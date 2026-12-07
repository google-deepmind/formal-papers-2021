module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haishan Ye, Dachao Lin, Zhihua Zhang,
   Xiangyu Chang, "Explicit Superlinear Convergence Rates of The SR1 Algorithm",
   arXiv:2105.07162, https://arxiv.org/abs/2105.07162. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.SecondOrder.CubicRegularization.SR1
public import PaperLib.Probability.Concentration.RidgeLeverage
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.LinearAlgebra.Matrix.Woodbury
import PaperLib.Optimization.SelfConcordant.MatrixBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Symmetric Rank-1 (SR1) Update, Spectral Rank Reduction, and Potential Functions

Matrix-analytic foundations of the Symmetric Rank-1 ($\mathrm{SR1}$) quasi-Newton update from
Sections 1.2 and 2 (together with Proposition 1 and the log-sum-exp telescoping inequality used in
Sections 3 and 4) of Haishan Ye, Dachao Lin, Zhihua Zhang, and Xiangyu Chang, *Explicit Superlinear
Convergence Rates of The SR1 Algorithm* (`arXiv:2105.07162v3`), in Lean with standard axioms,
reusing `Matrix.ellipsoidNorm` (`PaperLib.Probability.Concentration.RidgeLeverage`) and
`Optimization.sr1Update` (`PaperLib.Optimization.CubicRegularization.SR1`):

1. **Conditioning and matrix-weighted seminorms**: `conditionNumber`, `matrixNorm` (reusing
   `Matrix.ellipsoidNorm`), `matrixInner`, positive-definite definiteness, Loewner monotonicity,
   and inverse-norm scaling under `A ≤ c • B`.
2. **SR1 update, null-space stability, and secant equation**: `sr1Update` (reusing
   `Optimization.sr1Update G u (A *ᵥ u)`), outer-product and matrix-product equivalence, PSD
   null-space equivalence `u ⬝ᵥ ((G - A) *ᵥ u) = 0 ↔ (G - A) *ᵥ u = 0`, exact secant equation
   `sr1Update A G u *ᵥ u = A *ᵥ u`, and kernel monotonicity.
3. **Loewner sandwich preservation**: `A ≤ sr1Update A G u ≤ G ≤ η • A` and `PosDef` preservation.
4. **Trace potential and spectral contraction**: `tracePotential`, `posSemidefMaxEig`,
   `posSemidefMinNonzeroEig`, `posSemidefCondNumber`, operator bound `λ_min(R) • R ≤ R * R`, and
   trace contraction.
5. **Exact rank decrease by one and eigenvalue interlacing**:
   `(sr1Update A G u - A).rank = (G - A).rank - 1` when `0 < u ⬝ᵥ ((G - A) *ᵥ u)`, Weyl rank-one
   interlacing, and monotonicity of `posSemidefCondNumber`.
6. **Log-determinant potential, inverse SR1 update, and measure `ν(A, G, u)`**:
   `logDetPotential`, `sr1MeasureSq`, `sr1Measure`, Sherman–Morrison inverse SR1 update, one-step
   decrease `ln(1 + ν(A, G, u)^2)`, and `(uᵀ (G - A) G₊⁻¹ (G - A) u) / (uᵀ G u) ≤ ν(A, G, u)^2`.
7. **Convexity of `t ↦ ln(1 + e^t)` and superlinear telescoping bounds**: global convexity and
   zero-safe Jensen telescoping ratio bounds.
8. **Non-diagonal `Fin 2` benchmark witnesses**: two-step rank reduction `2 → 1 → 0` and
   rank-deficient Rayleigh behavior.

## Main declarations

- `conditionNumber`, `matrixNorm`, `matrixInner`, `matrixNorm_inv_le_of_le_smul`, `sr1Update`,
  `dotProduct_sub_mulVec_eq_zero_iff`, `sr1Update_mulVec_self`, `ker_sub_le_ker_sr1Update_sub`.
- `le_sr1Update`, `sr1Update_le`, `posDef_sr1Update`, `sr1Update_loewner_sandwich`,
  `tracePotential`, `posSemidefMaxEig`, `posSemidefMinNonzeroEig`, `posSemidefCondNumber`,
  `tracePotential_sr1Update_le`.
- `rank_sr1Update_sub`, `posSemidefCondNumber_sr1Update_sub_le`, `logDetPotential`,
  `sr1MeasureSq`, `sr1Measure`, `inv_sr1Update`, `logDetPotential_sub_sr1Update`,
  `div_le_sq_sr1Measure`, `convexOn_log_one_add_exp`, `telescoping_ratio_bound_of_sum_log_le`,
  `sr1Update_nonDiag_fin_two_witness`, `rayleigh_lt_minNonzeroEig_rankDeficient_fin_two`.

## Source correspondence

Read against `sr1.tex` (`arXiv:2105.07162v3`):

- Section 1.2 (``, ``, ``): `conditionNumber`,
  `matrixNorm` (via `Matrix.ellipsoidNorm`), `matrixInner`, `posDef_of_le`,
  `matrixNorm_le_matrixNorm_of_le`, `matrixNorm_inv_le_of_le_smul`.
- Section 2 (``) and Section 4.3, Proposition 1 (``): `sr1Update`
  (via `Optimization.sr1Update`), `sub_mul_vecMulVec_mul_sub`,
  `dotProduct_sub_mulVec_eq_zero_iff`, `sr1Update_eq_of_dotProduct_eq_zero`,
  `sr1Update_mulVec_self`, `ker_sub_le_ker_sr1Update_sub`.
- Section 2, Lemma 1 (``, ``): `le_sr1Update`, `sr1Update_le`,
  `posDef_sr1Update`, `sr1Update_loewner_sandwich`.
- Section 2 (``) and Lemma 2 (``): `tracePotential`,
  `posSemidefMaxEig`, `posSemidefMinNonzeroEig`, `posSemidefCondNumber`,
  `posSemidefMinNonzeroEig_smul_le_mul_self`, `tracePotential_sr1Update_le`.
- Section 2, unlabelled Lemma 3 (`sr1.tex` lines 407–417): `rank_sr1Update_sub`,
  `posSemidefMaxEig_sr1Update_sub_le`, `posSemidefMinNonzeroEig_le_sr1Update_sub`,
  `posSemidefCondNumber_sr1Update_sub_le`.
- Section 2 (``, ``, ``), unlabelled Lemma 4
  (`sr1.tex` lines 457–462, ``), and Lemma 5 (``, ``):
  `logDetPotential`, `sr1MeasureSq`, `sr1Measure`, `inv_sr1Update`,
  `logDetPotential_sub_sr1Update`, `div_le_sq_sr1Measure`.
- Sections 3–4 (Theorems 3 and 6, Corollary 7): `logDetPotential_sub_smul_right`,
  `neg_card_mul_log_le_logDetPotential_sub_left`, `convexOn_log_one_add_exp`,
  `telescoping_ratio_bound_of_sum_log_le`, `exp_sub_one_le_div_one_sub`, `exp_sub_one_le_two_mul`.

## Formalization notes

- In the proof of Lemma 2 (``, `sr1.tex` lines 384–403 of `arXiv:2105.07162v3`),
  the lemma statement holds as written, whereas the intermediate step bounding
  `(u^\top (G - A)^2 u) / (u^\top (G - A) u)` below via `(u^\top (G - A) u) / (u^\top u) \ge
  \lambda_{\min}(G - A)` (where `\lambda_{\min}(G - A)` is the smallest nonzero eigenvalue) fails
  when `G - A` has a nontrivial kernel (`rayleigh_lt_minNonzeroEig_rankDeficient_fin_two`). Instead,
  `\lambda_{\min}(G - A) (G - A) \preceq (G - A)^2` (`posSemidefMinNonzeroEig_smul_le_mul_self`)
  gives `(u^\top (G - A)^2 u) / (u^\top (G - A) u) \ge \lambda_{\min}(G - A)` directly.
-/

@[expose] public section

namespace Papers.arxiv_2105_07162

open scoped Matrix MatrixOrder

/-! ### 1. Condition Number, Matrix-Weighted Seminorms, and Matrix Inner Product -/

section ConditioningAndNorms

/-- Condition number `κ = L / μ` associated with strong-convexity modulus `μ` and smoothness `L`. -/
noncomputable def conditionNumber (μ L : ℝ) : ℝ := L / μ
theorem conditionNumber_def (μ L : ℝ) : conditionNumber μ L = L / μ := rfl
theorem conditionNumber_pos {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) : 0 < conditionNumber μ L :=
  div_pos hL hμ
theorem one_le_conditionNumber {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    1 ≤ conditionNumber μ L := (one_le_div hμ).mpr hμL

variable {ι : Type*} [Fintype ι]

/-- Matrix-weighted seminorm `‖x‖_A = √(xᵀ A x)` on `ι → ℝ`, reusing `Matrix.ellipsoidNorm`. -/
noncomputable abbrev matrixNorm (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := Matrix.ellipsoidNorm A x
theorem matrixNorm_def (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    matrixNorm A x = Real.sqrt (x ⬝ᵥ (A *ᵥ x)) := Matrix.ellipsoidNorm_def A x
theorem matrixNorm_zero (A : Matrix ι ι ℝ) : matrixNorm A 0 = 0 :=
  Matrix.ellipsoidNorm_zero A
theorem matrixNorm_neg (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    matrixNorm A (-x) = matrixNorm A x := by
  simp [matrixNorm_def, Matrix.mulVec_neg]
theorem matrixNorm_smul (A : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    matrixNorm A (c • x) = |c| * matrixNorm A x := by
  rw [matrixNorm_def, matrixNorm_def, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
theorem matrixNorm_smul_matrix {c : ℝ} (hc : 0 ≤ c) (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    matrixNorm (c • A) x = Real.sqrt c * matrixNorm A x := by
  rw [matrixNorm_def, matrixNorm_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Real.sqrt_mul hc]
theorem matrixNorm_nonneg (A : Matrix ι ι ℝ) (x : ι → ℝ) : 0 ≤ matrixNorm A x :=
  Real.sqrt_nonneg _
theorem sq_matrixNorm {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (x : ι → ℝ) :
    matrixNorm A x ^ 2 = x ⬝ᵥ (A *ᵥ x) :=
  Matrix.ellipsoidNorm_sq hA x
theorem matrixNorm_eq_zero_iff {A : Matrix ι ι ℝ} (hA : A.PosDef) (x : ι → ℝ) :
    matrixNorm A x = 0 ↔ x = 0 := by
  rw [matrixNorm_def, Real.sqrt_eq_zero (by simpa using hA.posSemidef.dotProduct_mulVec_nonneg x)]
  refine ⟨fun hx ↦ ?_, fun hx ↦ by simp [hx]⟩
  by_contra hne
  linarith [show 0 < x ⬝ᵥ (A *ᵥ x) by simpa using hA.dotProduct_mulVec_pos hne]
theorem matrixNorm_pos_iff {A : Matrix ι ι ℝ} (hA : A.PosDef) (x : ι → ℝ) :
    0 < matrixNorm A x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (matrixNorm_nonneg A x), ne_comm, Ne,
    matrixNorm_eq_zero_iff hA]
theorem matrixNorm_le_matrixNorm_of_le {A B : Matrix ι ι ℝ} (hAB : A ≤ B) (x : ι → ℝ) :
    matrixNorm A x ≤ matrixNorm B x :=
  Real.sqrt_le_sqrt (Matrix.dotProduct_mulVec_le_of_loewner hAB x)

omit [Fintype ι] in
/-- If `A` is positive definite and `A ≤ B`, then `B` is positive definite. -/
theorem posDef_of_le {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hAB : A ≤ B) : B.PosDef := by
  simpa only [add_sub_cancel] using hA.add_posSemidef (Matrix.le_iff.mp hAB)

private lemma inv_smul_real [DecidableEq ι] {c : ℝ} (hc : c ≠ 0) (B : Matrix ι ι ℝ) :
    (c • B)⁻¹ = c⁻¹ • B⁻¹ := by
  let _ : Invertible c := invertibleOfNonzero hc
  by_cases hdet : IsUnit B.det
  · rw [Matrix.inv_smul B c hdet, invOf_eq_inv]
  · have hcdet : ¬ IsUnit (c • B).det := by
      rw [Matrix.det_smul, IsUnit.mul_iff]; exact fun h ↦ hdet h.2
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet,
      Matrix.nonsing_inv_apply_not_isUnit _ hcdet, smul_zero]

/-- If `A` is positive definite, `0 < c`, and `A ≤ c • B`, then `B.PosDef` and `B⁻¹ ≤ c • A⁻¹`. -/
theorem inv_le_smul_inv_of_le_smul [DecidableEq ι] {A B : Matrix ι ι ℝ} {c : ℝ}
    (hA : A.PosDef) (hc : 0 < c) (hAB : A ≤ c • B) :
    B.PosDef ∧ B⁻¹ ≤ c • A⁻¹ := by
  have hcB : (c • B).PosDef := posDef_of_le hA hAB
  have hB : B.PosDef := by
    simpa only [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] using hcB.smul (inv_pos.mpr hc)
  have hinv : (c • B)⁻¹ ≤ A⁻¹ := hA.inv_le_inv hAB
  rw [inv_smul_real hc.ne'] at hinv
  have hscaled := smul_le_smul_of_nonneg_left hinv hc.le
  rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul] at hscaled
  exact ⟨hB, hscaled⟩

/-- Inverse matrix-norm comparison: if `A` is positive definite, `0 < c`, and `A ≤ c • B`, then
`matrixNorm B⁻¹ x ≤ √c * matrixNorm A⁻¹ x` for every `x : ι → ℝ`. -/
theorem matrixNorm_inv_le_of_le_smul [DecidableEq ι] {A B : Matrix ι ι ℝ} {c : ℝ}
    (hA : A.PosDef) (hc : 0 < c) (hAB : A ≤ c • B) (x : ι → ℝ) :
    matrixNorm B⁻¹ x ≤ Real.sqrt c * matrixNorm A⁻¹ x := by
  rw [← matrixNorm_smul_matrix hc.le]
  exact matrixNorm_le_matrixNorm_of_le (inv_le_smul_inv_of_le_smul hA hc hAB).2 x

/-- Frobenius inner product `⟨A, B⟩ = tr(Aᵀ B)` of two square matrices. -/
def matrixInner (A B : Matrix ι ι ℝ) : ℝ := (Matrix.transpose A * B).trace
theorem matrixInner_def (A B : Matrix ι ι ℝ) : matrixInner A B = (Aᵀ * B).trace := rfl
theorem matrixInner_comm (A B : Matrix ι ι ℝ) : matrixInner A B = matrixInner B A := by
  rw [matrixInner_def, matrixInner_def, ← Matrix.trace_transpose, Matrix.transpose_mul,
    Matrix.transpose_transpose]
theorem matrixInner_self_nonneg (A : Matrix ι ι ℝ) : 0 ≤ matrixInner A A := by
  rw [matrixInner_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg

end ConditioningAndNorms

/-! ### 2. Symmetric Rank-1 Update, Null-Space Stability, and Secant Equation -/

section SR1Definition

set_option linter.unusedFintypeInType false

open PaperLib

variable {ι : Type*} [Fintype ι]

/-- Symmetric Rank-1 (`SR1`) quasi-Newton update of `G` toward target `A` along direction `u`,
reusing `Optimization.sr1Update G u (A *ᵥ u)`. -/
noncomputable abbrev sr1Update (A G : Matrix ι ι ℝ) (u : ι → ℝ) : Matrix ι ι ℝ :=
  Optimization.sr1Update G u (A *ᵥ u)
theorem sr1Update_eq_sub (A G : Matrix ι ι ℝ) (u : ι → ℝ) :
    sr1Update A G u =
      G - (1 / (u ⬝ᵥ ((G - A) *ᵥ u))) • Matrix.vecMulVec ((G - A) *ᵥ u) ((G - A) *ᵥ u) := by
  have hres : Optimization.sr1Residual G u (A *ᵥ u) = -((G - A) *ᵥ u) := by
    ext i; simp [Optimization.sr1Residual_apply, Matrix.sub_mulVec]
  have hdot : u ⬝ᵥ Optimization.sr1Residual G u (A *ᵥ u) = -(u ⬝ᵥ ((G - A) *ᵥ u)) := by
    rw [hres, dotProduct_neg]
  ext i j
  rw [sr1Update, Optimization.sr1Update_apply, hdot, hres]
  simp only [Pi.neg_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  ring
theorem sr1Update_def (A G : Matrix ι ι ℝ) (u : ι → ℝ) :
    sr1Update A G u =
      if (G - A) *ᵥ u = 0 then G
      else G - (1 / (u ⬝ᵥ ((G - A) *ᵥ u))) • Matrix.vecMulVec ((G - A) *ᵥ u) ((G - A) *ᵥ u) := by
  rw [sr1Update_eq_sub]; split_ifs with h <;> simp [h]
theorem sr1Update_of_sub_mulVec_eq_zero {A G : Matrix ι ι ℝ} {u : ι → ℝ}
    (h : (G - A) *ᵥ u = 0) : sr1Update A G u = G := by
  rw [sr1Update_eq_sub, h, Matrix.vecMulVec_zero, smul_zero, sub_zero]
theorem sr1Update_of_sub_mulVec_ne_zero {A G : Matrix ι ι ℝ} {u : ι → ℝ}
    (h : (G - A) *ᵥ u ≠ 0) :
    sr1Update A G u =
      G - (1 / (u ⬝ᵥ ((G - A) *ᵥ u))) • Matrix.vecMulVec ((G - A) *ᵥ u) ((G - A) *ᵥ u) := by
  simp [sr1Update_def, h]
theorem sr1Update_zero_right (A G : Matrix ι ι ℝ) : sr1Update A G 0 = G := by
  simp [sr1Update_def]
theorem sr1Update_self (A : Matrix ι ι ℝ) (u : ι → ℝ) : sr1Update A A u = A := by
  simp [sr1Update_def]
theorem mul_vecMulVec_mul_transpose (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    M * Matrix.vecMulVec u u * Mᵀ = Matrix.vecMulVec (M *ᵥ u) (M *ᵥ u) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
theorem sub_mul_vecMulVec_mul_sub {A G : Matrix ι ι ℝ} (hSymm : (G - A).IsSymm) (u : ι → ℝ) :
    (G - A) * Matrix.vecMulVec u u * (G - A) =
      Matrix.vecMulVec ((G - A) *ᵥ u) ((G - A) *ᵥ u) := by
  simpa only [hSymm.eq] using mul_vecMulVec_mul_transpose (G - A) u
theorem sr1Update_eq_sub_mul_vecMulVec_mul_sub {A G : Matrix ι ι ℝ} (hSymm : (G - A).IsSymm)
    (u : ι → ℝ) :
    sr1Update A G u =
      G - (1 / (u ⬝ᵥ ((G - A) *ᵥ u))) • ((G - A) * Matrix.vecMulVec u u * (G - A)) := by
  rw [sr1Update_eq_sub, sub_mul_vecMulVec_mul_sub hSymm]

omit [Fintype ι] in
private lemma isSymm_vecMulVec_self (w : ι → ℝ) : (Matrix.vecMulVec w w).IsSymm := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

theorem isSymm_sr1Update (A : Matrix ι ι ℝ) {G : Matrix ι ι ℝ} (hG : G.IsSymm) (u : ι → ℝ) :
    (sr1Update A G u).IsSymm :=
  Optimization.isSymm_sr1Update hG u (A *ᵥ u)

private lemma dotProduct_mulVec_symm {M : Matrix ι ι ℝ} (hM : M.IsSymm) (x y : ι → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
private lemma dotProduct_mul_mul_mulVec {R M : Matrix ι ι ℝ} (hR : R.IsSymm) (u : ι → ℝ) :
    u ⬝ᵥ ((R * M * R) *ᵥ u) = (R *ᵥ u) ⬝ᵥ (M *ᵥ (R *ᵥ u)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hR.eq, ← Matrix.mulVec_mulVec]
private lemma vecMulVec_mulVec (v w x : ι → ℝ) :
    Matrix.vecMulVec v w *ᵥ x = (w ⬝ᵥ x) • v := by
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_comm, mul_left_comm]

/-- Null-space stability under `A ≤ G`: `u ⬝ᵥ ((G - A) *ᵥ u) = 0 ↔ (G - A) *ᵥ u = 0`. -/
theorem dotProduct_sub_mulVec_eq_zero_iff {A G : Matrix ι ι ℝ} (hAG : A ≤ G) (u : ι → ℝ) :
    u ⬝ᵥ ((G - A) *ᵥ u) = 0 ↔ (G - A) *ᵥ u = 0 := by
  simpa using (Matrix.le_iff.mp hAG).dotProduct_mulVec_zero_iff

/-- Strict positivity equivalence under `A ≤ G`: `0 < u ⬝ᵥ ((G - A) *ᵥ u) ↔ (G - A) *ᵥ u ≠ 0`. -/
theorem dotProduct_sub_mulVec_pos_iff {A G : Matrix ι ι ℝ} (hAG : A ≤ G) (u : ι → ℝ) :
    0 < u ⬝ᵥ ((G - A) *ᵥ u) ↔ (G - A) *ᵥ u ≠ 0 := by
  have hnn : 0 ≤ u ⬝ᵥ ((G - A) *ᵥ u) := by
    simpa using (Matrix.le_iff.mp hAG).dotProduct_mulVec_nonneg u
  rw [lt_iff_le_and_ne, and_iff_right hnn, ne_comm, Ne, dotProduct_sub_mulVec_eq_zero_iff hAG]

/-- Stability when the denominator vanishes: if `A ≤ G` and `u ⬝ᵥ ((G - A) *ᵥ u) = 0`, then
`(G - A) *ᵥ u = 0` and `sr1Update A G u = G`. -/
theorem sr1Update_eq_of_dotProduct_eq_zero {A G : Matrix ι ι ℝ} (hAG : A ≤ G) {u : ι → ℝ}
    (hu : u ⬝ᵥ ((G - A) *ᵥ u) = 0) :
    (G - A) *ᵥ u = 0 ∧ sr1Update A G u = G := by
  have h0 : (G - A) *ᵥ u = 0 := (dotProduct_sub_mulVec_eq_zero_iff hAG u).mp hu
  exact ⟨h0, sr1Update_of_sub_mulVec_eq_zero h0⟩

/-- Residual secant identity: when `A ≤ G`, `(sr1Update A G u - A) *ᵥ u = 0` for every `u`. -/
theorem sr1Update_sub_mulVec_self {A G : Matrix ι ι ℝ} (hAG : A ≤ G) (u : ι → ℝ) :
    (sr1Update A G u - A) *ᵥ u = 0 := by
  by_cases h0 : (G - A) *ᵥ u = 0
  · rw [sr1Update_of_sub_mulVec_eq_zero h0, h0]
  · have hpos : 0 < u ⬝ᵥ ((G - A) *ᵥ u) := (dotProduct_sub_mulVec_pos_iff hAG u).mpr h0
    have hne : ((G - A) *ᵥ u) ⬝ᵥ u ≠ 0 := by rw [dotProduct_comm]; exact hpos.ne'
    rw [sr1Update_of_sub_mulVec_ne_zero h0, sub_right_comm, Matrix.sub_mulVec, Matrix.smul_mulVec,
      vecMulVec_mulVec, dotProduct_comm u ((G - A) *ᵥ u), smul_smul, one_div_mul_cancel hne,
      one_smul, sub_self]

/-- Exact secant equation: when `A ≤ G`, `sr1Update A G u *ᵥ u = A *ᵥ u` for every `u : ι → ℝ`. -/
theorem sr1Update_mulVec_self {A G : Matrix ι ι ℝ} (hAG : A ≤ G) (u : ι → ℝ) :
    sr1Update A G u *ᵥ u = A *ᵥ u := by
  have h := sr1Update_sub_mulVec_self hAG u; rwa [Matrix.sub_mulVec, sub_eq_zero] at h

/-- Kernel preservation for symmetric residuals: if `G - A` is symmetric and `(G - A) *ᵥ v = 0`,
then `(sr1Update A G u - A) *ᵥ v = 0`. -/
theorem sr1Update_sub_mulVec_of_sub_mulVec_eq_zero {A G : Matrix ι ι ℝ} (hSymm : (G - A).IsSymm)
    (u : ι → ℝ) {v : ι → ℝ} (hv : (G - A) *ᵥ v = 0) :
    (sr1Update A G u - A) *ᵥ v = 0 := by
  have horth : ((G - A) *ᵥ u) ⬝ᵥ v = 0 := by
    rw [dotProduct_comm, dotProduct_mulVec_symm hSymm v u, hv, dotProduct_zero]
  rw [sr1Update_eq_sub, sub_right_comm, Matrix.sub_mulVec, hv, Matrix.smul_mulVec,
    vecMulVec_mulVec, horth, zero_smul, smul_zero, sub_self]

/-- Secant preservation along prior directions: if `G - A` is symmetric and `(G - A) *ᵥ v = 0`,
then `sr1Update A G u *ᵥ v = A *ᵥ v`. -/
theorem sr1Update_mulVec_of_sub_mulVec_eq_zero {A G : Matrix ι ι ℝ} (hSymm : (G - A).IsSymm)
    (u : ι → ℝ) {v : ι → ℝ} (hv : (G - A) *ᵥ v = 0) :
    sr1Update A G u *ᵥ v = A *ᵥ v := by
  have h := sr1Update_sub_mulVec_of_sub_mulVec_eq_zero hSymm u hv
  rwa [Matrix.sub_mulVec, sub_eq_zero] at h

/-- Kernel monotonicity of the SR1 residual operator under `A ≤ G`. -/
theorem ker_sub_le_ker_sr1Update_sub [DecidableEq ι] {A G : Matrix ι ι ℝ} (hAG : A ≤ G)
    (u : ι → ℝ) :
    LinearMap.ker (Matrix.toLin' (G - A)) ≤
      LinearMap.ker (Matrix.toLin' (sr1Update A G u - A)) := by
  have hSymm := Matrix.isHermitian_iff_isSymm.mp (Matrix.le_iff.mp hAG).isHermitian
  intro v hv
  simp only [LinearMap.mem_ker, Matrix.toLin'_apply] at hv ⊢
  exact sr1Update_sub_mulVec_of_sub_mulVec_eq_zero hSymm u hv

end SR1Definition

/-! ### 3. Loewner Order Sandwich Preservation -/

section LoewnerSandwich

set_option linter.unusedFintypeInType false

variable {ι : Type*} [Fintype ι]

/-- Upper Loewner bound: when `A ≤ G`, `sr1Update A G u ≤ G` for every `u : ι → ℝ`. -/
theorem sr1Update_le {A G : Matrix ι ι ℝ} (hAG : A ≤ G) (u : ι → ℝ) :
    sr1Update A G u ≤ G := by
  rw [Matrix.le_iff, sr1Update_eq_sub, sub_sub_cancel]
  have hnn : 0 ≤ 1 / (u ⬝ᵥ ((G - A) *ᵥ u)) :=
    one_div_nonneg.mpr (by simpa using (Matrix.le_iff.mp hAG).dotProduct_mulVec_nonneg u)
  have hpsd : (Matrix.vecMulVec ((G - A) *ᵥ u) ((G - A) *ᵥ u)).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star ((G - A) *ᵥ u)
  exact hpsd.smul hnn

/-- Lower Loewner bound: when `A ≤ G`, `A ≤ sr1Update A G u` for every `u : ι → ℝ`. -/
theorem le_sr1Update {A G : Matrix ι ι ℝ} (hAG : A ≤ G) (u : ι → ℝ) :
    A ≤ sr1Update A G u := by
  rw [Matrix.le_iff]
  set R : Matrix ι ι ℝ := G - A
  have hR : R.PosSemidef := Matrix.le_iff.mp hAG
  have hR_symm : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR.isHermitian
  by_cases h0 : R *ᵥ u = 0
  · rwa [sr1Update_of_sub_mulVec_eq_zero h0]
  · have hpos : 0 < u ⬝ᵥ (R *ᵥ u) := (dotProduct_sub_mulVec_pos_iff hAG u).mpr h0
    have hHerm : (sr1Update A G u - A).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm, sr1Update_eq_sub, sub_right_comm]
      exact hR_symm.sub ((isSymm_vecMulVec_self (R *ᵥ u)).smul _)
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
    rw [star_trivial, sr1Update_of_sub_mulVec_ne_zero h0, sub_right_comm, Matrix.sub_mulVec,
      dotProduct_sub, Matrix.smul_mulVec, vecMulVec_mulVec, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
    set α : ℝ := u ⬝ᵥ (R *ᵥ u)
    set β : ℝ := x ⬝ᵥ (R *ᵥ u)
    have hβ_comm : (R *ᵥ u) ⬝ᵥ x = β := dotProduct_comm (R *ᵥ u) x
    have huRx : u ⬝ᵥ (R *ᵥ x) = β := dotProduct_mulVec_symm hR_symm u x
    let z : ι → ℝ := α • x - β • u
    have hz_nn : 0 ≤ z ⬝ᵥ (R *ᵥ z) := by simpa using hR.dotProduct_mulVec_nonneg z
    have hz_eq : z ⬝ᵥ (R *ᵥ z) = α * (α * (x ⬝ᵥ (R *ᵥ x)) - β ^ 2) := by
      simp only [z, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, huRx]; ring
    rw [hz_eq] at hz_nn
    rw [hβ_comm, sub_nonneg, one_div, inv_mul_eq_div, div_le_iff₀ hpos]
    nlinarith [hpos, hz_nn]

/-- Positive definiteness preservation: if `A.PosDef` and `A ≤ G`, `(sr1Update A G u).PosDef`. -/
theorem posDef_sr1Update {A G : Matrix ι ι ℝ} (hA : A.PosDef) (hAG : A ≤ G) (u : ι → ℝ) :
    (sr1Update A G u).PosDef := posDef_of_le hA (le_sr1Update hAG u)

/-- Relative eigenvalue Loewner sandwich: `A ≤ sr1Update A G u ≤ G ≤ η • A`. -/
theorem sr1Update_loewner_sandwich {A G : Matrix ι ι ℝ} {η : ℝ}
    (hAG : A ≤ G) (hGη : G ≤ η • A) (u : ι → ℝ) :
    A ≤ sr1Update A G u ∧ sr1Update A G u ≤ G ∧ G ≤ η • A :=
  ⟨le_sr1Update hAG u, sr1Update_le hAG u, hGη⟩

/-- Positive-definite Loewner sandwich under `A.PosDef` and `A ≤ G ≤ η • A`. -/
theorem sr1Update_posDef_sandwich {A G : Matrix ι ι ℝ} {η : ℝ}
    (hA : A.PosDef) (hAG : A ≤ G) (hGη : G ≤ η • A) (u : ι → ℝ) :
    (sr1Update A G u).PosDef ∧ A ≤ sr1Update A G u ∧ sr1Update A G u ≤ G ∧ G ≤ η • A :=
  ⟨posDef_sr1Update hA hAG u, le_sr1Update hAG u, sr1Update_le hAG u, hGη⟩

end LoewnerSandwich

/-! ### 4. Trace Potential, Sorted Eigenvalues, and Contraction Bound -/

section TracePotential

variable {ι : Type*} [Fintype ι]

/-- Trace potential `σ(A, G) = tr(G - A)` measuring the approximation gap when `A ≤ G`. -/
def tracePotential (A G : Matrix ι ι ℝ) : ℝ := (G - A).trace
theorem tracePotential_def (A G : Matrix ι ι ℝ) : tracePotential A G = (G - A).trace := rfl

@[simp, grind =]
theorem tracePotential_self (A : Matrix ι ι ℝ) : tracePotential A A = 0 := by
  simp [tracePotential_def]

theorem tracePotential_nonneg {A G : Matrix ι ι ℝ} (hAG : A ≤ G) : 0 ≤ tracePotential A G :=
  (Matrix.le_iff.mp hAG).trace_nonneg

/-- Under `A ≤ G`, `tracePotential A G = 0` holds if and only if `G = A`. -/
theorem tracePotential_eq_zero_iff {A G : Matrix ι ι ℝ} (hAG : A ≤ G) :
    tracePotential A G = 0 ↔ G = A := by
  classical
  rw [tracePotential_def]
  refine ⟨fun htr ↦ ?_, fun h ↦ by simp [h]⟩
  have hR : (G - A).PosSemidef := Matrix.le_iff.mp hAG
  let S : Matrix ι ι ℝ := CFC.sqrt (G - A)
  have hS_herm := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (G - A))).isHermitian
  have hSS : Sᴴ * S = G - A := by rw [hS_herm.eq]; exact CFC.sqrt_mul_sqrt_self (G - A) hR.nonneg
  rw [← hSS, Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at htr
  exact sub_eq_zero.mp (by rw [← hSS, htr, Matrix.mul_zero])

/-- The rank of a positive semidefinite matrix `R : Matrix ι ι ℝ` is at most `Fintype.card ι`. -/
theorem posSemidef_rank_le_card {R : Matrix ι ι ℝ} (hR : R.PosSemidef) :
    R.rank ≤ Fintype.card ι := by
  classical
  rw [hR.isHermitian.rank_eq_card_non_zero_eigenvalues₀]
  exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)

private lemma trace_vecMulVec_self (w : ι → ℝ) : (Matrix.vecMulVec w w).trace = w ⬝ᵥ w := by
  simp [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct]

/-- Exact one-step trace potential identity for `sr1Update`. -/
theorem tracePotential_sr1Update_eq {A G : Matrix ι ι ℝ} (hSymm : (G - A).IsSymm) (u : ι → ℝ) :
    tracePotential A (sr1Update A G u) =
      tracePotential A G - (u ⬝ᵥ (((G - A) * (G - A)) *ᵥ u)) / (u ⬝ᵥ ((G - A) *ᵥ u)) := by
  rw [tracePotential_def, tracePotential_def, sr1Update_eq_sub, sub_right_comm, Matrix.trace_sub,
    Matrix.trace_smul, trace_vecMulVec_self, smul_eq_mul, one_div_mul_eq_div]
  congr 2
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm.eq,
    dotProduct_comm]

/-- If `0 < u ⬝ᵥ ((G - A) *ᵥ u)`, then `0 < (G - A).rank`. -/
theorem rank_sub_pos_of_dotProduct_pos {A G : Matrix ι ι ℝ} {u : ι → ℝ}
    (hu : 0 < u ⬝ᵥ ((G - A) *ᵥ u)) : 0 < (G - A).rank := by
  by_contra! hr0
  have hrange : LinearMap.range (G - A).mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hr0)
  have hmem : (G - A).mulVecLin u ∈ (⊥ : Submodule ℝ (ι → ℝ)) :=
    hrange ▸ LinearMap.mem_range_self _ u
  have h0 : (G - A) *ᵥ u = 0 := Submodule.mem_bot ℝ |>.mp hmem
  simp [h0] at hu

variable [DecidableEq ι]

/-- Sorted eigenvalue `eigenvalues₀ i` of PSD `R` is strictly positive iff `(i : ℕ) < R.rank`. -/
theorem posSemidef_eigenvalues₀_pos_iff {R : Matrix ι ι ℝ} (hR : R.PosSemidef)
    (i : Fin (Fintype.card ι)) :
    0 < hR.isHermitian.eigenvalues₀ i ↔ (i : ℕ) < R.rank := by
  refine ⟨fun hpos ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra! hge; linarith [hR.eigenvalues₀_eq_zero_of_rank_le hge i le_rfl]
  · refine lt_of_le_of_ne (hR.eigenvalues₀_nonneg i) fun hz ↦ ?_
    have hle : R.rank ≤ (i : ℕ) := by
      rw [hR.rank_le_iff_eigenvalues₀_eq_zero]
      intro j hij
      linarith [hR.isHermitian.eigenvalues₀_antitone (Fin.le_def.mpr hij),
        hR.eigenvalues₀_nonneg j, hz]
    omega

/-- Largest eigenvalue `λ_max(R)` of a positive semidefinite matrix `R` (`0` if `R.rank = 0`). -/
noncomputable def posSemidefMaxEig (R : Matrix ι ι ℝ) (hR : R.PosSemidef) : ℝ :=
  if h : 0 < R.rank then
    hR.isHermitian.eigenvalues₀ ⟨0, lt_of_lt_of_le h (posSemidef_rank_le_card hR)⟩
  else 0

/-- Smallest nonzero eigenvalue `λ_min(R)` of a positive semidefinite matrix `R` (`0` if
`R.rank = 0`). -/
noncomputable def posSemidefMinNonzeroEig (R : Matrix ι ι ℝ) (hR : R.PosSemidef) : ℝ :=
  if h : 0 < R.rank then
    hR.isHermitian.eigenvalues₀ ⟨R.rank - 1,
      lt_of_lt_of_le (Nat.sub_lt h Nat.one_pos) (posSemidef_rank_le_card hR)⟩
  else 0

/-- Spectral condition number `κ(R) = λ_max(R) / λ_min(R)` on the nonzero eigenspace of `R`. -/
noncomputable def posSemidefCondNumber (R : Matrix ι ι ℝ) (hR : R.PosSemidef) : ℝ :=
  posSemidefMaxEig R hR / posSemidefMinNonzeroEig R hR

theorem posSemidefCondNumber_def (R : Matrix ι ι ℝ) (hR : R.PosSemidef) :
    posSemidefCondNumber R hR = posSemidefMaxEig R hR / posSemidefMinNonzeroEig R hR := rfl
theorem posSemidefMaxEig_eq_eigenvalues₀_zero {R : Matrix ι ι ℝ} (hR : R.PosSemidef)
    (hcard : 0 < Fintype.card ι) :
    posSemidefMaxEig R hR = hR.isHermitian.eigenvalues₀ ⟨0, hcard⟩ := by
  unfold posSemidefMaxEig; split_ifs with hr
  · rfl
  · exact (hR.eigenvalues₀_eq_zero_of_rank_le (by omega : R.rank ≤ 0) ⟨0, hcard⟩ le_rfl).symm
theorem posSemidefMaxEig_nonneg (R : Matrix ι ι ℝ) (hR : R.PosSemidef) :
    0 ≤ posSemidefMaxEig R hR := by
  unfold posSemidefMaxEig; split_ifs with hr; exacts [hR.eigenvalues₀_nonneg _, le_rfl]
theorem posSemidefMinNonzeroEig_nonneg (R : Matrix ι ι ℝ) (hR : R.PosSemidef) :
    0 ≤ posSemidefMinNonzeroEig R hR := by
  unfold posSemidefMinNonzeroEig; split_ifs with hr; exacts [hR.eigenvalues₀_nonneg _, le_rfl]
theorem posSemidefCondNumber_nonneg (R : Matrix ι ι ℝ) (hR : R.PosSemidef) :
    0 ≤ posSemidefCondNumber R hR :=
  div_nonneg (posSemidefMaxEig_nonneg R hR) (posSemidefMinNonzeroEig_nonneg R hR)
theorem posSemidefMinNonzeroEig_pos {R : Matrix ι ι ℝ} (hR : R.PosSemidef) (hr : 0 < R.rank) :
    0 < posSemidefMinNonzeroEig R hR := by
  simp only [posSemidefMinNonzeroEig, hr, ↓reduceDIte]
  exact (posSemidef_eigenvalues₀_pos_iff hR _).mpr (Nat.sub_lt hr Nat.one_pos)
theorem eigenvalues₀_le_posSemidefMaxEig {R : Matrix ι ι ℝ} (hR : R.PosSemidef)
    (i : Fin (Fintype.card ι)) :
    hR.isHermitian.eigenvalues₀ i ≤ posSemidefMaxEig R hR := by
  rw [posSemidefMaxEig_eq_eigenvalues₀_zero hR (Nat.zero_lt_of_lt i.2)]
  exact hR.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))
theorem posSemidefMinNonzeroEig_le_eigenvalues₀ {R : Matrix ι ι ℝ} (hR : R.PosSemidef)
    (i : Fin (Fintype.card ι)) (hi : (i : ℕ) < R.rank) :
    posSemidefMinNonzeroEig R hR ≤ hR.isHermitian.eigenvalues₀ i := by
  have hr : 0 < R.rank := Nat.zero_lt_of_lt hi
  simp only [posSemidefMinNonzeroEig, hr, ↓reduceDIte]
  exact hR.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
theorem posSemidefMinNonzeroEig_le_posSemidefMaxEig (R : Matrix ι ι ℝ) (hR : R.PosSemidef) :
    posSemidefMinNonzeroEig R hR ≤ posSemidefMaxEig R hR := by
  by_cases hr : 0 < R.rank
  · simp only [posSemidefMinNonzeroEig, posSemidefMaxEig, hr, ↓reduceDIte]
    exact hR.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))
  · simp [posSemidefMinNonzeroEig, posSemidefMaxEig, hr]
theorem one_le_posSemidefCondNumber {R : Matrix ι ι ℝ} (hR : R.PosSemidef) (hr : 0 < R.rank) :
    1 ≤ posSemidefCondNumber R hR :=
  (one_le_div (posSemidefMinNonzeroEig_pos hR hr)).mpr
    (posSemidefMinNonzeroEig_le_posSemidefMaxEig R hR)

/-- The trace of a positive semidefinite matrix equals the sum of all its sorted eigenvalues. -/
theorem trace_eq_sum_eigenvalues₀ (R : Matrix ι ι ℝ) (hR : R.PosSemidef) :
    R.trace = ∑ i : Fin (Fintype.card ι), hR.isHermitian.eigenvalues₀ i := by
  have htr : R.trace = ∑ j : ι, hR.isHermitian.eigenvalues j := by
    simpa using hR.isHermitian.trace_eq_sum_eigenvalues
  rw [htr, ← Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)))]
  simp only [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq]

/-- When `R.rank ≤ d ≤ Fintype.card ι`, `R.trace` equals the sum of the first `d` sorted
eigenvalues. -/
theorem trace_eq_sum_eigenvalues₀_of_rank_le {R : Matrix ι ι ℝ} (hR : R.PosSemidef) {d : ℕ}
    (hrank : R.rank ≤ d) (hd : d ≤ Fintype.card ι) :
    R.trace = ∑ i : Fin d, hR.isHermitian.eigenvalues₀ ⟨i.1, lt_of_lt_of_le i.2 hd⟩ := by
  rw [trace_eq_sum_eigenvalues₀ R hR]
  have h1 : (∑ k : Fin (Fintype.card ι), hR.isHermitian.eigenvalues₀ k) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card ι) ↦ (k : ℕ) < d),
        hR.isHermitian.eigenvalues₀ k := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
    exact hR.eigenvalues₀_eq_zero_of_rank_le hrank k hk
  rw [h1]
  refine Finset.sum_bij (fun (k : Fin (Fintype.card ι)) hk ↦
      (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin d))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun b _ ↦ ⟨⟨b.1, lt_of_lt_of_le b.2 hd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- The trace of PSD `R` equals the sum of its `R.rank` positive sorted eigenvalues. -/
theorem trace_eq_sum_rank_eigenvalues₀ (R : Matrix ι ι ℝ) (hR : R.PosSemidef) :
    R.trace = ∑ i : Fin R.rank,
      hR.isHermitian.eigenvalues₀ ⟨i.1, lt_of_lt_of_le i.2 (posSemidef_rank_le_card hR)⟩ :=
  trace_eq_sum_eigenvalues₀_of_rank_le hR le_rfl (posSemidef_rank_le_card hR)

theorem trace_le_rank_mul_posSemidefMaxEig (R : Matrix ι ι ℝ) (hR : R.PosSemidef) :
    R.trace ≤ (R.rank : ℝ) * posSemidefMaxEig R hR := by
  rw [trace_eq_sum_rank_eigenvalues₀ R hR]
  exact (Finset.sum_le_sum fun _ _ ↦ eigenvalues₀_le_posSemidefMaxEig hR _).trans_eq (by simp)

theorem posSemidefMinNonzeroEig_le_trace {R : Matrix ι ι ℝ} (hR : R.PosSemidef) (hr : 0 < R.rank) :
    posSemidefMinNonzeroEig R hR ≤ R.trace := by
  rw [trace_eq_sum_rank_eigenvalues₀ R hR]
  have hsum : (∑ _i : Fin R.rank, posSemidefMinNonzeroEig R hR) ≤
      ∑ i : Fin R.rank,
        hR.isHermitian.eigenvalues₀ ⟨i.1, lt_of_lt_of_le i.2 (posSemidef_rank_le_card hR)⟩ :=
    Finset.sum_le_sum fun i _ ↦ posSemidefMinNonzeroEig_le_eigenvalues₀ hR _ i.2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  nlinarith [posSemidefMinNonzeroEig_pos hR hr, (Nat.one_le_cast.mpr hr : (1 : ℝ) ≤ (R.rank : ℝ))]

theorem posSemidefMinNonzeroEig_eq_posSemidefMaxEig_of_rank_eq_one {R : Matrix ι ι ℝ}
    (hR : R.PosSemidef) (hr : R.rank = 1) :
    posSemidefMinNonzeroEig R hR = posSemidefMaxEig R hR := by
  simp [posSemidefMinNonzeroEig, posSemidefMaxEig, hr]

theorem trace_eq_posSemidefMinNonzeroEig_of_rank_eq_one {R : Matrix ι ι ℝ} (hR : R.PosSemidef)
    (hr : R.rank = 1) : R.trace = posSemidefMinNonzeroEig R hR := by
  simpa [posSemidefMinNonzeroEig, hr] using
    trace_eq_sum_eigenvalues₀_of_rank_le hR hr.le (hr ▸ posSemidef_rank_le_card hR)

theorem posSemidefCondNumber_eq_one_of_rank_eq_one {R : Matrix ι ι ℝ} (hR : R.PosSemidef)
    (hr : R.rank = 1) : posSemidefCondNumber R hR = 1 := by
  rw [posSemidefCondNumber_def, ← posSemidefMinNonzeroEig_eq_posSemidefMaxEig_of_rank_eq_one hR hr]
  exact div_self (posSemidefMinNonzeroEig_pos hR (by omega)).ne'

/-- Spectral operator square bound: `posSemidefMinNonzeroEig R hR • R ≤ R * R` for PSD `R`. -/
theorem posSemidefMinNonzeroEig_smul_le_mul_self {R : Matrix ι ι ℝ} (hR : R.PosSemidef) :
    posSemidefMinNonzeroEig R hR • R ≤ R * R := by
  let U : Matrix ι ι ℝ := hR.isHermitian.eigenvectorUnitary
  let d : ι → ℝ := hR.isHermitian.eigenvalues
  have hUT : Uᵀ = star U := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hstarU_U : star U * U = 1 := Unitary.coe_star_mul_self hR.isHermitian.eigenvectorUnitary
  have hR_eq : R = U * Matrix.diagonal d * star U := by
    simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq,
      U, d] using hR.isHermitian.spectral_theorem
  have hRR_eq : U * Matrix.diagonal (fun j ↦ (d j) ^ 2) * Uᵀ = R * R := by
    rw [hR_eq, hUT]
    calc
      U * Matrix.diagonal (fun j ↦ (d j) ^ 2) * star U
        = U * (Matrix.diagonal d * Matrix.diagonal d) * star U := by
          simp only [Matrix.diagonal_mul_diagonal, sq]
      _ = U * Matrix.diagonal d * (star U * U) * Matrix.diagonal d * star U := by
          rw [hstarU_U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (U * Matrix.diagonal d * star U) * (U * Matrix.diagonal d * star U) := by
          simp only [Matrix.mul_assoc]
  have hsmul_eq : U * Matrix.diagonal (fun j ↦ posSemidefMinNonzeroEig R hR * d j) * Uᵀ =
      posSemidefMinNonzeroEig R hR • R := by
    have hdiag : Matrix.diagonal (fun j ↦ posSemidefMinNonzeroEig R hR * d j) =
        posSemidefMinNonzeroEig R hR • Matrix.diagonal d := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, hUT, ← hR_eq]
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have hdiag_le : Matrix.diagonal (fun j ↦ posSemidefMinNonzeroEig R hR * d j) ≤
      Matrix.diagonal (fun j ↦ (d j) ^ 2) := by
    rw [Matrix.le_iff, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
    intro j
    have hdj : d j = hR.isHermitian.eigenvalues₀ (e.symm j) := by
      rw [← hR.isHermitian.eigenvalues_apply_equivOfCardEq (e.symm j)]
      change hR.isHermitian.eigenvalues j = hR.isHermitian.eigenvalues (e (e.symm j))
      rw [Equiv.apply_symm_apply]
    rw [hdj, sub_nonneg]
    by_cases hi : ((e.symm j : Fin (Fintype.card ι)) : ℕ) < R.rank
    · nlinarith [posSemidefMinNonzeroEig_le_eigenvalues₀ hR (e.symm j) hi,
        hR.eigenvalues₀_nonneg (e.symm j)]
    · simp [hR.eigenvalues₀_eq_zero_of_rank_le le_rfl (e.symm j) (by omega)]
  have hconj := Matrix.transpose_mul_mul_le_of_le hdiag_le Uᵀ
  rwa [Matrix.transpose_transpose, hsmul_eq, hRR_eq] at hconj

/-- Quadratic-square lower bound
`posSemidefMinNonzeroEig R hR * (u ⬝ᵥ (R *ᵥ u)) ≤ u ⬝ᵥ ((R * R) *ᵥ u)` for PSD `R`. -/
theorem posSemidefMinNonzeroEig_mul_dotProduct_le_sq {R : Matrix ι ι ℝ} (hR : R.PosSemidef)
    (u : ι → ℝ) :
    posSemidefMinNonzeroEig R hR * (u ⬝ᵥ (R *ᵥ u)) ≤ u ⬝ᵥ ((R * R) *ᵥ u) := by
  simpa only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
    Matrix.dotProduct_mulVec_le_of_loewner (posSemidefMinNonzeroEig_smul_le_mul_self hR) u

/-- Additive trace decrease: `σ(A, SR1(A, G, u)) ≤ σ(A, G) - λ_min(G - A)`. -/
theorem tracePotential_sr1Update_le_sub_minNonzeroEig {A G : Matrix ι ι ℝ} (hAG : A ≤ G)
    {u : ι → ℝ} (hu : 0 < u ⬝ᵥ ((G - A) *ᵥ u)) :
    tracePotential A (sr1Update A G u) ≤
      tracePotential A G - posSemidefMinNonzeroEig (G - A) (Matrix.le_iff.mp hAG) := by
  have hR : (G - A).PosSemidef := Matrix.le_iff.mp hAG
  have hSymm : (G - A).IsSymm := Matrix.isHermitian_iff_isSymm.mp hR.isHermitian
  rw [tracePotential_sr1Update_eq hSymm u]
  linarith [(le_div_iff₀ hu).mpr (posSemidefMinNonzeroEig_mul_dotProduct_le_sq hR u)]

/-- Multiplicative trace potential contraction: when `A ≤ G` and `0 < u ⬝ᵥ ((G - A) *ᵥ u)`,
`σ(A, SR1(A, G, u)) ≤ (1 - λ_min(G - A) / ∑_{i < rank(G - A)} λ_i(G - A)) * σ(A, G)`. -/
theorem tracePotential_sr1Update_le {A G : Matrix ι ι ℝ} (hAG : A ≤ G) {u : ι → ℝ}
    (hu : 0 < u ⬝ᵥ ((G - A) *ᵥ u)) :
    tracePotential A (sr1Update A G u) ≤
      (1 - posSemidefMinNonzeroEig (G - A) (Matrix.le_iff.mp hAG) /
        ∑ i : Fin (G - A).rank, (Matrix.le_iff.mp hAG).isHermitian.eigenvalues₀
          ⟨i.1, lt_of_lt_of_le i.2 (posSemidef_rank_le_card (Matrix.le_iff.mp hAG))⟩) *
        tracePotential A G := by
  let hR : (G - A).PosSemidef := Matrix.le_iff.mp hAG
  have hr : 0 < (G - A).rank := rank_sub_pos_of_dotProduct_pos hu
  have htr_pos : 0 < (G - A).trace :=
    lt_of_lt_of_le (posSemidefMinNonzeroEig_pos hR hr) (posSemidefMinNonzeroEig_le_trace hR hr)
  rw [← trace_eq_sum_rank_eigenvalues₀ (G - A) hR]
  have hstep := tracePotential_sr1Update_le_sub_minNonzeroEig hAG hu
  rw [tracePotential_def, tracePotential_def] at hstep ⊢
  have hident : (1 - posSemidefMinNonzeroEig (G - A) hR / (G - A).trace) * (G - A).trace =
      (G - A).trace - posSemidefMinNonzeroEig (G - A) hR := by
    rw [sub_mul, one_mul, div_mul_cancel₀ _ htr_pos.ne']
  linarith

/-- Condition-number trace contraction under `(G - A).rank ≤ d`:
`σ(A, SR1(A, G, u)) ≤ (1 - 1 / (d * κ(G - A))) * σ(A, G)`. -/
theorem tracePotential_sr1Update_le_of_rank_le {A G : Matrix ι ι ℝ} (hAG : A ≤ G) {u : ι → ℝ}
    (hu : 0 < u ⬝ᵥ ((G - A) *ᵥ u)) {d : ℕ} (hd : (G - A).rank ≤ d) :
    tracePotential A (sr1Update A G u) ≤
      (1 - 1 / ((d : ℝ) * posSemidefCondNumber (G - A) (Matrix.le_iff.mp hAG))) *
        tracePotential A G := by
  let hR : (G - A).PosSemidef := Matrix.le_iff.mp hAG
  have hr : 0 < (G - A).rank := rank_sub_pos_of_dotProduct_pos hu
  have hmin_pos : 0 < posSemidefMinNonzeroEig (G - A) hR := posSemidefMinNonzeroEig_pos hR hr
  have hmax_pos : 0 < posSemidefMaxEig (G - A) hR :=
    lt_of_lt_of_le hmin_pos (posSemidefMinNonzeroEig_le_posSemidefMaxEig (G - A) hR)
  have htr_le : (G - A).trace ≤ (d : ℝ) * posSemidefMaxEig (G - A) hR :=
    (trace_le_rank_mul_posSemidefMaxEig (G - A) hR).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) hmax_pos.le)
  have htr_pos : 0 < (G - A).trace :=
    lt_of_lt_of_le hmin_pos (posSemidefMinNonzeroEig_le_trace hR hr)
  have hstep := tracePotential_sr1Update_le_sub_minNonzeroEig hAG hu
  have hdiv : 1 / ((d : ℝ) * posSemidefCondNumber (G - A) hR) ≤
      posSemidefMinNonzeroEig (G - A) hR / (G - A).trace := by
    rw [posSemidefCondNumber_def, ← mul_div_assoc, one_div_div]
    exact div_le_div_of_nonneg_left hmin_pos.le htr_pos htr_le
  have hmul : (1 / ((d : ℝ) * posSemidefCondNumber (G - A) hR)) * (G - A).trace ≤
      posSemidefMinNonzeroEig (G - A) hR := by
    have h := mul_le_mul_of_nonneg_right hdiv htr_pos.le; rwa [div_mul_cancel₀ _ htr_pos.ne'] at h
  rw [tracePotential_def, tracePotential_def] at hstep ⊢; nlinarith

end TracePotential

/-! ### 5. Exact Rank Reduction by One and Condition Number Monotonicity -/

section RankAndInterlacing

variable {ι : Type*} [Fintype ι]

/-- Exact rank reduction identity: when `A ≤ G` and `0 < u ⬝ᵥ ((G - A) *ᵥ u)`,
`(G - A).rank = (sr1Update A G u - A).rank + 1`. -/
theorem rank_sub_eq_rank_sr1Update_sub_add_one {A G : Matrix ι ι ℝ} (hAG : A ≤ G) {u : ι → ℝ}
    (hu : 0 < u ⬝ᵥ ((G - A) *ᵥ u)) :
    (G - A).rank = (sr1Update A G u - A).rank + 1 := by
  classical
  let R : Matrix ι ι ℝ := G - A
  let R1 : Matrix ι ι ℝ := sr1Update A G u - A
  let w : ι → ℝ := R *ᵥ u
  have hR1_symm := Matrix.isHermitian_iff_isSymm.mp (Matrix.le_iff.mp (le_sr1Update hAG u)).1
  have hw_ne : w ≠ 0 := (dotProduct_sub_mulVec_pos_iff hAG u).mp hu
  have hR1_eq : R1 = R - (1 / (u ⬝ᵥ w)) • Matrix.vecMulVec w w := by
    dsimp only [R1, R, w]; rw [sr1Update_of_sub_mulVec_ne_zero hw_ne, sub_right_comm]
  have hsup : LinearMap.range R.mulVecLin =
      LinearMap.range R1.mulVecLin ⊔ Submodule.span ℝ {w} := by
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · rintro _ ⟨x, rfl⟩
      have hx : R.mulVecLin x = R1.mulVecLin x + ((w ⬝ᵥ x) / (u ⬝ᵥ w)) • w := by
        simp only [Matrix.mulVecLin_apply, hR1_eq, Matrix.sub_mulVec, Matrix.smul_mulVec,
          vecMulVec_mulVec, smul_smul, one_div_mul_eq_div, sub_add_cancel]
      rw [hx]
      exact Submodule.add_mem_sup ⟨x, rfl⟩ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    · rintro _ ⟨x, rfl⟩
      refine ⟨x - ((w ⬝ᵥ x) / (u ⬝ᵥ w)) • u, ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_sub, Matrix.mulVec_smul, hR1_eq,
        Matrix.sub_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec, smul_smul, one_div_mul_eq_div]
      rfl
    · rw [Submodule.span_singleton_le_iff_mem]; exact ⟨u, rfl⟩
  have hinf : LinearMap.range R1.mulVecLin ⊓ Submodule.span ℝ {w} = ⊥ := by
    rw [eq_bot_iff]
    intro z ⟨⟨x, hx⟩, hz_span⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz_span
    have hu_orth : u ⬝ᵥ (c • w) = 0 := by
      rw [← hx, Matrix.mulVecLin_apply, dotProduct_mulVec_symm hR1_symm u x]
      simp only [sr1Update_sub_mulVec_self hAG u, dotProduct_zero]
    rw [dotProduct_smul, smul_eq_mul] at hu_orth
    have hc0 : c = 0 := by nlinarith [hu, hu_orth]
    simp [hc0]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range R1.mulVecLin) (Submodule.span ℝ {w})
  rw [← hsup, hinf, finrank_bot, add_zero, finrank_span_singleton hw_ne] at hdim
  exact hdim

/-- Rank reduction by `1`: `(sr1Update A G u - A).rank = (G - A).rank - 1` when
`0 < u ⬝ᵥ ((G - A) *ᵥ u)`. -/
theorem rank_sr1Update_sub {A G : Matrix ι ι ℝ} (hAG : A ≤ G) {u : ι → ℝ}
    (hu : 0 < u ⬝ᵥ ((G - A) *ᵥ u)) :
    (sr1Update A G u - A).rank = (G - A).rank - 1 := by
  rw [rank_sub_eq_rank_sr1Update_sub_add_one hAG hu, Nat.add_sub_cancel]

variable [DecidableEq ι]

/-- Sorted eigenvalue monotonicity under Loewner order on Hermitian real matrices. -/
theorem eigenvalues₀_mono_of_le {M N : Matrix ι ι ℝ} (hM : M.IsHermitian) (hN : N.IsHermitian)
    (hMN : M ≤ N) (i : Fin (Fintype.card ι)) :
    hM.eigenvalues₀ i ≤ hN.eigenvalues₀ i := by
  simp only [Matrix.IsHermitian.eigenvalues₀]
  refine LinearMap.IsSymmetric.eigenvalue_mono
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hN)
    finrank_euclideanSpace (fun x ↦ ?_) i
  have hinner (P : Matrix ι ι ℝ) :
      RCLike.re (inner ℝ (P.toEuclideanLin x) x) = x.ofLp ⬝ᵥ (P *ᵥ x.ofLp) := by
    simp only [RCLike.re_to_real, PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply,
      conj_trivial, dotProduct]
  rw [hinner, hinner]; exact Matrix.dotProduct_mulVec_le_of_loewner hMN x.ofLp

/-- Rank-one interlacing for `sr1Update A G u - A`: for `A ≤ G` and `(i : ℕ) + 1 ≤ (k : ℕ)`,
`λ_k(G - A) ≤ λ_i(sr1Update A G u - A) ≤ λ_i(G - A)`. -/
theorem eigenvalues₀_sr1Update_sub_interlace {A G : Matrix ι ι ℝ} (hAG : A ≤ G) (u : ι → ℝ) :
    (∀ i : Fin (Fintype.card ι),
      (Matrix.le_iff.mp (le_sr1Update hAG u)).isHermitian.eigenvalues₀ i ≤
        (Matrix.le_iff.mp hAG).isHermitian.eigenvalues₀ i) ∧
    (∀ i k : Fin (Fintype.card ι), (i : ℕ) + 1 ≤ (k : ℕ) →
      (Matrix.le_iff.mp hAG).isHermitian.eigenvalues₀ k ≤
        (Matrix.le_iff.mp (le_sr1Update hAG u)).isHermitian.eigenvalues₀ i) := by
  let hR : (G - A).PosSemidef := Matrix.le_iff.mp hAG
  let hR1 : (sr1Update A G u - A).PosSemidef := Matrix.le_iff.mp (le_sr1Update hAG u)
  refine ⟨fun i ↦ eigenvalues₀_mono_of_le hR1.isHermitian hR.isHermitian
    (sub_le_sub_right (sr1Update_le hAG u) A) i, fun i k hik ↦ ?_⟩
  have hrank : ((G - A) - (sr1Update A G u - A)).rank ≤ 1 := by
    have hdiff : (G - A) - (sr1Update A G u - A) =
        (1 / (u ⬝ᵥ ((G - A) *ᵥ u))) • Matrix.vecMulVec ((G - A) *ᵥ u) ((G - A) *ᵥ u) := by
      rw [sr1Update_eq_sub]; abel
    rw [hdiff, Matrix.rank]
    let w : ι → ℝ := (G - A) *ᵥ u
    have hle : LinearMap.range
        (((1 / (u ⬝ᵥ w)) • Matrix.vecMulVec w w).mulVecLin) ≤ Submodule.span ℝ {w} := by
      rintro _ ⟨x, rfl⟩
      simp only [Matrix.mulVecLin_apply, Matrix.smul_mulVec, vecMulVec_mulVec, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    exact (Submodule.finrank_mono hle).trans ((finrank_span_le_card {w}).trans (by simp))
  exact hR.isHermitian.eigenvalues₀_le_of_rank_sub_le hR1.isHermitian hrank hik

/-- `posSemidefMaxEig` is non-increasing under `sr1Update`. -/
theorem posSemidefMaxEig_sr1Update_sub_le {A G : Matrix ι ι ℝ} (hAG : A ≤ G) (u : ι → ℝ) :
    posSemidefMaxEig (sr1Update A G u - A) (Matrix.le_iff.mp (le_sr1Update hAG u)) ≤
      posSemidefMaxEig (G - A) (Matrix.le_iff.mp hAG) := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hcard0 | hcard
  · have hr0 : (sr1Update A G u - A).rank = 0 := by
      have h := posSemidef_rank_le_card (Matrix.le_iff.mp (le_sr1Update hAG u)); omega
    have h0 : posSemidefMaxEig (sr1Update A G u - A) (Matrix.le_iff.mp (le_sr1Update hAG u)) = 0 :=
      by simp [posSemidefMaxEig, hr0]
    rw [h0]; exact posSemidefMaxEig_nonneg _ _
  · rw [posSemidefMaxEig_eq_eigenvalues₀_zero _ hcard,
      posSemidefMaxEig_eq_eigenvalues₀_zero _ hcard]
    exact (eigenvalues₀_sr1Update_sub_interlace hAG u).1 ⟨0, hcard⟩

/-- When `0 < (sr1Update A G u - A).rank`, `posSemidefMinNonzeroEig` is non-decreasing. -/
theorem posSemidefMinNonzeroEig_le_sr1Update_sub {A G : Matrix ι ι ℝ} (hAG : A ≤ G) (u : ι → ℝ)
    (hr1 : 0 < (sr1Update A G u - A).rank) :
    posSemidefMinNonzeroEig (G - A) (Matrix.le_iff.mp hAG) ≤
      posSemidefMinNonzeroEig (sr1Update A G u - A) (Matrix.le_iff.mp (le_sr1Update hAG u)) := by
  by_cases h0 : (G - A) *ᵥ u = 0
  · simp only [sr1Update_of_sub_mulVec_eq_zero h0, le_rfl]
  · have hu : 0 < u ⬝ᵥ ((G - A) *ᵥ u) := (dotProduct_sub_mulVec_pos_iff hAG u).mpr h0
    have hrank_eq := rank_sub_eq_rank_sr1Update_sub_add_one hAG hu
    have hr : 0 < (G - A).rank := by omega
    simp only [posSemidefMinNonzeroEig, hr, hr1, ↓reduceDIte]
    have hidx : (sr1Update A G u - A).rank - 1 + 1 ≤ (G - A).rank - 1 := by omega
    exact (eigenvalues₀_sr1Update_sub_interlace hAG u).2
      ⟨(sr1Update A G u - A).rank - 1, lt_of_lt_of_le (Nat.sub_lt hr1 Nat.one_pos)
        (posSemidef_rank_le_card (Matrix.le_iff.mp (le_sr1Update hAG u)))⟩
      ⟨(G - A).rank - 1, lt_of_lt_of_le (Nat.sub_lt hr Nat.one_pos)
        (posSemidef_rank_le_card (Matrix.le_iff.mp hAG))⟩
      hidx

/-- Spectral condition number monotonicity:
`posSemidefCondNumber (sr1Update A G u - A) hR1 ≤ posSemidefCondNumber (G - A) hR`. -/
theorem posSemidefCondNumber_sr1Update_sub_le {A G : Matrix ι ι ℝ} (hAG : A ≤ G) (u : ι → ℝ) :
    posSemidefCondNumber (sr1Update A G u - A) (Matrix.le_iff.mp (le_sr1Update hAG u)) ≤
      posSemidefCondNumber (G - A) (Matrix.le_iff.mp hAG) := by
  set hR : (G - A).PosSemidef := Matrix.le_iff.mp hAG
  set hR1 : (sr1Update A G u - A).PosSemidef := Matrix.le_iff.mp (le_sr1Update hAG u)
  by_cases hr1 : 0 < (sr1Update A G u - A).rank
  · have hmin_le := posSemidefMinNonzeroEig_le_sr1Update_sub hAG u hr1
    have hmax_le := posSemidefMaxEig_sr1Update_sub_le hAG u
    have hr : 0 < (G - A).rank := by
      by_cases h0 : (G - A) *ᵥ u = 0
      · rwa [sr1Update_of_sub_mulVec_eq_zero h0] at hr1
      · exact rank_sub_pos_of_dotProduct_pos ((dotProduct_sub_mulVec_pos_iff hAG u).mpr h0)
    have hmin_pos : 0 < posSemidefMinNonzeroEig (G - A) hR := posSemidefMinNonzeroEig_pos hR hr
    have hmin1_pos : 0 < posSemidefMinNonzeroEig (sr1Update A G u - A) hR1 :=
      lt_of_lt_of_le hmin_pos hmin_le
    rw [posSemidefCondNumber_def, posSemidefCondNumber_def]
    exact (div_le_div_of_nonneg_right hmax_le hmin1_pos.le).trans
      (div_le_div_of_nonneg_left (posSemidefMaxEig_nonneg (G - A) hR) hmin_pos hmin_le)
  · have h0 : posSemidefMaxEig (sr1Update A G u - A) hR1 = 0 := by simp [posSemidefMaxEig, hr1]
    rw [posSemidefCondNumber_def, h0, zero_div]
    exact posSemidefCondNumber_nonneg (G - A) hR

/-- Combined rank-reduction and positive-rank condition-number monotonicity. -/
theorem rank_and_condNumber_sr1Update_sub {A G : Matrix ι ι ℝ} (hAG : A ≤ G) {u : ι → ℝ}
    (hu : 0 < u ⬝ᵥ ((G - A) *ᵥ u)) (hr1 : 0 < (sr1Update A G u - A).rank) :
    (sr1Update A G u - A).rank = (G - A).rank - 1 ∧
      1 ≤ posSemidefCondNumber (sr1Update A G u - A) (Matrix.le_iff.mp (le_sr1Update hAG u)) ∧
      posSemidefCondNumber (sr1Update A G u - A) (Matrix.le_iff.mp (le_sr1Update hAG u)) ≤
        posSemidefCondNumber (G - A) (Matrix.le_iff.mp hAG) :=
  ⟨rank_sr1Update_sub hAG hu, one_le_posSemidefCondNumber _ hr1,
    posSemidefCondNumber_sr1Update_sub_le hAG u⟩

end RankAndInterlacing

/-! ### 6. Log-Determinant Potential, Inverse SR1 Update, and Measure `ν(A, G, u)` -/

section LogDetPotentialAndMeasure

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Log-determinant potential `V(A, G) = ln det(G A⁻¹)`. -/
noncomputable def logDetPotential (A G : Matrix ι ι ℝ) : ℝ := Real.log (G * A⁻¹).det
theorem logDetPotential_def (A G : Matrix ι ι ℝ) :
    logDetPotential A G = Real.log (G * A⁻¹).det := rfl
theorem logDetPotential_eq_log_det_inv_mul (A G : Matrix ι ι ℝ) :
    logDetPotential A G = Real.log (A⁻¹ * G).det := by
  rw [logDetPotential_def, Matrix.det_mul, Matrix.det_mul, mul_comm]
theorem logDetPotential_eq_sub {A G : Matrix ι ι ℝ} (hA : A.PosDef) (hG : G.PosDef) :
    logDetPotential A G = Real.log G.det - Real.log A.det := by
  rw [logDetPotential_def, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
    ← div_eq_mul_inv, Real.log_div hG.det_pos.ne' hA.det_pos.ne']
theorem logDetPotential_self {A : Matrix ι ι ℝ} (hA : A.PosDef) : logDetPotential A A = 0 := by
  rw [logDetPotential_eq_sub hA hA, sub_self]
theorem logDetPotential_nonneg {A G : Matrix ι ι ℝ} (hA : A.PosDef) (hAG : A ≤ G) :
    0 ≤ logDetPotential A G := by
  have hG : G.PosDef := posDef_of_le hA hAG
  rw [logDetPotential_eq_sub hA hG, sub_nonneg]
  exact Real.log_le_log hA.det_pos (hA.posSemidef.det_le_det hAG)
theorem logDetPotential_sub_logDetPotential_right {A G H : Matrix ι ι ℝ}
    (hA : A.PosDef) (hG : G.PosDef) (hH : H.PosDef) :
    logDetPotential A G - logDetPotential A H = Real.log (G * H⁻¹).det := by
  rw [logDetPotential_eq_sub hA hG, logDetPotential_eq_sub hA hH, sub_sub_sub_cancel_right,
    ← logDetPotential_eq_sub hH hG, logDetPotential_def]
theorem logDetPotential_sub_logDetPotential_left {A₁ A₂ G : Matrix ι ι ℝ}
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef) (hG : G.PosDef) :
    logDetPotential A₁ G - logDetPotential A₂ G = Real.log (A₂ * A₁⁻¹).det := by
  rw [logDetPotential_eq_sub hA₁ hG, logDetPotential_eq_sub hA₂ hG, sub_sub_sub_cancel_left,
    ← logDetPotential_eq_sub hA₁ hA₂, logDetPotential_def]
theorem logDetPotential_smul_right {A G : Matrix ι ι ℝ} {c : ℝ}
    (hA : A.PosDef) (hG : G.PosDef) (hc : 0 < c) :
    logDetPotential A (c • G) = (Fintype.card ι : ℝ) * Real.log c + logDetPotential A G := by
  rw [logDetPotential_eq_sub hA (hG.smul hc), logDetPotential_eq_sub hA hG, Matrix.det_smul,
    Real.log_mul (pow_ne_zero _ hc.ne') hG.det_pos.ne', Real.log_pow, add_sub_assoc]
theorem logDetPotential_sub_smul_right {A G : Matrix ι ι ℝ} {c : ℝ}
    (hA : A.PosDef) (hG : G.PosDef) (hc : 0 < c) :
    logDetPotential A G - logDetPotential A (c • G) = -(Fintype.card ι : ℝ) * Real.log c := by
  rw [logDetPotential_smul_right hA hG hc]; ring
theorem logDetPotential_le_card_mul_log {A G : Matrix ι ι ℝ} {c : ℝ}
    (hA : A.PosDef) (hG : G.PosDef) (hc : 0 < c) (hGc : G ≤ c • A) :
    logDetPotential A G ≤ (Fintype.card ι : ℝ) * Real.log c := by
  have hdet : G.det ≤ (c • A).det := hG.posSemidef.det_le_det hGc
  rw [Matrix.det_smul] at hdet
  rw [logDetPotential_eq_sub hA hG, sub_le_iff_le_add, ← Real.log_pow,
    ← Real.log_mul (pow_ne_zero _ hc.ne') hA.det_pos.ne']
  exact Real.log_le_log hG.det_pos hdet
theorem neg_card_mul_log_le_logDetPotential_sub_left {A₁ A₂ G : Matrix ι ι ℝ} {c : ℝ}
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef) (hG : G.PosDef) (hc : 0 < c) (hA : A₁ ≤ c • A₂) :
    -(Fintype.card ι : ℝ) * Real.log c ≤ logDetPotential A₁ G - logDetPotential A₂ G := by
  rw [logDetPotential_sub_logDetPotential_left hA₁ hA₂ hG, ← logDetPotential_def]
  have hbound := logDetPotential_le_card_mul_log hA₂ hA₁ hc hA
  rw [logDetPotential_eq_sub hA₁ hA₂]
  rw [logDetPotential_eq_sub hA₂ hA₁] at hbound; linarith

/-- Squared closeness measure
`ν(A, G, u)^2 = (uᵀ (G - A) G⁻¹ (G - A) u) / (uᵀ (A - A G⁻¹ A) u)`. -/
noncomputable def sr1MeasureSq (A G : Matrix ι ι ℝ) (u : ι → ℝ) : ℝ :=
  (u ⬝ᵥ (((G - A) * G⁻¹ * (G - A)) *ᵥ u)) / (u ⬝ᵥ ((A - A * G⁻¹ * A) *ᵥ u))

/-- Closeness measure `ν(A, G, u) = √(sr1MeasureSq A G u)`. -/
noncomputable def sr1Measure (A G : Matrix ι ι ℝ) (u : ι → ℝ) : ℝ :=
  Real.sqrt (sr1MeasureSq A G u)

theorem sr1MeasureSq_def (A G : Matrix ι ι ℝ) (u : ι → ℝ) :
    sr1MeasureSq A G u =
      (u ⬝ᵥ (((G - A) * G⁻¹ * (G - A)) *ᵥ u)) / (u ⬝ᵥ ((A - A * G⁻¹ * A) *ᵥ u)) := rfl
theorem sr1Measure_def (A G : Matrix ι ι ℝ) (u : ι → ℝ) :
    sr1Measure A G u = Real.sqrt (sr1MeasureSq A G u) := rfl
theorem sr1Measure_nonneg (A G : Matrix ι ι ℝ) (u : ι → ℝ) : 0 ≤ sr1Measure A G u :=
  Real.sqrt_nonneg _

private lemma sub_mul_inv_mul_sub_add_sub_mul_inv_mul {A G : Matrix ι ι ℝ} (hG : IsUnit G) :
    (G - A) * G⁻¹ * (G - A) + (A - A * G⁻¹ * A) = G - A := by
  have hdet := (Matrix.isUnit_iff_isUnit_det G).mp hG
  have h1 : (G - A) * G⁻¹ = 1 - A * G⁻¹ := by
    rw [Matrix.sub_mul, Matrix.mul_nonsing_inv G hdet]
  have h2 : (1 - A * G⁻¹) * (G - A) = G - A - A + A * G⁻¹ * A := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc A G⁻¹ G,
      Matrix.nonsing_inv_mul G hdet, Matrix.mul_one]; abel
  rw [h1, h2]; abel

private lemma dotProduct_sr1_num_add_denom (A : Matrix ι ι ℝ) {G : Matrix ι ι ℝ} (hG : IsUnit G)
    (u : ι → ℝ) :
    u ⬝ᵥ (((G - A) * G⁻¹ * (G - A)) *ᵥ u) + u ⬝ᵥ ((A - A * G⁻¹ * A) *ᵥ u) =
      u ⬝ᵥ ((G - A) *ᵥ u) := by
  rw [← dotProduct_add, ← Matrix.add_mulVec, sub_mul_inv_mul_sub_add_sub_mul_inv_mul hG]

/-- Positive semidefiniteness of `(G - A) * G⁻¹ * (G - A)` and `A - A * G⁻¹ * A`. -/
theorem posSemidef_sr1_num_and_denom {A G : Matrix ι ι ℝ} (hA : A.PosDef) (hAG : A ≤ G) :
    ((G - A) * G⁻¹ * (G - A)).PosSemidef ∧ (A - A * G⁻¹ * A).PosSemidef := by
  have hG : G.PosDef := posDef_of_le hA hAG
  have hR_herm : (G - A).IsHermitian := (Matrix.le_iff.mp hAG).isHermitian
  have hnum : ((G - A) * G⁻¹ * (G - A)).PosSemidef := by
    simpa only [hR_herm.eq] using hG.inv.posSemidef.conjTranspose_mul_mul_same (G - A)
  have hfac : A - A * G⁻¹ * A = Aᴴ * (A⁻¹ - G⁻¹) * A := by
    rw [hA.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), Matrix.one_mul]
  exact ⟨hnum, hfac ▸ (Matrix.le_iff.mp (hA.inv_le_inv hAG)).conjTranspose_mul_mul_same A⟩

/-- When `A.PosDef` and `A ≤ G`, `u ⬝ᵥ ((A - A * G⁻¹ * A) *ᵥ u) = 0 ↔ (G - A) *ᵥ u = 0`. -/
theorem dotProduct_sub_mul_inv_mul_eq_zero_iff {A G : Matrix ι ι ℝ} (hA : A.PosDef)
    (hAG : A ≤ G) (u : ι → ℝ) :
    u ⬝ᵥ ((A - A * G⁻¹ * A) *ᵥ u) = 0 ↔ (G - A) *ᵥ u = 0 := by
  have hG : G.PosDef := posDef_of_le hA hAG
  have hA_det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hG_det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
  refine ⟨fun hb0 ↦ ?_, fun h0 ↦ ?_⟩
  · have hA_symm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
    have hm : A - A * G⁻¹ * A = A * (A⁻¹ - G⁻¹) * A := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_nonsing_inv A hA_det, Matrix.one_mul]
    rw [hm, dotProduct_mul_mul_mulVec hA_symm u] at hb0
    have hpsd : (A⁻¹ - G⁻¹).PosSemidef := Matrix.le_iff.mp (hA.inv_le_inv hAG)
    have hker : (A⁻¹ - G⁻¹) *ᵥ (A *ᵥ u) = 0 :=
      hpsd.dotProduct_mulVec_zero_iff.mp (by simpa using hb0)
    rw [Matrix.sub_mulVec, sub_eq_zero, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA_det,
      Matrix.one_mulVec] at hker
    have hGu : G *ᵥ u = A *ᵥ u := by
      calc
        G *ᵥ u = G *ᵥ (G⁻¹ *ᵥ (A *ᵥ u)) := by conv_lhs => rw [hker]
        _ = A *ᵥ u := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hG_det, Matrix.one_mulVec]
    rw [Matrix.sub_mulVec, hGu, sub_self]
  · obtain ⟨hnum, hdenom⟩ := posSemidef_sr1_num_and_denom hA hAG
    have ha : 0 ≤ u ⬝ᵥ (((G - A) * G⁻¹ * (G - A)) *ᵥ u) := by
      simpa using hnum.dotProduct_mulVec_nonneg u
    have hb : 0 ≤ u ⬝ᵥ ((A - A * G⁻¹ * A) *ᵥ u) := by
      simpa using hdenom.dotProduct_mulVec_nonneg u
    have hsum := dotProduct_sr1_num_add_denom A hG.isUnit u
    rw [h0, dotProduct_zero] at hsum; linarith

/-- Strict positivity of the denominator in `sr1Measure` iff `(G - A) *ᵥ u ≠ 0`. -/
theorem dotProduct_sub_mul_inv_mul_pos_iff {A G : Matrix ι ι ℝ} (hA : A.PosDef) (hAG : A ≤ G)
    (u : ι → ℝ) :
    0 < u ⬝ᵥ ((A - A * G⁻¹ * A) *ᵥ u) ↔ (G - A) *ᵥ u ≠ 0 := by
  have hb : 0 ≤ u ⬝ᵥ ((A - A * G⁻¹ * A) *ᵥ u) := by
    simpa using (posSemidef_sr1_num_and_denom hA hAG).2.dotProduct_mulVec_nonneg u
  rw [lt_iff_le_and_ne, and_iff_right hb, ne_comm, Ne,
    dotProduct_sub_mul_inv_mul_eq_zero_iff hA hAG]
theorem sr1MeasureSq_nonneg {A G : Matrix ι ι ℝ} (hA : A.PosDef) (hAG : A ≤ G) (u : ι → ℝ) :
    0 ≤ sr1MeasureSq A G u := by
  obtain ⟨hnum, hdenom⟩ := posSemidef_sr1_num_and_denom hA hAG
  exact div_nonneg (by simpa using hnum.dotProduct_mulVec_nonneg u)
    (by simpa using hdenom.dotProduct_mulVec_nonneg u)
theorem sq_sr1Measure {A G : Matrix ι ι ℝ} (hA : A.PosDef) (hAG : A ≤ G) (u : ι → ℝ) :
    sr1Measure A G u ^ 2 = sr1MeasureSq A G u :=
  Real.sq_sqrt (sr1MeasureSq_nonneg hA hAG u)
theorem sr1Measure_eq_zero_of_sub_mulVec_eq_zero {A G : Matrix ι ι ℝ} (hA : A.PosDef)
    (hAG : A ≤ G) {u : ι → ℝ} (h0 : (G - A) *ᵥ u = 0) : sr1Measure A G u = 0 := by
  simp [sr1Measure_def, sr1MeasureSq_def, (dotProduct_sub_mul_inv_mul_eq_zero_iff hA hAG u).mpr h0]
@[simp] theorem sr1Measure_zero_right (A G : Matrix ι ι ℝ) : sr1Measure A G 0 = 0 := by
  simp [sr1Measure_def, sr1MeasureSq_def]

omit [DecidableEq ι] in
private lemma mul_vecMulVec_left (M : Matrix ι ι ℝ) (x y : ι → ℝ) :
    M * Matrix.vecMulVec x y = Matrix.vecMulVec (M *ᵥ x) y := by
  ext i j
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
    mul_assoc]

/-- Inverse SR1 update formula (outer-product form): when `A.PosDef` and `A ≤ G`,
`(sr1Update A G u)⁻¹ = G⁻¹ + (1 / (uᵀ (A - A G⁻¹ A) u)) • ((I - G⁻¹ A) u) ((I - G⁻¹ A) u)ᵀ`. -/
theorem inv_sr1Update {A G : Matrix ι ι ℝ} (hA : A.PosDef) (hAG : A ≤ G) (u : ι → ℝ) :
    (sr1Update A G u)⁻¹ =
      G⁻¹ + (1 / (u ⬝ᵥ ((A - A * G⁻¹ * A) *ᵥ u))) •
        Matrix.vecMulVec ((1 - G⁻¹ * A) *ᵥ u) ((1 - G⁻¹ * A) *ᵥ u) := by
  have hG : G.PosDef := posDef_of_le hA hAG
  have hG_det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
  have hR_symm := Matrix.isHermitian_iff_isSymm.mp (Matrix.le_iff.mp hAG).isHermitian
  have hGinv_symm : G⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp hG.inv.isHermitian
  have hv_eq : G⁻¹ *ᵥ ((G - A) *ᵥ u) = (1 - G⁻¹ * A) *ᵥ u := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.nonsing_inv_mul G hG_det]
  by_cases h0 : (G - A) *ᵥ u = 0
  · have hv0 : (1 - G⁻¹ * A) *ᵥ u = 0 := by rw [← hv_eq, h0, Matrix.mulVec_zero]
    simp [sr1Update_of_sub_mulVec_eq_zero h0, hv0]
  · let w : ι → ℝ := (G - A) *ᵥ u
    let a : ℝ := u ⬝ᵥ (((G - A) * G⁻¹ * (G - A)) *ᵥ u)
    let b : ℝ := u ⬝ᵥ ((A - A * G⁻¹ * A) *ᵥ u)
    have hb_pos : 0 < b := (dotProduct_sub_mul_inv_mul_pos_iff hA hAG u).mpr h0
    have hpos : 0 < u ⬝ᵥ w := (dotProduct_sub_mulVec_pos_iff hAG u).mpr h0
    have hab : a + b = u ⬝ᵥ w := dotProduct_sr1_num_add_denom A hG.isUnit u
    have hab_ne : a + b ≠ 0 := hab ▸ hpos.ne'
    have hwa : w ⬝ᵥ (G⁻¹ *ᵥ w) = a := (dotProduct_mul_mul_mulVec hR_symm u).symm
    have hw_vecMul : w ᵥ* G⁻¹ = (1 - G⁻¹ * A) *ᵥ u := by
      rw [← Matrix.mulVec_transpose, hGinv_symm.eq, hv_eq]
    let c : ℝ := -(1 / (u ⬝ᵥ w))
    have hG1_eq : sr1Update A G u = G + c • Matrix.vecMulVec w w := by
      rw [sr1Update_of_sub_mulVec_ne_zero h0, sub_eq_add_neg, ← neg_smul]
    have hcap : 1 + c * (w ⬝ᵥ (G⁻¹ *ᵥ w)) = b / (a + b) := by
      rw [hwa]; dsimp only [c]; rw [← hab]; field_simp [hab_ne]; ring
    have hcap_ne : 1 + c * (w ⬝ᵥ (G⁻¹ *ᵥ w)) ≠ 0 := by
      rw [hcap]; exact div_ne_zero hb_pos.ne' hab_ne
    rw [hG1_eq, Matrix.sherman_morrison_inv_add_smul_vecMulVec hG.isUnit c hcap_ne, hcap,
      hv_eq, hw_vecMul, sub_eq_add_neg, ← neg_smul]
    congr 2
    change -(c / (b / (a + b))) = 1 / b
    dsimp only [c]; rw [← hab]; field_simp [hab_ne, hb_pos.ne']

/-- Inverse SR1 update formula in symmetric matrix-product form. -/
theorem inv_sr1Update_mul_vecMulVec_mul {A G : Matrix ι ι ℝ} (hA : A.PosDef) (hAG : A ≤ G)
    (u : ι → ℝ) :
    (sr1Update A G u)⁻¹ =
      G⁻¹ + (1 / (u ⬝ᵥ ((A - A * G⁻¹ * A) *ᵥ u))) •
        ((1 - G⁻¹ * A) * Matrix.vecMulVec u u * (1 - A * G⁻¹)) := by
  have hG : G.PosDef := posDef_of_le hA hAG
  have hA_symm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hGinv_symm : G⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp hG.inv.isHermitian
  have htr : (1 - G⁻¹ * A)ᵀ = 1 - A * G⁻¹ := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, hA_symm.eq, hGinv_symm.eq]
  rw [inv_sr1Update hA hAG u, ← mul_vecMulVec_mul_transpose (1 - G⁻¹ * A) u, htr]

/-- Exact one-step log-determinant potential decrease: when `A.PosDef` and `A ≤ G`,
`V(A, G) - V(A, SR1(A, G, u)) = ln(1 + ν(A, G, u)^2)` for every `u : ι → ℝ`. -/
theorem logDetPotential_sub_sr1Update {A G : Matrix ι ι ℝ} (hA : A.PosDef) (hAG : A ≤ G)
    (u : ι → ℝ) :
    logDetPotential A G - logDetPotential A (sr1Update A G u) =
      Real.log (1 + sr1Measure A G u ^ 2) := by
  have hG : G.PosDef := posDef_of_le hA hAG
  have hG_det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
  have hG1 : (sr1Update A G u).PosDef := posDef_sr1Update hA hAG u
  have hR_symm := Matrix.isHermitian_iff_isSymm.mp (Matrix.le_iff.mp hAG).isHermitian
  rw [logDetPotential_sub_logDetPotential_right hA hG hG1, sq_sr1Measure hA hAG u]
  by_cases h0 : (G - A) *ᵥ u = 0
  · have hb0 := (dotProduct_sub_mul_inv_mul_eq_zero_iff hA hAG u).mpr h0
    simp [sr1Update_of_sub_mulVec_eq_zero h0, sr1MeasureSq_def, hb0,
      Matrix.mul_nonsing_inv G hG_det]
  · let b : ℝ := u ⬝ᵥ ((A - A * G⁻¹ * A) *ᵥ u)
    let v : ι → ℝ := (1 - G⁻¹ * A) *ᵥ u
    have hmul : G * (sr1Update A G u)⁻¹ =
        1 + Matrix.vecMulVec ((1 / b) • ((G - A) *ᵥ u)) v := by
      rw [inv_sr1Update hA hAG u, Matrix.mul_add, Matrix.mul_nonsing_inv G hG_det]
      congr 1
      have hGv : G *ᵥ v = (G - A) *ᵥ u := by
        dsimp only [v]
        rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv G hG_det, Matrix.one_mul]
      change G * ((1 / b) • Matrix.vecMulVec v v) = _
      rw [Matrix.mul_smul, mul_vecMulVec_left, hGv, Matrix.smul_vecMulVec]
    rw [hmul, Matrix.det_add_vecMulVec isUnit_one, Matrix.det_one, one_mul, inv_one,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hv_dot : v ⬝ᵥ ((G - A) *ᵥ u) = u ⬝ᵥ (((G - A) * G⁻¹ * (G - A)) *ᵥ u) := by
      have hv_eq : v = G⁻¹ *ᵥ ((G - A) *ᵥ u) := by
        dsimp only [v]; rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.nonsing_inv_mul G hG_det]
      rw [hv_eq, dotProduct_comm, ← dotProduct_mul_mul_mulVec hR_symm u]
    rw [hv_dot, one_div_mul_eq_div, ← sr1MeasureSq_def]

/-- Exact quadratic identity `uᵀ (G - A) G₊⁻¹ (G - A) u = ν(A, G, u)^2 * (uᵀ (G - A) u)`. -/
theorem dotProduct_sub_mul_inv_sr1Update_mul_sub {A G : Matrix ι ι ℝ} (hA : A.PosDef)
    (hAG : A ≤ G) (u : ι → ℝ) :
    u ⬝ᵥ (((G - A) * (sr1Update A G u)⁻¹ * (G - A)) *ᵥ u) =
      sr1Measure A G u ^ 2 * (u ⬝ᵥ ((G - A) *ᵥ u)) := by
  have hG : G.PosDef := posDef_of_le hA hAG
  have hG_det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
  have hR_symm := Matrix.isHermitian_iff_isSymm.mp (Matrix.le_iff.mp hAG).isHermitian
  rw [dotProduct_mul_mul_mulVec hR_symm u, sq_sr1Measure hA hAG u]
  by_cases h0 : (G - A) *ᵥ u = 0
  · simp [h0]
  · let w : ι → ℝ := (G - A) *ᵥ u
    let a : ℝ := u ⬝ᵥ (((G - A) * G⁻¹ * (G - A)) *ᵥ u)
    let b : ℝ := u ⬝ᵥ ((A - A * G⁻¹ * A) *ᵥ u)
    have hb_pos : 0 < b := (dotProduct_sub_mul_inv_mul_pos_iff hA hAG u).mpr h0
    have hab : a + b = u ⬝ᵥ w := dotProduct_sr1_num_add_denom A hG.isUnit u
    have hwa : w ⬝ᵥ (G⁻¹ *ᵥ w) = a := (dotProduct_mul_mul_mulVec hR_symm u).symm
    have hv_eq : (1 - G⁻¹ * A) *ᵥ u = G⁻¹ *ᵥ w := by
      dsimp only [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.nonsing_inv_mul G hG_det]
    change w ⬝ᵥ ((sr1Update A G u)⁻¹ *ᵥ w) = (a / b) * (u ⬝ᵥ w)
    rw [inv_sr1Update hA hAG u, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
      vecMulVec_mulVec, hv_eq, dotProduct_comm (G⁻¹ *ᵥ w) w, hwa, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, hwa, ← hab]
    change a + (1 / b) * (a * a) = (a / b) * (a + b)
    field_simp [hb_pos.ne']; ring

/-- Progress-measure lower bound: when `A.PosDef` and `A ≤ G`,
`(uᵀ (G - A) G₊⁻¹ (G - A) u) / (uᵀ G u) ≤ ν(A, G, u)^2` for every `u : ι → ℝ`. -/
theorem div_le_sq_sr1Measure {A G : Matrix ι ι ℝ} (hA : A.PosDef) (hAG : A ≤ G) (u : ι → ℝ) :
    (u ⬝ᵥ (((G - A) * (sr1Update A G u)⁻¹ * (G - A)) *ᵥ u)) / (u ⬝ᵥ (G *ᵥ u)) ≤
      sr1Measure A G u ^ 2 := by
  by_cases hu0 : u = 0
  · simp [hu0]
  · have hG : G.PosDef := posDef_of_le hA hAG
    have hGu_pos : 0 < u ⬝ᵥ (G *ᵥ u) := by simpa using hG.dotProduct_mulVec_pos hu0
    have hAu_nn : 0 ≤ u ⬝ᵥ (A *ᵥ u) := by simpa using hA.posSemidef.dotProduct_mulVec_nonneg u
    have hsub_le : u ⬝ᵥ ((G - A) *ᵥ u) ≤ u ⬝ᵥ (G *ᵥ u) := by
      rw [Matrix.sub_mulVec, dotProduct_sub]; linarith
    rw [dotProduct_sub_mul_inv_sr1Update_mul_sub hA hAG u, div_le_iff₀ hGu_pos]
    exact mul_le_mul_of_nonneg_left hsub_le (sq_nonneg _)

end LogDetPotentialAndMeasure

/-! ### 7. Convexity of `t ↦ ln(1 + e^t)` and Superlinear Telescoping Ratio Bounds -/

section ConvexityAndTelescoping

private lemma hasDerivAt_log_one_add_exp (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.log (1 + Real.exp s))
      (Real.exp t / (1 + Real.exp t)) t := by
  have hpos : 1 + Real.exp t ≠ 0 := by positivity
  simpa using ((Real.hasDerivAt_exp t).const_add 1).log hpos

/-- Global convexity of `t ↦ Real.log (1 + Real.exp t)` on `ℝ`. -/
theorem convexOn_log_one_add_exp :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.log (1 + Real.exp t)) := by
  have hdiff : Differentiable ℝ (fun t : ℝ ↦ Real.log (1 + Real.exp t)) :=
    fun t ↦ (hasDerivAt_log_one_add_exp t).differentiableAt
  refine Monotone.convexOn_univ_of_deriv hdiff fun t₁ t₂ ht ↦ ?_
  rw [(hasDerivAt_log_one_add_exp t₁).deriv, (hasDerivAt_log_one_add_exp t₂).deriv]
  have h1 : 0 < 1 + Real.exp t₁ := by positivity
  have h2 : 1 + Real.exp t₁ ≤ 1 + Real.exp t₂ := add_le_add_right (Real.exp_le_exp.mpr ht) 1
  have hrew (s : ℝ) : Real.exp s / (1 + Real.exp s) = 1 - 1 / (1 + Real.exp s) := by
    have hs : 1 + Real.exp s ≠ 0 := by positivity
    field_simp [hs]; ring
  rw [hrew t₁, hrew t₂]; linarith [one_div_le_one_div_of_le h1 h2]

/-- Zero-safe superlinear telescoping ratio bound: for `k : ℕ`, `g : ℕ → ℝ` nonnegative on
`{0, …, k}` with zero-propagation `g i = 0 → g (i + 1) = 0` (`i < k`), `0 < c`, and
`∑_{i < k} ln(1 + c * g_{i+1}^2 / g_i^2) ≤ B`, one has
`g k ≤ ((exp(B / k) - 1) / c) ^ (k / 2) * g 0`. -/
theorem telescoping_ratio_bound_of_sum_log_le {k : ℕ} {g : ℕ → ℝ} {c B : ℝ}
    (hg_nn : ∀ i ≤ k, 0 ≤ g i)
    (hg_zero : ∀ i < k, g i = 0 → g (i + 1) = 0)
    (hc : 0 < c)
    (hsum : ∑ i ∈ Finset.range k, Real.log (1 + c * (g (i + 1) ^ 2 / g i ^ 2)) ≤ B) :
    g k ≤ ((Real.exp (B / (k : ℝ)) - 1) / c) ^ ((k : ℝ) / 2) * g 0 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
  have hB_nn : 0 ≤ B :=
    (Finset.sum_nonneg fun _ _ ↦ Real.log_nonneg (le_add_of_nonneg_right (by positivity))).trans
      hsum
  have hexp_sub_nn : 0 ≤ (Real.exp (B / (k : ℝ)) - 1) / c :=
    div_nonneg (sub_nonneg.mpr (Real.one_le_exp (div_nonneg hB_nn hk_real_pos.le))) hc.le
  rcases eq_or_lt_of_le (hg_nn k le_rfl) with hgk0 | hgk_pos
  · rw [← hgk0]
    exact mul_nonneg (Real.rpow_nonneg hexp_sub_nn _) (hg_nn 0 (Nat.zero_le k))
  · have hg_pos : ∀ i ≤ k, 0 < g i := by
      intro i hik
      refine lt_of_le_of_ne (hg_nn i hik) fun hgi0 ↦ ?_
      have hprop : ∀ d : ℕ, i + d ≤ k → g (i + d) = 0 := by
        intro d
        induction d with
        | zero => intro _; simpa using hgi0.symm
        | succ d ih => exact fun hd ↦ hg_zero (i + d) (by omega) (ih (by omega))
      have hgk_z := hprop (k - i) (by omega)
      rw [Nat.add_sub_of_le hik] at hgk_z; linarith
    let t : ℕ → ℝ := fun i ↦ Real.log (c * (g (i + 1) ^ 2 / g i ^ 2))
    have ht_exp : ∀ i ∈ Finset.range k,
        Real.log (1 + Real.exp (t i)) = Real.log (1 + c * (g (i + 1) ^ 2 / g i ^ 2)) := by
      intro i hi; rw [Finset.mem_range] at hi
      have hgi : 0 < g i := hg_pos i (by omega)
      have hgi1 : 0 < g (i + 1) := hg_pos (i + 1) (by omega)
      simp [t, Real.exp_log (by positivity : 0 < c * (g (i + 1) ^ 2 / g i ^ 2))]
    have hjensen := convexOn_log_one_add_exp.map_sum_le
      (t := Finset.range k) (w := fun _ ↦ (k : ℝ)⁻¹) (p := t)
      (fun _ _ ↦ by positivity) (by simp [hk_real_pos.ne']) (fun _ _ ↦ Set.mem_univ _)
    have hsum_rhs : (∑ i ∈ Finset.range k, (k : ℝ)⁻¹ • Real.log (1 + Real.exp (t i))) ≤
        B / (k : ℝ) := by
      simp only [smul_eq_mul]
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [ht_exp i hi], ← Finset.mul_sum, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hsum hk_real_pos.le
    have htele : ∑ i ∈ Finset.range k, t i =
        (k : ℝ) * Real.log c + 2 * Real.log (g k / g 0) := by
      have hterm : ∀ i ∈ Finset.range k,
          t i = Real.log c + (Real.log (g (i + 1) ^ 2) - Real.log (g i ^ 2)) := by
        intro i hi; rw [Finset.mem_range] at hi
        have hgi : 0 < g i := hg_pos i (by omega)
        have hgi1 : 0 < g (i + 1) := hg_pos (i + 1) (by omega)
        dsimp only [t]
        rw [Real.log_mul hc.ne' (by positivity),
          Real.log_div (pow_ne_zero 2 hgi1.ne') (pow_ne_zero 2 hgi.ne')]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, Finset.sum_range_sub (fun i ↦ Real.log (g i ^ 2)),
        Real.log_pow, Real.log_pow, Real.log_div hgk_pos.ne' (hg_pos 0 (Nat.zero_le k)).ne']
      ring
    have hmean : (∑ i ∈ Finset.range k, (k : ℝ)⁻¹ • t i) =
        Real.log c + Real.log (g k / g 0) * (2 / (k : ℝ)) := by
      simp only [smul_eq_mul, ← Finset.mul_sum, htele]; field_simp [hk_real_pos.ne']
    have hq_pos : 0 < g k / g 0 := div_pos hgk_pos (hg_pos 0 (Nat.zero_le k))
    have hexp_mean : Real.exp (∑ i ∈ Finset.range k, (k : ℝ)⁻¹ • t i) =
        c * (g k / g 0) ^ (2 / (k : ℝ)) := by
      rw [hmean, Real.exp_add, Real.exp_log hc, ← Real.rpow_def_of_pos hq_pos]
    have hlog_le : Real.log (1 + c * (g k / g 0) ^ (2 / (k : ℝ))) ≤ B / (k : ℝ) := by
      rw [← hexp_mean]; exact hjensen.trans hsum_rhs
    have hexp_le : 1 + c * (g k / g 0) ^ (2 / (k : ℝ)) ≤ Real.exp (B / (k : ℝ)) := by
      have hpos1 : 0 < 1 + c * (g k / g 0) ^ (2 / (k : ℝ)) := by positivity
      simpa only [Real.exp_log hpos1] using Real.exp_le_exp.mpr hlog_le
    have hrpow_le : (g k / g 0) ^ (2 / (k : ℝ)) ≤ (Real.exp (B / (k : ℝ)) - 1) / c :=
      (le_div_iff₀ hc).mpr (by linarith)
    have hpow := Real.rpow_le_rpow (by positivity) hrpow_le (by positivity : (0 : ℝ) ≤ (k : ℝ) / 2)
    have hlhs : ((g k / g 0) ^ (2 / (k : ℝ))) ^ ((k : ℝ) / 2) = g k / g 0 := by
      rw [← Real.rpow_mul hq_pos.le,
        show (2 / (k : ℝ)) * ((k : ℝ) / 2) = 1 by field_simp [hk_real_pos.ne'], Real.rpow_one]
    rw [hlhs, div_le_iff₀ (hg_pos 0 (Nat.zero_le k))] at hpow; exact hpow

/-- Specialization of `telescoping_ratio_bound_of_sum_log_le` when `1 ≤ c`. -/
theorem telescoping_ratio_bound_of_one_le {k : ℕ} {g : ℕ → ℝ} {c B : ℝ}
    (hg_nn : ∀ i ≤ k, 0 ≤ g i)
    (hg_zero : ∀ i < k, g i = 0 → g (i + 1) = 0)
    (hc : 1 ≤ c)
    (hsum : ∑ i ∈ Finset.range k, Real.log (1 + c * (g (i + 1) ^ 2 / g i ^ 2)) ≤ B) :
    g k ≤ (Real.exp (B / (k : ℝ)) - 1) ^ ((k : ℝ) / 2) * g 0 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
  have hB_nn : 0 ≤ B :=
    (Finset.sum_nonneg fun _ _ ↦ Real.log_nonneg (le_add_of_nonneg_right (by positivity))).trans
      hsum
  have hexp_nn : 0 ≤ Real.exp (B / (k : ℝ)) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (div_nonneg hB_nn hk_real_pos.le))
  have hbase := telescoping_ratio_bound_of_sum_log_le hg_nn hg_zero (lt_of_lt_of_le one_pos hc) hsum
  refine hbase.trans (mul_le_mul_of_nonneg_right ?_ (hg_nn 0 (Nat.zero_le k)))
  exact Real.rpow_le_rpow (div_nonneg hexp_nn (by linarith))
    (div_le_self hexp_nn hc) (by positivity)

/-- Elementary exponential upper bound `exp t - 1 ≤ t / (1 - t)` for `t < 1`. -/
theorem exp_sub_one_le_div_one_sub {t : ℝ} (ht : t < 1) :
    Real.exp t - 1 ≤ t / (1 - t) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht
  have hexp_neg : 1 - t ≤ (Real.exp t)⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-t)]
  have hexp_le : Real.exp t ≤ 1 / (1 - t) := by
    rw [le_div_iff₀ h1t, mul_comm]
    have h := mul_le_mul_of_nonneg_right hexp_neg (Real.exp_pos t).le
    rwa [inv_mul_cancel₀ (Real.exp_pos t).ne'] at h
  have hrew : 1 / (1 - t) - 1 = t / (1 - t) := by field_simp [h1t.ne']; ring
  linarith

/-- When `0 ≤ t ≤ 1 / 2`, `exp t - 1 ≤ 2 * t`. -/
theorem exp_sub_one_le_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    Real.exp t - 1 ≤ 2 * t := by
  have hstep := exp_sub_one_le_div_one_sub (lt_of_le_of_lt ht (by norm_num))
  have hdiv : t / (1 - t) ≤ 2 * t := by rw [div_le_iff₀ (by linarith)]; nlinarith [ht0, ht]
  exact hstep.trans hdiv

end ConvexityAndTelescoping

/-! ### 8. Non-Diagonal `2 × 2` Positive-Definite Benchmark Witnesses -/

section BenchmarkWitnesses

private lemma ne_zero_or_ne_zero_fin_two {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    x 0 ≠ 0 ∨ x 1 ≠ 0 := by
  by_contra! h; exact hx (funext fun i ↦ by fin_cases i <;> simp [h])

private lemma dotProduct_mulVec_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    x ⬝ᵥ (M *ᵥ x) = x 0 * (M 0 0 * x 0 + M 0 1 * x 1) + x 1 * (M 1 0 * x 0 + M 1 1 * x 1) := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]

/-- Non-diagonal `2 × 2` positive-definite benchmark witness `A = [[2, 1], [1, 2]]` and
`G₀ = [[5, 2], [2, 5]]` updated along `u₀ = ![1, 0]` and `u₁ = ![0, 1]`, verifying Loewner
sandwich preservation, exact rank reduction `2 → 1 → 0` with `G₂ = A`, strict trace potential
contraction, and exact log-determinant decrease `ln(1 + ν^2)` with `0 < sr1Measure A G₀ u₀`. -/
theorem sr1Update_nonDiag_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let G₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![5, 2], ![2, 5]]
    let u₀ : Fin 2 → ℝ := ![1, 0]
    let u₁ : Fin 2 → ℝ := ![0, 1]
    let G₁ : Matrix (Fin 2) (Fin 2) ℝ := sr1Update A G₀ u₀
    let G₂ : Matrix (Fin 2) (Fin 2) ℝ := sr1Update A G₁ u₁
    A 0 1 ≠ 0 ∧ G₀ 0 1 ≠ 0 ∧ A.PosDef ∧ G₀.PosDef ∧
      G₁ = Matrix.of ![![2, 1], ![1, (14 / 3 : ℝ)]] ∧
      A ≤ G₁ ∧ G₁ ≤ G₀ ∧ G₀ ≤ (3 : ℝ) • A ∧
      (G₀ - A).rank = 2 ∧ (G₁ - A).rank = 1 ∧ (G₂ - A).rank = 0 ∧ G₂ = A ∧
      tracePotential A G₀ = 6 ∧ tracePotential A G₁ = 8 / 3 ∧ tracePotential A G₂ = 0 ∧
      0 < sr1Measure A G₀ u₀ ∧
      logDetPotential A G₀ - logDetPotential A G₁ = Real.log (1 + sr1Measure A G₀ u₀ ^ 2) := by
  intro A G₀ u₀ u₁ G₁ G₂
  have hA_symm : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hG₀_symm : G₀.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [G₀]
  have hA : A.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hA_symm) fun x hx ↦ ?_
    have hq : star x ⬝ᵥ (A *ᵥ x) = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      rw [star_trivial, dotProduct_mulVec_fin_two]
      simp only [A, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.isValue]; ring
    rw [hq]
    rcases ne_zero_or_ne_zero_fin_two hx with h0 | h1
    · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0; positivity
    · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1; positivity
  have hAG₀ : A ≤ G₀ := by
    rw [hA_symm.le_iff_dotProduct_mulVec hG₀_symm]; intro x
    have hdiff : x ⬝ᵥ (G₀ *ᵥ x) - x ⬝ᵥ (A *ᵥ x) =
        (x 0 + x 1) ^ 2 + 2 * x 0 ^ 2 + 2 * x 1 ^ 2 := by
      rw [dotProduct_mulVec_fin_two, dotProduct_mulVec_fin_two]
      simp only [A, G₀, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]; ring
    linarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  have hG₀ : G₀.PosDef := posDef_of_le hA hAG₀
  have hG₀_upper : G₀ ≤ (3 : ℝ) • A := by
    rw [hG₀_symm.le_iff_dotProduct_mulVec (hA_symm.smul 3)]; intro x
    have hdiff : x ⬝ᵥ (((3 : ℝ) • A) *ᵥ x) - x ⬝ᵥ (G₀ *ᵥ x) = (x 0 + x 1) ^ 2 := by
      rw [dotProduct_mulVec_fin_two, dotProduct_mulVec_fin_two]
      simp only [A, G₀, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]; ring
    linarith [sq_nonneg (x 0 + x 1)]
  have hu₀_pos : 0 < u₀ ⬝ᵥ ((G₀ - A) *ᵥ u₀) := by
    norm_num [A, G₀, u₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hne₀ : (G₀ - A) *ᵥ u₀ ≠ 0 := (dotProduct_sub_mulVec_pos_iff hAG₀ u₀).mp hu₀_pos
  have hG₁_eq : G₁ = Matrix.of ![![2, 1], ![1, (14 / 3 : ℝ)]] := by
    change sr1Update A G₀ u₀ = _
    rw [sr1Update_of_sub_mulVec_ne_zero hne₀]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, G₀, u₀, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Fin.sum_univ_two]
  have hAG₁ : A ≤ G₁ := le_sr1Update hAG₀ u₀
  have hu₁_pos : 0 < u₁ ⬝ᵥ ((G₁ - A) *ᵥ u₁) := by
    rw [hG₁_eq]; norm_num [A, u₁, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hrank0 : (G₀ - A).rank = 2 := by
    have hdet : (G₀ - A).det ≠ 0 := by norm_num [A, G₀, Matrix.det_fin_two]
    simpa using Matrix.rank_of_det_ne_zero hdet
  have hrank1 : (G₁ - A).rank = 1 := by
    change (sr1Update A G₀ u₀ - A).rank = 1
    rw [rank_sr1Update_sub hAG₀ hu₀_pos, hrank0]
  have hrank2 : (G₂ - A).rank = 0 := by
    change (sr1Update A G₁ u₁ - A).rank = 0
    rw [rank_sr1Update_sub hAG₁ hu₁_pos, hrank1]
  have hG₂_eq : G₂ = A := by
    have hAG₂ : A ≤ G₂ := le_sr1Update hAG₁ u₁
    have htr0 : tracePotential A G₂ = 0 := by
      rw [tracePotential_def, trace_eq_sum_rank_eigenvalues₀ (G₂ - A) (Matrix.le_iff.mp hAG₂)]
      simp [hrank2]
    exact (tracePotential_eq_zero_iff hAG₂).mp htr0
  have hν_pos : 0 < sr1Measure A G₀ u₀ := by
    have hb_pos : 0 < u₀ ⬝ᵥ ((A - A * G₀⁻¹ * A) *ᵥ u₀) :=
      (dotProduct_sub_mul_inv_mul_pos_iff hA hAG₀ u₀).mpr hne₀
    have ha_pos : 0 < u₀ ⬝ᵥ (((G₀ - A) * G₀⁻¹ * (G₀ - A)) *ᵥ u₀) := by
      rw [dotProduct_mul_mul_mulVec (hG₀_symm.sub hA_symm) u₀]
      simpa using hG₀.inv.dotProduct_mulVec_pos hne₀
    exact Real.sqrt_pos.mpr (div_pos ha_pos hb_pos)
  refine ⟨by simp [A], by simp [G₀], hA, hG₀, hG₁_eq, hAG₁, sr1Update_le hAG₀ u₀, hG₀_upper,
    hrank0, hrank1, hrank2, hG₂_eq,
    by norm_num [tracePotential_def, A, G₀, Matrix.trace, Fin.sum_univ_two],
    by rw [hG₁_eq]; norm_num [tracePotential_def, A, Matrix.trace, Fin.sum_univ_two],
    by simp [hG₂_eq], hν_pos, logDetPotential_sub_sr1Update hA hAG₀ u₀⟩

/-- Non-diagonal positive-definite `Fin 2` witness on a rank-deficient residual: for
`A = [[2, 1], [1, 2]]`, `G = [[2, 1], [1, 14/3]]`, and `u = ![2, 1]`, `A` and `G` are positive
definite with `A ≤ G` and `0 < u ⬝ᵥ ((G - A) *ᵥ u)`, yet the ordinary Rayleigh quotient
`(u ⬝ᵥ ((G - A) *ᵥ u)) / (u ⬝ᵥ u) = 8 / 15` is strictly smaller than
`posSemidefMinNonzeroEig (G - A) hR = 8 / 3`, while
`(u ⬝ᵥ (((G - A) * (G - A)) *ᵥ u)) / (u ⬝ᵥ ((G - A) *ᵥ u)) = 8 / 3` and
`tracePotential_sr1Update_le` holds. -/
theorem rayleigh_lt_minNonzeroEig_rankDeficient_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, (14 / 3 : ℝ)]]
    let u : Fin 2 → ℝ := ![2, 1]
    A.PosDef ∧ G.PosDef ∧ ∃ hAG : A ≤ G,
      0 < u ⬝ᵥ ((G - A) *ᵥ u) ∧
        (u ⬝ᵥ ((G - A) *ᵥ u)) / (u ⬝ᵥ u) <
          posSemidefMinNonzeroEig (G - A) (Matrix.le_iff.mp hAG) ∧
        posSemidefMinNonzeroEig (G - A) (Matrix.le_iff.mp hAG) ≤
          (u ⬝ᵥ (((G - A) * (G - A)) *ᵥ u)) / (u ⬝ᵥ ((G - A) *ᵥ u)) := by
  intro A G u
  obtain ⟨-, -, hA, -, hG₁_eq, hAG₁, -, -, -, hrank1, -, -, -, -, -, -, -⟩ :=
    sr1Update_nonDiag_fin_two_witness
  rw [hG₁_eq] at hAG₁ hrank1
  have hAG : A ≤ G := hAG₁
  have hG : G.PosDef := posDef_of_le hA hAG
  have hrankG : (G - A).rank = 1 := hrank1
  have hmin_eq : posSemidefMinNonzeroEig (G - A) (Matrix.le_iff.mp hAG) = 8 / 3 := by
    rw [← trace_eq_posSemidefMinNonzeroEig_of_rank_eq_one (Matrix.le_iff.mp hAG) hrankG]
    norm_num [A, G, Matrix.trace, Fin.sum_univ_two]
  have hu_pos : 0 < u ⬝ᵥ ((G - A) *ᵥ u) := by
    norm_num [A, G, u, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  refine ⟨hA, hG, hAG, hu_pos, ?_,
    (le_div_iff₀ hu_pos).mpr (posSemidefMinNonzeroEig_mul_dotProduct_le_sq _ u)⟩
  rw [hmin_eq]
  norm_num [A, G, u, dotProduct, Matrix.mulVec, Fin.sum_univ_two]

end BenchmarkWitnesses

end Papers.arxiv_2105_07162
