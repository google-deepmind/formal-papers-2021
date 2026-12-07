module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhyung Lyle Kim, Panos Toulis, Anastasios
   Kyrillidis, "Convergence and Stability of the Stochastic Proximal Point Algorithm with
   Momentum", arXiv:2111.06171 (v1), https://arxiv.org/abs/2111.06171. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Calculus.Gradient
import PaperLib.Optimization.FirstOrder.Smoothness

/-!
# Quadratic Model Convergence and Stability

Formalization of Section 3 (deterministic quadratic optimization) and Supplement Section A of
Kim, Toulis, and Kyrillidis, *"Convergence and Stability of the Stochastic Proximal Point
Algorithm with Momentum"* (`arXiv:2111.06171v5`).

## Main declarations

* `quadObjective`, `hasGradientAt_quadObjective`, `gradient_quadObjective`,
  `strongConvexOn_quadObjective`, `isMinOn_quadObjective_iff_eq`: convex quadratic objective
  `f(x) = (1 / 2) ⟪x, A x⟫ - ⟪b, x⟫`, its gradient `A x - b`, strong convexity under
  `μ • 1 ≤ A`, and unique global minimizer `A⁻¹ b` for positive definite `A`.
* `gdStep`, `gdIter`, `ppaStep`, `ppaIter`, `gdmStep`, `gdmPair`, `gdmIter`, `ppamStep`,
  `ppamPair`, `ppamIter`, `ppamClassicalPair`: deterministic GD, PPA/IGD, GDM, and PPAM
  iterates, implicit gradient characterizations, and equivalence with the classical momentum
  formulation.
* `tendsto_gdIter_iff`: exact step-size convergence characterization `0 < η < 2 / λᵢ` for GD.
* `tendsto_ppaIter_iff`, `tendsto_ppaIter_of_pos`: exact step-size convergence characterization
  `|1 / (1 + η λᵢ)| < 1` for PPA and unconditional convergence for `η > 0`.
* `tendsto_gdmIter_iff`: exact step-size and momentum convergence characterization
  `0 < η λᵢ < 2 + 2β` for GDM when `β ∈ [0, 1)`.
* `ppamDiscriminant`, `ppamStateCompanion`, `ppamClassicalCompanion`, `ppamIter_eigenmode_eq`,
  `ppamClassical_eigenmode_eq`, `ppamClassicalCompanion_eigenvalues_eq`, `tendsto_ppamIter_iff`,
  `tendsto_ppamIter_iff_of_one_add_pos`: eigenmode companion systems and repaired exact
  convergence characterization for PPAM.
* `prop_ppam_unrepaired_not_sufficient`, `prop_ppam_unrepaired_not_necessary`: explicit
  counterexamples on `A = 1` showing that replacing `β / (1 + η λᵢ) < 1` by
  `η > (β - 1) / λᵢ` in the `δᵢ ≤ 0` branch fails both sufficiency and necessity when
  `1 + η λᵢ < 0`.

## Source correspondence

From `sppam-l4dc2022-final.tex` (Section `\label{sec:quad-model}`)
and `supplement.tex` (Supplement Section A):

* `\label{eq:obj-quad}`: `quadObjective`, `hasGradientAt_quadObjective`, `gradient_quadObjective`,
  `strongConvexOn_quadObjective`, `isMinOn_quadObjective_iff_eq`.
* `\label{prop:gd}`: `tendsto_gdIter_iff`.
* `\label{prop:ppa}`: `tendsto_ppaIter_iff`, `tendsto_ppaIter_of_pos`.
* `\label{prop:gdm}`: `tendsto_gdmIter_iff`.
* `\label{prop:ppam}` and Supplement `\label{eq:iGD-CM}`: `ppamClassicalPair`,
  `ppamDiscriminant`, `ppamStateCompanion`, `ppamClassicalCompanion`, `ppamIter_eigenmode_eq`,
  `ppamClassical_eigenmode_eq`, `ppamClassicalCompanion_eigenvalues_eq`, `tendsto_ppamIter_iff`,
  `tendsto_ppamIter_iff_of_one_add_pos`.

## Formalization Notes

* In `\label{prop:ppam}` (`sppam-l4dc2022-final.tex`) and its proof (`supplement.tex`, Section A),
  when `δᵢ ≤ 0`, the complex-conjugate eigenvalues have squared modulus `β / (1 + η λᵢ)`.
  Rewriting `β / (1 + η λᵢ) < 1` as `η > (β - 1) / λᵢ` tacitly assumes `1 + η λᵢ > 0`, which
  can fail when `β < 0` and `1 + η λᵢ < 0`. `tendsto_ppamIter_iff` states the repaired condition
  `β / (1 + η λᵢ) < 1`, `tendsto_ppamIter_iff_of_one_add_pos` recovers the paper's inequality
  under `0 < 1 + η λᵢ`, and `prop_ppam_unrepaired_not_sufficient` (`β = -1 / 2`, `η = -11 / 8`)
  and `prop_ppam_unrepaired_not_necessary` (`β = -1 / 2`, `η = -2`) witness both directions of
  the discrepancy on `A = 1`.
-/

@[expose] public section

noncomputable section

open Filter Matrix Set Topology
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2111_06171

/-! ### Quadratic objective, gradient, strong convexity, and minimizer -/

section Objective

private lemma inner_toEuclideanLin_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪x, A.toEuclideanLin y⟫_ℝ = WithLp.ofLp x ⬝ᵥ (A *ᵥ WithLp.ofLp y) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
    star_trivial, dotProduct_comm]

private lemma toEuclideanLin_inv_mul_cancel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsUnit M) (x : EuclideanSpace ℝ ι) :
    M.toEuclideanLin (M⁻¹.toEuclideanLin x) = x := by
  have hinv : M * M⁻¹ = 1 := @Matrix.mul_inv_of_invertible _ _ _ _ _ M hM.invertible
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hinv, Matrix.toLpLin_one,
    LinearMap.id_apply]

private lemma inv_toEuclideanLin_mul_cancel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsUnit M) (x : EuclideanSpace ℝ ι) :
    M⁻¹.toEuclideanLin (M.toEuclideanLin x) = x := by
  have hinv : M⁻¹ * M = 1 := @Matrix.inv_mul_of_invertible _ _ _ _ _ M hM.invertible
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hinv, Matrix.toLpLin_one,
    LinearMap.id_apply]

/-- Convex quadratic objective `f(x) = (1 / 2) ⟪x, A x⟫ - ⟪b, x⟫` on `EuclideanSpace ℝ ι`. -/
def quadObjective {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (b x : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫_ℝ - ⟪b, x⟫_ℝ

/-- Defining formula for `quadObjective`. -/
theorem quadObjective_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (b x : EuclideanSpace ℝ ι) :
    quadObjective A b x = (1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫_ℝ - ⟪b, x⟫_ℝ := rfl

/-- Evaluating `quadObjective` at `0` yields `0`. -/
@[simp, grind =]
theorem quadObjective_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) : quadObjective A b 0 = 0 := by simp [quadObjective]

/-- When `A` is Hermitian (symmetric), `quadObjective A b` has gradient `A x - b` at `x`. -/
theorem hasGradientAt_quadObjective {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (b x : EuclideanSpace ℝ ι) :
    HasGradientAt (quadObjective A b) (A.toEuclideanLin x - b) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := A.toEuclideanLin.toContinuousLinearMap
  have hq : HasFDerivAt (fun y : EuclideanSpace ℝ ι => ⟪y, T y⟫_ℝ)
      ((fderivInnerCLM ℝ (x, T x)).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)).prod T)) x :=
    (hasFDerivAt_id x).inner ℝ T.hasFDerivAt
  have hb : HasFDerivAt (fun y : EuclideanSpace ℝ ι => ⟪b, y⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) b) x :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) b).hasFDerivAt
  refine ((hq.const_mul (1 / 2 : ℝ)).sub hb).congr_fderiv ?_
  have hsymm : A.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  ext v
  simp [fderivInnerCLM_apply, T, (hsymm x v).symm, real_inner_comm v (A.toEuclideanLin x)]
  ring

/-- Gradient of `quadObjective A b` at `x` for Hermitian `A`. -/
theorem gradient_quadObjective {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (b x : EuclideanSpace ℝ ι) :
    gradient (quadObjective A b) x = A.toEuclideanLin x - b :=
  (hasGradientAt_quadObjective hA b x).gradient

/-- If `μ • 1 ≤ A` in the Loewner order, then `quadObjective A b` is `μ`-strongly convex. -/
theorem strongConvexOn_quadObjective {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {μ : ℝ} (hμ : μ • (1 : Matrix ι ι ℝ) ≤ A) (b : EuclideanSpace ℝ ι) :
    StrongConvexOn Set.univ μ (quadObjective A b) := by
  have hPos : (A - μ • (1 : Matrix ι ι ℝ)).PosSemidef := Matrix.le_iff.mp hμ
  have hHerm : A.IsHermitian := by
    have h1 : (A - μ • (1 : Matrix ι ι ℝ) + μ • (1 : Matrix ι ι ℝ)).IsHermitian :=
      hPos.isHermitian.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all μ))
    simpa [sub_add_cancel] using h1
  have hSymm : A.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm
  rw [StrongConvexOn]
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
  have hQuad : ∀ z : EuclideanSpace ℝ ι, μ * ‖z‖ ^ 2 ≤ ⟪z, A.toEuclideanLin z⟫_ℝ := by
    intro z
    have hdot := hPos.dotProduct_mulVec_nonneg (WithLp.ofLp z)
    have hz_norm : WithLp.ofLp z ⬝ᵥ WithLp.ofLp z = ‖z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq z, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
      smul_eq_mul, ← inner_toEuclideanLin_eq, hz_norm] at hdot
    linarith
  have hid : quadObjective A b (s • x + t • y) =
      s * quadObjective A b x + t * quadObjective A b y -
        s * t * ((1 / 2 : ℝ) * ⟪x - y, A.toEuclideanLin (x - y)⟫_ℝ) := by
    simp only [quadObjective, map_add, map_smul, map_sub, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, starRingEnd_apply,
      star_trivial]
    rw [show ⟪y, A.toEuclideanLin x⟫_ℝ = ⟪x, A.toEuclideanLin y⟫_ℝ by
      rw [real_inner_comm, hSymm x y]]
    have hs2 : s - s ^ 2 = s * t := by linear_combination -s * hst
    have ht2 : t - t ^ 2 = s * t := by linear_combination -t * hst
    linear_combination -(1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫_ℝ * hs2 -
      (1 / 2 : ℝ) * ⟪y, A.toEuclideanLin y⟫_ℝ * ht2
  have hle : s * t * (μ / 2 * ‖x - y‖ ^ 2) ≤
      s * t * ((1 / 2 : ℝ) * ⟪x - y, A.toEuclideanLin (x - y)⟫_ℝ) := by
    have hst_nn : 0 ≤ s * t := mul_nonneg hs ht
    have hq := hQuad (x - y)
    nlinarith
  simp only [smul_eq_mul]
  linarith

/-- For positive definite `A`, `x` is a global minimizer of `quadObjective A b` if and only if
`x = A⁻¹ b`. -/
theorem isMinOn_quadObjective_iff_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (b x : EuclideanSpace ℝ ι) :
    IsMinOn (quadObjective A b) Set.univ x ↔ x = A⁻¹.toEuclideanLin b := by
  let xStar := A⁻¹.toEuclideanLin b
  have hxStar : A.toEuclideanLin xStar = b := toEuclideanLin_inv_mul_cancel hA.isUnit b
  have hSymm : A.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  have hDiff : ∀ y : EuclideanSpace ℝ ι,
      quadObjective A b y - quadObjective A b xStar =
        (1 / 2 : ℝ) * ⟪y - xStar, A.toEuclideanLin (y - xStar)⟫_ℝ := by
    intro y
    simp only [quadObjective, map_sub, inner_sub_left, inner_sub_right]
    rw [show ⟪b, y⟫_ℝ = ⟪y, A.toEuclideanLin xStar⟫_ℝ by rw [hxStar, real_inner_comm],
      show ⟪b, xStar⟫_ℝ = ⟪xStar, A.toEuclideanLin xStar⟫_ℝ by rw [hxStar, real_inner_comm],
      show ⟪xStar, A.toEuclideanLin y⟫_ℝ = ⟪y, A.toEuclideanLin xStar⟫_ℝ by
        rw [real_inner_comm, hSymm y xStar]]
    ring
  constructor
  · intro hmin
    let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := A.toEuclideanLin.toContinuousLinearMap
    have hSmooth : TauCeti.HasLipschitzGrad ‖T‖ (quadObjective A b)
        (fun y => A.toEuclideanLin y - b) := by
      refine ⟨norm_nonneg T, fun y => (hasGradientAt_quadObjective hA.isHermitian b y).hasFDerivAt,
        fun u v => ?_⟩
      simpa [T, sub_sub_sub_cancel_right, ← map_sub] using T.le_opNorm (u - v)
    have hgrad := hSmooth.grad_eq_zero_of_isMin hmin
    rw [sub_eq_zero] at hgrad
    calc x = A⁻¹.toEuclideanLin (A.toEuclideanLin x) :=
          (inv_toEuclideanLin_mul_cancel hA.isUnit x).symm
      _ = A⁻¹.toEuclideanLin b := by rw [hgrad]
  · rintro rfl y _
    have hnn : 0 ≤ ⟪y - xStar, A.toEuclideanLin (y - xStar)⟫_ℝ := by
      rw [inner_toEuclideanLin_eq]
      simpa [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg (WithLp.ofLp (y - xStar))
    exact sub_nonneg.1 (by rw [hDiff y]; exact mul_nonneg (by norm_num) hnn)

end Objective

/-! ### Deterministic optimization algorithms: GD, PPA, GDM, and PPAM -/

section Algorithms

/-- One step of deterministic gradient descent (GD) on `quadObjective A b`. -/
def gdStep {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (η : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  x - η • (A.toEuclideanLin x - b)

/-- Defining formula for `gdStep`. -/
theorem gdStep_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (η : ℝ) (x : EuclideanSpace ℝ ι) :
    gdStep A b η x = x - η • (A.toEuclideanLin x - b) := rfl

/-- Gradient expression for `gdStep` when `A` is Hermitian. -/
theorem gdStep_eq_sub_smul_gradient {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (b : EuclideanSpace ℝ ι)
    (η : ℝ) (x : EuclideanSpace ℝ ι) :
    gdStep A b η x = x - η • gradient (quadObjective A b) x := by
  rw [gdStep_def, gradient_quadObjective hA]

/-- Deterministic gradient descent (GD) iterate sequence starting at `x₀`. -/
def gdIter {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (η : ℝ) (x₀ : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι
  | 0 => x₀
  | t + 1 => gdStep A b η (gdIter A b η x₀ t)

/-- Initial iterate of `gdIter`. -/
@[simp, grind =]
theorem gdIter_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (η : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    gdIter A b η x₀ 0 = x₀ := rfl

/-- Recursive step of `gdIter`. -/
@[simp, grind =]
theorem gdIter_succ {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (η : ℝ) (x₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    gdIter A b η x₀ (t + 1) = gdStep A b η (gdIter A b η x₀ t) := rfl

/-- Gradient recursion for `gdIter` when `A` is Hermitian. -/
theorem gdIter_succ_eq_sub_smul_gradient {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (b : EuclideanSpace ℝ ι)
    (η : ℝ) (x₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    gdIter A b η x₀ (t + 1) =
      gdIter A b η x₀ t - η • gradient (quadObjective A b) (gdIter A b η x₀ t) := by
  rw [gdIter_succ, gdStep_eq_sub_smul_gradient hA]

/-- Invertibility of `1 + η • A` when `1 + η * λᵢ ≠ 0` for all eigenvalues `λᵢ` of `A`. -/
theorem isUnit_one_add_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {η : ℝ}
    (hInv : ∀ i, 1 + η * hA.eigenvalues i ≠ 0) : IsUnit (1 + η • A) := by
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  have hU : IsUnit U :=
    ⟨⟨U, star U, Unitary.coe_mul_star_self _, Unitary.coe_star_mul_self _⟩, rfl⟩
  have hUstar : IsUnit (star U) :=
    ⟨⟨star U, U, Unitary.coe_star_mul_self _, Unitary.coe_mul_star_self _⟩, rfl⟩
  have hUprod : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * star U := hA.spectral_theorem
  have hdiag :
      1 + η • A = U * Matrix.diagonal (fun i => 1 + η * hA.eigenvalues i) * star U := by
    conv_lhs => rw [hspec]
    ext i j
    have hij : ∑ x, U i x * star U x j = if i = j then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hUprod i) j
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rw [← hij, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [hdiag]
  exact (hU.mul (Matrix.isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => Ne.isUnit (hInv i)))).mul
    hUstar

/-- One step of the deterministic proximal point algorithm (PPA / IGD) on `quadObjective A b`. -/
def ppaStep {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (η : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (1 + η • A)⁻¹.toEuclideanLin (x + η • b)

/-- Defining formula for `ppaStep`. -/
theorem ppaStep_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (η : ℝ) (x : EuclideanSpace ℝ ι) :
    ppaStep A b η x = (1 + η • A)⁻¹.toEuclideanLin (x + η • b) := rfl

/-- Implicit gradient characterization of `ppaStep`. -/
theorem ppaStep_eq_sub_smul_gradient {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (b : EuclideanSpace ℝ ι) {η : ℝ}
    (hInv : ∀ i, 1 + η * hA.eigenvalues i ≠ 0) (x : EuclideanSpace ℝ ι) :
    ppaStep A b η x = x - η • gradient (quadObjective A b) (ppaStep A b η x) := by
  have hmul : (1 + η • A).toEuclideanLin (ppaStep A b η x) = x + η • b :=
    toEuclideanLin_inv_mul_cancel (isUnit_one_add_smul hA hInv) (x + η • b)
  simp only [map_add, map_smul, Matrix.toLpLin_one, LinearMap.id_apply,
    LinearMap.add_apply, LinearMap.smul_apply] at hmul
  rw [gradient_quadObjective hA, smul_sub, eq_sub_iff_add_eq]
  calc ppaStep A b η x + (η • A.toEuclideanLin (ppaStep A b η x) - η • b)
      = (ppaStep A b η x + η • A.toEuclideanLin (ppaStep A b η x)) - η • b := by abel
    _ = x := by rw [hmul, add_sub_cancel_right]

/-- Deterministic proximal point algorithm (PPA / IGD) iterate sequence starting at `x₀`. -/
def ppaIter {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (η : ℝ) (x₀ : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι
  | 0 => x₀
  | t + 1 => ppaStep A b η (ppaIter A b η x₀ t)

/-- Initial iterate of `ppaIter`. -/
@[simp, grind =]
theorem ppaIter_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (η : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    ppaIter A b η x₀ 0 = x₀ := rfl

/-- Recursive step of `ppaIter`. -/
@[simp, grind =]
theorem ppaIter_succ {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (η : ℝ) (x₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    ppaIter A b η x₀ (t + 1) = ppaStep A b η (ppaIter A b η x₀ t) := rfl

/-- Implicit gradient recursion for `ppaIter` when `1 + η * λᵢ ≠ 0` for all `i`. -/
theorem ppaIter_succ_eq_sub_smul_gradient {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (b : EuclideanSpace ℝ ι) {η : ℝ}
    (hInv : ∀ i, 1 + η * hA.eigenvalues i ≠ 0) (x₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    ppaIter A b η x₀ (t + 1) =
      ppaIter A b η x₀ t - η • gradient (quadObjective A b) (ppaIter A b η x₀ (t + 1)) :=
  ppaStep_eq_sub_smul_gradient hA b hInv (ppaIter A b η x₀ t)

/-- One step of deterministic gradient descent with momentum (GDM) on `quadObjective A b`. -/
def gdmStep {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (η β : ℝ) (xCurr xPrev : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  xCurr - η • (A.toEuclideanLin xCurr - b) + β • (xCurr - xPrev)

/-- Defining formula for `gdmStep`. -/
theorem gdmStep_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (η β : ℝ) (xCurr xPrev : EuclideanSpace ℝ ι) :
    gdmStep A b η β xCurr xPrev =
      xCurr - η • (A.toEuclideanLin xCurr - b) + β • (xCurr - xPrev) := rfl

/-- Gradient expression for `gdmStep` when `A` is Hermitian. -/
theorem gdmStep_eq_sub_smul_gradient {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (b : EuclideanSpace ℝ ι) (η β : ℝ)
    (xCurr xPrev : EuclideanSpace ℝ ι) :
    gdmStep A b η β xCurr xPrev =
      xCurr - η • gradient (quadObjective A b) xCurr + β • (xCurr - xPrev) := by
  rw [gdmStep_def, gradient_quadObjective hA]

/-- State-space pair `(x_t, x_{t-1})` of GDM iterates. -/
def gdmPair {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (η β : ℝ) (x₀ xNeg1 : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
  | 0 => (x₀, xNeg1)
  | t + 1 => let p := gdmPair A b η β x₀ xNeg1 t; (gdmStep A b η β p.1 p.2, p.1)

/-- Deterministic gradient descent with momentum (GDM) iterate sequence `x_t`. -/
def gdmIter {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (η β : ℝ) (x₀ xNeg1 : EuclideanSpace ℝ ι) (t : ℕ) : EuclideanSpace ℝ ι :=
  (gdmPair A b η β x₀ xNeg1 t).1

/-- Initial pair of `gdmPair`. -/
@[simp, grind =]
theorem gdmPair_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (η β : ℝ) (x₀ xNeg1 : EuclideanSpace ℝ ι) :
    gdmPair A b η β x₀ xNeg1 0 = (x₀, xNeg1) := rfl

/-- Recursive step of `gdmPair`. -/
@[simp, grind =]
theorem gdmPair_succ {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (η β : ℝ) (x₀ xNeg1 : EuclideanSpace ℝ ι) (t : ℕ) :
    gdmPair A b η β x₀ xNeg1 (t + 1) =
      (gdmStep A b η β (gdmPair A b η β x₀ xNeg1 t).1 (gdmPair A b η β x₀ xNeg1 t).2,
        (gdmPair A b η β x₀ xNeg1 t).1) := rfl

/-- Initial iterate `x_0` of `gdmIter`. -/
@[simp, grind =]
theorem gdmIter_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (η β : ℝ) (x₀ xNeg1 : EuclideanSpace ℝ ι) :
    gdmIter A b η β x₀ xNeg1 0 = x₀ := rfl

/-- First step `x_1` of `gdmIter`. -/
@[simp, grind =]
theorem gdmIter_one {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (η β : ℝ) (x₀ xNeg1 : EuclideanSpace ℝ ι) :
    gdmIter A b η β x₀ xNeg1 1 = gdmStep A b η β x₀ xNeg1 := rfl

/-- Second component of `gdmPair` at `t + 1` equals `gdmIter` at `t`. -/
theorem gdmPair_snd_succ {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (η β : ℝ) (x₀ xNeg1 : EuclideanSpace ℝ ι) (t : ℕ) :
    (gdmPair A b η β x₀ xNeg1 (t + 1)).2 = gdmIter A b η β x₀ xNeg1 t := rfl

/-- Two-step recursion `x_{t+2}` for `gdmIter`. -/
theorem gdmIter_add_two {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (η β : ℝ) (x₀ xNeg1 : EuclideanSpace ℝ ι) (t : ℕ) :
    gdmIter A b η β x₀ xNeg1 (t + 2) =
      gdmStep A b η β (gdmIter A b η β x₀ xNeg1 (t + 1)) (gdmIter A b η β x₀ xNeg1 t) := rfl

/-- Gradient recursion for `gdmIter` when `A` is Hermitian. -/
theorem gdmIter_succ_eq_sub_smul_gradient {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (b : EuclideanSpace ℝ ι) (η β : ℝ)
    (x₀ xNeg1 : EuclideanSpace ℝ ι) (t : ℕ) :
    gdmIter A b η β x₀ xNeg1 (t + 1) =
      gdmIter A b η β x₀ xNeg1 t -
        η • gradient (quadObjective A b) (gdmIter A b η β x₀ xNeg1 t) +
        β • (gdmIter A b η β x₀ xNeg1 t - (gdmPair A b η β x₀ xNeg1 t).2) :=
  gdmStep_eq_sub_smul_gradient hA b η β
    (gdmPair A b η β x₀ xNeg1 t).1 (gdmPair A b η β x₀ xNeg1 t).2

/-- One step of deterministic proximal point algorithm with momentum (PPAM) on
`quadObjective A b`. -/
def ppamStep {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (η β : ℝ) (xCurr xPrev : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (1 + η • A)⁻¹.toEuclideanLin (xCurr + η • b + β • (xCurr - xPrev))

/-- Defining formula for `ppamStep`. -/
theorem ppamStep_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (η β : ℝ) (xCurr xPrev : EuclideanSpace ℝ ι) :
    ppamStep A b η β xCurr xPrev =
      (1 + η • A)⁻¹.toEuclideanLin (xCurr + η • b + β • (xCurr - xPrev)) := rfl

/-- Implicit gradient characterization of `ppamStep`. -/
theorem ppamStep_eq_sub_smul_gradient {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (b : EuclideanSpace ℝ ι) {η : ℝ}
    (hInv : ∀ i, 1 + η * hA.eigenvalues i ≠ 0) (β : ℝ)
    (xCurr xPrev : EuclideanSpace ℝ ι) :
    ppamStep A b η β xCurr xPrev =
      xCurr - η • gradient (quadObjective A b) (ppamStep A b η β xCurr xPrev) +
        β • (xCurr - xPrev) := by
  have hu : IsUnit (1 + η • A) := isUnit_one_add_smul hA hInv
  have hmul : (1 + η • A).toEuclideanLin (ppamStep A b η β xCurr xPrev) =
      xCurr + η • b + β • (xCurr - xPrev) :=
    toEuclideanLin_inv_mul_cancel hu (xCurr + η • b + β • (xCurr - xPrev))
  simp only [map_add, map_smul, Matrix.toLpLin_one, LinearMap.id_apply,
    LinearMap.add_apply, LinearMap.smul_apply] at hmul
  rw [gradient_quadObjective hA, smul_sub]
  calc ppamStep A b η β xCurr xPrev
      = (ppamStep A b η β xCurr xPrev + η • A.toEuclideanLin (ppamStep A b η β xCurr xPrev)) -
          η • A.toEuclideanLin (ppamStep A b η β xCurr xPrev) := by abel
    _ = (xCurr + η • b + β • (xCurr - xPrev)) -
          η • A.toEuclideanLin (ppamStep A b η β xCurr xPrev) := by rw [hmul]
    _ = xCurr - (η • A.toEuclideanLin (ppamStep A b η β xCurr xPrev) - η • b) +
          β • (xCurr - xPrev) := by abel

/-- State-space pair `(x_t, x_{t-1})` of PPAM iterates. -/
def ppamPair {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (η β : ℝ) (x₀ xNeg1 : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
  | 0 => (x₀, xNeg1)
  | t + 1 => let p := ppamPair A b η β x₀ xNeg1 t; (ppamStep A b η β p.1 p.2, p.1)

/-- Deterministic proximal point algorithm with momentum (PPAM) iterate sequence `x_t`. -/
def ppamIter {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (η β : ℝ) (x₀ xNeg1 : EuclideanSpace ℝ ι) (t : ℕ) : EuclideanSpace ℝ ι :=
  (ppamPair A b η β x₀ xNeg1 t).1

/-- Initial pair of `ppamPair`. -/
@[simp, grind =]
theorem ppamPair_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (η β : ℝ) (x₀ xNeg1 : EuclideanSpace ℝ ι) :
    ppamPair A b η β x₀ xNeg1 0 = (x₀, xNeg1) := rfl

/-- Recursive step of `ppamPair`. -/
@[simp, grind =]
theorem ppamPair_succ {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (η β : ℝ) (x₀ xNeg1 : EuclideanSpace ℝ ι) (t : ℕ) :
    ppamPair A b η β x₀ xNeg1 (t + 1) =
      (ppamStep A b η β (ppamPair A b η β x₀ xNeg1 t).1 (ppamPair A b η β x₀ xNeg1 t).2,
        (ppamPair A b η β x₀ xNeg1 t).1) := rfl

/-- Initial iterate `x_0` of `ppamIter`. -/
@[simp, grind =]
theorem ppamIter_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (η β : ℝ) (x₀ xNeg1 : EuclideanSpace ℝ ι) :
    ppamIter A b η β x₀ xNeg1 0 = x₀ := rfl

/-- First step `x_1` of `ppamIter`. -/
@[simp, grind =]
theorem ppamIter_one {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (η β : ℝ) (x₀ xNeg1 : EuclideanSpace ℝ ι) :
    ppamIter A b η β x₀ xNeg1 1 = ppamStep A b η β x₀ xNeg1 := rfl

/-- Second component of `ppamPair` at `t + 1` equals `ppamIter` at `t`. -/
theorem ppamPair_snd_succ {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (η β : ℝ) (x₀ xNeg1 : EuclideanSpace ℝ ι) (t : ℕ) :
    (ppamPair A b η β x₀ xNeg1 (t + 1)).2 = ppamIter A b η β x₀ xNeg1 t := rfl

/-- Two-step recursion `x_{t+2}` for `ppamIter`. -/
theorem ppamIter_add_two {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (η β : ℝ) (x₀ xNeg1 : EuclideanSpace ℝ ι) (t : ℕ) :
    ppamIter A b η β x₀ xNeg1 (t + 2) =
      ppamStep A b η β (ppamIter A b η β x₀ xNeg1 (t + 1)) (ppamIter A b η β x₀ xNeg1 t) := rfl

/-- Implicit gradient recursion for `ppamIter`. -/
theorem ppamIter_succ_eq_sub_smul_gradient {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (b : EuclideanSpace ℝ ι) {η : ℝ}
    (hInv : ∀ i, 1 + η * hA.eigenvalues i ≠ 0) (β : ℝ)
    (x₀ xNeg1 : EuclideanSpace ℝ ι) (t : ℕ) :
    ppamIter A b η β x₀ xNeg1 (t + 1) =
      ppamIter A b η β x₀ xNeg1 t -
        η • gradient (quadObjective A b) (ppamIter A b η β x₀ xNeg1 (t + 1)) +
        β • (ppamIter A b η β x₀ xNeg1 t - (ppamPair A b η β x₀ xNeg1 t).2) :=
  ppamStep_eq_sub_smul_gradient hA b hInv β
    (ppamPair A b η β x₀ xNeg1 t).1 (ppamPair A b η β x₀ xNeg1 t).2

/-- Two-step implicit gradient recursion for `ppamIter`. -/
theorem ppamIter_add_two_eq_sub_smul_gradient {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (b : EuclideanSpace ℝ ι) {η : ℝ}
    (hInv : ∀ i, 1 + η * hA.eigenvalues i ≠ 0) (β : ℝ)
    (x₀ xNeg1 : EuclideanSpace ℝ ι) (t : ℕ) :
    ppamIter A b η β x₀ xNeg1 (t + 2) =
      ppamIter A b η β x₀ xNeg1 (t + 1) -
        η • gradient (quadObjective A b) (ppamIter A b η β x₀ xNeg1 (t + 2)) +
        β • (ppamIter A b η β x₀ xNeg1 (t + 1) - ppamIter A b η β x₀ xNeg1 t) := by
  conv_lhs =>
    rw [show t + 2 = t + 1 + 1 by rfl, ppamIter_succ_eq_sub_smul_gradient hA b hInv β x₀ xNeg1,
      ppamPair_snd_succ]

/-- One step of the classical-momentum formulation `(y_t, x_t) ↦ (y_{t+1}, x_{t+1})` of PPAM. -/
def ppamClassicalStep {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (η β : ℝ) (y x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  let yNext := (1 + η • A)⁻¹.toEuclideanLin (β • y + A.toEuclideanLin x - b)
  (yNext, x - η • yNext)

/-- Classical-momentum state sequence `(y_t, x_t)` of PPAM starting at `(y₀, x₀)`. -/
def ppamClassicalPair {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (η β : ℝ) (y₀ x₀ : EuclideanSpace ℝ ι) :
    ℕ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
  | 0 => (y₀, x₀)
  | t + 1 => let p := ppamClassicalPair A b η β y₀ x₀ t; ppamClassicalStep A b η β p.1 p.2

/-- Initial pair of `ppamClassicalPair`. -/
@[simp, grind =]
theorem ppamClassicalPair_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (η β : ℝ) (y₀ x₀ : EuclideanSpace ℝ ι) :
    ppamClassicalPair A b η β y₀ x₀ 0 = (y₀, x₀) := rfl

/-- Recursive step of `ppamClassicalPair`. -/
@[simp, grind =]
theorem ppamClassicalPair_succ {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) (η β : ℝ) (y₀ x₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    ppamClassicalPair A b η β y₀ x₀ (t + 1) =
      ppamClassicalStep A b η β
        (ppamClassicalPair A b η β y₀ x₀ t).1 (ppamClassicalPair A b η β y₀ x₀ t).2 := rfl

/-- Coupled implicit momentum equations `y_{t+1} = β y_t + ∇f(x_{t+1})` and
`x_{t+1} = x_t - η y_{t+1}` for `ppamClassicalPair`. -/
theorem ppamClassicalPair_succ_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (b : EuclideanSpace ℝ ι) {η : ℝ}
    (hInv : ∀ i, 1 + η * hA.eigenvalues i ≠ 0) (β : ℝ)
    (y₀ x₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    let p := ppamClassicalPair A b η β y₀ x₀ t
    let pNext := ppamClassicalPair A b η β y₀ x₀ (t + 1)
    pNext.1 = β • p.1 + gradient (quadObjective A b) pNext.2 ∧
      pNext.2 = p.2 - η • pNext.1 := by
  intro p pNext; refine ⟨?_, rfl⟩
  have hmul : (1 + η • A).toEuclideanLin pNext.1 = β • p.1 + A.toEuclideanLin p.2 - b :=
    toEuclideanLin_inv_mul_cancel (isUnit_one_add_smul hA hInv)
      (β • p.1 + A.toEuclideanLin p.2 - b)
  simp only [map_add, map_smul, Matrix.toLpLin_one, LinearMap.id_apply,
    LinearMap.add_apply, LinearMap.smul_apply] at hmul
  rw [gradient_quadObjective hA, show pNext.2 = p.2 - η • pNext.1 from rfl, map_sub, map_smul]
  calc pNext.1 = (pNext.1 + η • A.toEuclideanLin pNext.1) - η • A.toEuclideanLin pNext.1 := by abel
    _ = β • p.1 + (A.toEuclideanLin p.2 - η • A.toEuclideanLin pNext.1 - b) := by
        rw [hmul]; abel

/-- Equivalence between `ppamClassicalPair` starting at `(y₀, x₀)` and `ppamPair` starting at
`(x₀, x₀ + η • y₀)`. -/
theorem ppamClassicalPair_eq_ppamPair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (b : EuclideanSpace ℝ ι) {η : ℝ}
    (hInv : ∀ i, 1 + η * hA.eigenvalues i ≠ 0) (β : ℝ)
    (y₀ x₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    ppamPair A b η β x₀ (x₀ + η • y₀) t =
      ((ppamClassicalPair A b η β y₀ x₀ t).2,
        (ppamClassicalPair A b η β y₀ x₀ t).2 + η • (ppamClassicalPair A b η β y₀ x₀ t).1) := by
  have hu : IsUnit (1 + η • A) := isUnit_one_add_smul hA hInv
  induction t with
  | zero => rfl
  | succ t ih =>
    set p := ppamClassicalPair A b η β y₀ x₀ t
    set yNext := (1 + η • A)⁻¹.toEuclideanLin (β • p.1 + A.toEuclideanLin p.2 - b)
    have hmul : (1 + η • A).toEuclideanLin yNext = β • p.1 + A.toEuclideanLin p.2 - b :=
      toEuclideanLin_inv_mul_cancel hu (β • p.1 + A.toEuclideanLin p.2 - b)
    simp only [map_add, map_smul, Matrix.toLpLin_one, LinearMap.id_apply,
      LinearMap.add_apply, LinearMap.smul_apply] at hmul
    have hstep : ppamStep A b η β p.2 (p.2 + η • p.1) = p.2 - η • yNext := by
      rw [ppamStep_def]
      refine Eq.trans ?_ (inv_toEuclideanLin_mul_cancel hu (p.2 - η • yNext))
      congr 1
      simp only [map_add, map_sub, map_smul, Matrix.toLpLin_one, LinearMap.id_apply,
        LinearMap.add_apply, LinearMap.smul_apply]
      rw [show p.2 - (p.2 + η • p.1) = -(η • p.1) by abel, smul_neg]
      calc p.2 + η • b + -(β • (η • p.1))
          = p.2 + η • A.toEuclideanLin p.2 - η • (β • p.1 + A.toEuclideanLin p.2 - b) := by module
        _ = p.2 + η • A.toEuclideanLin p.2 -
              η • (yNext + η • A.toEuclideanLin yNext) := by rw [hmul]
    rw [ppamPair_succ, ih]
    simp only [ppamClassicalPair_succ, ppamClassicalStep, Prod.mk.injEq]
    exact ⟨hstep, by module⟩

/-- The primal sequence `(ppamClassicalPair A b η β y₀ x₀ t).2` equals
`ppamIter A b η β x₀ (x₀ + η • y₀) t`. -/
theorem ppamClassicalPair_snd_eq_ppamIter {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (b : EuclideanSpace ℝ ι) {η : ℝ}
    (hInv : ∀ i, 1 + η * hA.eigenvalues i ≠ 0) (β : ℝ)
    (y₀ x₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    (ppamClassicalPair A b η β y₀ x₀ t).2 = ppamIter A b η β x₀ (x₀ + η • y₀) t := by
  rw [ppamIter, ppamClassicalPair_eq_ppamPair hA b hInv β y₀ x₀ t]

end Algorithms

/-! ### Eigenbasis projections and `2 × 2` companion matrix convergence -/

section SpectralHelpers

private lemma toEuclideanLin_eigenvectorBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i : ι) :
    A.toEuclideanLin (hA.eigenvectorBasis i) = hA.eigenvalues i • hA.eigenvectorBasis i := by
  ext j; simpa [Matrix.toLpLin_apply] using congrFun (hA.mulVec_eigenvectorBasis i) j

private lemma repr_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (v : EuclideanSpace ℝ ι) (i : ι) :
    hA.eigenvectorBasis.repr (A.toEuclideanLin v) i =
      hA.eigenvalues i * hA.eigenvectorBasis.repr v i := by
  have hsymm : A.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  rw [OrthonormalBasis.repr_apply_apply, ← hsymm, toEuclideanLin_eigenvectorBasis hA i,
    real_inner_smul_left, ← OrthonormalBasis.repr_apply_apply]

private lemma repr_one_add_smul_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {η : ℝ}
    (hInv : ∀ i, 1 + η * hA.eigenvalues i ≠ 0) (v : EuclideanSpace ℝ ι) (i : ι) :
    hA.eigenvectorBasis.repr ((1 + η • A)⁻¹.toEuclideanLin v) i =
      (1 + η * hA.eigenvalues i)⁻¹ * hA.eigenvectorBasis.repr v i := by
  have hu : IsUnit (1 + η • A) := isUnit_one_add_smul hA hInv
  set w := (1 + η • A)⁻¹.toEuclideanLin v
  have hmul : (1 + η • A).toEuclideanLin w = v := toEuclideanLin_inv_mul_cancel hu v
  have hcoord : (1 + η * hA.eigenvalues i) * hA.eigenvectorBasis.repr w i =
      hA.eigenvectorBasis.repr v i := by
    calc (1 + η * hA.eigenvalues i) * hA.eigenvectorBasis.repr w i
        = hA.eigenvectorBasis.repr w i + η * hA.eigenvectorBasis.repr (A.toEuclideanLin w) i := by
          rw [repr_toEuclideanLin hA w i]; ring
      _ = hA.eigenvectorBasis.repr ((1 + η • A).toEuclideanLin w) i := by
          simp only [map_add, map_smul, Matrix.toLpLin_one, LinearMap.id_apply,
            LinearMap.add_apply, LinearMap.smul_apply, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul]
      _ = hA.eigenvectorBasis.repr v i := by rw [hmul]
  exact (eq_inv_mul_iff_mul_eq₀ (hInv i)).2 hcoord

private lemma tendsto_nhds_iff_repr {ι : Type*} [Fintype ι]
    (bOrth : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι))
    (u : ℕ → EuclideanSpace ℝ ι) (xStar : EuclideanSpace ℝ ι) :
    Tendsto u atTop (𝓝 xStar) ↔
      ∀ i : ι, Tendsto (fun t => bOrth.repr (u t - xStar) i) atTop (𝓝 0) := by
  classical
  rw [← tendsto_sub_nhds_zero_iff]
  constructor
  · intro h i
    exact tendsto_zero_iff_norm_tendsto_zero.2
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using h.norm)
        (fun _ => norm_nonneg _)
        (fun t => (PiLp.norm_apply_le (bOrth.repr (u t - xStar)) i).trans_eq
          (bOrth.repr.norm_map _)))
  · intro h
    have hsum : ∀ s : Finset ι,
        Tendsto (fun t => ∑ i ∈ s, ‖bOrth.repr (u t - xStar) i‖ ^ 2) atTop (𝓝 0) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        simpa [Finset.sum_insert hj] using ((h j).norm.pow 2).add ih
    have hsq : Tendsto (fun t => ‖u t - xStar‖ ^ 2) atTop (𝓝 0) := by
      have heq : (fun t => ‖u t - xStar‖ ^ 2) =
          fun t => ∑ i : ι, ‖bOrth.repr (u t - xStar) i‖ ^ 2 := by
        ext t; rw [← bOrth.repr.norm_map (u t - xStar), EuclideanSpace.norm_sq_eq]
      rw [heq]
      exact hsum Finset.univ
    exact tendsto_zero_iff_norm_tendsto_zero.2
      (by simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt)

private lemma norm_lt_one_of_pow_tendsto_zero {𝕜 : Type*} [NormedField 𝕜] {z : 𝕜}
    (hz : Tendsto (fun t : ℕ => z ^ t) atTop (𝓝 0)) : ‖z‖ < 1 := by
  by_contra hle; rw [not_lt] at hle
  have hnorm : Tendsto (fun t : ℕ => ‖z‖ ^ t) atTop (𝓝 0) := by
    simpa only [norm_pow, norm_zero] using hz.norm
  linarith [le_of_tendsto_of_tendsto' tendsto_const_nhds hnorm fun t => one_le_pow₀ hle]

private lemma tendsto_of_eigenmode_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ ι)
    (iter : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι) (r : ι → ℝ)
    (hmode : ∀ x₀ i t,
      hA.isHermitian.eigenvectorBasis.repr (iter x₀ t - A⁻¹.toEuclideanLin b) i =
        r i ^ t * hA.isHermitian.eigenvectorBasis.repr (x₀ - A⁻¹.toEuclideanLin b) i) :
    (∀ x₀ : EuclideanSpace ℝ ι, Tendsto (iter x₀) atTop (𝓝 (A⁻¹.toEuclideanLin b))) ↔
      ∀ i : ι, |r i| < 1 := by
  let bOrth := hA.isHermitian.eigenvectorBasis
  let xStar := A⁻¹.toEuclideanLin b
  constructor
  · intro hconv i
    have h0 := (tendsto_nhds_iff_repr bOrth (iter (xStar + bOrth i)) xStar).1
      (hconv (xStar + bOrth i)) i
    have hseq : (fun t => bOrth.repr (iter (xStar + bOrth i) t - xStar) i) =
        fun t => r i ^ t := by
      ext t
      rw [hmode (xStar + bOrth i) i t, add_sub_cancel_left, bOrth.repr_self, PiLp.single_apply,
        ite_eq_left_iff.2 (fun h => absurd rfl h), mul_one]
    rw [hseq] at h0
    simpa [Real.norm_eq_abs] using norm_lt_one_of_pow_tendsto_zero h0
  · intro hr x₀
    rw [tendsto_nhds_iff_repr bOrth (iter x₀) xStar]; intro i
    dsimp only [bOrth, xStar]
    simp_rw [hmode x₀ i]
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (hr i)).mul_const
      (bOrth.repr (x₀ - xStar) i)

private def companionMatrix (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![a, b], ![1, 0]]

private def companionConverges (a b : ℝ) : Prop :=
  let Δ := a ^ 2 + 4 * b
  if Δ ≤ 0 then -b < 1
  else if 0 ≤ a then a + Real.sqrt Δ < 2
  else a - Real.sqrt Δ > -2

private lemma companionMatrix_mulVec_eigenvector (a b : ℝ) {z : ℂ}
    (hz : z ^ 2 = (a : ℂ) * z + (b : ℂ)) (t : ℕ) :
    (((companionMatrix a b).map Complex.ofReal ^ t) *ᵥ ![z, 1]) 0 = z ^ (t + 1) ∧
      (((companionMatrix a b).map Complex.ofReal ^ t) *ᵥ ![z, 1]) 1 = z ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ← mulVec_mulVec]
    have hstep : ((companionMatrix a b).map Complex.ofReal) *ᵥ ![z, 1] = z • ![z, 1] := by
      ext i; fin_cases i <;> simp [companionMatrix, mulVec, dotProduct]
      simpa [add_comm, sq] using hz.symm
    rw [hstep, mulVec_smul]
    exact ⟨by simp [ih.1, pow_succ'], by simp [ih.2, pow_succ']⟩

private lemma quadratic_real_roots_lt_one {a b : ℝ} (hΔ : ¬ (a ^ 2 + 4 * b ≤ 0))
    (h : if 0 ≤ a then a + Real.sqrt (a ^ 2 + 4 * b) < 2
      else a - Real.sqrt (a ^ 2 + 4 * b) > -2)
    {z : ℂ} (hz : z ^ 2 - (a : ℂ) * z - (b : ℂ) = 0) : ‖z‖ < 1 := by
  set Δ : ℝ := a ^ 2 + 4 * b
  have hΔpos : 0 < Δ := lt_of_not_ge hΔ
  set s : ℝ := Real.sqrt Δ
  have hs2 : s ^ 2 = Δ := Real.sq_sqrt hΔpos.le
  have hspos : 0 < s := Real.sqrt_pos.2 hΔpos
  have hdiff : a ^ 2 + 4 * b - s ^ 2 = 0 := by dsimp [Δ] at hs2; linarith
  have hfac : (2 * z - (a : ℂ) - (s : ℂ)) * (2 * z - (a : ℂ) + (s : ℂ)) = 0 := by
    calc (2 * z - (a : ℂ) - (s : ℂ)) * (2 * z - (a : ℂ) + (s : ℂ))
        = 4 * (z ^ 2 - (a : ℂ) * z - (b : ℂ)) + ((a ^ 2 + 4 * b - s ^ 2 : ℝ) : ℂ) := by
          push_cast; ring
      _ = 0 := by rw [hz, hdiff]; simp
  have hz_or : z = (((a + s) / 2 : ℝ) : ℂ) ∨ z = (((a - s) / 2 : ℝ) : ℂ) := by
    rcases mul_eq_zero.1 hfac with h1 | h2
    · left; push_cast; linear_combination h1 / 2
    · right; push_cast; linear_combination h2 / 2
  split_ifs at h with ha <;> rcases hz_or with rfl | rfl <;>
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt] <;> constructor <;> linarith

private lemma quadratic_root_norm_lt_one_of_companionConverges {a b : ℝ}
    (h : companionConverges a b) {z : ℂ} (hz : z ^ 2 - (a : ℂ) * z - (b : ℂ) = 0) :
    ‖z‖ < 1 := by
  dsimp only [companionConverges] at h
  set Δ : ℝ := a ^ 2 + 4 * b
  by_cases hΔ : Δ ≤ 0
  · rw [ite_eq_left_iff.2 (fun h' => absurd hΔ h')] at h
    set r : ℝ := Real.sqrt (-Δ)
    have hr2 : r ^ 2 = -Δ := Real.sq_sqrt (neg_nonneg.2 hΔ)
    have hsum : a ^ 2 + 4 * b + r ^ 2 = 0 := by dsimp [Δ] at hr2; linarith
    have hfac : (2 * z - (a : ℂ) - Complex.I * (r : ℂ)) *
        (2 * z - (a : ℂ) + Complex.I * (r : ℂ)) = 0 := by
      calc (2 * z - (a : ℂ) - Complex.I * (r : ℂ)) *
            (2 * z - (a : ℂ) + Complex.I * (r : ℂ))
          = 4 * (z ^ 2 - (a : ℂ) * z - (b : ℂ)) + ((a ^ 2 + 4 * b + r ^ 2 : ℝ) : ℂ) := by
            push_cast; ring_nf; rw [Complex.I_sq]; ring
        _ = 0 := by rw [hz, hsum]; simp
    have hnormSq : Complex.normSq z = -b := by
      rcases mul_eq_zero.1 hfac with h1 | h2
      · have hz_eq : z = ((a / 2 : ℝ) : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I := by
          push_cast; linear_combination h1 / 2
        rw [hz_eq, Complex.normSq_add_mul_I]; linarith
      · have hz_eq : z = ((a / 2 : ℝ) : ℂ) + ((-r / 2 : ℝ) : ℂ) * Complex.I := by
          push_cast; linear_combination h2 / 2
        rw [hz_eq, Complex.normSq_add_mul_I]; linarith
    have hsq : ‖z‖ ^ 2 < 1 := by rw [← Complex.normSq_eq_norm_sq, hnormSq]; exact h
    nlinarith [norm_nonneg z]
  · rw [ite_eq_right_iff.2 (fun h' => absurd h' hΔ)] at h
    exact quadratic_real_roots_lt_one hΔ h hz

private lemma tendsto_companionMatrix_pow_iff (a b : ℝ) :
    (∀ v : Fin 2 → ℝ, Tendsto (fun t : ℕ => (companionMatrix a b ^ t) *ᵥ v) atTop (𝓝 0)) ↔
      companionConverges a b := by
  classical
  constructor
  · intro hv
    have h10 : Tendsto (fun t : ℕ => (companionMatrix a b ^ t) 1 0) atTop (𝓝 0) := by
      simpa [mulVec_single_one] using (tendsto_pi_nhds.1 (hv (Pi.single 0 1))) 1
    have h11 : Tendsto (fun t : ℕ => (companionMatrix a b ^ t) 1 1) atTop (𝓝 0) := by
      simpa [mulVec_single_one] using (tendsto_pi_nhds.1 (hv (Pi.single 1 1))) 1
    have hroot : ∀ z : ℂ, z ^ 2 = (a : ℂ) * z + (b : ℂ) → ‖z‖ < 1 := by
      intro z hz
      apply norm_lt_one_of_pow_tendsto_zero
      have hpow : (fun t : ℕ => z ^ t) = fun t : ℕ =>
          ((companionMatrix a b ^ t) 1 0 : ℂ) * z + ((companionMatrix a b ^ t) 1 1 : ℂ) := by
        ext t
        have hcomp := (companionMatrix_mulVec_eigenvector a b hz t).2
        have hmap : (companionMatrix a b).map Complex.ofReal ^ t =
            (companionMatrix a b ^ t).map Complex.ofReal :=
          ((Complex.ofRealHom.mapMatrix).map_pow (companionMatrix a b) t).symm
        rw [hmap] at hcomp
        simpa [mulVec, dotProduct, Fin.sum_univ_two] using hcomp.symm
      rw [hpow]
      have h10c : Tendsto (fun t : ℕ => ((companionMatrix a b ^ t) 1 0 : ℂ)) atTop (𝓝 0) :=
        (Complex.continuous_ofReal.continuousAt.tendsto.comp h10).congr'
          (Eventually.of_forall fun _ => rfl)
      have h11c : Tendsto (fun t : ℕ => ((companionMatrix a b ^ t) 1 1 : ℂ)) atTop (𝓝 0) :=
        (Complex.continuous_ofReal.continuousAt.tendsto.comp h11).congr'
          (Eventually.of_forall fun _ => rfl)
      simpa using (h10c.mul_const z).add h11c
    dsimp only [companionConverges]
    set Δ : ℝ := a ^ 2 + 4 * b
    by_cases hΔ : Δ ≤ 0
    · rw [ite_eq_left_iff.2 (fun h' => absurd hΔ h')]
      set r : ℝ := Real.sqrt (-Δ)
      have hr2 : r ^ 2 = -Δ := Real.sq_sqrt (neg_nonneg.2 hΔ)
      have hsum : a ^ 2 + 4 * b + r ^ 2 = 0 := by dsimp [Δ] at hr2; linarith
      set z : ℂ := ((a / 2 : ℝ) : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I
      have hz : z ^ 2 = (a : ℂ) * z + (b : ℂ) := by
        apply Complex.ext <;> simp [z, sq] <;> linarith
      have hsq : Complex.normSq z < 1 := by
        rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z, hroot z hz]
      rw [Complex.normSq_add_mul_I] at hsq; linarith
    · rw [ite_eq_right_iff.2 (fun h' => absurd h' hΔ)]
      have hΔpos : 0 < Δ := lt_of_not_ge hΔ
      set s : ℝ := Real.sqrt Δ
      have hs2 : s ^ 2 = Δ := Real.sq_sqrt hΔpos.le
      have hdiff : a ^ 2 + 4 * b - s ^ 2 = 0 := by dsimp [Δ] at hs2; linarith
      have h1 := hroot (((a + s) / 2 : ℝ) : ℂ)
        (by exact_mod_cast (by linarith : ((a + s) / 2) ^ 2 = a * ((a + s) / 2) + b))
      have h2 := hroot (((a - s) / 2 : ℝ) : ℂ)
        (by exact_mod_cast (by linarith : ((a - s) / 2) ^ 2 = a * ((a - s) / 2) + b))
      rw [Complex.norm_real, Real.norm_eq_abs, abs_lt] at h1 h2
      split_ifs <;> linarith
  · intro hconv
    set M : Matrix (Fin 2) (Fin 2) ℂ := (companionMatrix a b).map Complex.ofReal
    have hspec : ∀ z ∈ spectrum ℂ M, ‖z‖ < 1 := by
      intro z hz
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_fin_two] at hz
      have htr : M.trace = (a : ℂ) := by simp [M, companionMatrix, Matrix.trace]
      have hdet : M.det = -(b : ℂ) := by simp [M, companionMatrix, Matrix.det_fin_two]
      rw [htr, hdet] at hz
      apply quadratic_root_norm_lt_one_of_companionConverges hconv
      simpa [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, sub_eq_add_neg] using hz
    obtain ⟨z, hz_mem, hz_rad⟩ := spectrum.exists_nnNorm_eq_spectralRadius M
    have hrad_lt : spectralRadius ℂ M < 1 := by
      rw [← hz_rad]; exact_mod_cast (hspec z hz_mem)
    rw [spectrum.spectralRadius_eq_gelfandRadius] at hrad_lt
    have hgelf_lt : gelfandRadius M < 1 := by
      by_contra hle; rw [not_lt] at hle
      exact (not_le_of_gt hrad_lt) (ENNReal.one_le_ofReal.2 hle)
    set r : ℝ := (gelfandRadius M + 1) / 2
    have hr_gt : gelfandRadius M < r := by dsimp [r]; linarith
    have hr_nn : 0 ≤ r := by dsimp [r]; linarith [gelfandRadius_nonneg M]
    have hr_lt : r < 1 := by dsimp [r]; linarith
    obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt M hr_gt
    have hM_tend : Tendsto (fun t : ℕ => ‖M ^ t‖) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).const_mul C)
        (fun _ => norm_nonneg _) hC
    intro v; rw [tendsto_pi_nhds]; intro i
    let vC : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (Complex.ofReal ∘ v)
    have hbound : ∀ t : ℕ, ‖((companionMatrix a b ^ t) *ᵥ v) i‖ ≤ ‖M ^ t‖ * ‖vC‖ := by
      intro t
      have hmap : M ^ t = (companionMatrix a b ^ t).map Complex.ofReal :=
        ((Complex.ofRealHom.mapMatrix).map_pow (companionMatrix a b) t).symm
      have hcoord : Complex.ofReal (((companionMatrix a b ^ t) *ᵥ v) i) =
          ((M ^ t) *ᵥ WithLp.ofLp vC) i := by
        rw [hmap]; simp [mulVec, dotProduct, vC]
      calc ‖((companionMatrix a b ^ t) *ᵥ v) i‖
          = ‖Complex.ofReal (((companionMatrix a b ^ t) *ᵥ v) i)‖ := (Complex.norm_real _).symm
        _ = ‖((EuclideanSpace.equiv (Fin 2) ℂ).symm ((M ^ t) *ᵥ WithLp.ofLp vC)) i‖ := by
            rw [hcoord]; rfl
        _ ≤ ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm ((M ^ t) *ᵥ WithLp.ofLp vC)‖ :=
            PiLp.norm_apply_le _ i
        _ ≤ ‖M ^ t‖ * ‖vC‖ := Matrix.l2_opNorm_mulVec (M ^ t) vC
    exact tendsto_zero_iff_norm_tendsto_zero.2
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hM_tend.mul_const ‖vC‖) (fun _ => norm_nonneg _) hbound)

private lemma tendsto_of_eigenmode_companion {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ ι)
    (pair : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℕ →
      EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (a c : ι → ℝ)
    (hsnd : ∀ x₀ xNeg1 t, (pair x₀ xNeg1 (t + 1)).2 = (pair x₀ xNeg1 t).1)
    (hmode : ∀ x₀ xNeg1 i t,
      let bOrth := hA.isHermitian.eigenvectorBasis
      let xStar := A⁻¹.toEuclideanLin b
      ![bOrth.repr ((pair x₀ xNeg1 t).1 - xStar) i,
        bOrth.repr ((pair x₀ xNeg1 t).2 - xStar) i] =
        (companionMatrix (a i) (c i) ^ t) *ᵥ
          ![bOrth.repr (x₀ - xStar) i, bOrth.repr (xNeg1 - xStar) i]) :
    (∀ x₀ xNeg1 : EuclideanSpace ℝ ι,
      Tendsto (fun t => (pair x₀ xNeg1 t).1) atTop (𝓝 (A⁻¹.toEuclideanLin b))) ↔
      ∀ i : ι, companionConverges (a i) (c i) := by
  let bOrth := hA.isHermitian.eigenvectorBasis
  let xStar := A⁻¹.toEuclideanLin b
  constructor
  · intro hconv i; rw [← tendsto_companionMatrix_pow_iff]; intro v; rw [tendsto_pi_nhds]
    let x₀ := xStar + v 0 • bOrth i
    let xNeg1 := xStar + v 1 • bOrth i
    have hv_eq : ![bOrth.repr (x₀ - xStar) i, bOrth.repr (xNeg1 - xStar) i] = v := by
      ext k; fin_cases k <;> simp [x₀, xNeg1, bOrth]
    have hcurr := (tendsto_nhds_iff_repr bOrth (fun t => (pair x₀ xNeg1 t).1) xStar).1
      (hconv x₀ xNeg1) i
    have hprev : Tendsto (fun t => bOrth.repr ((pair x₀ xNeg1 t).2 - xStar) i) atTop (𝓝 0) := by
      rw [← tendsto_add_atTop_iff_nat 1]; simpa [hsnd] using hcurr
    intro k
    have hcomp : (fun t => ((companionMatrix (a i) (c i) ^ t) *ᵥ v) k) =
        fun t => ![bOrth.repr ((pair x₀ xNeg1 t).1 - xStar) i,
          bOrth.repr ((pair x₀ xNeg1 t).2 - xStar) i] k := by
      ext t; rw [← hv_eq, hmode x₀ xNeg1 i t]
    rw [hcomp]; fin_cases k
    · exact hcurr
    · exact hprev
  · intro hstep x₀ xNeg1
    rw [tendsto_nhds_iff_repr bOrth (fun t => (pair x₀ xNeg1 t).1) xStar]; intro i
    have hcomp := (tendsto_companionMatrix_pow_iff (a i) (c i)).2
      (hstep i) ![bOrth.repr (x₀ - xStar) i, bOrth.repr (xNeg1 - xStar) i]
    have h0 := (tendsto_pi_nhds.1 hcomp) 0
    have heq : (fun t => bOrth.repr ((pair x₀ xNeg1 t).1 - xStar) i) =
        fun t => ((companionMatrix (a i) (c i) ^ t) *ᵥ
          ![bOrth.repr (x₀ - xStar) i, bOrth.repr (xNeg1 - xStar) i]) 0 := by
      ext t
      simpa only [Matrix.cons_val_zero, bOrth, xStar] using congrFun (hmode x₀ xNeg1 i t) 0
    rw [heq]; exact h0

end SpectralHelpers

/-! ### Propositions 1–4 and Proposition 4 counterexamples -/

section Propositions

private lemma gdIter_eigenmode_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ ι)
    (η : ℝ) (x₀ : EuclideanSpace ℝ ι) (i : ι) (t : ℕ) :
    hA.isHermitian.eigenvectorBasis.repr (gdIter A b η x₀ t - A⁻¹.toEuclideanLin b) i =
      (1 - η * hA.isHermitian.eigenvalues i) ^ t *
        hA.isHermitian.eigenvectorBasis.repr (x₀ - A⁻¹.toEuclideanLin b) i := by
  set xStar := A⁻¹.toEuclideanLin b
  have hxStar : A.toEuclideanLin xStar = b := toEuclideanLin_inv_mul_cancel hA.isUnit b
  induction t with
  | zero => simp
  | succ t ih =>
    rw [gdIter_succ, gdStep_def]
    have hdiff : gdIter A b η x₀ t - η • (A.toEuclideanLin (gdIter A b η x₀ t) - b) - xStar =
        (gdIter A b η x₀ t - xStar) - η • A.toEuclideanLin (gdIter A b η x₀ t - xStar) := by
      rw [map_sub, hxStar]; abel
    rw [hdiff, map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      repr_toEuclideanLin hA.isHermitian, ih]
    ring

/-- Exact step-size convergence characterization for deterministic gradient descent on a quadratic
objective with positive definite `A`: iterates converge to `A⁻¹ b` from every initial point `x₀`
if and only if `0 < η < 2 / λᵢ` for every eigenvalue `λᵢ` of `A`. -/
theorem tendsto_gdIter_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ ι) (η : ℝ) :
    (∀ x₀ : EuclideanSpace ℝ ι,
      Tendsto (gdIter A b η x₀) atTop (𝓝 (A⁻¹.toEuclideanLin b))) ↔
      ∀ i : ι, 0 < η ∧ η < 2 / hA.isHermitian.eigenvalues i := by
  rw [tendsto_of_eigenmode_pow hA b (gdIter A b η)
    (fun i => 1 - η * hA.isHermitian.eigenvalues i) (gdIter_eigenmode_eq hA b η)]
  refine forall_congr' fun i => ?_
  have hlam : 0 < hA.isHermitian.eigenvalues i := hA.eigenvalues_pos i
  rw [abs_lt, lt_div_iff₀ hlam]
  exact ⟨fun ⟨h1, h2⟩ => ⟨by nlinarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by nlinarith⟩⟩

private lemma ppaIter_eigenmode_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ ι) {η : ℝ}
    (hInv : ∀ i, 1 + η * hA.isHermitian.eigenvalues i ≠ 0)
    (x₀ : EuclideanSpace ℝ ι) (i : ι) (t : ℕ) :
    hA.isHermitian.eigenvectorBasis.repr (ppaIter A b η x₀ t - A⁻¹.toEuclideanLin b) i =
      (1 / (1 + η * hA.isHermitian.eigenvalues i)) ^ t *
        hA.isHermitian.eigenvectorBasis.repr (x₀ - A⁻¹.toEuclideanLin b) i := by
  set xStar := A⁻¹.toEuclideanLin b
  have hu : IsUnit (1 + η • A) := isUnit_one_add_smul hA.isHermitian hInv
  have hxStar : A.toEuclideanLin xStar = b := toEuclideanLin_inv_mul_cancel hA.isUnit b
  have hxStarInv : (1 + η • A)⁻¹.toEuclideanLin (xStar + η • b) = xStar := by
    refine Eq.trans ?_ (inv_toEuclideanLin_mul_cancel hu xStar); congr 1; simp [hxStar]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [ppaIter_succ, ppaStep_def]
    have hdiff : (1 + η • A)⁻¹.toEuclideanLin (ppaIter A b η x₀ t + η • b) - xStar =
        (1 + η • A)⁻¹.toEuclideanLin (ppaIter A b η x₀ t - xStar) := by
      conv_lhs => rw [← hxStarInv]
      rw [← map_sub]; congr 1; abel
    rw [hdiff, repr_one_add_smul_inv hA.isHermitian hInv, one_div, ih]; ring

/-- Exact step-size convergence characterization for deterministic PPA / IGD on a quadratic
objective with positive definite `A` and `1 + η λᵢ ≠ 0`: iterates converge to `A⁻¹ b` from every
initial point `x₀` if and only if `|1 / (1 + η λᵢ)| < 1` for every eigenvalue `λᵢ` of `A`. -/
theorem tendsto_ppaIter_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ ι) {η : ℝ}
    (hInv : ∀ i, 1 + η * hA.isHermitian.eigenvalues i ≠ 0) :
    (∀ x₀ : EuclideanSpace ℝ ι,
      Tendsto (ppaIter A b η x₀) atTop (𝓝 (A⁻¹.toEuclideanLin b))) ↔
      ∀ i : ι, |1 / (1 + η * hA.isHermitian.eigenvalues i)| < 1 :=
  tendsto_of_eigenmode_pow hA b (ppaIter A b η)
    (fun i => 1 / (1 + η * hA.isHermitian.eigenvalues i)) (ppaIter_eigenmode_eq hA b hInv)

/-- Unconditional convergence of deterministic PPA for any positive step size `η > 0`. -/
theorem tendsto_ppaIter_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ ι) {η : ℝ} (hη : 0 < η)
    (x₀ : EuclideanSpace ℝ ι) :
    Tendsto (ppaIter A b η x₀) atTop (𝓝 (A⁻¹.toEuclideanLin b)) := by
  have hgt : ∀ i, 1 < 1 + η * hA.isHermitian.eigenvalues i :=
    fun i => by linarith [mul_pos hη (hA.eigenvalues_pos i)]
  have hInv : ∀ i, 1 + η * hA.isHermitian.eigenvalues i ≠ 0 := fun i => by linarith [hgt i]
  refine (tendsto_ppaIter_iff hA b hInv).2 (fun i => ?_) x₀
  have hpos : 0 < 1 + η * hA.isHermitian.eigenvalues i := by linarith [hgt i]
  rw [abs_of_pos (one_div_pos.2 hpos), div_lt_one hpos]; exact hgt i

private lemma gdmIter_eigenmode_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ ι)
    (η β : ℝ) (x₀ xNeg1 : EuclideanSpace ℝ ι) (i : ι) (t : ℕ) :
    let bOrth := hA.isHermitian.eigenvectorBasis
    let xStar := A⁻¹.toEuclideanLin b
    ![bOrth.repr ((gdmPair A b η β x₀ xNeg1 t).1 - xStar) i,
      bOrth.repr ((gdmPair A b η β x₀ xNeg1 t).2 - xStar) i] =
      (companionMatrix (1 - η * hA.isHermitian.eigenvalues i + β) (-β) ^ t) *ᵥ
        ![bOrth.repr (x₀ - xStar) i, bOrth.repr (xNeg1 - xStar) i] := by
  intro bOrth xStar
  have hxStar : A.toEuclideanLin xStar = b := toEuclideanLin_inv_mul_cancel hA.isUnit b
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← mulVec_mulVec, ← ih]
    set p := gdmPair A b η β x₀ xNeg1 t
    have hdiff : gdmStep A b η β p.1 p.2 - xStar =
        (1 + β) • (p.1 - xStar) - η • A.toEuclideanLin (p.1 - xStar) - β • (p.2 - xStar) := by
      rw [gdmStep_def, map_sub, hxStar]
      module
    ext k
    fin_cases k <;> dsimp
    · simp only [companionMatrix, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hdiff]
      dsimp only [bOrth]
      simp only [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        repr_toEuclideanLin hA.isHermitian]
      ring
    · simp [p, companionMatrix, mulVec, dotProduct]

/-- Exact step-size and momentum convergence characterization for deterministic gradient descent
with momentum on a quadratic objective with positive definite `A` and `β ∈ [0, 1)`: iterates
converge to `A⁻¹ b` from every `(x₀, xNeg1)` if and only if `0 < η λᵢ < 2 + 2β` for every
eigenvalue `λᵢ` of `A`. -/
theorem tendsto_gdmIter_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ ι) {η β : ℝ}
    (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    (∀ x₀ xNeg1 : EuclideanSpace ℝ ι,
      Tendsto (gdmIter A b η β x₀ xNeg1) atTop (𝓝 (A⁻¹.toEuclideanLin b))) ↔
      ∀ i : ι,
        0 < η * hA.isHermitian.eigenvalues i ∧
          η * hA.isHermitian.eigenvalues i < 2 + 2 * β := by
  obtain ⟨hβ0, hβ1⟩ := hβ
  have hgdm : ∀ x₀ xNeg1,
      gdmIter A b η β x₀ xNeg1 = fun t => (gdmPair A b η β x₀ xNeg1 t).1 := fun _ _ => rfl
  simp_rw [hgdm]
  rw [tendsto_of_eigenmode_companion hA b (gdmPair A b η β)
    (fun i => 1 - η * hA.isHermitian.eigenvalues i + β) (fun _ => -β)
    (fun _ _ _ => rfl) (gdmIter_eigenmode_eq hA b η β)]
  refine forall_congr' fun i => ?_
  set u := η * hA.isHermitian.eigenvalues i
  set a := 1 - u + β
  dsimp only [companionConverges]
  set Δ := a ^ 2 + 4 * (-β)
  split_ifs with hΔ ha
  · have hneg : -(-β) < 1 := by linarith
    simp only [hneg, true_iff]
    have hsq : (1 - u + β) ^ 2 ≤ 4 * β := by dsimp [Δ, a] at hΔ; linarith
    have h4 : 4 * β < (1 + β) ^ 2 := by nlinarith
    refine ⟨?_, ?_⟩
    · by_contra hu; rw [not_lt] at hu
      have : (1 + β) ^ 2 ≤ (1 - u + β) ^ 2 := by nlinarith
      linarith
    · by_contra hu; rw [not_lt] at hu
      have : (1 + β) ^ 2 ≤ (u - 1 - β) ^ 2 := by nlinarith
      have : (u - 1 - β) ^ 2 = (1 - u + β) ^ 2 := by ring
      linarith
  · have hΔpos : 0 < Δ := lt_of_not_ge hΔ
    have hs2 : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔpos.le
    have hspos : 0 < Real.sqrt Δ := Real.sqrt_pos.2 hΔpos
    constructor
    · intro hs_lt; have hlt2 : a < 2 := by linarith
      have hsq : Real.sqrt Δ ^ 2 < (2 - a) ^ 2 := by nlinarith
      rw [hs2] at hsq; dsimp [Δ, a] at hsq ha
      have hlin : (1 - u + β) ^ 2 + 4 * -β - (2 - (1 - u + β)) ^ 2 = -4 * u := by ring
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hu_pos, hu_lt⟩
      have hsq : Real.sqrt Δ ^ 2 < (2 - a) ^ 2 := by rw [hs2]; dsimp [Δ, a]; linarith
      have : a < 2 := by dsimp [a]; linarith
      nlinarith
  · have hΔpos : 0 < Δ := lt_of_not_ge hΔ
    have hs2 : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔpos.le
    have hspos : 0 < Real.sqrt Δ := Real.sqrt_pos.2 hΔpos
    constructor
    · intro hs_gt; have hgt2 : -2 < a := by linarith
      have hsq : Real.sqrt Δ ^ 2 < (a + 2) ^ 2 := by nlinarith
      rw [hs2] at hsq; dsimp [Δ, a] at hsq ha
      have hlin : (1 - u + β) ^ 2 + 4 * -β - (1 - u + β + 2) ^ 2 = 4 * u - 8 - 8 * β := by ring
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hu_pos, hu_lt⟩
      have hsq : Real.sqrt Δ ^ 2 < (a + 2) ^ 2 := by rw [hs2]; dsimp [Δ, a]; linarith
      have : -2 < a := by dsimp [a]; linarith
      nlinarith

/-- Discriminant `δᵢ = ((β + 1) / (1 + η λᵢ))^2 - 4β / (1 + η λᵢ)` of the PPAM eigenmode
characteristic polynomial. -/
def ppamDiscriminant (η β lam : ℝ) : ℝ :=
  ((β + 1) / (1 + η * lam)) ^ 2 - 4 * β / (1 + η * lam)

/-- Defining formula for `ppamDiscriminant`. -/
theorem ppamDiscriminant_def (η β lam : ℝ) :
    ppamDiscriminant η β lam = ((β + 1) / (1 + η * lam)) ^ 2 - 4 * β / (1 + η * lam) := rfl

/-- State-space `2 × 2` companion matrix for PPAM in coordinates `(x_t - x^*, x_{t-1} - x^*)`. -/
def ppamStateCompanion (η β lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 + β) / (1 + η * lam), -β / (1 + η * lam)], ![1, 0]]

/-- Defining formula for `ppamStateCompanion`. -/
theorem ppamStateCompanion_def (η β lam : ℝ) :
    ppamStateCompanion η β lam =
      Matrix.of ![![(1 + β) / (1 + η * lam), -β / (1 + η * lam)], ![1, 0]] := rfl

/-- Classical-momentum `2 × 2` transition matrix `R` for PPAM in coordinates
`(y_t, x_t - x^*)`. -/
def ppamClassicalCompanion (η β lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![β / (1 + η * lam), lam / (1 + η * lam)],
      ![-η * β / (1 + η * lam), 1 / (1 + η * lam)]]

/-- Defining formula for `ppamClassicalCompanion`. -/
theorem ppamClassicalCompanion_def (η β lam : ℝ) :
    ppamClassicalCompanion η β lam =
      Matrix.of
        ![![β / (1 + η * lam), lam / (1 + η * lam)],
          ![-η * β / (1 + η * lam), 1 / (1 + η * lam)]] := rfl

private lemma ppamPair_eigenmode_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ ι) {η : ℝ}
    (hInv : ∀ i, 1 + η * hA.isHermitian.eigenvalues i ≠ 0) (β : ℝ)
    (x₀ xNeg1 : EuclideanSpace ℝ ι) (i : ι) (t : ℕ) :
    let bOrth := hA.isHermitian.eigenvectorBasis
    let xStar := A⁻¹.toEuclideanLin b
    ![bOrth.repr ((ppamPair A b η β x₀ xNeg1 t).1 - xStar) i,
      bOrth.repr ((ppamPair A b η β x₀ xNeg1 t).2 - xStar) i] =
      (ppamStateCompanion η β (hA.isHermitian.eigenvalues i) ^ t) *ᵥ
        ![bOrth.repr (x₀ - xStar) i, bOrth.repr (xNeg1 - xStar) i] := by
  intro bOrth xStar
  have hu : IsUnit (1 + η • A) := isUnit_one_add_smul hA.isHermitian hInv
  have hxStar : A.toEuclideanLin xStar = b := toEuclideanLin_inv_mul_cancel hA.isUnit b
  have hxStarInv : (1 + η • A)⁻¹.toEuclideanLin (xStar + η • b) = xStar := by
    refine Eq.trans ?_ (inv_toEuclideanLin_mul_cancel hu xStar)
    congr 1; simp [hxStar]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← mulVec_mulVec, ← ih]
    set p := ppamPair A b η β x₀ xNeg1 t
    have hdiff : ppamStep A b η β p.1 p.2 - xStar =
        (1 + η • A)⁻¹.toEuclideanLin ((1 + β) • (p.1 - xStar) - β • (p.2 - xStar)) := by
      rw [ppamStep_def]; conv_lhs => rw [← hxStarInv]
      rw [← map_sub]; congr 1; module
    ext k
    fin_cases k <;> dsimp
    · simp only [ppamStateCompanion, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp only [bOrth]
      rw [hdiff, repr_one_add_smul_inv hA.isHermitian hInv]
      simp only [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · simp [p, ppamStateCompanion, mulVec, dotProduct]

/-- Eigenmode state-space recursion for PPAM via `ppamStateCompanion`. -/
theorem ppamIter_eigenmode_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ ι) {η : ℝ}
    (hInv : ∀ i, 1 + η * hA.isHermitian.eigenvalues i ≠ 0) (β : ℝ)
    (x₀ xNeg1 : EuclideanSpace ℝ ι) (i : ι) (t : ℕ) :
    let bOrth := hA.isHermitian.eigenvectorBasis
    let xStar := A⁻¹.toEuclideanLin b
    ![bOrth.repr (ppamIter A b η β x₀ xNeg1 t - xStar) i,
      bOrth.repr ((ppamPair A b η β x₀ xNeg1 t).2 - xStar) i] =
      (ppamStateCompanion η β (hA.isHermitian.eigenvalues i) ^ t) *ᵥ
        ![bOrth.repr (x₀ - xStar) i, bOrth.repr (xNeg1 - xStar) i] :=
  ppamPair_eigenmode_eq hA b hInv β x₀ xNeg1 i t

/-- Eigenmode recursion for the classical-momentum PPAM system via `ppamClassicalCompanion`. -/
theorem ppamClassical_eigenmode_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ ι) {η : ℝ}
    (hInv : ∀ i, 1 + η * hA.isHermitian.eigenvalues i ≠ 0) (β : ℝ)
    (y₀ x₀ : EuclideanSpace ℝ ι) (i : ι) (t : ℕ) :
    let bOrth := hA.isHermitian.eigenvectorBasis
    let xStar := A⁻¹.toEuclideanLin b
    let p := ppamClassicalPair A b η β y₀ x₀ t
    ![bOrth.repr p.1 i, bOrth.repr (p.2 - xStar) i] =
      (ppamClassicalCompanion η β (hA.isHermitian.eigenvalues i) ^ t) *ᵥ
        ![bOrth.repr y₀ i, bOrth.repr (x₀ - xStar) i] := by
  intro bOrth xStar
  have hxStar : A.toEuclideanLin xStar = b := toEuclideanLin_inv_mul_cancel hA.isUnit b
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← mulVec_mulVec, ← ih]
    set p := ppamClassicalPair A b η β y₀ x₀ t
    set lam := hA.isHermitian.eigenvalues i
    have hden : 1 + η * lam ≠ 0 := hInv i
    have hrepr_y : bOrth.repr ((ppamClassicalPair A b η β y₀ x₀ (t + 1)).1) i =
        (β / (1 + η * lam)) * bOrth.repr p.1 i +
          (lam / (1 + η * lam)) * bOrth.repr (p.2 - xStar) i := by
      have hy : β • p.1 + A.toEuclideanLin p.2 - b =
          β • p.1 + A.toEuclideanLin (p.2 - xStar) := by rw [map_sub, hxStar]; abel
      dsimp only [ppamClassicalPair, ppamClassicalStep, bOrth]
      rw [hy, repr_one_add_smul_inv hA.isHermitian hInv]
      simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        repr_toEuclideanLin hA.isHermitian]
      ring
    ext k
    fin_cases k <;> dsimp
    · simp only [ppamClassicalCompanion, mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact hrepr_y
    · simp only [ppamClassicalCompanion, mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hx : (ppamClassicalStep A b η β (ppamClassicalPair A b η β y₀ x₀ t).1
          (ppamClassicalPair A b η β y₀ x₀ t).2).2 - xStar =
          (p.2 - xStar) - η • (ppamClassicalPair A b η β y₀ x₀ (t + 1)).1 := by
        dsimp only [ppamClassicalStep, ppamClassicalPair_succ]; abel
      rw [hx, map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hrepr_y]
      field_simp [hden]; ring

/-- Complex spectrum of `ppamClassicalCompanion η β lam`, given explicitly by the two quadratic
eigenvalue branches `(1 / 2) * ((β + 1) / (1 + η * lam) ± √(ppamDiscriminant η β lam))`. -/
theorem ppamClassicalCompanion_eigenvalues_eq (η β lam : ℝ) :
    spectrum ℂ ((ppamClassicalCompanion η β lam).map Complex.ofReal) =
      {((β + 1) / (1 + η * lam) + Complex.sqrt (ppamDiscriminant η β lam)) / 2,
       ((β + 1) / (1 + η * lam) - Complex.sqrt (ppamDiscriminant η β lam)) / 2} := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := (ppamClassicalCompanion η β lam).map Complex.ofReal
  let d : ℝ := 1 + η * lam
  have htr : M.trace = (((β + 1) / d : ℝ) : ℂ) := by
    dsimp only [M, ppamClassicalCompanion, Matrix.trace, d]; simp [Fin.sum_univ_two]; ring
  have hdet : M.det = ((β / d : ℝ) : ℂ) := by
    dsimp only [M, ppamClassicalCompanion]; rw [Matrix.det_fin_two]
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hdetR : (β / d) * (1 / d) - (lam / d) * (-η * β / d) = β / d := by
      by_cases hd : d = 0
      · simp [hd]
      · have hd' : 1 + η * lam = d := rfl
        field_simp [hd]; rw [← hd']; ring
    exact_mod_cast hdetR
  have hsq : Complex.sqrt (ppamDiscriminant η β lam) ^ 2 = (ppamDiscriminant η β lam : ℂ) := by
    by_cases hδ : (ppamDiscriminant η β lam : ℂ) = 0
    · simp [hδ]
    · rw [Complex.sqrt, sq, ← Complex.cpow_add _ _ hδ]; norm_num
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = (((β + 1) / d : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = ((β / d : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s = Complex.sqrt (ppamDiscriminant η β lam) := ⟨_, rfl⟩
  ext z
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_fin_two, htr, hdet, ← ha, ← hc]
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  have hs2 : s ^ 2 = a ^ 2 - 4 * c := by
    rw [hs, hsq, ha, hc]; simp only [ppamDiscriminant, d]; push_cast; ring
  have hfac : 4 * (z ^ 2 - a * z + c) = (2 * z - (a + s)) * (2 * z - (a - s)) := by
    calc 4 * (z ^ 2 - a * z + c) = (2 * z - a) ^ 2 - (a ^ 2 - 4 * c) := by ring
      _ = (2 * z - a) ^ 2 - s ^ 2 := by rw [hs2]
      _ = (2 * z - (a + s)) * (2 * z - (a - s)) := by ring
  have hba : ((β : ℂ) + 1) / (1 + (η : ℂ) * (lam : ℂ)) = a := by
    rw [ha]; simp only [d]; push_cast; rfl
  rw [hba, ← hs]
  constructor
  · intro hz
    have hmul : (2 * z - (a + s)) * (2 * z - (a - s)) = 0 := by rw [← hfac, hz, mul_zero]
    rcases mul_eq_zero.1 hmul with h1 | h2
    · left; linear_combination h1 / 2
    · right; linear_combination h2 / 2
  · rintro (rfl | rfl)
    · have hmul : (2 * ((a + s) / 2) - (a + s)) * (2 * ((a + s) / 2) - (a - s)) = 0 := by ring
      rw [← hfac] at hmul; exact (mul_eq_zero.1 hmul).resolve_left (by norm_num)
    · have hmul : (2 * ((a - s) / 2) - (a + s)) * (2 * ((a - s) / 2) - (a - s)) = 0 := by ring
      rw [← hfac] at hmul; exact (mul_eq_zero.1 hmul).resolve_left (by norm_num)

/-- Exact step-size and momentum convergence characterization for deterministic PPAM on a
quadratic objective with positive definite `A` and `1 + η λᵢ ≠ 0`: iterates converge to `A⁻¹ b`
from every pair `(x₀, xNeg1)` if and only if for every eigenvalue `λᵢ` of `A`, with
`δᵢ = ppamDiscriminant η β λᵢ`:
- when `δᵢ ≤ 0`, `β / (1 + η λᵢ) < 1`;
- when `δᵢ > 0` and `(β + 1) / (1 + η λᵢ) ≥ 0`, `(β + 1) / (1 + η λᵢ) + √δᵢ < 2`;
- otherwise, `(β + 1) / (1 + η λᵢ) - √δᵢ > -2`. -/
theorem tendsto_ppamIter_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ ι) {η β : ℝ}
    (hInv : ∀ i, 1 + η * hA.isHermitian.eigenvalues i ≠ 0) :
    (∀ x₀ xNeg1 : EuclideanSpace ℝ ι,
      Tendsto (ppamIter A b η β x₀ xNeg1) atTop (𝓝 (A⁻¹.toEuclideanLin b))) ↔
      ∀ i : ι,
        let lam := hA.isHermitian.eigenvalues i
        let δ := ppamDiscriminant η β lam
        if δ ≤ 0 then β / (1 + η * lam) < 1
        else if 0 ≤ (β + 1) / (1 + η * lam) then
          (β + 1) / (1 + η * lam) + Real.sqrt δ < 2
        else (β + 1) / (1 + η * lam) - Real.sqrt δ > -2 := by
  have hppam : ∀ x₀ xNeg1,
      ppamIter A b η β x₀ xNeg1 = fun t => (ppamPair A b η β x₀ xNeg1 t).1 := fun _ _ => rfl
  simp_rw [hppam]
  rw [tendsto_of_eigenmode_companion hA b (ppamPair A b η β)
    (fun i => (1 + β) / (1 + η * hA.isHermitian.eigenvalues i))
    (fun i => -β / (1 + η * hA.isHermitian.eigenvalues i))
    (fun _ _ _ => rfl) (ppamPair_eigenmode_eq hA b hInv β)]
  refine forall_congr' fun i => ?_
  set l := hA.isHermitian.eigenvalues i
  have hdisc : ((1 + β) / (1 + η * l)) ^ 2 + 4 * (-β / (1 + η * l)) =
      ppamDiscriminant η β l := by dsimp [ppamDiscriminant]; ring
  have hneg : -(-β / (1 + η * l)) = β / (1 + η * l) := by ring
  have hadd : (1 + β) / (1 + η * l) = (β + 1) / (1 + η * l) := by ring
  dsimp only [companionConverges]
  rw [hdisc, hneg, hadd]

/-- When `0 < 1 + η λᵢ` for every eigenvalue `λᵢ` of `A`, the `δᵢ ≤ 0` branch of
`tendsto_ppamIter_iff` simplifies to `η > (β - 1) / λᵢ`. -/
theorem tendsto_ppamIter_iff_of_one_add_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ ι) {η β : ℝ}
    (hPos : ∀ i, 0 < 1 + η * hA.isHermitian.eigenvalues i) :
    (∀ x₀ xNeg1 : EuclideanSpace ℝ ι,
      Tendsto (ppamIter A b η β x₀ xNeg1) atTop (𝓝 (A⁻¹.toEuclideanLin b))) ↔
      ∀ i : ι,
        let lam := hA.isHermitian.eigenvalues i
        let δ := ppamDiscriminant η β lam
        if δ ≤ 0 then η > (β - 1) / lam
        else if 0 ≤ (β + 1) / (1 + η * lam) then
          (β + 1) / (1 + η * lam) + Real.sqrt δ < 2
        else (β + 1) / (1 + η * lam) - Real.sqrt δ > -2 := by
  have hInv : ∀ i, 1 + η * hA.isHermitian.eigenvalues i ≠ 0 := fun i => (hPos i).ne'
  rw [tendsto_ppamIter_iff hA b hInv]
  refine forall_congr' fun i => ?_
  have hlam : 0 < hA.isHermitian.eigenvalues i := hA.eigenvalues_pos i
  have hbranch : β / (1 + η * hA.isHermitian.eigenvalues i) < 1 ↔
      η > (β - 1) / hA.isHermitian.eigenvalues i := by
    rw [div_lt_one (hPos i), gt_iff_lt, div_lt_iff₀ hlam]
    constructor <;> intro h <;> linarith
  dsimp only; split_ifs <;> [exact hbranch; rfl; rfl]

private lemma eigenvalue_one_fin_one :
    (Matrix.PosDef.one (n := Fin 1) (R := ℝ)).isHermitian.eigenvalues 0 = 1 := by
  have hA : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hv_ne : (WithLp.ofLp (hA.isHermitian.eigenvectorBasis 0) : Fin 1 → ℝ) ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hA.isHermitian.eigenvectorBasis.orthonormal.ne_zero 0)
  have hmul := hA.isHermitian.mulVec_eigenvectorBasis 0
  conv_lhs at hmul =>
    rw [one_mulVec, ← one_smul ℝ (WithLp.ofLp (hA.isHermitian.eigenvectorBasis 0))]
  exact (smul_left_injective ℝ hv_ne hmul).symm

/-- Counterexample showing the unrepaired `δᵢ ≤ 0 => η > (β - 1) / λᵢ` condition is not
sufficient when `1 + η λᵢ < 0`: on `A = 1`, `b = 0`, `β = -1 / 2`, `η = -11 / 8`, all unrepaired
hypotheses hold, yet the PPAM trajectory from `(![1], 0)` does not converge to `0`. -/
theorem prop_ppam_unrepaired_not_sufficient :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let hA : A.PosDef := Matrix.PosDef.one
    let η : ℝ := -11 / 8
    let β : ℝ := -1 / 2
    (∀ i, 1 + η * hA.isHermitian.eigenvalues i ≠ 0) ∧
      ppamDiscriminant η β (hA.isHermitian.eigenvalues 0) ≤ 0 ∧
      η > (β - 1) / hA.isHermitian.eigenvalues 0 ∧
      ¬ Tendsto (ppamIter 1 0 η β (WithLp.toLp 2 ![1]) 0) atTop (𝓝 0) := by
  intro A hA η β
  have hlam : hA.isHermitian.eigenvalues 0 = 1 := eigenvalue_one_fin_one
  have hInv : ∀ i, 1 + η * hA.isHermitian.eigenvalues i ≠ 0 := by
    intro i; fin_cases i; dsimp; rw [hlam]; norm_num [η]
  refine ⟨hInv, ?_, ?_, ?_⟩
  · rw [hlam]; norm_num [ppamDiscriminant, η, β]
  · rw [hlam]; norm_num [η, β]
  · intro hconv
    set x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let Q : ℕ → ℝ := fun t =>
      ((ppamPair A 0 η β x₀ 0 t).1 0) ^ 2 +
        (4 / 3 : ℝ) * ((ppamPair A 0 η β x₀ 0 t).1 0) * ((ppamPair A 0 η β x₀ 0 t).2 0) +
        (4 / 3 : ℝ) * ((ppamPair A 0 η β x₀ 0 t).2 0) ^ 2
    have hinvMat : (1 + η • A)⁻¹ = (-8 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      have hmat : 1 + η • A = (-3 / 8 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext i j; fin_cases i; fin_cases j; norm_num [A, η]
      rw [hmat]; refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i; fin_cases j; norm_num
    have hstep : ∀ xCurr xPrev : EuclideanSpace ℝ (Fin 1),
        (ppamStep A 0 η β xCurr xPrev) 0 = (-4 / 3 : ℝ) * xCurr 0 + (-4 / 3 : ℝ) * xPrev 0 := by
      intro xCurr xPrev; simp [ppamStep_def, hinvMat, η, β]; ring
    have hQ : ∀ t : ℕ, Q t = (4 / 3 : ℝ) ^ t := by
      intro t; induction t with
      | zero => simp [Q, x₀]
      | succ t ih =>
        have hQ_step : Q (t + 1) = (4 / 3 : ℝ) * Q t := by
          dsimp only [Q, ppamPair]; rw [hstep _ _]; ring
        rw [hQ_step, ih, pow_succ']
    have hu_tend : Tendsto (fun t => (ppamPair A 0 η β x₀ 0 t).1 0) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa [A] using hconv.norm) (fun _ => norm_nonneg _)
          (fun t => PiLp.norm_apply_le (ppamIter A 0 η β x₀ 0 t) 0))
    have hv_tend : Tendsto (fun t => (ppamPair A 0 η β x₀ 0 t).2 0) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).1 hu_tend
    have hQ_tend : Tendsto Q atTop (𝓝 0) := by
      simpa [Q] using
        ((hu_tend.pow 2).add ((hu_tend.const_mul (4 / 3 : ℝ)).mul hv_tend)).add
          ((hv_tend.pow 2).const_mul (4 / 3 : ℝ))
    have hQ_ge : ∀ t : ℕ, (1 : ℝ) ≤ Q t := fun t => by rw [hQ t]; exact one_le_pow₀ (by norm_num)
    linarith [le_of_tendsto_of_tendsto' tendsto_const_nhds hQ_tend hQ_ge]

/-- Counterexample showing the unrepaired `δᵢ ≤ 0 => η > (β - 1) / λᵢ` condition is not
necessary when `1 + η λᵢ < 0`: on `A = 1`, `b = 0`, `β = -1 / 2`, `η = -2`, `δ₀ ≤ 0` and
PPAM converges to `0` from all initializations, yet `¬ (η > (β - 1) / λ₀)`. -/
theorem prop_ppam_unrepaired_not_necessary :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let hA : A.PosDef := Matrix.PosDef.one
    let η : ℝ := -2
    let β : ℝ := -1 / 2
    (∀ i, 1 + η * hA.isHermitian.eigenvalues i ≠ 0) ∧
      ppamDiscriminant η β (hA.isHermitian.eigenvalues 0) ≤ 0 ∧
      (∀ x₀ xNeg1 : EuclideanSpace ℝ (Fin 1),
        Tendsto (ppamIter 1 0 η β x₀ xNeg1) atTop (𝓝 0)) ∧
      ¬ (η > (β - 1) / hA.isHermitian.eigenvalues 0) := by
  intro A hA η β
  have hlam : hA.isHermitian.eigenvalues 0 = 1 := eigenvalue_one_fin_one
  have hInv : ∀ i, 1 + η * hA.isHermitian.eigenvalues i ≠ 0 := by
    intro i; fin_cases i; dsimp; rw [hlam]; norm_num [η]
  refine ⟨hInv, ?_, ?_, ?_⟩
  · rw [hlam]; norm_num [ppamDiscriminant, η, β]
  · have hcond : ∀ i : Fin 1,
        let l := hA.isHermitian.eigenvalues i
        let δ := ppamDiscriminant η β l
        if δ ≤ 0 then β / (1 + η * l) < 1
        else if 0 ≤ (β + 1) / (1 + η * l) then (β + 1) / (1 + η * l) + Real.sqrt δ < 2
        else (β + 1) / (1 + η * l) - Real.sqrt δ > -2 := by
      intro i; fin_cases i; dsimp only
      rw [show (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 from rfl, hlam]
      have hδ : ppamDiscriminant η β 1 ≤ 0 := by norm_num [ppamDiscriminant, η, β]
      rw [ite_eq_left_iff.2 (fun h => absurd hδ h)]; norm_num [η, β]
    simpa only [map_zero] using (tendsto_ppamIter_iff hA 0 hInv).2 hcond
  · rw [hlam]; norm_num [η, β]

end Propositions

end Papers.arxiv_2111_06171

end
