module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mengmeng Song, Hongying Liu, Yong Xia,
"On Local Minimizers of Quadratically Constrained Nonconvex Homogeneous Quadratic Optimization
with at Most Two Constraints", arXiv:2107.05816 (v2), https://arxiv.org/abs/2107.05816.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Block

import PaperLib.Optimization.NonlinearProgramming.SecondOrderNecessity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Definitions, Problem Formulations, and Second-Order Conditions for (QQ1) and (QQ2)

Core definitions, problem reformulations, regularity/Polyak conditions, LICQ bridge, and standard
second-order optimality conditions on `EuclideanSpace ℝ n` for quadratically constrained
nonconvex homogeneous quadratic optimization with at most two constraints (`arXiv:2107.05816v2`):

1. **Quadratic forms & calculus**: `quadForm` on `EuclideanSpace ℝ n`, algebraic expansion and
   positivity APIs, $C^\infty$ regularity, Fréchet derivatives, Hilbert gradients, and coordinate
   Hessian matrices.
2. **Minimizer predicates**: `IsGlobalMinOn`, `IsLocalNonGlobalMinOn`,
   `IsStrictLocalNonGlobalMinOn`, and `IsStrictGlobalMinOn`, built on Mathlib's `IsMinOn`/
   `IsLocalMinOn` and `Optimization.IsStrictLocalMinOn`.
3. **Problem formulations & transformations**: `(QQ2)`, `(QQ2ee)`, `(QQ1)`, `(QQ1I)`, `(TRS)` and
   its homogenized form, `(GCDT)`, Rayleigh quotient `(RQ)`, primal and fractional `(TLS)` with the
   rank-one projection identity, generalized Charnes–Cooper transformation, and `(ETLS)` with its
   homogenized QCQP matrices.
4. **Polyak conditions, LICQ, and standard second-order conditions**: `HasPencilPosDef`,
   `HasTriplePosDef`, `HasSlaterQQ2`, `HasStrictUpperQQ2`, `qq2Program`, LICQ characterization at
   binding points, and proofs of the standard second-order necessary and sufficient optimality
   conditions for `(QQ2)`.

## Main declarations

- `Papers.arxiv_2107_05816.quadForm`, `Papers.arxiv_2107_05816.quadForm_def`,
  `Papers.arxiv_2107_05816.quadForm_apply`, `Papers.arxiv_2107_05816.quadForm_add_smul`,
  `Papers.arxiv_2107_05816.contDiff_quadForm`, `Papers.arxiv_2107_05816.hasFDerivAt_quadForm`,
  `Papers.arxiv_2107_05816.fderiv_quadForm_apply`,
  `Papers.arxiv_2107_05816.gradient_quadForm`,
  `Papers.arxiv_2107_05816.hessianMatrix_quadForm`.
- `Papers.arxiv_2107_05816.IsGlobalMinOn`, `Papers.arxiv_2107_05816.IsLocalNonGlobalMinOn`,
  `Papers.arxiv_2107_05816.IsStrictLocalNonGlobalMinOn`,
  `Papers.arxiv_2107_05816.IsStrictGlobalMinOn`.
- `Papers.arxiv_2107_05816.qq2FeasibleSet`, `Papers.arxiv_2107_05816.qq2EqFeasibleSet`,
  `Papers.arxiv_2107_05816.qq1FeasibleSet`, `Papers.arxiv_2107_05816.qq1IneqFeasibleSet`,
  `Papers.arxiv_2107_05816.trsObj`, `Papers.arxiv_2107_05816.trsFeasibleSet`,
  `Papers.arxiv_2107_05816.trsHomogA₀`, `Papers.arxiv_2107_05816.trsHomogA₁`,
  `Papers.arxiv_2107_05816.trsHomogA₂`, `Papers.arxiv_2107_05816.gcdtQuad`,
  `Papers.arxiv_2107_05816.gcdtFeasibleSet`, `Papers.arxiv_2107_05816.rayleighQuotient`,
  `Papers.arxiv_2107_05816.tlsPrimalObj`, `Papers.arxiv_2107_05816.tlsPrimalFeasibleSet`,
  `Papers.arxiv_2107_05816.tlsObj`, `Papers.arxiv_2107_05816.tlsOptMatrix`,
  `Papers.arxiv_2107_05816.tlsOptVec`, `Papers.arxiv_2107_05816.tlsPrimalObj_eq_tlsObj_add`,
  `Papers.arxiv_2107_05816.isLeast_tlsPrimalObj_slice`,
  `Papers.arxiv_2107_05816.charnesCooper`, `Papers.arxiv_2107_05816.charnesCooperInv`,
  `Papers.arxiv_2107_05816.tlsHomogA₀`, `Papers.arxiv_2107_05816.tlsHomogA₁`,
  `Papers.arxiv_2107_05816.etlsFeasibleSet`, `Papers.arxiv_2107_05816.etlsHomogA₂`.
- `Papers.arxiv_2107_05816.HasPencilPosDef`, `Papers.arxiv_2107_05816.HasTriplePosDef`,
  `Papers.arxiv_2107_05816.HasSlaterQQ2`, `Papers.arxiv_2107_05816.HasStrictUpperQQ2`,
  `Papers.arxiv_2107_05816.qq2Program`,
  `Papers.arxiv_2107_05816.exists_kkt_secondOrder_of_isLocalMinOn_qq2`,
  `Papers.arxiv_2107_05816.isStrictLocalMinOn_qq2_of_ssoc`.

## Source correspondence

Formalizes Section 1 (`\eqref{eq:HQCQP_2}`–`\eqref{eq:TLS}`) and Section 2 (`\eqref{eq:PolyakA2}`–
`\eqref{eq:as2ee}`), plus the generalized Charnes–Cooper
transformations (`\eqref{eq:CG}`, `\eqref{eq:CG-Q}`) and homogenized `(TRS)` matrices
(`\eqref{eq:trsJZ}`) of `HCDT_20200429.tex` (`arXiv:2107.05816v2`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Optimization Set
open scoped Topology BigOperators ContDiff Gradient InnerProductSpace

namespace Papers.arxiv_2107_05816

/-! ### 1. Quadratic Forms on `EuclideanSpace ℝ n` and Calculus API -/

section QuadFormBasic

private lemma euclidean_proj_apply {n : Type*} (i : n) (x : EuclideanSpace ℝ n) :
    EuclideanSpace.proj (𝕜 := ℝ) i x = x.ofLp i := rfl

variable {n : Type*} [Fintype n]

/-- Homogeneous quadratic form `x ↦ xᵀ A x` on `EuclideanSpace ℝ n`. -/
def quadForm (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) : ℝ := x.ofLp ⬝ᵥ A *ᵥ x.ofLp
theorem quadForm_def (A : Matrix n n ℝ) :
    quadForm A = fun x ↦ x.ofLp ⬝ᵥ A *ᵥ x.ofLp := rfl
@[simp, grind =] theorem quadForm_apply (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    quadForm A x = x.ofLp ⬝ᵥ A *ᵥ x.ofLp := rfl
theorem quadForm_zero (A : Matrix n n ℝ) : quadForm A 0 = 0 := by simp
theorem quadForm_neg (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    quadForm A (-x) = quadForm A x := by simp [mulVec_neg]
theorem quadForm_smul (A : Matrix n n ℝ) (t : ℝ) (x : EuclideanSpace ℝ n) :
    quadForm A (t • x) = t ^ 2 * quadForm A x := by
  simp only [quadForm_apply, WithLp.ofLp_smul, mulVec_smul, dotProduct_smul, smul_dotProduct,
    smul_eq_mul]
  ring
theorem quadForm_zero_matrix (x : EuclideanSpace ℝ n) :
    quadForm (0 : Matrix n n ℝ) x = 0 := by simp
theorem quadForm_add_matrix (A B : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    quadForm (A + B) x = quadForm A x + quadForm B x := by simp [add_mulVec, dotProduct_add]
theorem quadForm_smul_matrix (c : ℝ) (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    quadForm (c • A) x = c * quadForm A x := by simp [smul_mulVec, dotProduct_smul]
theorem quadForm_sub_matrix (A B : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    quadForm (A - B) x = quadForm A x - quadForm B x := by simp [sub_mulVec, dotProduct_sub]
theorem quadForm_transpose (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    quadForm Aᵀ x = quadForm A x := by
  rw [quadForm_apply, quadForm_apply, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
    dotProduct_comm]
theorem quadForm_symmPart (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    quadForm ((1 / 2 : ℝ) • (A + Aᵀ)) x = quadForm A x := by
  rw [quadForm_smul_matrix, quadForm_add_matrix, quadForm_transpose]; ring
theorem quadForm_one [DecidableEq n] (x : EuclideanSpace ℝ n) :
    quadForm (1 : Matrix n n ℝ) x = ‖x‖ ^ 2 := by
  rw [quadForm_apply, one_mulVec, EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

private lemma dotProduct_mulVec_comm_of_isSymm {A : Matrix n n ℝ} (hA : A.IsSymm)
    (u v : n → ℝ) : u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]

/-- Second-order expansion of `quadForm A (x + t • v)` when `A` is symmetric. -/
theorem quadForm_add_smul {A : Matrix n n ℝ} (hA : A.IsSymm)
    (x v : EuclideanSpace ℝ n) (t : ℝ) :
    quadForm A (x + t • v) =
      quadForm A x + 2 * t * (v.ofLp ⬝ᵥ A *ᵥ x.ofLp) + t ^ 2 * quadForm A v := by
  simp only [quadForm_apply, WithLp.ofLp_add, WithLp.ofLp_smul, mulVec_add, mulVec_smul,
    dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    dotProduct_mulVec_comm_of_isSymm hA x.ofLp v.ofLp]
  ring

theorem quadForm_add {A : Matrix n n ℝ} (hA : A.IsSymm) (x y : EuclideanSpace ℝ n) :
    quadForm A (x + y) = quadForm A x + 2 * (y.ofLp ⬝ᵥ A *ᵥ x.ofLp) + quadForm A y := by
  simpa using quadForm_add_smul hA x y 1

theorem quadForm_sub {A : Matrix n n ℝ} (hA : A.IsSymm) (x y : EuclideanSpace ℝ n) :
    quadForm A (x - y) = quadForm A x - 2 * (y.ofLp ⬝ᵥ A *ᵥ x.ofLp) + quadForm A y := by
  have h := quadForm_add_smul hA x y (-1)
  rw [neg_one_smul, ← sub_eq_add_neg] at h
  linarith

theorem quadForm_nonneg_of_posSemidef {A : Matrix n n ℝ} (hA : A.PosSemidef)
    (x : EuclideanSpace ℝ n) : 0 ≤ quadForm A x := by
  simpa [quadForm_apply, star_trivial] using hA.dotProduct_mulVec_nonneg x.ofLp

theorem quadForm_pos_of_posDef {A : Matrix n n ℝ} (hA : A.PosDef)
    {x : EuclideanSpace ℝ n} (hx : x ≠ 0) : 0 < quadForm A x := by
  have hne : x.ofLp ≠ 0 := fun h0 ↦ hx (by ext i; exact congr_fun h0 i)
  simpa [quadForm_apply, star_trivial] using hA.dotProduct_mulVec_pos hne

private lemma quadForm_eq_sum (A : Matrix n n ℝ) :
    quadForm A = fun x : EuclideanSpace ℝ n ↦ ∑ i : n, ∑ j : n, A i j * (x.ofLp i * x.ofLp j) := by
  ext x; rw [quadForm_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mulVec, dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- `quadForm A` is smooth of arbitrary order on `EuclideanSpace ℝ n`. -/
theorem contDiff_quadForm (k : ℕ∞ω) (A : Matrix n n ℝ) : ContDiff ℝ k (quadForm A) := by
  rw [quadForm_eq_sum]
  refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ contDiff_const.mul
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff)

theorem continuous_quadForm (A : Matrix n n ℝ) : Continuous (quadForm A) :=
  (contDiff_quadForm 0 A).continuous

/-- Fréchet derivative of `quadForm A` at `x` for any square matrix `A`. -/
theorem hasFDerivAt_quadForm_general (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    HasFDerivAt (quadForm A)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n) (WithLp.toLp 2 ((A + Aᵀ) *ᵥ x.ofLp))) x := by
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ n ↦ ∑ i : n, ∑ j : n,
        A i j * (y.ofLp i * y.ofLp j))
      (∑ i : n, ∑ j : n,
        A i j • (x.ofLp i • EuclideanSpace.proj (𝕜 := ℝ) j +
          x.ofLp j • EuclideanSpace.proj (𝕜 := ℝ) i)) x := by
    refine HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ ?_
    exact (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.fun_mul
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt).const_mul (A i j)).congr_fderiv (by
        ext v; simp [smul_eq_mul])
  rw [quadForm_eq_sum]
  refine hd.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, add_apply, Pi.smul_apply,
    smul_eq_mul, euclidean_proj_apply, InnerProductSpace.toDual_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, add_mulVec, dotProduct_add]
  have h1 : (∑ i : n, ∑ j : n, A i j * (x.ofLp i * v.ofLp j + x.ofLp j * v.ofLp i)) =
      (∑ i : n, ∑ j : n, A i j * x.ofLp i * v.ofLp j) +
      (∑ i : n, ∑ j : n, A i j * x.ofLp j * v.ofLp i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hA1 : (∑ i : n, ∑ j : n, A i j * x.ofLp i * v.ofLp j) = v.ofLp ⬝ᵥ (Aᵀ *ᵥ x.ofLp) := by
    rw [Finset.sum_comm]; simp only [dotProduct, mulVec, transpose_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hA2 : (∑ i : n, ∑ j : n, A i j * x.ofLp j * v.ofLp i) = v.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, hA1, hA2, add_comm]

/-- Fréchet derivative of `quadForm A` at `x` when `A` is symmetric. -/
theorem hasFDerivAt_quadForm {A : Matrix n n ℝ} (hA : A.IsSymm) (x : EuclideanSpace ℝ n) :
    HasFDerivAt (quadForm A)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n)
        (WithLp.toLp 2 (A *ᵥ x.ofLp))) x := by
  refine (hasFDerivAt_quadForm_general A x).congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hA.eq, add_mulVec, dotProduct_add]
  ring

/-- Evaluation formula for `fderiv ℝ (quadForm A) x v` when `A` is symmetric. -/
theorem fderiv_quadForm_apply {A : Matrix n n ℝ} (hA : A.IsSymm) (x v : EuclideanSpace ℝ n) :
    fderiv ℝ (quadForm A) x v = 2 * (v.ofLp ⬝ᵥ A *ᵥ x.ofLp) := by
  rw [(hasFDerivAt_quadForm hA x).fderiv]
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]

theorem hasGradientAt_quadForm {A : Matrix n n ℝ} (hA : A.IsSymm) (x : EuclideanSpace ℝ n) :
    HasGradientAt (quadForm A) (WithLp.toLp 2 ((2 : ℝ) • (A *ᵥ x.ofLp))) x := by
  rw [hasGradientAt_iff_hasFDerivAt, WithLp.toLp_smul, map_smul]; exact hasFDerivAt_quadForm hA x

/-- Gradient of `quadForm A` at `x` when `A` is symmetric. -/
theorem gradient_quadForm {A : Matrix n n ℝ} (hA : A.IsSymm) (x : EuclideanSpace ℝ n) :
    ∇ (quadForm A) x = WithLp.toLp 2 ((2 : ℝ) • (A *ᵥ x.ofLp)) :=
  (hasGradientAt_quadForm hA x).gradient

/-- Second Fréchet derivative of `quadForm A` when `A` is symmetric. -/
theorem fderiv_fderiv_quadForm_apply {A : Matrix n n ℝ} (hA : A.IsSymm)
    (x p q : EuclideanSpace ℝ n) :
    fderiv ℝ (fderiv ℝ (quadForm A)) x p q = 2 * (p.ofLp ⬝ᵥ A *ᵥ q.ofLp) := by
  let L : EuclideanSpace ℝ n →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ n) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y ↦ (2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n)
          (WithLp.toLp 2 (A *ᵥ y.ofLp))
        map_add' := fun u v ↦ by
          ext w; simp [mulVec_add, EuclideanSpace.inner_eq_star_dotProduct,
            InnerProductSpace.toDual_apply_apply]
        map_smul' := fun c u ↦ by
          ext w; simp [mulVec_smul, EuclideanSpace.inner_eq_star_dotProduct,
            InnerProductSpace.toDual_apply_apply]; ring }
  have hfun : fderiv ℝ (quadForm A) = fun y ↦ L y := by
    ext y v; exact (hasFDerivAt_quadForm hA y).fderiv ▸ rfl
  rw [hfun, L.hasFDerivAt.fderiv]
  change (2 : ℝ) * ⟪WithLp.toLp 2 (A *ᵥ p.ofLp), q⟫_ℝ = 2 * (p.ofLp ⬝ᵥ A *ᵥ q.ofLp)
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp,
    dotProduct_mulVec_comm_of_isSymm hA, dotProduct_comm]

/-- Coordinate Hessian matrix of `quadForm A` when `A` is symmetric: `2 • A`. -/
theorem hessianMatrix_quadForm [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsSymm)
    (x : EuclideanSpace ℝ n) : hessianMatrix (quadForm A) x = (2 : ℝ) • A := by
  ext j k; rw [hessianMatrix_apply, fderiv_fderiv_quadForm_apply hA]
  simp [mulVec, dotProduct, hA.apply]

end QuadFormBasic

/-! ### 2. Minimizer Predicates -/

section GlobalMinimizer
variable {E : Type*}

/-- `x` is a **global minimizer** of `f` on `S`: `x ∈ S` and `f x ≤ f y` for all `y ∈ S`. -/
def IsGlobalMinOn (f : E → ℝ) (S : Set E) (x : E) : Prop := x ∈ S ∧ IsMinOn f S x
theorem isGlobalMinOn_def (f : E → ℝ) (S : Set E) (x : E) :
    IsGlobalMinOn f S x = (x ∈ S ∧ IsMinOn f S x) := rfl
@[simp, grind =] theorem isGlobalMinOn_iff (f : E → ℝ) (S : Set E) (x : E) :
    IsGlobalMinOn f S x ↔ x ∈ S ∧ IsMinOn f S x := Iff.rfl
theorem IsGlobalMinOn.mem {f : E → ℝ} {S : Set E} {x : E} (h : IsGlobalMinOn f S x) : x ∈ S := h.1
theorem IsGlobalMinOn.isMinOn {f : E → ℝ} {S : Set E} {x : E} (h : IsGlobalMinOn f S x) :
    IsMinOn f S x := h.2
end GlobalMinimizer

section LocalMinimizerPredicates
variable {E : Type*} [TopologicalSpace E]

theorem IsGlobalMinOn.isLocalMinOn {f : E → ℝ} {S : Set E} {x : E}
    (h : IsGlobalMinOn f S x) : IsLocalMinOn f S x := h.2.isLocalMinOn

/-- `x` is a **local non-global minimizer** of `f` on `S`: `x ∈ S` is locally optimal on `S`
while some `y ∈ S` achieves `f y < f x`. -/
def IsLocalNonGlobalMinOn (f : E → ℝ) (S : Set E) (x : E) : Prop :=
  x ∈ S ∧ IsLocalMinOn f S x ∧ ∃ y ∈ S, f y < f x
theorem isLocalNonGlobalMinOn_def (f : E → ℝ) (S : Set E) (x : E) :
    IsLocalNonGlobalMinOn f S x = (x ∈ S ∧ IsLocalMinOn f S x ∧ ∃ y ∈ S, f y < f x) := rfl
@[simp, grind =] theorem isLocalNonGlobalMinOn_iff (f : E → ℝ) (S : Set E) (x : E) :
    IsLocalNonGlobalMinOn f S x ↔ x ∈ S ∧ IsLocalMinOn f S x ∧ ∃ y ∈ S, f y < f x := Iff.rfl
theorem IsLocalNonGlobalMinOn.mem {f : E → ℝ} {S : Set E} {x : E}
    (h : IsLocalNonGlobalMinOn f S x) : x ∈ S := h.1
theorem IsLocalNonGlobalMinOn.isLocalMinOn {f : E → ℝ} {S : Set E} {x : E}
    (h : IsLocalNonGlobalMinOn f S x) : IsLocalMinOn f S x := h.2.1
theorem isLocalNonGlobalMinOn_iff_not_isMinOn (f : E → ℝ) (S : Set E) (x : E) :
    IsLocalNonGlobalMinOn f S x ↔ x ∈ S ∧ IsLocalMinOn f S x ∧ ¬ IsMinOn f S x := by
  simp only [isLocalNonGlobalMinOn_iff, IsMinOn, IsMinFilter, eventually_principal, not_forall,
    not_le, exists_prop]
theorem not_isLocalNonGlobalMinOn_of_forall_isMinOn {f : E → ℝ} {S : Set E}
    (h : ∀ x ∈ S, IsLocalMinOn f S x → IsGlobalMinOn f S x) (x : E) :
    ¬ IsLocalNonGlobalMinOn f S x := by
  intro hx; rw [isLocalNonGlobalMinOn_iff_not_isMinOn] at hx
  exact hx.2.2 (h x hx.1 hx.2.1).isMinOn

/-- `x` is a **strict local non-global minimizer** of `f` on `S`: `IsStrictLocalMinOn f S x`
and some `y ∈ S` achieves `f y < f x`. -/
def IsStrictLocalNonGlobalMinOn (f : E → ℝ) (S : Set E) (x : E) : Prop :=
  IsStrictLocalMinOn f S x ∧ ∃ y ∈ S, f y < f x
theorem isStrictLocalNonGlobalMinOn_def (f : E → ℝ) (S : Set E) (x : E) :
    IsStrictLocalNonGlobalMinOn f S x = (IsStrictLocalMinOn f S x ∧ ∃ y ∈ S, f y < f x) := rfl
@[simp, grind =] theorem isStrictLocalNonGlobalMinOn_iff (f : E → ℝ) (S : Set E) (x : E) :
    IsStrictLocalNonGlobalMinOn f S x ↔ IsStrictLocalMinOn f S x ∧ ∃ y ∈ S, f y < f x := Iff.rfl
theorem IsStrictLocalNonGlobalMinOn.isLocalNonGlobalMinOn {f : E → ℝ} {S : Set E} {x : E}
    (h : IsStrictLocalNonGlobalMinOn f S x) : IsLocalNonGlobalMinOn f S x :=
  ⟨h.1.mem, h.1.isLocalMinOn, h.2⟩
theorem isStrictLocalNonGlobalMinOn_iff_not_isMinOn (f : E → ℝ) (S : Set E) (x : E) :
    IsStrictLocalNonGlobalMinOn f S x ↔ IsStrictLocalMinOn f S x ∧ ¬ IsMinOn f S x := by
  simp only [isStrictLocalNonGlobalMinOn_iff, IsMinOn, IsMinFilter, eventually_principal,
    not_forall, not_le, exists_prop]

/-- `x` is a **strict global minimizer** of `f` on `S`: a global minimizer on `S` that is also
a strict local minimizer on `S`. -/
def IsStrictGlobalMinOn (f : E → ℝ) (S : Set E) (x : E) : Prop :=
  IsStrictLocalMinOn f S x ∧ IsMinOn f S x
theorem isStrictGlobalMinOn_def (f : E → ℝ) (S : Set E) (x : E) :
    IsStrictGlobalMinOn f S x = (IsStrictLocalMinOn f S x ∧ IsMinOn f S x) := rfl
@[simp, grind =] theorem isStrictGlobalMinOn_iff (f : E → ℝ) (S : Set E) (x : E) :
    IsStrictGlobalMinOn f S x ↔ IsStrictLocalMinOn f S x ∧ IsMinOn f S x := Iff.rfl
theorem IsStrictGlobalMinOn.isGlobalMinOn {f : E → ℝ} {S : Set E} {x : E}
    (h : IsStrictGlobalMinOn f S x) : IsGlobalMinOn f S x := ⟨h.1.mem, h.2⟩

end LocalMinimizerPredicates

/-! ### 3. Problem Formulations and Reductions -/

section QQProblems
variable {n : Type*} [Fintype n]

/-- Feasible set `{x | quadForm A₁ x = 1 ∧ quadForm A₂ x ≤ 1}` of problem (QQ2). -/
def qq2FeasibleSet (A₁ A₂ : Matrix n n ℝ) : Set (EuclideanSpace ℝ n) :=
  {x | quadForm A₁ x = 1 ∧ quadForm A₂ x ≤ 1}
theorem qq2FeasibleSet_def (A₁ A₂ : Matrix n n ℝ) :
    qq2FeasibleSet A₁ A₂ = {x | quadForm A₁ x = 1 ∧ quadForm A₂ x ≤ 1} := rfl
@[simp, grind =] theorem mem_qq2FeasibleSet_iff (A₁ A₂ : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    x ∈ qq2FeasibleSet A₁ A₂ ↔ quadForm A₁ x = 1 ∧ quadForm A₂ x ≤ 1 := Iff.rfl

/-- Feasible set `{x | quadForm A₁ x = 1 ∧ quadForm A₂ x = 1}` of equality-constrained (QQ2). -/
def qq2EqFeasibleSet (A₁ A₂ : Matrix n n ℝ) : Set (EuclideanSpace ℝ n) :=
  {x | quadForm A₁ x = 1 ∧ quadForm A₂ x = 1}
theorem qq2EqFeasibleSet_def (A₁ A₂ : Matrix n n ℝ) :
    qq2EqFeasibleSet A₁ A₂ = {x | quadForm A₁ x = 1 ∧ quadForm A₂ x = 1} := rfl
@[simp, grind =] theorem mem_qq2EqFeasibleSet_iff (A₁ A₂ : Matrix n n ℝ)
    (x : EuclideanSpace ℝ n) :
    x ∈ qq2EqFeasibleSet A₁ A₂ ↔ quadForm A₁ x = 1 ∧ quadForm A₂ x = 1 := Iff.rfl

/-- Feasible set `{x | quadForm A₁ x = 1}` of problem (QQ1). -/
def qq1FeasibleSet (A₁ : Matrix n n ℝ) : Set (EuclideanSpace ℝ n) := {x | quadForm A₁ x = 1}
theorem qq1FeasibleSet_def (A₁ : Matrix n n ℝ) :
    qq1FeasibleSet A₁ = {x | quadForm A₁ x = 1} := rfl
@[simp, grind =] theorem mem_qq1FeasibleSet_iff (A₁ : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    x ∈ qq1FeasibleSet A₁ ↔ quadForm A₁ x = 1 := Iff.rfl

/-- Feasible set `{x | quadForm A₁ x ≤ 1}` of inequality-constrained (QQ1). -/
def qq1IneqFeasibleSet (A₁ : Matrix n n ℝ) : Set (EuclideanSpace ℝ n) := {x | quadForm A₁ x ≤ 1}
theorem qq1IneqFeasibleSet_def (A₁ : Matrix n n ℝ) :
    qq1IneqFeasibleSet A₁ = {x | quadForm A₁ x ≤ 1} := rfl
@[simp, grind =] theorem mem_qq1IneqFeasibleSet_iff (A₁ : Matrix n n ℝ)
    (x : EuclideanSpace ℝ n) : x ∈ qq1IneqFeasibleSet A₁ ↔ quadForm A₁ x ≤ 1 := Iff.rfl

@[simp] theorem qq2FeasibleSet_zero_right (A₁ : Matrix n n ℝ) :
    qq2FeasibleSet A₁ 0 = qq1FeasibleSet A₁ := by ext x; simp
theorem qq2EqFeasibleSet_subset_qq2FeasibleSet (A₁ A₂ : Matrix n n ℝ) :
    qq2EqFeasibleSet A₁ A₂ ⊆ qq2FeasibleSet A₁ A₂ := fun _ hx ↦ ⟨hx.1, hx.2.le⟩
theorem qq2FeasibleSet_subset_qq1FeasibleSet (A₁ A₂ : Matrix n n ℝ) :
    qq2FeasibleSet A₁ A₂ ⊆ qq1FeasibleSet A₁ := fun _ hx ↦ hx.1
theorem qq1FeasibleSet_subset_qq1IneqFeasibleSet (A₁ : Matrix n n ℝ) :
    qq1FeasibleSet A₁ ⊆ qq1IneqFeasibleSet A₁ := fun _ hx ↦ hx.le
theorem isClosed_qq2FeasibleSet (A₁ A₂ : Matrix n n ℝ) : IsClosed (qq2FeasibleSet A₁ A₂) :=
  (isClosed_eq (continuous_quadForm A₁) continuous_const).inter
    (isClosed_le (continuous_quadForm A₂) continuous_const)
theorem isClosed_qq2EqFeasibleSet (A₁ A₂ : Matrix n n ℝ) : IsClosed (qq2EqFeasibleSet A₁ A₂) :=
  (isClosed_eq (continuous_quadForm A₁) continuous_const).inter
    (isClosed_eq (continuous_quadForm A₂) continuous_const)
theorem isClosed_qq1FeasibleSet (A₁ : Matrix n n ℝ) : IsClosed (qq1FeasibleSet A₁) :=
  isClosed_eq (continuous_quadForm A₁) continuous_const
theorem neg_mem_qq2FeasibleSet_iff (A₁ A₂ : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    -x ∈ qq2FeasibleSet A₁ A₂ ↔ x ∈ qq2FeasibleSet A₁ A₂ := by simp [mulVec_neg]
theorem neg_mem_qq1FeasibleSet_iff (A₁ : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    -x ∈ qq1FeasibleSet A₁ ↔ x ∈ qq1FeasibleSet A₁ := by simp [mulVec_neg]

end QQProblems

section FromBlocksQuadForm

private lemma quadForm_fromBlocks {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ)
    (w : EuclideanSpace ℝ (n ⊕ m)) :
    quadForm (Matrix.fromBlocks A B C D) w =
      (w.ofLp ∘ Sum.inl) ⬝ᵥ A *ᵥ (w.ofLp ∘ Sum.inl) +
      (w.ofLp ∘ Sum.inl) ⬝ᵥ B *ᵥ (w.ofLp ∘ Sum.inr) +
      (w.ofLp ∘ Sum.inr) ⬝ᵥ C *ᵥ (w.ofLp ∘ Sum.inl) +
      (w.ofLp ∘ Sum.inr) ⬝ᵥ D *ᵥ (w.ofLp ∘ Sum.inr) := by
  let x : n → ℝ := w.ofLp ∘ Sum.inl
  let z : m → ℝ := w.ofLp ∘ Sum.inr
  have h1 : w.ofLp ⬝ᵥ (Matrix.fromBlocks A B C D) *ᵥ w.ofLp =
      (∑ i : n, x i * ((Matrix.fromBlocks A B C D *ᵥ w.ofLp) (Sum.inl i))) +
      (∑ j : m, z j * ((Matrix.fromBlocks A B C D *ᵥ w.ofLp) (Sum.inr j))) := by
    simp [dotProduct, Fintype.sum_sum_type, x, z]
  have hinl (i : n) : ((Matrix.fromBlocks A B C D) *ᵥ w.ofLp) (Sum.inl i) =
      (A *ᵥ x) i + (B *ᵥ z) i := by
    simp [mulVec, dotProduct, Fintype.sum_sum_type, x, z]
  have hinr (j : m) : ((Matrix.fromBlocks A B C D) *ᵥ w.ofLp) (Sum.inr j) =
      (C *ᵥ x) j + (D *ᵥ z) j := by
    simp [mulVec, dotProduct, Fintype.sum_sum_type, x, z]
  rw [quadForm_apply, h1]; simp_rw [hinl, hinr, mul_add, Finset.sum_add_distrib]
  change (x ⬝ᵥ A *ᵥ x + x ⬝ᵥ B *ᵥ z) + (z ⬝ᵥ C *ᵥ x + z ⬝ᵥ D *ᵥ z) = _
  ring

end FromBlocksQuadForm

section TRSHomogDefs

/-- Homogenized objective matrix `[[Q, b], [bᵀ, 0]]` for (TRS) on `n ⊕ Unit`. -/
def trsHomogA₀ {n : Type*} (Q : Matrix n n ℝ) (b : n → ℝ) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
  Matrix.fromBlocks Q (Matrix.of fun i _ ↦ b i) (Matrix.of fun _ j ↦ b j) 0
/-- Homogenized equality-constraint matrix `[[0, 0], [0, 1]]` for (TRS) on `n ⊕ Unit`. -/
def trsHomogA₁ {n : Type*} : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ := Matrix.fromBlocks 0 0 0 1
/-- Homogenized inequality-constraint matrix `[[I, 0], [0, 0]]` for (TRS) on `n ⊕ Unit`. -/
def trsHomogA₂ {n : Type*} [DecidableEq n] : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
  Matrix.fromBlocks 1 0 0 0
theorem trsHomogA₀_isSymm {n : Type*} {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (b : n → ℝ) :
    (trsHomogA₀ Q b).IsSymm := by
  ext (i | _) (j | _) <;> simp [trsHomogA₀, hQ.apply]
theorem trsHomogA₁_isSymm {n : Type*} : (trsHomogA₁ (n := n)).IsSymm := by
  ext (i | _) (j | _) <;> simp [trsHomogA₁]
theorem trsHomogA₂_isSymm {n : Type*} [DecidableEq n] : (trsHomogA₂ (n := n)).IsSymm := by
  ext (i | _) (j | _) <;> simp [trsHomogA₂, Matrix.one_apply, eq_comm]

end TRSHomogDefs

section TRSandGCDT
variable {n : Type*} [Fintype n]

/-- Objective function `x ↦ xᵀ Q x + 2 bᵀ x` of the trust-region subproblem (TRS). -/
def trsObj (Q : Matrix n n ℝ) (b : n → ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  x.ofLp ⬝ᵥ Q *ᵥ x.ofLp + 2 * (b ⬝ᵥ x.ofLp)
theorem trsObj_def (Q : Matrix n n ℝ) (b : n → ℝ) :
    trsObj Q b = fun x ↦ x.ofLp ⬝ᵥ Q *ᵥ x.ofLp + 2 * (b ⬝ᵥ x.ofLp) := rfl
@[simp, grind =] theorem trsObj_apply (Q : Matrix n n ℝ) (b : n → ℝ) (x : EuclideanSpace ℝ n) :
    trsObj Q b x = x.ofLp ⬝ᵥ Q *ᵥ x.ofLp + 2 * (b ⬝ᵥ x.ofLp) := rfl

/-- Unit-ball feasible set `{x | ‖x‖ ^ 2 ≤ 1}` of (TRS). -/
def trsFeasibleSet : Set (EuclideanSpace ℝ n) := {x | ‖x‖ ^ 2 ≤ 1}
theorem trsFeasibleSet_def : (trsFeasibleSet : Set (EuclideanSpace ℝ n)) = {x | ‖x‖ ^ 2 ≤ 1} := rfl
@[simp, grind =] theorem mem_trsFeasibleSet_iff (x : EuclideanSpace ℝ n) :
    x ∈ (trsFeasibleSet : Set (EuclideanSpace ℝ n)) ↔ ‖x‖ ^ 2 ≤ 1 := Iff.rfl
theorem mem_trsFeasibleSet_iff_dotProduct (x : EuclideanSpace ℝ n) :
    x ∈ (trsFeasibleSet : Set (EuclideanSpace ℝ n)) ↔ x.ofLp ⬝ᵥ x.ofLp ≤ 1 := by
  rw [mem_trsFeasibleSet_iff, EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]

/-- Quadratic objective/constraint polynomial `x ↦ xᵀ Q x + 2 bᵀ x + c` of (GCDT). -/
def gcdtQuad (Q : Matrix n n ℝ) (b : n → ℝ) (c : ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  x.ofLp ⬝ᵥ Q *ᵥ x.ofLp + 2 * (b ⬝ᵥ x.ofLp) + c
theorem gcdtQuad_def (Q : Matrix n n ℝ) (b : n → ℝ) (c : ℝ) :
    gcdtQuad Q b c = fun x ↦ x.ofLp ⬝ᵥ Q *ᵥ x.ofLp + 2 * (b ⬝ᵥ x.ofLp) + c := rfl
@[simp, grind =] theorem gcdtQuad_apply (Q : Matrix n n ℝ) (b : n → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ n) :
    gcdtQuad Q b c x = x.ofLp ⬝ᵥ Q *ᵥ x.ofLp + 2 * (b ⬝ᵥ x.ofLp) + c := rfl
theorem trsObj_eq_gcdtQuad (Q : Matrix n n ℝ) (b : n → ℝ) (x : EuclideanSpace ℝ n) :
    trsObj Q b x = gcdtQuad Q b 0 x := by simp
theorem contDiff_gcdtQuad (k : ℕ∞ω) (Q : Matrix n n ℝ) (b : n → ℝ) (c : ℝ) :
    ContDiff ℝ k (gcdtQuad Q b c) := by
  have heq : gcdtQuad Q b c =
      fun x : EuclideanSpace ℝ n ↦ quadForm Q x + 2 * (∑ i : n, b i * x.ofLp i) + c := by
    ext x; simp [dotProduct]
  rw [heq]
  exact ((contDiff_quadForm k Q).add (contDiff_const.mul (ContDiff.sum fun i _ ↦
    contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff))).add contDiff_const

/-- Feasible set `{x | gcdtQuad Q₁ b₁ c₁ x ≤ 0 ∧ gcdtQuad Q₂ b₂ c₂ x ≤ 0}` of (GCDT). -/
def gcdtFeasibleSet (Q₁ : Matrix n n ℝ) (b₁ : n → ℝ) (c₁ : ℝ)
    (Q₂ : Matrix n n ℝ) (b₂ : n → ℝ) (c₂ : ℝ) : Set (EuclideanSpace ℝ n) :=
  {x | gcdtQuad Q₁ b₁ c₁ x ≤ 0 ∧ gcdtQuad Q₂ b₂ c₂ x ≤ 0}
theorem gcdtFeasibleSet_def (Q₁ : Matrix n n ℝ) (b₁ : n → ℝ) (c₁ : ℝ)
    (Q₂ : Matrix n n ℝ) (b₂ : n → ℝ) (c₂ : ℝ) :
    gcdtFeasibleSet Q₁ b₁ c₁ Q₂ b₂ c₂ =
      {x | gcdtQuad Q₁ b₁ c₁ x ≤ 0 ∧ gcdtQuad Q₂ b₂ c₂ x ≤ 0} := rfl
@[simp, grind =] theorem mem_gcdtFeasibleSet_iff (Q₁ : Matrix n n ℝ) (b₁ : n → ℝ) (c₁ : ℝ)
    (Q₂ : Matrix n n ℝ) (b₂ : n → ℝ) (c₂ : ℝ) (x : EuclideanSpace ℝ n) :
    x ∈ gcdtFeasibleSet Q₁ b₁ c₁ Q₂ b₂ c₂ ↔
      gcdtQuad Q₁ b₁ c₁ x ≤ 0 ∧ gcdtQuad Q₂ b₂ c₂ x ≤ 0 := Iff.rfl

theorem quadForm_trsHomogA₀ (Q : Matrix n n ℝ) (b : n → ℝ) (w : EuclideanSpace ℝ (n ⊕ Unit)) :
    quadForm (trsHomogA₀ Q b) w =
      (w.ofLp ∘ Sum.inl) ⬝ᵥ Q *ᵥ (w.ofLp ∘ Sum.inl) +
        2 * (w.ofLp (Sum.inr ())) * (b ⬝ᵥ (w.ofLp ∘ Sum.inl)) := by
  rw [trsHomogA₀, quadForm_fromBlocks]
  simp only [dotProduct, mulVec, Fintype.sum_unique, PUnit.default_eq_unit, Function.comp_apply,
    Matrix.of_apply, Matrix.zero_apply]
  have hsum : ∑ i : n, w.ofLp (Sum.inl i) * (b i * w.ofLp (Sum.inr ())) =
      w.ofLp (Sum.inr ()) * ∑ i : n, b i * w.ofLp (Sum.inl i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]; ring
theorem quadForm_trsHomogA₁ (w : EuclideanSpace ℝ (n ⊕ Unit)) :
    quadForm (trsHomogA₁ (n := n)) w = (w.ofLp (Sum.inr ())) ^ 2 := by
  rw [trsHomogA₁, quadForm_fromBlocks]; simp [dotProduct, one_mulVec, sq]
theorem quadForm_trsHomogA₂ [DecidableEq n] (w : EuclideanSpace ℝ (n ⊕ Unit)) :
    quadForm (trsHomogA₂ (n := n)) w = (w.ofLp ∘ Sum.inl) ⬝ᵥ (w.ofLp ∘ Sum.inl) := by
  rw [trsHomogA₂, quadForm_fromBlocks]; simp [one_mulVec]
theorem mem_qq2FeasibleSet_trsHomog_iff [DecidableEq n] (w : EuclideanSpace ℝ (n ⊕ Unit)) :
    w ∈ qq2FeasibleSet (trsHomogA₁ (n := n)) (trsHomogA₂ (n := n)) ↔
      (w.ofLp (Sum.inr ())) ^ 2 = 1 ∧ (w.ofLp ∘ Sum.inl) ⬝ᵥ (w.ofLp ∘ Sum.inl) ≤ 1 := by
  rw [mem_qq2FeasibleSet_iff, quadForm_trsHomogA₁, quadForm_trsHomogA₂]

end TRSandGCDT

section RayleighQuotient
variable {n : Type*} [Fintype n]

/-- Generalized Rayleigh quotient `x ↦ (xᵀ A₀ x) / (xᵀ A₁ x)` on `EuclideanSpace ℝ n`. -/
noncomputable def rayleighQuotient (A₀ A₁ : Matrix n n ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  quadForm A₀ x / quadForm A₁ x
theorem rayleighQuotient_def (A₀ A₁ : Matrix n n ℝ) :
    rayleighQuotient A₀ A₁ = fun x ↦ quadForm A₀ x / quadForm A₁ x := rfl
@[simp, grind =] theorem rayleighQuotient_apply (A₀ A₁ : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    rayleighQuotient A₀ A₁ x = quadForm A₀ x / quadForm A₁ x := rfl
theorem rayleighQuotient_smul (A₀ A₁ : Matrix n n ℝ) {t : ℝ} (ht : t ≠ 0)
    (x : EuclideanSpace ℝ n) : rayleighQuotient A₀ A₁ (t • x) = rayleighQuotient A₀ A₁ x := by
  rw [rayleighQuotient_apply, rayleighQuotient_apply, quadForm_smul, quadForm_smul]
  field_simp [pow_ne_zero 2 ht]
theorem rayleighQuotient_neg (A₀ A₁ : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    rayleighQuotient A₀ A₁ (-x) = rayleighQuotient A₀ A₁ x := by simp [mulVec_neg]
theorem continuousOn_rayleighQuotient (A₀ : Matrix n n ℝ) {A₁ : Matrix n n ℝ}
    (hA₁ : A₁.PosDef) : ContinuousOn (rayleighQuotient A₀ A₁) {x | x ≠ 0} :=
  (continuous_quadForm A₀).continuousOn.div (continuous_quadForm A₁).continuousOn
    fun _ hx ↦ (quadForm_pos_of_posDef hA₁ hx).ne'

end RayleighQuotient

section TLSandETLS

noncomputable section

/-- Primal objective `‖E‖_F² + ‖r‖² = ∑ i, ∑ j, (E i j)² + ‖r‖²` for Total Least Squares. -/
def tlsPrimalObj {m n : Type*} [Fintype m] [Fintype n] (E : Matrix m n ℝ)
    (r : EuclideanSpace ℝ m) : ℝ := ∑ i : m, ∑ j : n, (E i j) ^ 2 + ‖r‖ ^ 2
theorem tlsPrimalObj_def {m n : Type*} [Fintype m] [Fintype n] (E : Matrix m n ℝ)
    (r : EuclideanSpace ℝ m) : tlsPrimalObj E r = ∑ i : m, ∑ j : n, (E i j) ^ 2 + ‖r‖ ^ 2 := rfl
@[simp, grind =] theorem tlsPrimalObj_apply {m n : Type*} [Fintype m] [Fintype n]
    (E : Matrix m n ℝ) (r : EuclideanSpace ℝ m) :
    tlsPrimalObj E r = ∑ i : m, ∑ j : n, (E i j) ^ 2 + ‖r‖ ^ 2 := rfl

section FrobeniusBridge
open scoped Matrix.Norms.Frobenius
theorem tlsPrimalObj_eq_frobenius_norm_sq_add {m n : Type*} [Fintype m] [Fintype n]
    (E : Matrix m n ℝ) (r : EuclideanSpace ℝ m) : tlsPrimalObj E r = ‖E‖ ^ 2 + ‖r‖ ^ 2 := by
  rw [tlsPrimalObj_apply, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [Real.norm_eq_abs]
end FrobeniusBridge

/-- Primal TLS feasible set `{(E, r, x) | (A + E) x = b + r}`. -/
def tlsPrimalFeasibleSet {m n : Type*} [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) : Set (Matrix m n ℝ × EuclideanSpace ℝ m × EuclideanSpace ℝ n) :=
  {p | (A + p.1).toEuclideanLin p.2.2 = b + p.2.1}
theorem tlsPrimalFeasibleSet_def {m n : Type*} [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) :
    tlsPrimalFeasibleSet A b = {p | (A + p.1).toEuclideanLin p.2.2 = b + p.2.1} := rfl
@[simp, grind =] theorem mem_tlsPrimalFeasibleSet_iff {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (E : Matrix m n ℝ) (rv : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) :
    (E, rv, x) ∈ tlsPrimalFeasibleSet A b ↔ (A + E).toEuclideanLin x = b + rv := Iff.rfl

/-- Fractional objective `x ↦ ‖A x - b‖² / (‖x‖² + 1)` for Total Least Squares. -/
def tlsObj {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) : ℝ :=
  ‖A.toEuclideanLin x - b‖ ^ 2 / (‖x‖ ^ 2 + 1)
theorem tlsObj_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) :
    tlsObj A b = fun x ↦ ‖A.toEuclideanLin x - b‖ ^ 2 / (‖x‖ ^ 2 + 1) := rfl
@[simp, grind =] theorem tlsObj_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    tlsObj A b x = ‖A.toEuclideanLin x - b‖ ^ 2 / (‖x‖ ^ 2 + 1) := rfl
theorem tlsObj_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) : 0 ≤ tlsObj A b x := by
  rw [tlsObj_apply]; positivity
theorem continuous_tlsObj {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) : Continuous (tlsObj A b) := by
  have hlin : Continuous fun x : EuclideanSpace ℝ n ↦ A.toEuclideanLin x :=
    A.toEuclideanLin.continuous_of_finiteDimensional
  refine ((hlin.sub continuous_const).norm.pow 2).div
    ((continuous_norm.pow 2).add continuous_const) fun x ↦ by positivity

/-- Rank-one optimal perturbation matrix `E*(x) = -(A x - b) xᵀ / (‖x‖² + 1)` in (TLS). -/
def tlsOptMatrix {m n : Type*} [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ -((A.toEuclideanLin x - b) i * x j) / (‖x‖ ^ 2 + 1)

/-- Optimal residual vector `r*(x) = (A x - b) / (‖x‖² + 1)` in (TLS). -/
def tlsOptVec {m n : Type*} [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ m :=
  (‖x‖ ^ 2 + 1)⁻¹ • (A.toEuclideanLin x - b)

theorem continuous_tlsOptMatrix {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) : Continuous (tlsOptMatrix A b) := by
  have := Fintype.ofFinite m
  have hlin : Continuous fun x : EuclideanSpace ℝ n ↦ A.toEuclideanLin x :=
    A.toEuclideanLin.continuous_of_finiteDimensional
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have h1 : Continuous fun x : EuclideanSpace ℝ n ↦ (A.toEuclideanLin x - b) i :=
    (PiLp.continuous_apply 2 _ i).comp (hlin.sub continuous_const)
  have h2 : Continuous fun x : EuclideanSpace ℝ n ↦ x j := PiLp.continuous_apply 2 _ j
  exact (h1.mul h2).neg.div ((continuous_norm.pow 2).add continuous_const)
    fun x ↦ (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) zero_lt_one).ne'

theorem continuous_tlsOptVec {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) : Continuous (tlsOptVec A b) := by
  have := Fintype.ofFinite m
  have hlin : Continuous fun x : EuclideanSpace ℝ n ↦ A.toEuclideanLin x :=
    A.toEuclideanLin.continuous_of_finiteDimensional
  have hden : Continuous fun x : EuclideanSpace ℝ n ↦ (‖x‖ ^ 2 + 1)⁻¹ :=
    ((continuous_norm.pow 2).add continuous_const).inv₀
      fun x ↦ (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) zero_lt_one).ne'
  exact hden.smul (hlin.sub continuous_const)

private lemma toEuclideanLin_apply_eq_mulVec {m n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (i : m) :
    (M.toEuclideanLin x) i = (M *ᵥ x.ofLp) i := rfl

private lemma norm_toEuclideanLin_sq {r n : Type*} [Fintype r] [Fintype n] [DecidableEq n]
    (L : Matrix r n ℝ) (y : EuclideanSpace ℝ n) :
    ‖L.toEuclideanLin y‖ ^ 2 = y.ofLp ⬝ᵥ (Lᵀ * L) *ᵥ y.ofLp := by
  rw [EuclideanSpace.norm_sq_eq, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp [dotProduct, toEuclideanLin_apply_eq_mulVec, Real.norm_eq_abs, sq]

theorem tlsOptMatrix_mem_tlsPrimalFeasibleSet {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    (tlsOptMatrix A b x, tlsOptVec A b x, x) ∈ tlsPrimalFeasibleSet A b := by
  rw [mem_tlsPrimalFeasibleSet_iff]; ext i
  rw [map_add, LinearMap.add_apply, PiLp.add_apply, PiLp.add_apply,
    toEuclideanLin_apply_eq_mulVec, toEuclideanLin_apply_eq_mulVec]
  have hden : ‖x‖ ^ 2 + 1 ≠ 0 := by positivity
  have hnorm : ∑ j : n, x j * x j = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq]
  have hE : (tlsOptMatrix A b x *ᵥ x.ofLp) i =
      -((A.toEuclideanLin x - b) i * ‖x‖ ^ 2) / (‖x‖ ^ 2 + 1) := by
    simp only [tlsOptMatrix, mulVec, Matrix.of_apply, dotProduct]
    have hterm : ∀ j : n, -((A.toEuclideanLin x - b) i * x j) / (‖x‖ ^ 2 + 1) * x j =
        -((A.toEuclideanLin x - b) i / (‖x‖ ^ 2 + 1)) * (x j * x j) := fun j ↦ by ring
    simp_rw [hterm, ← Finset.mul_sum, hnorm]; ring
  rw [hE]
  simp only [tlsOptVec, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
    toEuclideanLin_apply_eq_mulVec]
  field_simp [hden]; ring

theorem tlsPrimalObj_tlsOpt {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    tlsPrimalObj (tlsOptMatrix A b x) (tlsOptVec A b x) = tlsObj A b x := by
  rw [tlsPrimalObj_apply, tlsObj_apply]
  have hden : ‖x‖ ^ 2 + 1 ≠ 0 := by positivity
  have hnorm_x : ∑ j : n, x.ofLp j ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
  have hnorm_res : ∑ i : m, ((A.toEuclideanLin x - b) i) ^ 2 = ‖A.toEuclideanLin x - b‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
  have hE : ∑ i : m, ∑ j : n, (tlsOptMatrix A b x i j) ^ 2 =
      ‖A.toEuclideanLin x - b‖ ^ 2 * ‖x‖ ^ 2 / (‖x‖ ^ 2 + 1) ^ 2 := by
    simp only [tlsOptMatrix, Matrix.of_apply]
    have hinner : ∀ i : m, ∑ j : n, (-((A.toEuclideanLin x - b) i * x j) / (‖x‖ ^ 2 + 1)) ^ 2 =
        ((A.toEuclideanLin x - b) i) ^ 2 * ‖x‖ ^ 2 / (‖x‖ ^ 2 + 1) ^ 2 := fun i ↦ by
      have ht : ∀ j : n, (-((A.toEuclideanLin x - b) i * x j) / (‖x‖ ^ 2 + 1)) ^ 2 =
          (((A.toEuclideanLin x - b) i) ^ 2 / (‖x‖ ^ 2 + 1) ^ 2) * x.ofLp j ^ 2 := fun j ↦ by
        rw [div_pow, neg_sq, mul_pow]; exact mul_div_right_comm _ _ _
      simp_rw [ht, ← Finset.mul_sum, hnorm_x, div_mul_eq_mul_div]
    simp_rw [hinner, ← Finset.sum_div, ← Finset.sum_mul, hnorm_res]
  have hr : ‖tlsOptVec A b x‖ ^ 2 = ‖A.toEuclideanLin x - b‖ ^ 2 / (‖x‖ ^ 2 + 1) ^ 2 := by
    rw [tlsOptVec, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by positivity)),
      mul_pow, inv_pow, mul_comm, ← div_eq_mul_inv]
  rw [hE, hr]; field_simp [hden]

/-- Orthogonal decomposition of the primal TLS objective along any feasible `(E, rv, x)`. -/
theorem tlsPrimalObj_eq_tlsObj_add {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    {E : Matrix m n ℝ} {rv : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n}
    (hfeas : (E, rv, x) ∈ tlsPrimalFeasibleSet A b) :
    tlsPrimalObj E rv =
      tlsObj A b x + tlsPrimalObj (E - tlsOptMatrix A b x) (rv - tlsOptVec A b x) := by
  let E₀ := tlsOptMatrix A b x; let r₀ := tlsOptVec A b x
  let dE := E - E₀; let dr := rv - r₀
  have hfeas₀ := tlsOptMatrix_mem_tlsPrimalFeasibleSet A b x
  rw [mem_tlsPrimalFeasibleSet_iff] at hfeas hfeas₀
  have hker : ∀ i : m, dr i = (dE *ᵥ x.ofLp) i := fun i ↦ by
    have h1 := congr_arg (fun v : EuclideanSpace ℝ m ↦ v i) hfeas
    have h0 := congr_arg (fun v : EuclideanSpace ℝ m ↦ v i) hfeas₀
    simp only [map_add, LinearMap.add_apply, PiLp.add_apply, toEuclideanLin_apply_eq_mulVec]
      at h1 h0
    simp only [dr, dE, PiLp.sub_apply, sub_mulVec, Pi.sub_apply]; linarith
  have horth : (∑ i : m, ∑ j : n, E₀ i j * dE i j) + ⟪r₀, dr⟫_ℝ = 0 := by
    have hinner : ⟪r₀, dr⟫_ℝ = ∑ i : m, ((A.toEuclideanLin x - b) i / (‖x‖ ^ 2 + 1)) * dr i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp only [dotProduct, r₀, tlsOptVec, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hmat : ∑ i : m, ∑ j : n, E₀ i j * dE i j =
        -∑ i : m, ((A.toEuclideanLin x - b) i / (‖x‖ ^ 2 + 1)) * (dE *ᵥ x.ofLp) i := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [E₀, tlsOptMatrix, Matrix.of_apply, mulVec, dotProduct, Finset.mul_sum]
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmat, hinner, neg_add_eq_zero]
    exact Finset.sum_congr rfl fun i _ ↦ congr_arg _ (hker i).symm
  have hE_split : ∑ i : m, ∑ j : n, (E i j) ^ 2 =
      (∑ i : m, ∑ j : n, (E₀ i j) ^ 2) + 2 * (∑ i : m, ∑ j : n, E₀ i j * dE i j) +
        (∑ i : m, ∑ j : n, (dE i j) ^ 2) := by
    have hterm : ∀ i : m, ∀ j : n, (E i j) ^ 2 = (E₀ i j) ^ 2 + 2 * (E₀ i j * dE i j) +
        (dE i j) ^ 2 := fun i j ↦ by simp only [dE, Matrix.sub_apply]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.mul_sum]
  have hr_split : ‖rv‖ ^ 2 = ‖r₀‖ ^ 2 + 2 * ⟪r₀, dr⟫_ℝ + ‖dr‖ ^ 2 := by
    have hrv : rv = r₀ + dr := (add_sub_cancel r₀ rv).symm
    conv_lhs => rw [hrv, norm_add_sq_real]
  have hobj₀ := tlsPrimalObj_tlsOpt A b x
  rw [tlsPrimalObj_apply] at hobj₀
  rw [tlsPrimalObj_apply, tlsPrimalObj_apply, hE_split, hr_split]
  change _ = tlsObj A b x + (∑ i : m, ∑ j : n, (dE i j) ^ 2 + ‖dr‖ ^ 2)
  linarith

theorem tlsObj_le_tlsPrimalObj {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    {E : Matrix m n ℝ} {rv : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n}
    (hfeas : (E, rv, x) ∈ tlsPrimalFeasibleSet A b) : tlsObj A b x ≤ tlsPrimalObj E rv := by
  rw [tlsPrimalObj_eq_tlsObj_add A b hfeas]
  have hnonneg : 0 ≤ tlsPrimalObj (E - tlsOptMatrix A b x) (rv - tlsOptVec A b x) := by
    rw [tlsPrimalObj_apply]; positivity
  linarith

/-- For each fixed `x`, minimizing `‖E‖_F² + ‖r‖²` subject to `(A + E) x = b + r` yields
`tlsObj A b x` (`\eqref{eq:TLS1}`). -/
theorem isLeast_tlsPrimalObj_slice {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    IsLeast {v : ℝ | ∃ E rv, (E, rv, x) ∈ tlsPrimalFeasibleSet A b ∧ tlsPrimalObj E rv = v}
      (tlsObj A b x) :=
  ⟨⟨tlsOptMatrix A b x, tlsOptVec A b x, tlsOptMatrix_mem_tlsPrimalFeasibleSet A b x,
      tlsPrimalObj_tlsOpt A b x⟩,
    fun _ ⟨_, _, hfeas, hval⟩ ↦ hval ▸ tlsObj_le_tlsPrimalObj A b hfeas⟩

/-- Generalized Charnes–Cooper transformation `x ↦ (x / √(‖x‖² + 1), 1 / √(‖x‖² + 1))`. -/
def charnesCooper {n : Type*} [Fintype n] (x : EuclideanSpace ℝ n) :
    EuclideanSpace ℝ (n ⊕ Unit) :=
  WithLp.toLp 2 (Sum.elim (fun i ↦ x i / Real.sqrt (‖x‖ ^ 2 + 1))
    (fun _ ↦ 1 / Real.sqrt (‖x‖ ^ 2 + 1)))
@[simp, grind =] theorem charnesCooper_apply_inl {n : Type*} [Fintype n] (x : EuclideanSpace ℝ n)
    (i : n) : charnesCooper x (Sum.inl i) = x i / Real.sqrt (‖x‖ ^ 2 + 1) := rfl
@[simp, grind =] theorem charnesCooper_apply_inr {n : Type*} [Fintype n] (x : EuclideanSpace ℝ n)
    (u : Unit) : charnesCooper x (Sum.inr u) = 1 / Real.sqrt (‖x‖ ^ 2 + 1) := rfl
theorem charnesCooper_inr_pos {n : Type*} [Fintype n] (x : EuclideanSpace ℝ n) :
    0 < charnesCooper x (Sum.inr ()) := by rw [charnesCooper_apply_inr]; positivity
theorem charnesCooper_norm_sq {n : Type*} [Fintype n] (x : EuclideanSpace ℝ n) :
    ‖charnesCooper x‖ ^ 2 = 1 := by
  have hden : 0 < ‖x‖ ^ 2 + 1 := by positivity
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  simp only [charnesCooper_apply_inl, charnesCooper_apply_inr, Real.norm_eq_abs, sq_abs,
    Fintype.sum_unique, div_pow, Real.sq_sqrt hden.le]
  have hnx : ∑ i : n, x.ofLp i ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
  rw [← Finset.sum_div, hnx]; field_simp [hden.ne']
theorem continuous_charnesCooper {n : Type*} [Fintype n] : Continuous (charnesCooper (n := n)) := by
  have hcomp : Continuous fun x : EuclideanSpace ℝ n ↦ fun k : n ⊕ Unit ↦
      Sum.elim (fun i ↦ x i / Real.sqrt (‖x‖ ^ 2 + 1))
        (fun _ ↦ 1 / Real.sqrt (‖x‖ ^ 2 + 1)) k := by
    refine continuous_pi ?_; rintro (i | _)
    · exact (PiLp.continuous_apply 2 _ i).div
        ((continuous_norm.pow 2).add continuous_const).sqrt fun x ↦ by positivity
    · exact continuous_const.div
        ((continuous_norm.pow 2).add continuous_const).sqrt fun x ↦ by positivity
  exact (PiLp.continuous_toLp (p := 2) (β := fun _ : n ⊕ Unit ↦ ℝ)).comp hcomp

private lemma charnesCooper_inl_eq {n : Type*} [Fintype n] (x : EuclideanSpace ℝ n) :
    WithLp.toLp 2 ((charnesCooper x).ofLp ∘ Sum.inl) = (Real.sqrt (‖x‖ ^ 2 + 1))⁻¹ • x := by
  ext i; simp [charnesCooper_apply_inl, div_eq_inv_mul, mul_comm]

/-- Inverse Charnes–Cooper map `(y, z) ↦ z⁻¹ • y` on `z ≠ 0`. -/
def charnesCooperInv {n : Type*} (w : EuclideanSpace ℝ (n ⊕ Unit)) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (fun i ↦ w (Sum.inl i) / w (Sum.inr ()))
@[simp, grind =] theorem charnesCooperInv_apply {n : Type*} (w : EuclideanSpace ℝ (n ⊕ Unit))
    (i : n) : charnesCooperInv w i = w (Sum.inl i) / w (Sum.inr ()) := rfl
@[simp] theorem charnesCooperInv_charnesCooper {n : Type*} [Fintype n] (x : EuclideanSpace ℝ n) :
    charnesCooperInv (charnesCooper x) = x := by
  ext i; have hden : Real.sqrt (‖x‖ ^ 2 + 1) ≠ 0 := by positivity
  simp only [charnesCooperInv_apply, charnesCooper_apply_inl, charnesCooper_apply_inr]
  field_simp [hden]
theorem charnesCooper_charnesCooperInv {n : Type*} [Fintype n] {w : EuclideanSpace ℝ (n ⊕ Unit)}
    (hnorm : ‖w‖ ^ 2 = 1) (hz : 0 < w (Sum.inr ())) :
    charnesCooper (charnesCooperInv w) = w := by
  have hsum : ∑ i : n, (w (Sum.inl i)) ^ 2 + (w (Sum.inr ())) ^ 2 = 1 := by
    simpa [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Real.norm_eq_abs] using hnorm
  have hinv_norm : ‖charnesCooperInv w‖ ^ 2 + 1 = (w (Sum.inr ()))⁻¹ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [charnesCooperInv_apply, Real.norm_eq_abs, sq_abs, div_pow, ← Finset.sum_div]
    have hsum' : ∑ i : n, w.ofLp (Sum.inl i) ^ 2 = 1 - w.ofLp (Sum.inr ()) ^ 2 := by linarith
    rw [hsum']; field_simp [hz.ne']; ring
  have hsqrt : Real.sqrt (‖charnesCooperInv w‖ ^ 2 + 1) = (w (Sum.inr ()))⁻¹ := by
    rw [hinv_norm, Real.sqrt_sq (inv_nonneg.mpr hz.le)]
  ext (i | u)
  · rw [charnesCooper_apply_inl, charnesCooperInv_apply, hsqrt, div_inv_eq_mul,
      div_mul_cancel₀ _ hz.ne']
  · cases u; rw [charnesCooper_apply_inr, hsqrt, one_div, inv_inv]
theorem continuousAt_charnesCooperInv {n : Type*} {w : EuclideanSpace ℝ (n ⊕ Unit)}
    (hz : w (Sum.inr ()) ≠ 0) : ContinuousAt (charnesCooperInv (n := n)) w := by
  refine (PiLp.continuous_toLp (p := 2) (β := fun _ : n ↦ ℝ)).continuousAt.comp
    (continuousAt_pi.2 fun i ↦ ?_)
  exact (PiLp.continuous_apply 2 _ (Sum.inl i)).continuousAt.div
    (PiLp.continuous_apply 2 _ (Sum.inr ())).continuousAt hz

/-- Homogenized objective matrix for (TLS) and (ETLS):
`[[Aᵀ * A, -Aᵀ *ᵥ b], [-bᵀ A, ‖b‖²]]` representing `(y, z) ↦ ‖A y - z • b‖²`. -/
def tlsHomogA₀ {m n : Type*} [Fintype m] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
  Matrix.fromBlocks (Aᵀ * A) (Matrix.of fun i _ ↦ -(Aᵀ *ᵥ b.ofLp) i)
    (Matrix.of fun _ j ↦ -(Aᵀ *ᵥ b.ofLp) j) (Matrix.of fun _ _ ↦ ‖b‖ ^ 2)
/-- Homogenized sphere-constraint matrix `1` on `n ⊕ Unit` for (TLS) and (ETLS). -/
def tlsHomogA₁ {n : Type*} [DecidableEq n] : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ := 1
/-- Ellipsoid-regularized TLS feasible set `{x | ‖L x‖² ≤ ρ}`. -/
def etlsFeasibleSet {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r] (L : Matrix r n ℝ)
    (ρ : ℝ) : Set (EuclideanSpace ℝ n) := {x | ‖L.toEuclideanLin x‖ ^ 2 ≤ ρ}
theorem etlsFeasibleSet_def {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    (L : Matrix r n ℝ) (ρ : ℝ) : etlsFeasibleSet L ρ = {x | ‖L.toEuclideanLin x‖ ^ 2 ≤ ρ} := rfl
@[simp, grind =] theorem mem_etlsFeasibleSet_iff {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] (L : Matrix r n ℝ) (ρ : ℝ) (x : EuclideanSpace ℝ n) :
    x ∈ etlsFeasibleSet L ρ ↔ ‖L.toEuclideanLin x‖ ^ 2 ≤ ρ := Iff.rfl
/-- Homogenized second-constraint matrix `[[1 + Lᵀ * L, 0], [0, 1 - ρ]]` for (ETLS). -/
def etlsHomogA₂ {n r : Type*} [DecidableEq n] [Fintype r] (L : Matrix r n ℝ) (ρ : ℝ) :
    Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
  Matrix.fromBlocks (1 + Lᵀ * L) 0 0 (Matrix.of fun _ _ ↦ 1 - ρ)

theorem tlsHomogA₀_isSymm {m n : Type*} [Fintype m] (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) : (tlsHomogA₀ A b).IsSymm := by
  ext (i | _) (j | _) <;> simp [tlsHomogA₀, Matrix.mul_apply, mul_comm]
theorem tlsHomogA₁_isSymm {n : Type*} [DecidableEq n] : (tlsHomogA₁ (n := n)).IsSymm := by
  ext (i | _) (j | _) <;> simp [tlsHomogA₁, Matrix.one_apply, eq_comm]
theorem etlsHomogA₂_isSymm {n r : Type*} [DecidableEq n] [Fintype r] (L : Matrix r n ℝ)
    (ρ : ℝ) : (etlsHomogA₂ L ρ).IsSymm := by
  ext (i | _) (j | _) <;> simp [etlsHomogA₂, Matrix.one_apply, Matrix.mul_apply, eq_comm, mul_comm]

/-- Evaluation of `quadForm (tlsHomogA₀ A b)` as `‖A y - z • b‖²`. -/
theorem quadForm_tlsHomogA₀ {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (w : EuclideanSpace ℝ (n ⊕ Unit)) :
    quadForm (tlsHomogA₀ A b) w =
      ‖A.toEuclideanLin (WithLp.toLp 2 (w.ofLp ∘ Sum.inl)) - w (Sum.inr ()) • b‖ ^ 2 := by
  let y : EuclideanSpace ℝ n := WithLp.toLp 2 (w.ofLp ∘ Sum.inl)
  let z : ℝ := w (Sum.inr ())
  have hAy : ‖A.toEuclideanLin y‖ ^ 2 = y.ofLp ⬝ᵥ (Aᵀ * A) *ᵥ y.ofLp := norm_toEuclideanLin_sq A y
  have hCross : ⟪A.toEuclideanLin y, b⟫_ℝ = (Aᵀ *ᵥ b.ofLp) ⬝ᵥ y.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change b.ofLp ⬝ᵥ (A *ᵥ y.ofLp) = _
    rw [dotProduct_mulVec, ← mulVec_transpose]
  have hnorm : ‖A.toEuclideanLin y - z • b‖ ^ 2 =
      y.ofLp ⬝ᵥ (Aᵀ * A) *ᵥ y.ofLp - 2 * z * ((Aᵀ *ᵥ b.ofLp) ⬝ᵥ y.ofLp) +
        z ^ 2 * ‖b‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, hAy, hCross, mul_pow,
      sq_abs]; ring
  rw [hnorm, tlsHomogA₀, quadForm_fromBlocks]
  have hB : (w.ofLp ∘ Sum.inl) ⬝ᵥ (Matrix.of fun i (_ : Unit) ↦ -(Aᵀ *ᵥ b.ofLp) i) *ᵥ
      (w.ofLp ∘ Sum.inr) = -z * ((Aᵀ *ᵥ b.ofLp) ⬝ᵥ y.ofLp) := by
    rw [dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrow : ((Matrix.of fun i (_ : Unit) ↦ -(Aᵀ *ᵥ b.ofLp) i) *ᵥ (w.ofLp ∘ Sum.inr)) i =
        -(Aᵀ *ᵥ b.ofLp) i * z := by
      simp [mulVec, dotProduct, z]
    change y.ofLp i * _ = -z * ((Aᵀ *ᵥ b.ofLp) i * y.ofLp i)
    rw [hrow]; ring
  have hC : (w.ofLp ∘ Sum.inr) ⬝ᵥ (Matrix.of fun (_ : Unit) j ↦ -(Aᵀ *ᵥ b.ofLp) j) *ᵥ
      (w.ofLp ∘ Sum.inl) = -z * ((Aᵀ *ᵥ b.ofLp) ⬝ᵥ y.ofLp) := by
    rw [dotProduct, Fintype.sum_unique, PUnit.default_eq_unit, dotProduct]
    have hcol : ((Matrix.of fun (_ : Unit) j ↦ -(Aᵀ *ᵥ b.ofLp) j) *ᵥ (w.ofLp ∘ Sum.inl)) () =
        -∑ j : n, (Aᵀ *ᵥ b.ofLp) j * y.ofLp j := by
      simp [mulVec, dotProduct, y, Finset.sum_neg_distrib]
    change z * _ = -z * ∑ j : n, (Aᵀ *ᵥ b.ofLp) j * y.ofLp j
    rw [hcol, mul_neg, neg_mul]
  have hD : (w.ofLp ∘ Sum.inr) ⬝ᵥ (Matrix.of fun (_ _ : Unit) ↦ ‖b‖ ^ 2) *ᵥ (w.ofLp ∘ Sum.inr) =
      z ^ 2 * ‖b‖ ^ 2 := by simp [dotProduct, mulVec, z]; ring
  rw [hB, hC, hD]
  have hA' : (w.ofLp ∘ Sum.inl) ⬝ᵥ (Aᵀ * A) *ᵥ (w.ofLp ∘ Sum.inl) =
      y.ofLp ⬝ᵥ (Aᵀ * A) *ᵥ y.ofLp := rfl
  rw [hA']; ring

theorem quadForm_tlsHomogA₁ {n : Type*} [Fintype n] [DecidableEq n]
    (w : EuclideanSpace ℝ (n ⊕ Unit)) : quadForm (tlsHomogA₁ (n := n)) w = ‖w‖ ^ 2 := by
  simpa [tlsHomogA₁] using quadForm_one w

/-- Evaluation of `quadForm (etlsHomogA₂ L ρ)`. -/
theorem quadForm_etlsHomogA₂ {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    (L : Matrix r n ℝ) (ρ : ℝ) (w : EuclideanSpace ℝ (n ⊕ Unit)) :
    quadForm (etlsHomogA₂ L ρ) w =
      ‖w‖ ^ 2 + (‖L.toEuclideanLin (WithLp.toLp 2 (w.ofLp ∘ Sum.inl))‖ ^ 2 -
        ρ * (w (Sum.inr ())) ^ 2) := by
  let y : EuclideanSpace ℝ n := WithLp.toLp 2 (w.ofLp ∘ Sum.inl); let z : ℝ := w (Sum.inr ())
  have hwn : ‖w‖ ^ 2 = y.ofLp ⬝ᵥ y.ofLp + z ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    simp [dotProduct, y, z, Real.norm_eq_abs, sq]
  rw [etlsHomogA₂, quadForm_fromBlocks, norm_toEuclideanLin_sq L y, hwn]
  have hA : (w.ofLp ∘ Sum.inl) ⬝ᵥ (1 + Lᵀ * L) *ᵥ (w.ofLp ∘ Sum.inl) =
      y.ofLp ⬝ᵥ y.ofLp + y.ofLp ⬝ᵥ (Lᵀ * L) *ᵥ y.ofLp := by
    simp [add_mulVec, one_mulVec, dotProduct_add, y]
  have hD : (w.ofLp ∘ Sum.inr) ⬝ᵥ (Matrix.of fun (_ _ : Unit) ↦ 1 - ρ) *ᵥ (w.ofLp ∘ Sum.inr) =
      (1 - ρ) * z ^ 2 := by simp [dotProduct, mulVec, z]; ring
  rw [hA, hD]; simp only [zero_mulVec, dotProduct_zero, add_zero]; ring

/-- `quadForm (tlsHomogA₀ A b)` at `charnesCooper x` equals `tlsObj A b x`. -/
theorem quadForm_tlsHomogA₀_charnesCooper {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    quadForm (tlsHomogA₀ A b) (charnesCooper x) = tlsObj A b x := by
  rw [quadForm_tlsHomogA₀, tlsObj_apply, charnesCooper_inl_eq]
  let s : ℝ := Real.sqrt (‖x‖ ^ 2 + 1)
  have hs_pos : 0 < s := by positivity
  have hs_sq : s ^ 2 = ‖x‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
  rw [map_smul, charnesCooper_apply_inr, one_div, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hs_pos.le), mul_pow, inv_pow, hs_sq, div_eq_inv_mul, mul_comm]

/-- On `{w | ‖w‖² = 1 ∧ w (Sum.inr ()) ≠ 0}`, `quadForm (tlsHomogA₀ A b) w` equals
`tlsObj A b (charnesCooperInv w)`. -/
theorem quadForm_tlsHomogA₀_eq_tlsObj_charnesCooperInv {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    {w : EuclideanSpace ℝ (n ⊕ Unit)} (hnorm : ‖w‖ ^ 2 = 1) (hz : w (Sum.inr ()) ≠ 0) :
    quadForm (tlsHomogA₀ A b) w = tlsObj A b (charnesCooperInv w) := by
  let y : EuclideanSpace ℝ n := WithLp.toLp 2 (w.ofLp ∘ Sum.inl); let z : ℝ := w (Sum.inr ())
  have hsum : ‖y‖ ^ 2 + z ^ 2 = 1 := by
    simpa [y, z, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Real.norm_eq_abs] using hnorm
  have hinv : charnesCooperInv w = z⁻¹ • y := by
    ext i; simp [charnesCooperInv_apply, y, z, div_eq_inv_mul, mul_comm]
  have hinv_den : ‖charnesCooperInv w‖ ^ 2 + 1 = z⁻¹ ^ 2 := by
    rw [hinv, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hy2 : ‖y‖ ^ 2 = 1 - z ^ 2 := by linarith
    rw [hy2, mul_sub, mul_one, ← mul_pow, inv_mul_cancel₀ hz, one_pow, sub_add_cancel]
  have hlin : A.toEuclideanLin (charnesCooperInv w) - b = z⁻¹ • (A.toEuclideanLin y - z • b) := by
    rw [hinv, map_smul, smul_sub, smul_smul, inv_mul_cancel₀ hz, one_smul]
  rw [quadForm_tlsHomogA₀, tlsObj_apply, hlin, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    hinv_den]
  change ‖A.toEuclideanLin y - z • b‖ ^ 2 = z⁻¹ ^ 2 * ‖A.toEuclideanLin y - z • b‖ ^ 2 / z⁻¹ ^ 2
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 (inv_ne_zero hz))]

theorem mem_qq2FeasibleSet_etlsHomog_iff {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    (L : Matrix r n ℝ) (ρ : ℝ) (w : EuclideanSpace ℝ (n ⊕ Unit)) :
    w ∈ qq2FeasibleSet (tlsHomogA₁ (n := n)) (etlsHomogA₂ L ρ) ↔
      ‖w‖ ^ 2 = 1 ∧
        ‖L.toEuclideanLin (WithLp.toLp 2 (w.ofLp ∘ Sum.inl))‖ ^ 2 -
          ρ * (w (Sum.inr ())) ^ 2 ≤ 0 := by
  rw [mem_qq2FeasibleSet_iff, quadForm_tlsHomogA₁, quadForm_etlsHomogA₂]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, by linarith⟩

theorem charnesCooper_mem_etlsHomog_iff {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    (L : Matrix r n ℝ) (ρ : ℝ) (x : EuclideanSpace ℝ n) :
    charnesCooper x ∈ qq2FeasibleSet (tlsHomogA₁ (n := n)) (etlsHomogA₂ L ρ) ↔
      x ∈ etlsFeasibleSet L ρ := by
  rw [mem_qq2FeasibleSet_etlsHomog_iff, mem_etlsFeasibleSet_iff, charnesCooper_inl_eq]
  simp only [charnesCooper_norm_sq, true_and]
  let s : ℝ := Real.sqrt (‖x‖ ^ 2 + 1); have hs_pos : 0 < s := by positivity
  have hs_sq : s ^ 2 = ‖x‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs_pos.le),
    mul_pow, inv_pow, charnesCooper_apply_inr, one_div, inv_pow, hs_sq, sub_nonpos]
  have hden : 0 < ‖x‖ ^ 2 + 1 := by positivity
  rw [mul_comm (‖x‖ ^ 2 + 1)⁻¹]
  exact mul_le_mul_iff_left₀ (inv_pos.mpr hden)

end

end TLSandETLS

/-! ### 4. Polyak Conditions, LICQ, and Standard Second-Order Conditions for (QQ2) -/

section PolyakDefs
variable {n : Type*}

/-- Polyak's definiteness assumption (C1): `∃ μ₁ μ₂, (μ₁ • A₁ + μ₂ • A₂).PosDef`. -/
def HasPencilPosDef (A₁ A₂ : Matrix n n ℝ) : Prop := ∃ μ₁ μ₂ : ℝ, (μ₁ • A₁ + μ₂ • A₂).PosDef
theorem hasPencilPosDef_def (A₁ A₂ : Matrix n n ℝ) :
    HasPencilPosDef A₁ A₂ = ∃ μ₁ μ₂ : ℝ, (μ₁ • A₁ + μ₂ • A₂).PosDef := rfl
@[simp, grind =] theorem hasPencilPosDef_iff (A₁ A₂ : Matrix n n ℝ) :
    HasPencilPosDef A₁ A₂ ↔ ∃ μ₁ μ₂ : ℝ, (μ₁ • A₁ + μ₂ • A₂).PosDef := Iff.rfl

/-- Generalized Polyak assumption `\eqref{eq:A1A22}`:
`∃ μ₀ μ₁ μ₂, (μ₀ • A₀ + μ₁ • A₁ + μ₂ • A₂).PosDef`. -/
def HasTriplePosDef (A₀ A₁ A₂ : Matrix n n ℝ) : Prop :=
  ∃ μ₀ μ₁ μ₂ : ℝ, (μ₀ • A₀ + μ₁ • A₁ + μ₂ • A₂).PosDef
theorem hasTriplePosDef_def (A₀ A₁ A₂ : Matrix n n ℝ) :
    HasTriplePosDef A₀ A₁ A₂ = ∃ μ₀ μ₁ μ₂ : ℝ, (μ₀ • A₀ + μ₁ • A₁ + μ₂ • A₂).PosDef := rfl
@[simp, grind =] theorem hasTriplePosDef_iff (A₀ A₁ A₂ : Matrix n n ℝ) :
    HasTriplePosDef A₀ A₁ A₂ ↔ ∃ μ₀ μ₁ μ₂ : ℝ, (μ₀ • A₀ + μ₁ • A₁ + μ₂ • A₂).PosDef := Iff.rfl
theorem HasPencilPosDef.hasTriplePosDef {A₁ A₂ : Matrix n n ℝ} (h : HasPencilPosDef A₁ A₂)
    (A₀ : Matrix n n ℝ) : HasTriplePosDef A₀ A₁ A₂ := by
  rcases h with ⟨μ₁, μ₂, hpos⟩; exact ⟨0, μ₁, μ₂, by simpa using hpos⟩

end PolyakDefs

section PolyakAndLICQ
variable {n : Type*} [Fintype n]

/-- Polyak's Slater condition (C2) for (QQ2): `∃ x₀, q₁(x₀) = 1 ∧ q₂(x₀) < 1`. -/
def HasSlaterQQ2 (A₁ A₂ : Matrix n n ℝ) : Prop :=
  ∃ x₀ : EuclideanSpace ℝ n, quadForm A₁ x₀ = 1 ∧ quadForm A₂ x₀ < 1
theorem hasSlaterQQ2_def (A₁ A₂ : Matrix n n ℝ) :
    HasSlaterQQ2 A₁ A₂ = ∃ x₀ : EuclideanSpace ℝ n, quadForm A₁ x₀ = 1 ∧ quadForm A₂ x₀ < 1 := rfl
@[simp, grind =] theorem hasSlaterQQ2_iff (A₁ A₂ : Matrix n n ℝ) :
    HasSlaterQQ2 A₁ A₂ ↔ ∃ x₀ : EuclideanSpace ℝ n, quadForm A₁ x₀ = 1 ∧ quadForm A₂ x₀ < 1 :=
  Iff.rfl

/-- Upper feasibility assumption (C3) for (QQ2ee): `∃ x₁, q₁(x₁) = 1 ∧ 1 < q₂(x₁)`. -/
def HasStrictUpperQQ2 (A₁ A₂ : Matrix n n ℝ) : Prop :=
  ∃ x₁ : EuclideanSpace ℝ n, quadForm A₁ x₁ = 1 ∧ 1 < quadForm A₂ x₁
theorem hasStrictUpperQQ2_def (A₁ A₂ : Matrix n n ℝ) :
    HasStrictUpperQQ2 A₁ A₂ =
      ∃ x₁ : EuclideanSpace ℝ n, quadForm A₁ x₁ = 1 ∧ 1 < quadForm A₂ x₁ := rfl
@[simp, grind =] theorem hasStrictUpperQQ2_iff (A₁ A₂ : Matrix n n ℝ) :
    HasStrictUpperQQ2 A₁ A₂ ↔
      ∃ x₁ : EuclideanSpace ℝ n, quadForm A₁ x₁ = 1 ∧ 1 < quadForm A₂ x₁ := Iff.rfl

/-- Canonical `NonlinearProgram` encoding of (QQ2):
minimize `quadForm A₀ x` subject to `quadForm A₁ x - 1 = 0` and `0 ≤ 1 - quadForm A₂ x`. -/
noncomputable def qq2Program (A₀ A₁ A₂ : Matrix n n ℝ) :
    NonlinearProgram (EuclideanSpace ℝ n) (Fin 1) (Fin 1) where
  obj := quadForm A₀
  eqCon _ x := quadForm A₁ x - 1
  ineqCon _ x := 1 - quadForm A₂ x
theorem qq2Program_def (A₀ A₁ A₂ : Matrix n n ℝ) :
    qq2Program A₀ A₁ A₂ = ⟨quadForm A₀, fun _ x ↦ quadForm A₁ x - 1,
      fun _ x ↦ 1 - quadForm A₂ x⟩ := rfl
@[simp, grind =] theorem qq2Program_obj (A₀ A₁ A₂ : Matrix n n ℝ) :
    (qq2Program A₀ A₁ A₂).obj = quadForm A₀ := rfl
@[simp, grind =] theorem qq2Program_eqCon (A₀ A₁ A₂ : Matrix n n ℝ) (i : Fin 1)
    (x : EuclideanSpace ℝ n) : (qq2Program A₀ A₁ A₂).eqCon i x = quadForm A₁ x - 1 := rfl
@[simp, grind =] theorem qq2Program_ineqCon (A₀ A₁ A₂ : Matrix n n ℝ) (j : Fin 1)
    (x : EuclideanSpace ℝ n) : (qq2Program A₀ A₁ A₂).ineqCon j x = 1 - quadForm A₂ x := rfl
@[simp] theorem qq2Program_feasibleSet (A₀ A₁ A₂ : Matrix n n ℝ) :
    (qq2Program A₀ A₁ A₂).feasibleSet = qq2FeasibleSet A₁ A₂ := by
  ext x
  simp [NonlinearProgram.mem_feasibleSet_iff, NonlinearProgram.isFeasible_iff, sub_eq_zero,
    sub_nonneg]
theorem qq2Program_mem_activeSet_iff (A₀ A₁ A₂ : Matrix n n ℝ) (x : EuclideanSpace ℝ n)
    (j : Fin 1) : j ∈ (qq2Program A₀ A₁ A₂).activeSet x ↔ quadForm A₂ x = 1 := by
  rw [NonlinearProgram.mem_activeSet_iff, qq2Program_ineqCon, sub_eq_zero, eq_comm]

private lemma fderiv_qq2Program_eqCon {A₀ A₁ A₂ : Matrix n n ℝ} (hA₁ : A₁.IsSymm)
    (i : Fin 1) (x : EuclideanSpace ℝ n) :
    fderiv ℝ ((qq2Program A₀ A₁ A₂).eqCon i) x =
      (2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n) (WithLp.toLp 2 (A₁ *ᵥ x.ofLp)) :=
  ((hasFDerivAt_quadForm hA₁ x).sub_const (1 : ℝ)).fderiv

private lemma fderiv_qq2Program_ineqCon {A₀ A₁ A₂ : Matrix n n ℝ} (hA₂ : A₂.IsSymm)
    (j : Fin 1) (x : EuclideanSpace ℝ n) :
    fderiv ℝ ((qq2Program A₀ A₁ A₂).ineqCon j) x =
      -((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n)
        (WithLp.toLp 2 (A₂ *ᵥ x.ofLp))) :=
  ((hasFDerivAt_quadForm hA₂ x).const_sub (1 : ℝ)).fderiv

private lemma toDual_toLp_eval (u : n → ℝ) (v : EuclideanSpace ℝ n) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n) (WithLp.toLp 2 u) v = v.ofLp ⬝ᵥ u := by
  rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    WithLp.ofLp_toLp, dotProduct_comm]

/-- At a binding point `quadForm A₂ x = 1`, LICQ for `qq2Program A₀ A₁ A₂` holds if and only if
`A₁ *ᵥ x.ofLp` and `A₂ *ᵥ x.ofLp` are linearly independent. -/
theorem qq2Program_hasLICQ_iff_of_eq (A₀ : Matrix n n ℝ) {A₁ A₂ : Matrix n n ℝ}
    (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm) {x : EuclideanSpace ℝ n}
    (hq2 : quadForm A₂ x = 1) :
    (qq2Program A₀ A₁ A₂).HasLICQ x ↔ LinearIndependent ℝ ![A₁ *ᵥ x.ofLp, A₂ *ᵥ x.ofLp] := by
  rw [(qq2Program A₀ A₁ A₂).hasLICQ_iff_forall_sum_eq_zero x, Fintype.linearIndependent_iff]
  have hact : (0 : Fin 1) ∈ (qq2Program A₀ A₁ A₂).activeSet x :=
    (qq2Program_mem_activeSet_iff A₀ A₁ A₂ x 0).mpr hq2
  have hinj : Function.Injective (fun u : n → ℝ ↦
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n) (WithLp.toLp 2 u)) := fun u v huv ↦ by
    simpa using congr_arg (WithLp.ofLp ∘ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n)).symm) huv
  constructor
  · intro h c hc
    have hsum : (fun _ : Fin 1 ↦ c 0) 0 • fderiv ℝ ((qq2Program A₀ A₁ A₂).eqCon 0) x +
        (fun _ : Fin 1 ↦ -(c 1)) 0 • fderiv ℝ ((qq2Program A₀ A₁ A₂).ineqCon 0) x = 0 := by
      rw [fderiv_qq2Program_eqCon hA₁, fderiv_qq2Program_ineqCon hA₂]
      have hcomb : (2 : ℝ) • (c 0 • (A₁ *ᵥ x.ofLp) + c 1 • (A₂ *ᵥ x.ofLp)) = 0 := by
        rw [Fin.sum_univ_two] at hc; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
        rw [hc, smul_zero]
      have hd := congr_arg (fun u : n → ℝ ↦
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n) (WithLp.toLp 2 u)) hcomb
      have h0 : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n) (WithLp.toLp 2 (0 : n → ℝ)) = 0 :=
        by rw [WithLp.toLp_zero, map_zero]
      rw [h0] at hd; simp only [WithLp.toLp_smul, WithLp.toLp_add, map_smul, map_add] at hd
      rw [← hd]; module
    have hres := h (fun _ ↦ c 0) (fun _ ↦ -(c 1))
      (fun j hj ↦ absurd (by fin_cases j; exact hact) hj) (by simpa using hsum)
    have hc0 : c 0 = 0 := congr_fun hres.1 0
    have hc1 : -c 1 = 0 := congr_fun hres.2 0
    intro k; fin_cases k
    · exact hc0
    · change c 1 = 0; linarith
  · intro h μ lam _ hsum
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.sum_singleton,
      fderiv_qq2Program_eqCon hA₁, fderiv_qq2Program_ineqCon hA₂] at hsum
    have hd : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n)
        (WithLp.toLp 2 ((2 * μ 0) • (A₁ *ᵥ x.ofLp) + (-2 * lam 0) • (A₂ *ᵥ x.ofLp))) = 0 := by
      rw [WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_smul, map_add, map_smul, map_smul, ← hsum]
      ext v; simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, neg_apply, smul_eq_mul]; ring
    have hvec : (2 * μ 0) • (A₁ *ᵥ x.ofLp) + (-2 * lam 0) • (A₂ *ᵥ x.ofLp) = 0 :=
      hinj (by simpa using hd)
    have hc := h ![2 * μ 0, -2 * lam 0] (by simpa [Fin.sum_univ_two] using hvec)
    have h0 : 2 * μ 0 = 0 := hc 0; have h1 : -2 * lam 0 = 0 := hc 1
    exact ⟨funext fun i ↦ by fin_cases i; change μ 0 = 0; linarith,
      funext fun j ↦ by fin_cases j; change lam 0 = 0; linarith⟩

/-- Whenever `quadForm A₁ x = 1` and `quadForm A₂ x < 1` (with `A₁` symmetric), LICQ holds
automatically for `qq2Program A₀ A₁ A₂` at `x`. -/
theorem qq2Program_hasLICQ_of_lt (A₀ : Matrix n n ℝ) {A₁ A₂ : Matrix n n ℝ} (hA₁ : A₁.IsSymm)
    {x : EuclideanSpace ℝ n} (hq1 : quadForm A₁ x = 1) (hq2 : quadForm A₂ x < 1) :
    (qq2Program A₀ A₁ A₂).HasLICQ x := by
  rw [(qq2Program A₀ A₁ A₂).hasLICQ_iff_forall_sum_eq_zero x]
  intro μ lam hzero hsum
  have hlam0 : lam 0 = 0 := hzero 0 (by rw [qq2Program_mem_activeSet_iff]; exact hq2.ne)
  rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.sum_singleton,
    hlam0, zero_smul, add_zero, fderiv_qq2Program_eqCon hA₁] at hsum
  have heval := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ n) ↦ L x) hsum
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, toDual_toLp_eval, zero_apply] at heval
  have hdot : x.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 1 := hq1
  rw [hdot, mul_one] at heval
  have hμ0 : μ 0 = 0 := by linarith
  exact ⟨funext fun i ↦ by fin_cases i; exact hμ0, funext fun j ↦ by fin_cases j; exact hlam0⟩

private lemma second_order_curve_beta_zero {A₀ A₁ A₂ : Matrix n n ℝ}
    (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    {x : EuclideanSpace ℝ n} (hx : x ∈ qq2FeasibleSet A₁ A₂) (hq2 : quadForm A₂ x = 1)
    (hmin : IsLocalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) x) {α : ℝ}
    (hgrad : (A₀ + α • A₁) *ᵥ x.ofLp = 0) {v : EuclideanSpace ℝ n}
    (hv1 : v.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 0) (hv2 : v.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp < 0) :
    0 ≤ v.ofLp ⬝ᵥ (A₀ + α • A₁) *ᵥ v.ofLp := by
  let d₁ : ℝ := quadForm A₁ v; let d₂ : ℝ := quadForm A₂ v
  let s : ℝ → ℝ := fun t ↦ 1 + t ^ 2 * d₁
  let γ : ℝ → EuclideanSpace ℝ n := fun t ↦ (Real.sqrt (s t))⁻¹ • (x + t • v)
  have hs_cont : Continuous s := continuous_const.add ((continuous_pow 2).mul continuous_const)
  have hs0 : s 0 = 1 := by simp [s]
  have hs_pos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < s t :=
    (hs_cont.tendsto 0).eventually (by rw [hs0]; exact Ioi_mem_nhds zero_lt_one)
  have hγ_feas : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ qq2FeasibleSet A₁ A₂ := by
    have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), 2 * (v.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp) + t * (d₂ - d₁) < 0 := by
      have hc : Continuous fun t : ℝ ↦ 2 * (v.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp) + t * (d₂ - d₁) := by fun_prop
      exact nhdsWithin_le_nhds ((hc.tendsto 0).eventually (Iio_mem_nhds (by linarith)))
    filter_upwards [nhdsWithin_le_nhds hs_pos, hlt, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with
      t hst ht_neg ht_pos
    have hst' : 1 + t ^ 2 * d₁ ≠ 0 := by simpa [s] using hst.ne'
    have hq1t : quadForm A₁ (γ t) = 1 := by
      rw [quadForm_smul, inv_pow, Real.sq_sqrt hst.le, quadForm_add_smul hA₁ x v t, hx.1, hv1]
      change (s t)⁻¹ * (1 + 2 * t * 0 + t ^ 2 * d₁) = 1
      have hs_eq : 1 + 2 * t * 0 + t ^ 2 * d₁ = s t := by simp [s]
      rw [hs_eq, inv_mul_cancel₀ hst.ne']
    have hq2t : quadForm A₂ (γ t) ≤ 1 := by
      rw [quadForm_smul, inv_pow, Real.sq_sqrt hst.le, quadForm_add_smul hA₂ x v t, hq2,
        ← sub_nonpos]
      change (s t)⁻¹ * (1 + 2 * t * (v.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp) + t ^ 2 * d₂) - 1 ≤ 0
      have hs_eq : s t = 1 + t ^ 2 * d₁ := rfl
      have hdiff : (s t)⁻¹ * (1 + 2 * t * (v.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp) + t ^ 2 * d₂) - 1 =
          t * (2 * (v.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp) + t * (d₂ - d₁)) / (1 + t ^ 2 * d₁) := by
        rw [hs_eq]; field_simp [hst']; ring
      rw [hdiff, ← hs_eq]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ht_pos.le ht_neg.le)
        hst.le
    exact ⟨hq1t, hq2t⟩
  have hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[qq2FeasibleSet A₁ A₂] x) := by
    have hγ_cont : ContinuousAt γ 0 :=
      (hs_cont.sqrt.continuousAt.inv₀ (by rw [hs0]; norm_num)).smul
        (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
    have hγ0 : γ 0 = x := by simp [γ, hs0]
    exact tendsto_nhdsWithin_iff.2 ⟨Tendsto.mono_left
      (by simpa [hγ0] using hγ_cont.tendsto) nhdsWithin_le_nhds, hγ_feas⟩
  have hmin_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ t ^ 2 * quadForm (A₀ + α • A₁) v := by
    filter_upwards [hγ_tend.eventually hmin, nhdsWithin_le_nhds hs_pos, hγ_feas] with
      t ht hst htfeas
    have hH : (A₀ + α • A₁).IsSymm := hA₀.add (hA₁.smul α)
    have hHx : quadForm (A₀ + α • A₁) x = 0 := by rw [quadForm_apply, hgrad, dotProduct_zero]
    have hvH : v.ofLp ⬝ᵥ (A₀ + α • A₁) *ᵥ x.ofLp = 0 := by rw [hgrad, dotProduct_zero]
    have h0 : quadForm (A₀ + α • A₁) (γ t) = (s t)⁻¹ * (t ^ 2 * quadForm (A₀ + α • A₁) v) := by
      rw [quadForm_smul, inv_pow, Real.sq_sqrt hst.le, quadForm_add_smul hH x v t, hHx, hvH,
        mul_zero, add_zero, zero_add]
    rw [quadForm_add_matrix, quadForm_smul_matrix, htfeas.1] at h0
    have hx0 : quadForm (A₀ + α • A₁) x = quadForm A₀ x + α * 1 := by
      rw [quadForm_add_matrix, quadForm_smul_matrix, hx.1]
    have hle : 0 ≤ (s t)⁻¹ * (t ^ 2 * quadForm (A₀ + α • A₁) v) := by linarith [sub_nonneg.mpr ht]
    exact nonneg_of_mul_nonneg_right hle (inv_pos.mpr hst)
  obtain ⟨r, hr, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hmin_ev
  exact nonneg_of_mul_nonneg_right (hb ⟨half_pos hr, half_lt_self hr⟩)
    (sq_pos_of_pos (half_pos hr))

private lemma qq2_second_order_pos_beta {A₀ A₁ A₂ : Matrix n n ℝ}
    (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    {x : EuclideanSpace ℝ n} (hx : x ∈ qq2FeasibleSet A₁ A₂) (hq2 : quadForm A₂ x = 1)
    (hmin : IsLocalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) x)
    (hlicq : (qq2Program A₀ A₁ A₂).HasLICQ x) {μ lam : Fin 1 → ℝ}
    (hkkt : (qq2Program A₀ A₁ A₂).IsKKTPoint x μ lam)
    {v : EuclideanSpace ℝ n} (hv1 : v.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 0)
    (hv2 : v.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp = 0) :
    0 ≤ v.ofLp ⬝ᵥ (A₀ + (-(μ 0)) • A₁ + (lam 0) • A₂) *ᵥ v.ofLp := by
  let P := qq2Program A₀ A₁ A₂
  let Peq : NonlinearProgram (EuclideanSpace ℝ n) (Fin 2) Empty :=
    ⟨quadForm A₀, ![fun y ↦ quadForm A₁ y - 1, fun y ↦ quadForm A₂ y - 1], isEmptyElim⟩
  have hPeq_feas : Peq.IsFeasible x := ⟨fun k ↦ by
    fin_cases k
    · change quadForm A₁ x - 1 = 0; linarith [hx.1]
    · change quadForm A₂ x - 1 = 0; linarith [hq2], isEmptyElim⟩
  have hPeq_sub : Peq.feasibleSet ⊆ qq2FeasibleSet A₁ A₂ := fun y hy ↦
    ⟨sub_eq_zero.mp (hy.1 0), (sub_eq_zero.mp (hy.1 1)).le⟩
  have hPeq_min : IsLocalMinOn Peq.obj Peq.feasibleSet x :=
    hmin.filter_mono (nhdsWithin_mono x hPeq_sub)
  have hf0 : fderiv ℝ (Peq.eqCon 0) x = fderiv ℝ (P.eqCon 0) x := rfl
  have hf1 : fderiv ℝ (Peq.eqCon 1) x = -fderiv ℝ (P.ineqCon 0) x := by
    have hfn : Peq.eqCon 1 = fun y ↦ -(P.ineqCon 0 y) := by ext y; simp [Peq, P]
    rw [hfn, fderiv_fun_neg]
  have hPeq_licq : Peq.HasLICQ x := by
    rw [Peq.hasLICQ_iff_forall_sum_eq_zero x]
    intro μ' _ _ hsum'
    rw [Fin.sum_univ_two, hf0, hf1, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hsum'
    have hact : (0 : Fin 1) ∈ P.activeSet x :=
      (qq2Program_mem_activeSet_iff A₀ A₁ A₂ x 0).mpr hq2
    have hres := (P.hasLICQ_iff_forall_sum_eq_zero x).1 hlicq
      (fun _ ↦ μ' 0) (fun _ ↦ -(μ' 1)) (fun j hj ↦ absurd (by fin_cases j; exact hact) hj)
      (by simpa [smul_neg, ← sub_eq_add_neg] using hsum')
    have hm0 : μ' 0 = 0 := congr_fun hres.1 0
    have hm1 : -μ' 1 = 0 := congr_fun hres.2 0
    refine ⟨funext fun k ↦ ?_, funext isEmptyElim⟩
    fin_cases k
    · exact hm0
    · change μ' 1 = 0; linarith
  have hPeq_kkt : Peq.IsKKTPoint x ![μ 0, -lam 0] isEmptyElim := by
    refine ⟨hPeq_feas, isEmptyElim, isEmptyElim, ?_⟩
    have hstat := hkkt.stationarity
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.sum_singleton]
      at hstat
    rw [Fin.sum_univ_two, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, hf0, hf1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, smul_neg, neg_neg]
    change fderiv ℝ P.obj x - (μ 0 • fderiv ℝ (P.eqCon 0) x + lam 0 • fderiv ℝ (P.ineqCon 0) x) = 0
    rw [← hstat]; abel
  have hv_ker : v ∈ Peq.activeKernel x := by
    rw [Peq.mem_activeKernel_iff]
    refine ⟨fun k ↦ ?_, fun j _ ↦ isEmptyElim j⟩
    fin_cases k
    · change fderiv ℝ (Peq.eqCon 0) x v = 0
      rw [hf0, fderiv_qq2Program_eqCon hA₁, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        toDual_toLp_eval, hv1, mul_zero]
    · change fderiv ℝ (Peq.eqCon 1) x v = 0
      rw [hf1, neg_apply, fderiv_qq2Program_ineqCon hA₂, neg_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, toDual_toLp_eval, hv2, mul_zero, neg_zero, neg_zero]
  have hsec := Peq.lagrangianSecondDeriv_nonneg_of_isLocalMinOn_hasLICQ hPeq_min
    (contDiff_quadForm 2 A₀).contDiffAt
    (fun k ↦ by fin_cases k <;> exact ((contDiff_quadForm 2 _).sub contDiff_const).contDiffAt)
    hPeq_licq hPeq_kkt hv_ker
  let α : ℝ := -(μ 0); let β : ℝ := lam 0
  have hsymm : (A₀ + α • A₁ + β • A₂).IsSymm := (hA₀.add (hA₁.smul α)).add (hA₂.smul β)
  have hL : ∀ y, Peq.lagrangian y ![μ 0, -lam 0] isEmptyElim =
      quadForm (A₀ + α • A₁ + β • A₂) y - (α + β) := fun y ↦ by
    simp only [NonlinearProgram.lagrangian_apply, Peq, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, quadForm_add_matrix,
      quadForm_smul_matrix, α, β]
    ring
  have hfd : (fun y ↦ fderiv ℝ (fun z ↦ Peq.lagrangian z ![μ 0, -lam 0] isEmptyElim) y) =
      fderiv ℝ (quadForm (A₀ + α • A₁ + β • A₂)) := by
    ext y w
    rw [show (fun z ↦ Peq.lagrangian z ![μ 0, -lam 0] isEmptyElim) =
      fun z ↦ quadForm (A₀ + α • A₁ + β • A₂) z - (α + β) from funext hL,
      ((hasFDerivAt_quadForm hsymm y).sub_const (α + β)).fderiv,
      (hasFDerivAt_quadForm hsymm y).fderiv]
  rw [Peq.lagrangianSecondDeriv_apply, hfd, fderiv_fderiv_quadForm_apply hsymm] at hsec
  linarith

private lemma qq2_second_order_zero_beta {A₀ A₁ A₂ : Matrix n n ℝ}
    (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    {x : EuclideanSpace ℝ n} (hx : x ∈ qq2FeasibleSet A₁ A₂) (hq2 : quadForm A₂ x = 1)
    (hmin : IsLocalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) x)
    (hlicq : (qq2Program A₀ A₁ A₂).HasLICQ x) {α : ℝ}
    (hgrad : (A₀ + α • A₁) *ᵥ x.ofLp = 0) {v : EuclideanSpace ℝ n}
    (hv1 : v.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 0) (hv2 : v.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp ≤ 0) :
    0 ≤ v.ofLp ⬝ᵥ (A₀ + α • A₁) *ᵥ v.ofLp := by
  let P := qq2Program A₀ A₁ A₂
  rcases lt_or_eq_of_le hv2 with hv2_lt | hv2_eq
  · exact second_order_curve_beta_zero hA₀ hA₁ hA₂ hx hq2 hmin hgrad hv1 hv2_lt
  · have hact : (0 : Fin 1) ∈ P.activeSet x :=
      (qq2Program_mem_activeSet_iff A₀ A₁ A₂ x 0).mpr hq2
    have hsurj := (P.hasLICQ_iff_range_eq_top x).1 hlicq
    rw [LinearMap.range_eq_top] at hsurj
    obtain ⟨u, hu⟩ := hsurj (Sum.elim (fun _ ↦ 0) (fun _ ↦ (1 : ℝ)))
    have hu1 : u.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 0 := by
      have h0 := congr_fun hu (Sum.inl 0); change fderiv ℝ (P.eqCon 0) x u = 0 at h0
      rw [fderiv_qq2Program_eqCon hA₁, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        toDual_toLp_eval] at h0; linarith
    have hu2 : u.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp = -1 / 2 := by
      have h0 := congr_fun hu (Sum.inr ⟨0, hact⟩); change fderiv ℝ (P.ineqCon 0) x u = 1 at h0
      rw [fderiv_qq2Program_ineqCon hA₂, neg_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        toDual_toLp_eval] at h0; linarith
    have hε : ∀ ε : ℝ, 0 < ε → 0 ≤ quadForm (A₀ + α • A₁) (v + ε • u) := fun ε hε_pos ↦ by
      refine second_order_curve_beta_zero hA₀ hA₁ hA₂ hx hq2 hmin hgrad ?_ ?_
      · rw [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, smul_dotProduct, smul_eq_mul,
          hv1, hu1, mul_zero, add_zero]
      · rw [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, smul_dotProduct, smul_eq_mul,
          hv2_eq, hu2, zero_add]; linarith
    have htend : Tendsto (fun ε : ℝ ↦ quadForm (A₀ + α • A₁) (v + ε • u))
        (𝓝[>] (0 : ℝ)) (𝓝 (quadForm (A₀ + α • A₁) v)) := by
      have hcont : Continuous fun ε : ℝ ↦ quadForm (A₀ + α • A₁) (v + ε • u) :=
        (continuous_quadForm (A₀ + α • A₁)).comp
          (continuous_const.add (continuous_id.smul continuous_const))
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim := ge_of_tendsto htend
      (eventually_nhdsWithin_iff.2 (Eventually.of_forall fun ε hε_pos ↦ hε ε hε_pos))
    simpa [quadForm_apply] using hlim

/-- **Standard second-order necessary optimality condition for (QQ2)**:
if `x` is a local minimizer of `(QQ2)` with `quadForm A₂ x = 1` where LICQ holds, then there exist
multipliers `α ∈ ℝ` and `β ≥ 0` satisfying KKT stationarity and second-order nonnegativity on the
tangent cone (`vᵀ A₁ x = 0` and `vᵀ A₂ x = 0` when `β > 0`, or `vᵀ A₂ x ≤ 0` when `β = 0`). -/
theorem exists_kkt_secondOrder_of_isLocalMinOn_qq2 {A₀ A₁ A₂ : Matrix n n ℝ}
    (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    {x : EuclideanSpace ℝ n} (hx : x ∈ qq2FeasibleSet A₁ A₂) (hq2 : quadForm A₂ x = 1)
    (hmin : IsLocalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) x)
    (hlicq : (qq2Program A₀ A₁ A₂).HasLICQ x) :
    ∃ α β : ℝ, 0 ≤ β ∧ (A₀ + α • A₁ + β • A₂) *ᵥ x.ofLp = 0 ∧
      β * (quadForm A₂ x - 1) = 0 ∧
      (0 < β → ∀ v : EuclideanSpace ℝ n, v.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 0 →
        v.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp = 0 → 0 ≤ v.ofLp ⬝ᵥ (A₀ + α • A₁ + β • A₂) *ᵥ v.ofLp) ∧
      (β = 0 → ∀ v : EuclideanSpace ℝ n, v.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 0 →
        v.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp ≤ 0 → 0 ≤ v.ofLp ⬝ᵥ (A₀ + α • A₁ + β • A₂) *ᵥ v.ofLp) := by
  classical
  let P := qq2Program A₀ A₁ A₂
  have hP_feas : P.IsFeasible x := by rw [← P.mem_feasibleSet_iff, qq2Program_feasibleSet]; exact hx
  have hP_min : IsLocalMinOn P.obj P.feasibleSet x := by simpa [P] using hmin
  obtain ⟨⟨μ, lam⟩, hkkt, _⟩ := P.existsUnique_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
    hP_feas hP_min ((contDiff_quadForm 2 A₀).contDiffAt.differentiableAt (by norm_num))
    (fun _ ↦ ((contDiff_quadForm 1 A₁).sub contDiff_const).contDiffAt)
    (fun _ ↦ (contDiff_const.sub (contDiff_quadForm 1 A₂)).contDiffAt) hlicq
  let α : ℝ := -(μ 0); let β : ℝ := lam 0
  have hβ_nn : 0 ≤ β := hkkt.2.1 0
  have hcompl : β * (quadForm A₂ x - 1) = 0 := by
    have hc := hkkt.compl_slackness 0; change β * (1 - quadForm A₂ x) = 0 at hc; linarith
  have hgrad : (A₀ + α • A₁ + β • A₂) *ᵥ x.ofLp = 0 := by
    have hstat := hkkt.stationarity
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.sum_singleton,
      qq2Program_obj, (hasFDerivAt_quadForm hA₀ x).fderiv,
      fderiv_qq2Program_eqCon hA₁, fderiv_qq2Program_ineqCon hA₂] at hstat
    ext i
    let ei : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ if j = i then 1 else 0)
    have hei := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ n) ↦ L ei) hstat
    simp only [sub_apply, FunLike.coe_smul, Pi.smul_apply, neg_apply, smul_eq_mul,
      toDual_toLp_eval, zero_apply] at hei
    have hdot_eval : ∀ M : Matrix n n ℝ, ei.ofLp ⬝ᵥ (M *ᵥ x.ofLp) = (M *ᵥ x.ofLp) i := fun M ↦ by
      simp [ei, dotProduct]
    rw [hdot_eval A₀, hdot_eval A₁, hdot_eval A₂] at hei
    simp only [add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      α, β]
    linarith
  refine ⟨α, β, hβ_nn, hgrad, hcompl, fun _ v hv1 hv2 ↦ ?_, fun hβ0 v hv1 hv2 ↦ ?_⟩
  · exact qq2_second_order_pos_beta hA₀ hA₁ hA₂ hx hq2 hmin hlicq hkkt hv1 hv2
  · rw [hβ0, zero_smul, add_zero] at hgrad ⊢
    exact qq2_second_order_zero_beta hA₀ hA₁ hA₂ hx hq2 hmin hlicq hgrad hv1 hv2

/-- **Standard second-order sufficient optimality condition for (QQ2)**:
at a feasible point `x` with `quadForm A₂ x = 1`, if `α ∈ ℝ` and `β > 0` satisfy stationarity
`(A₀ + α • A₁ + β • A₂) *ᵥ x = 0` and strict positive definiteness of `A₀ + α • A₁ + β • A₂` on
nonzero vectors `v` orthogonal to `A₁ *ᵥ x` and `A₂ *ᵥ x`, then `x` is a strict local minimizer
of `(QQ2)`. -/
theorem isStrictLocalMinOn_qq2_of_ssoc {A₀ A₁ A₂ : Matrix n n ℝ}
    (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    {x : EuclideanSpace ℝ n} (hx : x ∈ qq2FeasibleSet A₁ A₂) (hq2 : quadForm A₂ x = 1)
    {α β : ℝ} (hβ : 0 < β) (hgrad : (A₀ + α • A₁ + β • A₂) *ᵥ x.ofLp = 0)
    (hssoc : ∀ v : EuclideanSpace ℝ n, v ≠ 0 →
      v.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 0 → v.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp = 0 →
      0 < v.ofLp ⬝ᵥ (A₀ + α • A₁ + β • A₂) *ᵥ v.ofLp) :
    IsStrictLocalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) x := by
  let P := qq2Program A₀ A₁ A₂; let μ : Fin 1 → ℝ := fun _ ↦ -α; let lam : Fin 1 → ℝ := fun _ ↦ β
  have hfeas : P.IsFeasible x := by rw [← P.mem_feasibleSet_iff, qq2Program_feasibleSet]; exact hx
  have hkkt : P.IsKKTPoint x μ lam := by
    refine ⟨hfeas, fun _ ↦ hβ.le, fun j ↦ ?_, ?_⟩
    · exact mul_eq_zero.mpr (Or.inr (by rw [qq2Program_ineqCon, hq2, sub_self]))
    · rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.sum_singleton,
        qq2Program_obj, (hasFDerivAt_quadForm hA₀ x).fderiv,
        fderiv_qq2Program_eqCon hA₁, fderiv_qq2Program_ineqCon hA₂]
      ext v
      have hv := congr_arg (fun u : n → ℝ ↦ v.ofLp ⬝ᵥ u) hgrad
      simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
        dotProduct_zero] at hv
      simp only [sub_apply, FunLike.coe_smul, Pi.smul_apply, neg_apply, smul_eq_mul,
        toDual_toLp_eval, zero_apply, μ, lam]
      linarith
  have hstrict : P.HasStrictComplementarity x lam := fun _ _ ↦ hβ
  have hssosc : P.HasSSOSC x μ lam := fun v hv hvne ↦ by
    have hact : (0 : Fin 1) ∈ P.activeSet x :=
      (qq2Program_mem_activeSet_iff A₀ A₁ A₂ x 0).mpr hq2
    have hmem := (P.mem_activeKernel_iff).1 hv
    have hv1 : v.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 0 := by
      have h0 := hmem.1 0
      rw [fderiv_qq2Program_eqCon hA₁, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        toDual_toLp_eval] at h0; linarith
    have hv2 : v.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp = 0 := by
      have h0 := hmem.2 0 hact
      rw [fderiv_qq2Program_ineqCon hA₂, neg_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        toDual_toLp_eval] at h0; linarith
    have hL_eq : (fun y ↦ P.lagrangian y μ lam) =
        fun y ↦ quadForm (A₀ + α • A₁ + β • A₂) y - (α + β) := by
      ext y
      simp only [NonlinearProgram.lagrangian_apply, P, qq2Program_obj, qq2Program_eqCon,
        qq2Program_ineqCon, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        quadForm_add_matrix, quadForm_smul_matrix, μ, lam]
      ring
    have hsymm : (A₀ + α • A₁ + β • A₂).IsSymm := (hA₀.add (hA₁.smul α)).add (hA₂.smul β)
    have hfd_eq : (fun y ↦ fderiv ℝ (fun z ↦ P.lagrangian z μ lam) y) =
        fderiv ℝ (quadForm (A₀ + α • A₁ + β • A₂)) := by
      ext y w
      rw [hL_eq, ((hasFDerivAt_quadForm hsymm y).sub_const (α + β)).fderiv,
        (hasFDerivAt_quadForm hsymm y).fderiv]
    rw [P.lagrangianSecondDeriv_apply, hfd_eq, fderiv_fderiv_quadForm_apply hsymm]
    exact mul_pos two_pos (hssoc v hvne hv1 hv2)
  have hres := P.isStrictLocalMinOn_of_ssosc (contDiff_quadForm 2 A₀).contDiffAt
    (fun _ ↦ ((contDiff_quadForm 2 A₁).sub contDiff_const).contDiffAt)
    (fun _ ↦ (contDiff_const.sub (contDiff_quadForm 2 A₂)).contDiffAt)
    hkkt hstrict hssosc
  simpa [P] using hres

end PolyakAndLICQ

end Papers.arxiv_2107_05816
