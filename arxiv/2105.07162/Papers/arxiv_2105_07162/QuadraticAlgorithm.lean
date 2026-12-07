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

public import PaperLib.Optimization.SelfConcordant.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2105_07162.SR1Update

import PaperLib.Optimization.SelfConcordant.MatrixBounds
import PaperLib.Optimization.SelfConcordant.Strong
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Section 3 (Part 1): Quadratic SR1 Algorithm, Linear Rate, and Secant Stability

Formalization of Algorithm 1 and Lemmas 6–8 of Haishan Ye, Dachao Lin, Zhihua Zhang, and
Xiangyu Chang, *Explicit Superlinear Convergence Rates of The SR1 Algorithm* (`arXiv:2105.07162v3`),
in Lean with standard axioms:

1. **Quadratic objective and gradient norm**: `quadraticObj`, exact Fréchet derivative, gradient,
   `Optimization.hessianMat`, strict convexity, global minimizer characterization, and equivalence
   between `quadGradNorm` and `Optimization.newtonDecrement`.
2. **Algorithm 1 (`SR1` for quadratic minimization)**: general-`G₀` recurrence `quadSR1Step`,
   `quadSR1StateFrom`, `quadSR1IterFrom`, `quadSR1MatFrom`, `quadSR1DirFrom`, together with the
   `G₀ = L • 1` specialization `quadSR1Iter`, `quadSR1Mat`, `quadSR1Dir`.
3. **Linear rate and one-step contraction**: one-step and iterated `quadGradNorm` bounds under
   `A ≤ G ≤ η • A` (Lemma 7), and global linear convergence `μ • 1 ≤ A ≤ L • 1` (Lemma 6).
4. **Linear independence and exact secant stability**: secant equations `A *ᵥ u_i = G_k *ᵥ u_i`
   for `i < k` and linear independence of active directions (Lemma 8).

## Main declarations

- `Papers.arxiv_2105_07162.quadraticObj`, `Papers.arxiv_2105_07162.quadGradNorm`.
- `Papers.arxiv_2105_07162.quadSR1Step`, `Papers.arxiv_2105_07162.quadSR1StateFrom`,
  `Papers.arxiv_2105_07162.quadSR1IterFrom`, `Papers.arxiv_2105_07162.quadSR1MatFrom`,
  `Papers.arxiv_2105_07162.quadSR1DirFrom`, `Papers.arxiv_2105_07162.quadSR1Iter`,
  `Papers.arxiv_2105_07162.quadSR1Mat`, `Papers.arxiv_2105_07162.quadSR1Dir`.
- `Papers.arxiv_2105_07162.quadGradNorm_step_le`,
  `Papers.arxiv_2105_07162.quadSR1Mat_sandwich_and_quadGradNorm_le`,
  `Papers.arxiv_2105_07162.quadSR1_lemma8`.

## Source correspondence

Read against `sr1.tex` (`arXiv:2105.07162v3`):

- Section 3 (``, ``): `quadraticObj`, `gradient_quadraticObj`,
  `hessianMat_quadraticObj`, `strictConvexOn_quadraticObj`, `isMinOn_quadraticObj_iff`,
  `quadGradNorm`, `quadGradNorm_eq_newtonDecrement`, `quadGradNorm_eq_zero_iff`.
- Algorithm 1 (``): `quadSR1Step`, `quadSR1StateFrom`, `quadSR1IterFrom`,
  `quadSR1MatFrom`, `quadSR1DirFrom`, `quadSR1Iter`, `quadSR1Mat`, `quadSR1Dir`.
- Lemma 6 (``): `quadSR1Mat_sandwich_and_quadGradNorm_le`.
- Lemma 7 (``): `quadGradNorm_step_le`, `quadGradNorm_step_le_sub_one`.
- Lemma 8 (``, ``): `quadSR1MatFrom_mulVec_dir_of_lt`,
  `linearIndependent_quadSR1DirFrom`, `quadSR1_lemma8`.
-/

@[expose] public section

namespace Papers.arxiv_2105_07162

open scoped Matrix MatrixOrder InnerProductSpace RealInnerProductSpace

/-! ### 1. Quadratic Objective, Calculus API, and Gradient Norm -/

section QuadraticObjective

variable {ι : Type*} [Fintype ι]

/-- Quadratic objective `f(x) = (1 / 2) * xᵀ A x - ⟪b, x⟫` on `EuclideanSpace ℝ ι`. -/
noncomputable def quadraticObj (A : Matrix ι ι ℝ) (b x : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)) - ⟪b, x⟫_ℝ

theorem quadraticObj_def (A : Matrix ι ι ℝ) (b x : EuclideanSpace ℝ ι) :
    quadraticObj A b x = (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)) - ⟪b, x⟫_ℝ := rfl

private lemma quadraticObj_eq_add_neg (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) :
    quadraticObj A b = fun x : EuclideanSpace ℝ ι ↦
      (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)) + ⟪-b, x⟫_ℝ + 0 := by
  ext x; simp [quadraticObj_def, sub_eq_add_neg]

private noncomputable def quadCLM (A : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (A *ᵥ x.ofLp)
      map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun r x ↦ by ext i; simp [Matrix.mulVec_smul] }

private lemma inner_quadCLM (A : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    ⟪u, quadCLM A v⟫_ℝ = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl

private lemma inner_quadCLM_symm {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (u v : EuclideanSpace ℝ ι) : ⟪u, quadCLM A v⟫_ℝ = ⟪v, quadCLM A u⟫_ℝ := by
  rw [inner_quadCLM, inner_quadCLM]
  conv_lhs => rw [Matrix.dotProduct_mulVec, ← hA.eq, Matrix.vecMul_transpose, dotProduct_comm]

/-- `quadraticObj A b` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_quadraticObj (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) :
    ContDiff ℝ ⊤ (quadraticObj A b) := by
  have heq : quadraticObj A b =
      fun x : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ⟪x, quadCLM A x⟫_ℝ - ⟪b, x⟫_ℝ := by
    ext x; rw [quadraticObj_def, inner_quadCLM]
  rw [heq]
  exact (contDiff_const.mul (contDiff_id.inner ℝ (quadCLM A).contDiff)).sub
    (contDiff_const.inner ℝ contDiff_id)

/-- Exact Fréchet derivative of `quadraticObj A b` when `A.IsSymm`. -/
theorem hasFDerivAt_quadraticObj {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (b x : EuclideanSpace ℝ ι) :
    HasFDerivAt (quadraticObj A b) (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
      (WithLp.toLp 2 (A *ᵥ x.ofLp - b.ofLp))) x := by
  have heq : quadraticObj A b =
      fun y : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ⟪y, quadCLM A y⟫_ℝ - ⟪b, y⟫_ℝ := by
    ext y; rw [quadraticObj_def, inner_quadCLM]
  rw [heq]
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ ⟪y, quadCLM A y⟫_ℝ)
      (2 • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (quadCLM A x)) x := by
    refine ((hasFDerivAt_id x).inner ℝ (quadCLM A).hasFDerivAt).congr_fderiv ?_
    ext v
    simp only [fderivInnerCLM_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, id_eq, smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
      InnerProductSpace.toDual_apply_apply]
    rw [inner_quadCLM_symm hA x v, real_inner_comm v (quadCLM A x)]; ring
  refine ((h1.const_mul (1 / 2 : ℝ)).sub
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) b).hasFDerivAt).congr_fderiv ?_
  ext v
  simp only [sub_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
    InnerProductSpace.toDual_apply_apply]
  change (1 / 2 : ℝ) * (2 * ⟪quadCLM A x, v⟫_ℝ) - ⟪b, v⟫_ℝ = ⟪quadCLM A x - b, v⟫_ℝ
  rw [inner_sub_left]; ring

/-- Exact gradient of `quadraticObj A b` when `A.IsSymm`: `∇f(x) = A *ᵥ x - b`. -/
@[simp, grind =]
theorem gradient_quadraticObj {A : Matrix ι ι ℝ} (hA : A.IsSymm) (b x : EuclideanSpace ℝ ι) :
    gradient (quadraticObj A b) x = WithLp.toLp 2 (A *ᵥ x.ofLp - b.ofLp) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).injective (by
    rw [toDual_gradient, (hasFDerivAt_quadraticObj hA b x).fderiv])

/-- Exact coordinate gradient `(∇f(x)).ofLp = A *ᵥ x.ofLp - b.ofLp` when `A.IsSymm`. -/
theorem gradient_quadraticObj_ofLp {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (b x : EuclideanSpace ℝ ι) :
    (gradient (quadraticObj A b) x).ofLp = A *ᵥ x.ofLp - b.ofLp := by
  simp [gradient_quadraticObj hA]

/-- Difference of gradients along a step `x - y`: `∇f(x) - ∇f(y) = A *ᵥ (x - y)`. -/
theorem gradient_quadraticObj_sub {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (b x y : EuclideanSpace ℝ ι) :
    (gradient (quadraticObj A b) x).ofLp - (gradient (quadraticObj A b) y).ofLp =
      A *ᵥ (x - y).ofLp := by
  simp [gradient_quadraticObj_ofLp hA, WithLp.ofLp_sub, Matrix.mulVec_sub]

/-- Exact Hessian matrix of `quadraticObj A b` is `A` when `A.IsSymm`. -/
@[simp, grind =]
theorem hessianMat_quadraticObj [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (b x : EuclideanSpace ℝ ι) :
    Optimization.hessianMat (quadraticObj A b) x = A := by
  rw [quadraticObj_eq_add_neg]; exact Optimization.hessianMat_quadratic_one_div hA (-b) 0 x

/-- `quadraticObj A b` is strictly convex on `Set.univ` whenever `A.PosDef`. -/
theorem strictConvexOn_quadraticObj {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ ι) :
    StrictConvexOn ℝ Set.univ (quadraticObj A b) := by
  rw [quadraticObj_eq_add_neg]; exact Optimization.strictConvexOn_quadratic_of_posDef hA (-b) 0

/-- Exact quadratic Taylor identity for `quadraticObj A b` when `A.IsSymm`. -/
theorem quadraticObj_sub_eq {A : Matrix ι ι ℝ} (hA : A.IsSymm) (b x y : EuclideanSpace ℝ ι) :
    quadraticObj A b y - quadraticObj A b x =
      (1 / 2 : ℝ) * ((y - x).ofLp ⬝ᵥ (A *ᵥ (y - x).ofLp)) +
        ⟪gradient (quadraticObj A b) x, y - x⟫_ℝ := by
  have h1 : (y - x).ofLp ⬝ᵥ (A *ᵥ (y - x).ofLp) =
      y.ofLp ⬝ᵥ (A *ᵥ y.ofLp) + x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) -
        2 * (x.ofLp ⬝ᵥ (A *ᵥ y.ofLp)) := by
    rw [WithLp.ofLp_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    have hxy : y.ofLp ⬝ᵥ (A *ᵥ x.ofLp) = x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]
    linarith
  have h2 : ⟪gradient (quadraticObj A b) x, y - x⟫_ℝ =
      x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) - x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) -
        (⟪b, y⟫_ℝ - ⟪b, x⟫_ℝ) := by
    rw [gradient_quadraticObj hA, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      WithLp.ofLp_sub, WithLp.ofLp_toLp, dotProduct_comm, sub_dotProduct,
      dotProduct_sub, dotProduct_sub]
    have hb : b.ofLp ⬝ᵥ y.ofLp = ⟪b, y⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    have hbx : b.ofLp ⬝ᵥ x.ofLp = ⟪b, x⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    have hxy : (A *ᵥ x.ofLp) ⬝ᵥ y.ofLp = x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq,
        dotProduct_comm]
    have hxx : (A *ᵥ x.ofLp) ⬝ᵥ x.ofLp = x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := dotProduct_comm _ _
    rw [hb, hbx, hxy, hxx]
  rw [quadraticObj_def, quadraticObj_def, h1, h2]; ring

/-- For `A.PosDef`, `IsMinOn (quadraticObj A b) Set.univ x ↔ gradient (quadraticObj A b) x = 0`. -/
theorem isMinOn_quadraticObj_iff_gradient_eq_zero {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (b x : EuclideanSpace ℝ ι) :
    IsMinOn (quadraticObj A b) Set.univ x ↔ gradient (quadraticObj A b) x = 0 := by
  have hSymm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  refine ⟨fun hmin ↦ ?_, fun hgrad y _ ↦ ?_⟩
  · have hloc : IsLocalMin (quadraticObj A b) x :=
      hmin.isLocalMin (Filter.mem_of_superset Filter.univ_mem fun _ _ ↦ Set.mem_univ _)
    have hfd : fderiv ℝ (quadraticObj A b) x = 0 := hloc.fderiv_eq_zero
    rw [(hasFDerivAt_quadraticObj hSymm b x).fderiv] at hfd
    rw [gradient_quadraticObj hSymm]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).injective (by rw [hfd, map_zero])
  · have hdiff := quadraticObj_sub_eq hSymm b x y
    rw [hgrad, inner_zero_left, add_zero] at hdiff
    have hnn : 0 ≤ (1 / 2 : ℝ) * ((y - x).ofLp ⬝ᵥ (A *ᵥ (y - x).ofLp)) :=
      mul_nonneg (by norm_num) (by simpa using hA.posSemidef.dotProduct_mulVec_nonneg (y - x).ofLp)
    change quadraticObj A b x ≤ quadraticObj A b y
    linarith

variable [DecidableEq ι]

/-- For `A.PosDef`, `gradient (quadraticObj A b) x = 0 ↔ x = WithLp.toLp 2 (A⁻¹ *ᵥ b.ofLp)`. -/
theorem gradient_quadraticObj_eq_zero_iff {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (b x : EuclideanSpace ℝ ι) :
    gradient (quadraticObj A b) x = 0 ↔ x = WithLp.toLp 2 (A⁻¹ *ᵥ b.ofLp) := by
  have hSymm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  rw [gradient_quadraticObj hSymm]
  constructor
  · intro h0
    have hvec : A *ᵥ x.ofLp = b.ofLp := sub_eq_zero.mp (congrArg WithLp.ofLp h0)
    apply WithLp.ofLp_injective
    calc
      x.ofLp = (A⁻¹ * A) *ᵥ x.ofLp := by rw [Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
      _ = A⁻¹ *ᵥ b.ofLp := by rw [← Matrix.mulVec_mulVec, hvec]
  · rintro rfl
    apply WithLp.ofLp_injective
    simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet]

/-- Global minimizer characterization: for `A.PosDef`,
`IsMinOn (quadraticObj A b) Set.univ x ↔ x = WithLp.toLp 2 (A⁻¹ *ᵥ b.ofLp)`. -/
theorem isMinOn_quadraticObj_iff {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (b x : EuclideanSpace ℝ ι) :
    IsMinOn (quadraticObj A b) Set.univ x ↔ x = WithLp.toLp 2 (A⁻¹ *ᵥ b.ofLp) :=
  (isMinOn_quadraticObj_iff_gradient_eq_zero hA b x).trans
    (gradient_quadraticObj_eq_zero_iff hA b x)

/-- Quadratic gradient norm `λ_f(x) = √(∇f(x)ᵀ A⁻¹ ∇f(x))`. -/
noncomputable def quadGradNorm (A : Matrix ι ι ℝ) (b x : EuclideanSpace ℝ ι) : ℝ :=
  matrixNorm A⁻¹ (gradient (quadraticObj A b) x).ofLp

theorem quadGradNorm_def (A : Matrix ι ι ℝ) (b x : EuclideanSpace ℝ ι) :
    quadGradNorm A b x = matrixNorm A⁻¹ (gradient (quadraticObj A b) x).ofLp := rfl

theorem quadGradNorm_nonneg (A : Matrix ι ι ℝ) (b x : EuclideanSpace ℝ ι) :
    0 ≤ quadGradNorm A b x :=
  matrixNorm_nonneg _ _

/-- Equivalence with `Optimization.newtonDecrement` when `A.IsSymm`. -/
theorem quadGradNorm_eq_newtonDecrement {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (b x : EuclideanSpace ℝ ι) :
    quadGradNorm A b x = Optimization.newtonDecrement (quadraticObj A b) x := by
  rw [quadGradNorm_def, matrixNorm_def, Optimization.newtonDecrement_def,
    Optimization.hessianDualNorm_def, hessianMat_quadraticObj hA]

/-- When `A.PosDef`, `quadGradNorm A b x = 0 ↔ gradient (quadraticObj A b) x = 0`. -/
theorem quadGradNorm_eq_zero_iff {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (b x : EuclideanSpace ℝ ι) :
    quadGradNorm A b x = 0 ↔ gradient (quadraticObj A b) x = 0 := by
  rw [quadGradNorm_def, matrixNorm_eq_zero_iff hA.inv]
  exact ⟨fun h ↦ WithLp.ofLp_injective 2 h, congrArg WithLp.ofLp⟩

/-- When `A.PosDef`, `quadGradNorm A b x = 0 ↔ IsMinOn (quadraticObj A b) Set.univ x`. -/
theorem quadGradNorm_eq_zero_iff_isMinOn {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (b x : EuclideanSpace ℝ ι) :
    quadGradNorm A b x = 0 ↔ IsMinOn (quadraticObj A b) Set.univ x :=
  (quadGradNorm_eq_zero_iff hA b x).trans (isMinOn_quadraticObj_iff_gradient_eq_zero hA b x).symm

end QuadraticObjective

/-! ### 2. Vanilla SR1 Iteration for Quadratic Minimization -/

section QuadraticSR1Iteration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single step `(x, G) ↦ (x - G⁻¹ ∇f(x), sr1Update A G (x' - x))` of the quadratic SR1
iteration. -/
noncomputable def quadSR1Step (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (p : EuclideanSpace ℝ ι × Matrix ι ι ℝ) : EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  let u : EuclideanSpace ℝ ι := -WithLp.toLp 2 (p.2⁻¹ *ᵥ (gradient (quadraticObj A b) p.1).ofLp)
  (p.1 + u, sr1Update A p.2 u.ofLp)

theorem quadSR1Step_def (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (p : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    quadSR1Step A b p =
      (p.1 - WithLp.toLp 2 (p.2⁻¹ *ᵥ (gradient (quadraticObj A b) p.1).ofLp),
        sr1Update A p.2
          (-WithLp.toLp 2 (p.2⁻¹ *ᵥ (gradient (quadraticObj A b) p.1).ofLp)).ofLp) := by
  simp [quadSR1Step, sub_eq_add_neg]

/-- `k`-th iterate pair `(x_k, G_k)` of the quadratic SR1 iteration started from `(x₀, G₀)`. -/
noncomputable def quadSR1StateFrom (A : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι)
    (G₀ : Matrix ι ι ℝ) (k : ℕ) : EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  (quadSR1Step A b)^[k] (x₀, G₀)

/-- `k`-th iterate `x_k` of the quadratic SR1 iteration started from `(x₀, G₀)`. -/
noncomputable def quadSR1IterFrom (A : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι)
    (G₀ : Matrix ι ι ℝ) (k : ℕ) : EuclideanSpace ℝ ι :=
  (quadSR1StateFrom A b x₀ G₀ k).1

/-- `k`-th Hessian approximation `G_k` of the quadratic SR1 iteration started from `(x₀, G₀)`. -/
noncomputable def quadSR1MatFrom (A : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι)
    (G₀ : Matrix ι ι ℝ) (k : ℕ) : Matrix ι ι ℝ :=
  (quadSR1StateFrom A b x₀ G₀ k).2

/-- `k`-th update direction `u_k = x_{k+1} - x_k` of the quadratic SR1 iteration started from
`(x₀, G₀)`. -/
noncomputable def quadSR1DirFrom (A : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι)
    (G₀ : Matrix ι ι ℝ) (k : ℕ) : EuclideanSpace ℝ ι :=
  quadSR1IterFrom A b x₀ G₀ (k + 1) - quadSR1IterFrom A b x₀ G₀ k

@[simp, grind =]
theorem quadSR1IterFrom_zero (A : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι) (G₀ : Matrix ι ι ℝ) :
    quadSR1IterFrom A b x₀ G₀ 0 = x₀ := rfl

@[simp, grind =]
theorem quadSR1MatFrom_zero (A : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι) (G₀ : Matrix ι ι ℝ) :
    quadSR1MatFrom A b x₀ G₀ 0 = G₀ := rfl

@[simp, grind =]
theorem quadSR1IterFrom_succ (A : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι)
    (G₀ : Matrix ι ι ℝ) (k : ℕ) :
    quadSR1IterFrom A b x₀ G₀ (k + 1) =
      quadSR1IterFrom A b x₀ G₀ k -
        WithLp.toLp 2 ((quadSR1MatFrom A b x₀ G₀ k)⁻¹ *ᵥ
          (gradient (quadraticObj A b) (quadSR1IterFrom A b x₀ G₀ k)).ofLp) := by
  simp [quadSR1IterFrom, quadSR1MatFrom, quadSR1StateFrom, Function.iterate_succ_apply',
    quadSR1Step_def]

theorem quadSR1DirFrom_def (A : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι)
    (G₀ : Matrix ι ι ℝ) (k : ℕ) :
    quadSR1DirFrom A b x₀ G₀ k =
      quadSR1IterFrom A b x₀ G₀ (k + 1) - quadSR1IterFrom A b x₀ G₀ k := rfl

@[simp, grind =]
theorem quadSR1DirFrom_eq_neg_inv_mulVec (A : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι)
    (G₀ : Matrix ι ι ℝ) (k : ℕ) :
    quadSR1DirFrom A b x₀ G₀ k =
      -WithLp.toLp 2 ((quadSR1MatFrom A b x₀ G₀ k)⁻¹ *ᵥ
        (gradient (quadraticObj A b) (quadSR1IterFrom A b x₀ G₀ k)).ofLp) := by
  simp [quadSR1DirFrom_def]

@[simp, grind =]
theorem quadSR1MatFrom_succ (A : Matrix ι ι ℝ) (b x₀ : EuclideanSpace ℝ ι)
    (G₀ : Matrix ι ι ℝ) (k : ℕ) :
    quadSR1MatFrom A b x₀ G₀ (k + 1) =
      sr1Update A (quadSR1MatFrom A b x₀ G₀ k) (quadSR1DirFrom A b x₀ G₀ k).ofLp := by
  simp [quadSR1MatFrom, quadSR1IterFrom, quadSR1StateFrom, Function.iterate_succ_apply',
    quadSR1Step_def, quadSR1DirFrom_eq_neg_inv_mulVec]

/-- Quadratic SR1 iterate `x_k` with standard initialization `G₀ = L • 1`. -/
noncomputable def quadSR1Iter (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (L : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) : EuclideanSpace ℝ ι :=
  quadSR1IterFrom A b x₀ (L • 1) k

/-- Quadratic SR1 Hessian approximation `G_k` with standard initialization `G₀ = L • 1`. -/
noncomputable def quadSR1Mat (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (L : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) : Matrix ι ι ℝ :=
  quadSR1MatFrom A b x₀ (L • 1) k

/-- Quadratic SR1 update direction `u_k` with standard initialization `G₀ = L • 1`. -/
noncomputable def quadSR1Dir (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (L : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) : EuclideanSpace ℝ ι :=
  quadSR1DirFrom A b x₀ (L • 1) k

theorem quadSR1Iter_def (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (L : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    quadSR1Iter A b L x₀ k = quadSR1IterFrom A b x₀ (L • 1) k := rfl

theorem quadSR1Mat_def (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (L : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    quadSR1Mat A b L x₀ k = quadSR1MatFrom A b x₀ (L • 1) k := rfl

theorem quadSR1Dir_def (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (L : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    quadSR1Dir A b L x₀ k = quadSR1DirFrom A b x₀ (L • 1) k := rfl

/-- When `A ≤ G₀`, `A ≤ G_k` holds for every step `k`. -/
theorem le_quadSR1MatFrom {A G₀ : Matrix ι ι ℝ} (hAG₀ : A ≤ G₀)
    (b x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    A ≤ quadSR1MatFrom A b x₀ G₀ k := by
  induction k with
  | zero => simpa using hAG₀
  | succ k ih => simpa using le_sr1Update ih (quadSR1DirFrom A b x₀ G₀ k).ofLp

/-- When `A ≤ G₀`, the Hessian approximations are non-increasing: `G_{k+1} ≤ G_k`. -/
theorem quadSR1MatFrom_succ_le {A G₀ : Matrix ι ι ℝ} (hAG₀ : A ≤ G₀)
    (b x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    quadSR1MatFrom A b x₀ G₀ (k + 1) ≤ quadSR1MatFrom A b x₀ G₀ k := by
  simpa using sr1Update_le (le_quadSR1MatFrom hAG₀ b x₀ k) (quadSR1DirFrom A b x₀ G₀ k).ofLp

/-- Monotonicity along the sequence: if `j ≤ k` and `A ≤ G₀`, then `G_k ≤ G_j`. -/
theorem quadSR1MatFrom_antitone {A G₀ : Matrix ι ι ℝ} (hAG₀ : A ≤ G₀)
    (b x₀ : EuclideanSpace ℝ ι) {j k : ℕ} (hjk : j ≤ k) :
    quadSR1MatFrom A b x₀ G₀ k ≤ quadSR1MatFrom A b x₀ G₀ j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact (quadSR1MatFrom_succ_le hAG₀ b x₀ (j + d)).trans (ih (by omega))

/-- When `A.PosDef` and `A ≤ G₀`, every `G_k` is positive definite. -/
theorem posDef_quadSR1MatFrom {A G₀ : Matrix ι ι ℝ} (hA : A.PosDef) (hAG₀ : A ≤ G₀)
    (b x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    (quadSR1MatFrom A b x₀ G₀ k).PosDef :=
  posDef_of_le hA (le_quadSR1MatFrom hAG₀ b x₀ k)

/-- Step equation `G_k *ᵥ u_k = -∇f(x_k)` when `G_k.PosDef`. -/
theorem quadSR1MatFrom_mulVec_dir {A G₀ : Matrix ι ι ℝ} (hA : A.PosDef) (hAG₀ : A ≤ G₀)
    (b x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    quadSR1MatFrom A b x₀ G₀ k *ᵥ (quadSR1DirFrom A b x₀ G₀ k).ofLp =
      -(gradient (quadraticObj A b) (quadSR1IterFrom A b x₀ G₀ k)).ofLp := by
  have hGk := posDef_quadSR1MatFrom hA hAG₀ b x₀ k
  have hdet : IsUnit (quadSR1MatFrom A b x₀ G₀ k).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hGk.isUnit
  rw [quadSR1DirFrom_eq_neg_inv_mulVec, WithLp.ofLp_neg, WithLp.ofLp_toLp, Matrix.mulVec_neg,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Residual identity `(G_k - A) *ᵥ u_k = -∇f(x_{k+1})` under `A.PosDef` and `A ≤ G₀`. -/
theorem quadSR1MatFrom_sub_mulVec_dir {A G₀ : Matrix ι ι ℝ} (hA : A.PosDef) (hAG₀ : A ≤ G₀)
    (b x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    (quadSR1MatFrom A b x₀ G₀ k - A) *ᵥ (quadSR1DirFrom A b x₀ G₀ k).ofLp =
      -(gradient (quadraticObj A b) (quadSR1IterFrom A b x₀ G₀ (k + 1))).ofLp := by
  have hSymm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  rw [Matrix.sub_mulVec, quadSR1MatFrom_mulVec_dir hA hAG₀ b x₀ k, quadSR1DirFrom_def,
    ← gradient_quadraticObj_sub hSymm b (quadSR1IterFrom A b x₀ G₀ (k + 1))
      (quadSR1IterFrom A b x₀ G₀ k)]
  abel

end QuadraticSR1Iteration

/-! ### 3. One-Step Gradient-Norm Contraction and Global Linear Rate -/

private lemma posDef_one {ι : Type*} [Finite ι] [DecidableEq ι] : (1 : Matrix ι ι ℝ).PosDef := by
  cases nonempty_fintype ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  rw [star_trivial, Matrix.one_mulVec]
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

section LinearAndOneStep

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma quadGradNorm_step_le_of_inv_sub_le {A G : Matrix ι ι ℝ} {β : ℝ}
    (hA : A.PosDef) (hAG : A ≤ G) (hβ : 0 ≤ β) (hupper : A⁻¹ - G⁻¹ ≤ β • A⁻¹)
    (b x : EuclideanSpace ℝ ι) :
    quadGradNorm A b (x - WithLp.toLp 2 (G⁻¹ *ᵥ (gradient (quadraticObj A b) x).ofLp)) ≤
      β * quadGradNorm A b x := by
  have hSymm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hG : G.PosDef := posDef_of_le hA hAG
  let x1 : EuclideanSpace ℝ ι :=
    x - WithLp.toLp 2 (G⁻¹ *ᵥ (gradient (quadraticObj A b) x).ofLp)
  let g : ι → ℝ := (gradient (quadraticObj A b) x).ofLp
  let g1 : ι → ℝ := (gradient (quadraticObj A b) x1).ofLp
  let H : Matrix ι ι ℝ := A⁻¹ - G⁻¹
  have hH_symm : H.IsSymm :=
    (Matrix.isHermitian_iff_isSymm.mp hA.inv.isHermitian).sub
      (Matrix.isHermitian_iff_isSymm.mp hG.inv.isHermitian)
  have hGinv_le : G⁻¹ ≤ A⁻¹ := by
    have h1 := (inv_le_smul_inv_of_le_smul hA zero_lt_one (by simpa using hAG)).2
    rwa [one_smul] at h1
  have hH_lower : (0 : ℝ) • A⁻¹ ≤ H := by
    rw [zero_smul, Matrix.le_iff, sub_zero]
    exact Matrix.le_iff.mp hGinv_le
  have hA_inv_inv : (A⁻¹)⁻¹ = A :=
    Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul A hA_det)
  have hsandwich := hA.inv.mul_inv_mul_le hH_symm hH_lower hupper
  have hmax : max |(0 : ℝ)| |β| = β := by
    rw [abs_zero, abs_of_nonneg hβ, max_eq_right hβ]
  rw [hA_inv_inv, hmax] at hsandwich
  have hg1_eq : g1 = A *ᵥ (H *ᵥ g) := by
    have hsub := gradient_quadraticObj_sub hSymm b x1 x
    have hxsub : (x1 - x).ofLp = -(G⁻¹ *ᵥ g) := by simp [x1, g]
    dsimp only [g1, g, H] at hsub ⊢
    rw [hxsub, Matrix.mulVec_neg] at hsub
    rw [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv A hA_det, Matrix.one_mulVec]
    have hsub' := sub_eq_iff_eq_add.mp hsub
    dsimp only [g] at hsub'
    rw [hsub']; abel
  have hcancel : A⁻¹ *ᵥ (A *ᵥ (H *ᵥ g)) = H *ᵥ g := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA_det, Matrix.one_mulVec]
  have hquad_eq : g1 ⬝ᵥ (A⁻¹ *ᵥ g1) = g ⬝ᵥ ((H * A * H) *ᵥ g) := by
    rw [hg1_eq, hcancel, Matrix.mul_assoc, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hH_symm.eq, dotProduct_comm, Matrix.mulVec_mulVec]
  have hquad_le : g1 ⬝ᵥ (A⁻¹ *ᵥ g1) ≤ β ^ 2 * (g ⬝ᵥ (A⁻¹ *ᵥ g)) := by
    rw [hquad_eq]
    simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
      Matrix.dotProduct_mulVec_le_of_loewner hsandwich g
  rw [quadGradNorm_def, quadGradNorm_def, matrixNorm_def, matrixNorm_def]
  calc
    Real.sqrt (g1 ⬝ᵥ (A⁻¹ *ᵥ g1))
      ≤ Real.sqrt (β ^ 2 * (g ⬝ᵥ (A⁻¹ *ᵥ g))) := Real.sqrt_le_sqrt hquad_le
    _ = β * Real.sqrt (g ⬝ᵥ (A⁻¹ *ᵥ g)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hβ]

/-- One-step contraction under `A ≤ G ≤ η • A` (`1 ≤ η`) for the quadratic quasi-Newton step
`x' = x - G⁻¹ ∇f(x)`. -/
theorem quadGradNorm_step_le {A G : Matrix ι ι ℝ} {η : ℝ} (hA : A.PosDef)
    (hAG : A ≤ G) (hGη : G ≤ η • A) (hη : 1 ≤ η) (b x : EuclideanSpace ℝ ι) :
    quadGradNorm A b (x - WithLp.toLp 2 (G⁻¹ *ᵥ (gradient (quadraticObj A b) x).ofLp)) ≤
      (1 - 1 / η) * quadGradNorm A b x := by
  have hG : G.PosDef := posDef_of_le hA hAG
  have hη_pos : 0 < η := lt_of_lt_of_le zero_lt_one hη
  have h1η_nn : 0 ≤ 1 - 1 / η := sub_nonneg.mpr ((div_le_one hη_pos).mpr hη)
  have hupper : A⁻¹ - G⁻¹ ≤ (1 - 1 / η) • A⁻¹ := by
    have hAinv_le : A⁻¹ ≤ η • G⁻¹ := (inv_le_smul_inv_of_le_smul hG hη_pos hGη).2
    have hscaled := smul_le_smul_of_nonneg_left hAinv_le (one_div_nonneg.mpr hη_pos.le)
    rw [smul_smul, one_div_mul_cancel hη_pos.ne', one_smul] at hscaled
    rw [sub_smul, one_smul]
    exact sub_le_sub_left hscaled A⁻¹
  exact quadGradNorm_step_le_of_inv_sub_le hA hAG h1η_nn hupper b x

/-- Relaxed one-step bound `quadGradNorm A b x' ≤ (η - 1) * quadGradNorm A b x` under
`A ≤ G ≤ η • A` and `1 ≤ η`. -/
theorem quadGradNorm_step_le_sub_one {A G : Matrix ι ι ℝ} {η : ℝ} (hA : A.PosDef)
    (hAG : A ≤ G) (hGη : G ≤ η • A) (hη : 1 ≤ η) (b x : EuclideanSpace ℝ ι) :
    quadGradNorm A b (x - WithLp.toLp 2 (G⁻¹ *ᵥ (gradient (quadraticObj A b) x).ofLp)) ≤
      (η - 1) * quadGradNorm A b x := by
  have hη_pos : 0 < η := lt_of_lt_of_le zero_lt_one hη
  have hcoef : 1 - 1 / η ≤ η - 1 := by
    rw [sub_le_iff_le_add]
    have hmul : 1 * η ≤ (η - 1 + 1 / η) * η := by
      rw [one_mul, add_mul, div_mul_cancel₀ 1 hη_pos.ne']
      nlinarith [sq_nonneg (η - 1)]
    exact le_of_mul_le_mul_right hmul hη_pos
  exact (quadGradNorm_step_le hA hAG hGη hη b x).trans
    (mul_le_mul_of_nonneg_right hcoef (quadGradNorm_nonneg A b x))

/-- One-step `(1 - 1 / η)` contraction along `quadSR1IterFrom` when `G_k ≤ η • A`. -/
theorem quadGradNorm_quadSR1IterFrom_succ_le {A G₀ : Matrix ι ι ℝ} {b x₀ : EuclideanSpace ℝ ι}
    {k : ℕ} {η : ℝ} (hA : A.PosDef) (hAG₀ : A ≤ G₀)
    (hGη : quadSR1MatFrom A b x₀ G₀ k ≤ η • A) (hη : 1 ≤ η) :
    quadGradNorm A b (quadSR1IterFrom A b x₀ G₀ (k + 1)) ≤
      (1 - 1 / η) * quadGradNorm A b (quadSR1IterFrom A b x₀ G₀ k) := by
  rw [quadSR1IterFrom_succ]
  exact quadGradNorm_step_le hA (le_quadSR1MatFrom hAG₀ b x₀ k) hGη hη b _

/-- One-step `(η - 1)` bound along `quadSR1IterFrom` when `G_k ≤ η • A`. -/
theorem quadGradNorm_quadSR1IterFrom_succ_le_sub_one {A G₀ : Matrix ι ι ℝ}
    {b x₀ : EuclideanSpace ℝ ι} {k : ℕ} {η : ℝ} (hA : A.PosDef) (hAG₀ : A ≤ G₀)
    (hGη : quadSR1MatFrom A b x₀ G₀ k ≤ η • A) (hη : 1 ≤ η) :
    quadGradNorm A b (quadSR1IterFrom A b x₀ G₀ (k + 1)) ≤
      (η - 1) * quadGradNorm A b (quadSR1IterFrom A b x₀ G₀ k) := by
  rw [quadSR1IterFrom_succ]
  exact quadGradNorm_step_le_sub_one hA (le_quadSR1MatFrom hAG₀ b x₀ k) hGη hη b _

/-- Non-expansion of `quadGradNorm` across each step of `quadSR1IterFrom` under `A.PosDef` and
`A ≤ G₀`. -/
theorem quadGradNorm_quadSR1IterFrom_succ_le_self {A G₀ : Matrix ι ι ℝ} (hA : A.PosDef)
    (hAG₀ : A ≤ G₀) (b x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    quadGradNorm A b (quadSR1IterFrom A b x₀ G₀ (k + 1)) ≤
      quadGradNorm A b (quadSR1IterFrom A b x₀ G₀ k) := by
  have hAG_k := le_quadSR1MatFrom hAG₀ b x₀ k
  have hGk := posDef_of_le hA hAG_k
  have hupper : A⁻¹ - (quadSR1MatFrom A b x₀ G₀ k)⁻¹ ≤ (1 : ℝ) • A⁻¹ := by
    rw [one_smul, Matrix.le_iff, sub_sub_cancel]
    exact hGk.inv.posSemidef
  rw [quadSR1IterFrom_succ]
  simpa using quadGradNorm_step_le_of_inv_sub_le hA hAG_k zero_le_one hupper b _

/-- Monotone bound `quadGradNorm A b x_k ≤ quadGradNorm A b x₀` for all `k` under `A.PosDef` and
`A ≤ G₀`. -/
theorem quadGradNorm_quadSR1IterFrom_le_zero {A G₀ : Matrix ι ι ℝ} (hA : A.PosDef)
    (hAG₀ : A ≤ G₀) (b x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    quadGradNorm A b (quadSR1IterFrom A b x₀ G₀ k) ≤ quadGradNorm A b x₀ := by
  induction k with
  | zero => simp
  | succ k ih => exact (quadGradNorm_quadSR1IterFrom_succ_le_self hA hAG₀ b x₀ k).trans ih

omit [Fintype ι] in
private lemma le_and_posDef_of_sandwich [Finite ι] [Nonempty ι] {A : Matrix ι ι ℝ} {μ L : ℝ}
    (hμ : 0 < μ) (hμA : μ • (1 : Matrix ι ι ℝ) ≤ A) (hAL : A ≤ L • (1 : Matrix ι ι ℝ)) :
    μ ≤ L ∧ 0 < L ∧ A.PosDef ∧ L • (1 : Matrix ι ι ℝ) ≤ conditionNumber μ L • A := by
  cases nonempty_fintype ι
  have hA : A.PosDef := posDef_of_le (posDef_one.smul hμ) hμA
  let i₀ : ι := Classical.arbitrary ι
  let e₀ : ι → ℝ := Pi.single i₀ 1
  have he₀ : e₀ ⬝ᵥ ((1 : Matrix ι ι ℝ) *ᵥ e₀) = 1 := by
    simp [e₀]
  have hμL : μ ≤ L := by
    have hq := Matrix.dotProduct_mulVec_le_of_loewner (hμA.trans hAL) e₀
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, he₀, mul_one] at hq
    exact hq
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hupper : L • (1 : Matrix ι ι ℝ) ≤ conditionNumber μ L • A := by
    have hscaled := smul_le_smul_of_nonneg_left hμA (div_nonneg hL.le hμ.le)
    rwa [smul_smul, div_mul_cancel₀ L hμ.ne', ← conditionNumber_def] at hscaled
  exact ⟨hμL, hL, hA, hupper⟩

/-- Loewner sandwich `A ≤ G_k ≤ (L / μ) • A` and global linear gradient-norm convergence
`quadGradNorm A b x_k ≤ (1 - μ / L) ^ k * quadGradNorm A b x₀` under `μ • 1 ≤ A ≤ L • 1`. -/
theorem quadSR1Mat_sandwich_and_quadGradNorm_le [Nonempty ι] {A : Matrix ι ι ℝ} {μ L : ℝ}
    (hμ : 0 < μ) (hμA : μ • (1 : Matrix ι ι ℝ) ≤ A) (hAL : A ≤ L • (1 : Matrix ι ι ℝ))
    (b x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    A ≤ quadSR1Mat A b L x₀ k ∧
      quadSR1Mat A b L x₀ k ≤ conditionNumber μ L • A ∧
      quadGradNorm A b (quadSR1Iter A b L x₀ k) ≤
        (1 - μ / L) ^ k * quadGradNorm A b x₀ := by
  obtain ⟨hμL, hL, hA, hG₀_upper⟩ := le_and_posDef_of_sandwich hμ hμA hAL
  have hsandwich : ∀ j : ℕ, quadSR1Mat A b L x₀ j ≤ conditionNumber μ L • A := fun j ↦
    (quadSR1MatFrom_antitone hAL b x₀ (Nat.zero_le j)).trans hG₀_upper
  have h1κ : 1 ≤ conditionNumber μ L := one_le_conditionNumber hμ hμL
  have hrate_nn : 0 ≤ 1 - μ / L := sub_nonneg.mpr ((div_le_one hL).mpr hμL)
  refine ⟨le_quadSR1MatFrom hAL b x₀ k, hsandwich k, ?_⟩
  induction k with
  | zero => simp [quadSR1Iter_def]
  | succ k ih =>
    have hstep := quadGradNorm_quadSR1IterFrom_succ_le hA hAL (hsandwich k) h1κ
    rw [conditionNumber_def, one_div_div, ← quadSR1Iter_def, ← quadSR1Iter_def] at hstep
    calc
      quadGradNorm A b (quadSR1Iter A b L x₀ (k + 1))
        ≤ (1 - μ / L) * quadGradNorm A b (quadSR1Iter A b L x₀ k) := hstep
      _ ≤ (1 - μ / L) * ((1 - μ / L) ^ k * quadGradNorm A b x₀) :=
        mul_le_mul_of_nonneg_left ih hrate_nn
      _ = (1 - μ / L) ^ (k + 1) * quadGradNorm A b x₀ := by rw [← mul_assoc, ← pow_succ']

end LinearAndOneStep

/-! ### 4. Secant Stability and Linear Independence of Active Update Directions -/

section SecantAndLinearIndependence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Residual annihilation along all earlier update directions: when `A ≤ G₀` and `i < k`,
`(G_k - A) *ᵥ u_i = 0`. -/
theorem quadSR1MatFrom_sub_mulVec_dir_of_lt {A G₀ : Matrix ι ι ℝ} (hAG₀ : A ≤ G₀)
    (b x₀ : EuclideanSpace ℝ ι) {i k : ℕ} (hik : i < k) :
    (quadSR1MatFrom A b x₀ G₀ k - A) *ᵥ (quadSR1DirFrom A b x₀ G₀ i).ofLp = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hik)
  induction d with
  | zero =>
    rw [Nat.add_zero, quadSR1MatFrom_succ]
    exact sr1Update_sub_mulVec_self (le_quadSR1MatFrom hAG₀ b x₀ i) _
  | succ d ih =>
    rw [Nat.add_succ, quadSR1MatFrom_succ]
    have hAG_m := le_quadSR1MatFrom hAG₀ b x₀ (i.succ + d)
    have hSymm := Matrix.isHermitian_iff_isSymm.mp (Matrix.le_iff.mp hAG_m).isHermitian
    exact sr1Update_sub_mulVec_of_sub_mulVec_eq_zero hSymm _ (ih (by omega))

/-- Exact secant stability along all earlier update directions: when `A ≤ G₀` and `i < k`,
`A *ᵥ u_i = G_k *ᵥ u_i`. -/
theorem quadSR1MatFrom_mulVec_dir_of_lt {A G₀ : Matrix ι ι ℝ} (hAG₀ : A ≤ G₀)
    (b x₀ : EuclideanSpace ℝ ι) {i k : ℕ} (hik : i < k) :
    A *ᵥ (quadSR1DirFrom A b x₀ G₀ i).ofLp =
      quadSR1MatFrom A b x₀ G₀ k *ᵥ (quadSR1DirFrom A b x₀ G₀ i).ofLp := by
  have h := quadSR1MatFrom_sub_mulVec_dir_of_lt hAG₀ b x₀ hik
  rw [Matrix.sub_mulVec, sub_eq_zero] at h
  exact h.symm

/-- Active update directions `u₀, …, u_k` with strictly positive SR1 denominators
`0 < u_iᵀ (G_i - A) u_i` are linearly independent over `ℝ`. -/
theorem linearIndependent_quadSR1DirFrom {A G₀ : Matrix ι ι ℝ} (hAG₀ : A ≤ G₀)
    {b x₀ : EuclideanSpace ℝ ι} {k : ℕ}
    (hpos : ∀ i : Fin (k + 1),
      0 < (quadSR1DirFrom A b x₀ G₀ i).ofLp ⬝ᵥ
        ((quadSR1MatFrom A b x₀ G₀ i - A) *ᵥ (quadSR1DirFrom A b x₀ G₀ i).ofLp)) :
    LinearIndependent ℝ (fun i : Fin (k + 1) ↦ quadSR1DirFrom A b x₀ G₀ i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra! hne
  obtain ⟨i₀, hi₀⟩ := hne
  let S : Finset (Fin (k + 1)) := Finset.univ.filter (fun i ↦ c i ≠ 0)
  have hS_ne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  let m : Fin (k + 1) := S.max' hS_ne
  have hm_mem : m ∈ S := S.max'_mem hS_ne
  have hcm : c m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
  let Rm : Matrix ι ι ℝ := quadSR1MatFrom A b x₀ G₀ m - A
  have hsum_zero : ∑ i : Fin (k + 1), c i • (Rm *ᵥ (quadSR1DirFrom A b x₀ G₀ i).ofLp) = 0 := by
    have hlp : (∑ i : Fin (k + 1), c i • quadSR1DirFrom A b x₀ G₀ i).ofLp = 0 :=
      congrArg WithLp.ofLp hc
    have hmul : Rm *ᵥ (∑ i : Fin (k + 1), c i • quadSR1DirFrom A b x₀ G₀ i).ofLp = 0 := by
      rw [hlp, Matrix.mulVec_zero]
    simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul]
      using hmul
  have hsingle : (∑ i : Fin (k + 1), c i • (Rm *ᵥ (quadSR1DirFrom A b x₀ G₀ i).ofLp)) =
      c m • (Rm *ᵥ (quadSR1DirFrom A b x₀ G₀ m).ofLp) := by
    refine Finset.sum_eq_single m (fun i _ him ↦ ?_) (fun hm ↦ absurd (Finset.mem_univ m) hm)
    rcases lt_or_gt_of_ne him with hlt | hgt
    · rw [quadSR1MatFrom_sub_mulVec_dir_of_lt hAG₀ b x₀ hlt, smul_zero]
    · have hci : c i = 0 := by
        by_contra hci
        exact not_le_of_gt hgt (S.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩))
      rw [hci, zero_smul]
  rw [hsingle, smul_eq_zero] at hsum_zero
  have hRm_zero : Rm *ᵥ (quadSR1DirFrom A b x₀ G₀ m).ofLp = 0 :=
    hsum_zero.resolve_left hcm
  have hm_pos := hpos m
  dsimp only [Rm] at hRm_zero
  rw [hRm_zero, dotProduct_zero] at hm_pos
  exact lt_irrefl 0 hm_pos

/-- Combined linear independence of `u₀, …, u_k` and secant equations `A *ᵥ u_i = G_k *ᵥ u_i`
(`i < k`) under `A ≤ G₀`. -/
theorem quadSR1_lemma8 {A G₀ : Matrix ι ι ℝ} (hAG₀ : A ≤ G₀)
    {b x₀ : EuclideanSpace ℝ ι} {k : ℕ}
    (hpos : ∀ i : Fin (k + 1),
      0 < (quadSR1DirFrom A b x₀ G₀ i).ofLp ⬝ᵥ
        ((quadSR1MatFrom A b x₀ G₀ i - A) *ᵥ (quadSR1DirFrom A b x₀ G₀ i).ofLp)) :
    LinearIndependent ℝ (fun i : Fin (k + 1) ↦ quadSR1DirFrom A b x₀ G₀ i) ∧
      ∀ i < k, A *ᵥ (quadSR1DirFrom A b x₀ G₀ i).ofLp =
        quadSR1MatFrom A b x₀ G₀ k *ᵥ (quadSR1DirFrom A b x₀ G₀ i).ofLp :=
  ⟨linearIndependent_quadSR1DirFrom hAG₀ hpos,
    fun _ hi ↦ quadSR1MatFrom_mulVec_dir_of_lt hAG₀ b x₀ hi⟩

/-- Specialization of `quadSR1_lemma8` to `quadSR1Dir` and `quadSR1Mat` under `A ≤ L • 1`. -/
theorem quadSR1_lemma8_iter {A : Matrix ι ι ℝ} {L : ℝ} (hAL : A ≤ L • (1 : Matrix ι ι ℝ))
    {b x₀ : EuclideanSpace ℝ ι} {k : ℕ}
    (hpos : ∀ i : Fin (k + 1),
      0 < (quadSR1Dir A b L x₀ i).ofLp ⬝ᵥ
        ((quadSR1Mat A b L x₀ i - A) *ᵥ (quadSR1Dir A b L x₀ i).ofLp)) :
    LinearIndependent ℝ (fun i : Fin (k + 1) ↦ quadSR1Dir A b L x₀ i) ∧
      ∀ i < k, A *ᵥ (quadSR1Dir A b L x₀ i).ofLp =
        quadSR1Mat A b L x₀ k *ᵥ (quadSR1Dir A b L x₀ i).ofLp :=
  quadSR1_lemma8 hAL hpos

end SecantAndLinearIndependence

end Papers.arxiv_2105_07162
