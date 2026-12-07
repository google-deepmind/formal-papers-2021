module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youhei Akimoto, "Saddle Point Optimization
   with Approximate Minimization Oracle", arXiv:2103.15985 (v2),
   https://arxiv.org/abs/2103.15985, DOI: https://doi.org/10.1145/3449639.3459266. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_15985.Calculus
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Matrix Analysis and Quadratic Exactness

This module establishes the Schur-complement, weighted-norm, interaction-matrix, and quadratic
exactness results for Youhei Akimoto, *Saddle Point Optimization with Approximate Minimization
Oracle* (`arXiv:2103.15985v2`), building on `Papers.arxiv_2103_15985.Calculus`:

1. Positive definiteness of Schur-complement matrices `G_{x,x}`, `G_{y,y}`, weighted matrix
   norms via `CFC.sqrt`, and non-negativity/vanishing of the local and global exact
   suboptimality errors `suboptErrorOn` / `suboptError` (`G`) and quadratic approximation
   `approxSuboptError` (`\tilde{G}`).
2. Core matrix identities for the normalized interaction matrix (`interactionMatrix_alt_eq`,
   `interactionMatrix_transpose_eq`) and skew-block norm bounds (`block_F_norm_sq_le`,
   `oracle_input_norm_sq_le`) used in the convergence proofs.
3. Exact equality `G(x, y) = \tilde{G}(x, y)` (`quadSaddle_suboptError_eq_approxSuboptError`)
   for strongly convex–concave quadratic functions `quadSaddle`.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2103_15985

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace

public section

/-! ### Section 3: Schur Complements, Weighted Norms, and Suboptimality Error -/

/-- Positive definiteness of the Schur-complement matrix `G_{x,x}` (`gecco.tex:296`). -/
theorem schurGXX_posDef {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hHxx : (hessXX f p).PosDef) (hHyy : (-hessYY f p).PosDef)
    (hSym : (hessXY f p)ᵀ = hessYX f p) :
    (schurGXX f p.1 p.2).PosDef := by
  rw [schurGXX_def, ← hSym]
  have hinv : (-hessYY f p)⁻¹.PosSemidef := hHyy.posSemidef.inv
  have hconj : (hessXY f p * (-hessYY f p)⁻¹ * (hessXY f p)ᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      hinv.mul_mul_conjTranspose_same (hessXY f p)
  exact hHxx.add_posSemidef hconj

/-- Positive definiteness of the Schur-complement matrix `G_{y,y}` (`gecco.tex:297`). -/
theorem schurGYY_posDef {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hHxx : (hessXX f p).PosDef) (hHyy : (-hessYY f p).PosDef)
    (hSym : (hessXY f p)ᵀ = hessYX f p) :
    (schurGYY f p.1 p.2).PosDef := by
  rw [schurGYY_def]
  have hSym' : (hessYX f p)ᵀ = hessXY f p := by rw [← hSym, transpose_transpose]
  rw [← hSym']
  have hinv : (hessXX f p)⁻¹.PosSemidef := hHxx.posSemidef.inv
  have hconj : (hessYX f p * (hessXX f p)⁻¹ * (hessYX f p)ᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      hinv.mul_mul_conjTranspose_same (hessYX f p)
  exact hHyy.add_posSemidef hconj

private lemma dotProduct_mulVec_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (Aᵀ *ᵥ u) := by
  rw [dotProduct_mulVec, dotProduct_comm _ v, ← mulVec_transpose]

private lemma sqrt_transpose {ℓ : ℕ} (A : Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    (CFC.sqrt A)ᵀ = CFC.sqrt A := by
  simpa [IsSelfAdjoint, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    (CFC.sqrt_nonneg A).isSelfAdjoint

/-- The squared `A`-norm equals the squared Euclidean norm after applying `CFC.sqrt A`. -/
theorem matrixNormSq_eq_norm_sqrt_sq {ℓ : ℕ}
    {A : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hA : A.PosSemidef) (z : EuclideanSpace ℝ (Fin ℓ)) :
    matrixNormSq A z = ‖WithLp.toLp 2 (CFC.sqrt A *ᵥ z.ofLp)‖ ^ 2 := by
  have hsq : CFC.sqrt A * CFC.sqrt A = A :=
    CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hA)
  rw [matrixNormSq_def, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  change z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) = (CFC.sqrt A *ᵥ z.ofLp) ⬝ᵥ (CFC.sqrt A *ᵥ z.ofLp)
  rw [dotProduct_mulVec_transpose (CFC.sqrt A) (CFC.sqrt A *ᵥ z.ofLp) z.ofLp, sqrt_transpose,
    Matrix.mulVec_mulVec, hsq]

/-- The `A`-norm equals the Euclidean norm of `CFC.sqrt A *ᵥ z`. -/
theorem matrixNorm_eq_norm_sqrt {ℓ : ℕ}
    {A : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hA : A.PosSemidef) (z : EuclideanSpace ℝ (Fin ℓ)) :
    matrixNorm A z = ‖WithLp.toLp 2 (CFC.sqrt A *ᵥ z.ofLp)‖ := by
  rw [matrixNorm_def, matrixNormSq_eq_norm_sqrt_sq hA, Real.sqrt_sq (norm_nonneg _)]

/-- Non-negativity of `matrixNormSq A z` for positive semidefinite `A`. -/
theorem matrixNormSq_nonneg {ℓ : ℕ}
    {A : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hA : A.PosSemidef) (z : EuclideanSpace ℝ (Fin ℓ)) :
    0 ≤ matrixNormSq A z := by
  simpa [matrixNormSq_def] using hA.dotProduct_mulVec_nonneg z.ofLp

/-- Positivity of `matrixNormSq A z` for positive definite `A` and `z ≠ 0`. -/
theorem matrixNormSq_pos {ℓ : ℕ}
    {A : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hA : A.PosDef) {z : EuclideanSpace ℝ (Fin ℓ)} (hz : z ≠ 0) :
    0 < matrixNormSq A z := by
  have hof : z.ofLp ≠ 0 := fun h => hz (by ext i; exact congrFun h i)
  simpa [matrixNormSq_def] using hA.dotProduct_mulVec_pos hof

/-- For positive definite `A`, `matrixNormSq A z = 0 ↔ z = 0`. -/
theorem matrixNormSq_eq_zero_iff {ℓ : ℕ}
    {A : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hA : A.PosDef) (z : EuclideanSpace ℝ (Fin ℓ)) :
    matrixNormSq A z = 0 ↔ z = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hz
    exact ne_of_gt (matrixNormSq_pos hA hz) h
  · rintro rfl
    exact matrixNormSq_zero A

/-- Non-negativity of `matrixNorm A z`. -/
theorem matrixNorm_nonneg {ℓ : ℕ}
    (A : Matrix (Fin ℓ) (Fin ℓ) ℝ) (z : EuclideanSpace ℝ (Fin ℓ)) :
    0 ≤ matrixNorm A z := by
  rw [matrixNorm_def]
  exact Real.sqrt_nonneg _

/-- Squaring `matrixNorm A z` recovers `matrixNormSq A z` for positive semidefinite `A`. -/
theorem matrixNorm_sq {ℓ : ℕ}
    {A : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hA : A.PosSemidef) (z : EuclideanSpace ℝ (Fin ℓ)) :
    matrixNorm A z ^ 2 = matrixNormSq A z := by
  rw [matrixNorm_def, Real.sq_sqrt (matrixNormSq_nonneg hA z)]

/-- Positivity of `matrixNorm A z` for positive definite `A` and `z ≠ 0`. -/
theorem matrixNorm_pos {ℓ : ℕ}
    {A : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hA : A.PosDef) {z : EuclideanSpace ℝ (Fin ℓ)} (hz : z ≠ 0) :
    0 < matrixNorm A z := by
  rw [matrixNorm_def]
  exact Real.sqrt_pos.mpr (matrixNormSq_pos hA hz)

/-- For positive definite `A`, `matrixNorm A z = 0 ↔ z = 0`. -/
theorem matrixNorm_eq_zero_iff {ℓ : ℕ}
    {A : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hA : A.PosDef) (z : EuclideanSpace ℝ (Fin ℓ)) :
    matrixNorm A z = 0 ↔ z = 0 := by
  rw [matrixNorm_def, Real.sqrt_eq_zero (matrixNormSq_nonneg hA.posSemidef z),
    matrixNormSq_eq_zero_iff hA]

/-- Non-negativity of the quadratic approximate suboptimality error `\tilde{G}` (`gecco.tex:307`).
-/
theorem approxSuboptError_nonneg {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)}
    (hGxx : (schurGXX f xStar yStar).PosDef) (hGyy : (schurGYY f xStar yStar).PosDef)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ approxSuboptError f xStar yStar x y := by
  rw [approxSuboptError_def]
  have hx := matrixNormSq_nonneg hGxx.posSemidef (x - xStar)
  have hy := matrixNormSq_nonneg hGyy.posSemidef (y - yStar)
  linarith

/-- Vanishing of `\tilde{G}(x, y)` characterizes the saddle point `(x*, y*)` (`gecco.tex:307`). -/
theorem approxSuboptError_eq_zero_iff {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)}
    (hGxx : (schurGXX f xStar yStar).PosDef) (hGyy : (schurGYY f xStar yStar).PosDef)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    approxSuboptError f xStar yStar x y = 0 ↔ x = xStar ∧ y = yStar := by
  rw [approxSuboptError_def]
  have hx := matrixNormSq_nonneg hGxx.posSemidef (x - xStar)
  have hy := matrixNormSq_nonneg hGyy.posSemidef (y - yStar)
  refine ⟨fun h => ?_, ?_⟩
  · have hx0 : matrixNormSq (schurGXX f xStar yStar) (x - xStar) = 0 := by linarith
    have hy0 : matrixNormSq (schurGYY f xStar yStar) (y - yStar) = 0 := by linarith
    exact ⟨sub_eq_zero.mp ((matrixNormSq_eq_zero_iff hGxx _).mp hx0),
      sub_eq_zero.mp ((matrixNormSq_eq_zero_iff hGyy _).mp hy0)⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Non-negativity of the local suboptimality error `suboptErrorOn Ex Ey f x y` on `Ex × Ey`
around a saddle point `(x*, y*) ∈ Ex × Ey` (`gecco.tex:281-284`). -/
theorem suboptErrorOn_nonneg {m n : ℕ}
    {Ex : Set (EuclideanSpace ℝ (Fin m))} {Ey : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : xStar ∈ Ex) (hyStar : yStar ∈ Ey)
    (hsadX : ∀ x' ∈ Ex, f (xStar, yStar) ≤ f (x', yStar))
    (hsadY : ∀ y' ∈ Ey, f (xStar, y') ≤ f (xStar, yStar))
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Ex) (hy : y ∈ Ey)
    (hBddY : BddAbove ((fun y' => f (x, y')) '' Ey))
    (hBddX : BddBelow ((fun x' => f (x', y)) '' Ex)) :
    0 ≤ suboptErrorOn Ex Ey f x y := by
  rw [suboptErrorOn_def]
  have hsup := le_csSup hBddY ⟨yStar, hyStar, rfl⟩
  have hinf := csInf_le hBddX ⟨xStar, hxStar, rfl⟩
  linarith [hsadX x hx, hsadY y hy]

/-- Vanishing of the local suboptimality error `suboptErrorOn Ex Ey f x y` on `Ex × Ey`
characterizes a strict saddle point `(x*, y*) ∈ Ex × Ey` (`gecco.tex:281-284`). -/
theorem suboptErrorOn_eq_zero_iff {m n : ℕ}
    {Ex : Set (EuclideanSpace ℝ (Fin m))} {Ey : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : xStar ∈ Ex) (hyStar : yStar ∈ Ey)
    (hsadX : ∀ x' ∈ Ex, x' ≠ xStar → f (xStar, yStar) < f (x', yStar))
    (hsadY : ∀ y' ∈ Ey, y' ≠ yStar → f (xStar, y') < f (xStar, yStar))
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Ex) (hy : y ∈ Ey)
    (hBddY : BddAbove ((fun y' => f (x, y')) '' Ey))
    (hBddX : BddBelow ((fun x' => f (x', y)) '' Ex)) :
    suboptErrorOn Ex Ey f x y = 0 ↔ x = xStar ∧ y = yStar := by
  have hleX : ∀ x' ∈ Ex, f (xStar, yStar) ≤ f (x', yStar) := fun x' hx' =>
    (eq_or_ne x' xStar).elim (fun h => h ▸ le_rfl) (fun h => le_of_lt (hsadX x' hx' h))
  have hleY : ∀ y' ∈ Ey, f (xStar, y') ≤ f (xStar, yStar) := fun y' hy' =>
    (eq_or_ne y' yStar).elim (fun h => h ▸ le_rfl) (fun h => le_of_lt (hsadY y' hy' h))
  refine ⟨fun h0 => ?_, ?_⟩
  · rw [suboptErrorOn_def] at h0
    have hsup := le_csSup hBddY ⟨yStar, hyStar, rfl⟩
    have hinf := csInf_le hBddX ⟨xStar, hxStar, rfl⟩
    have hx_le := hleX x hx
    have hy_le := hleY y hy
    refine ⟨by_contradiction fun hxne => ?_, by_contradiction fun hyne => ?_⟩
    · have := hsadX x hx hxne; linarith
    · have := hsadY y hy hyne; linarith
  · rintro ⟨rfl, rfl⟩
    rw [suboptErrorOn_def]
    have hsup : sSup ((fun y' => f (x, y')) '' Ey) = f (x, y) := by
      refine le_antisymm (csSup_le ⟨f (x, y), ⟨y, hyStar, rfl⟩⟩ ?_)
        (le_csSup hBddY ⟨y, hyStar, rfl⟩)
      rintro _ ⟨y', hy', rfl⟩
      exact hleY y' hy'
    have hinf : sInf ((fun x' => f (x', y)) '' Ex) = f (x, y) := by
      refine le_antisymm (csInf_le hBddX ⟨x, hxStar, rfl⟩)
        (le_csInf ⟨f (x, y), ⟨x, hxStar, rfl⟩⟩ ?_)
      rintro _ ⟨x', hx', rfl⟩
      exact hleX x' hx'
    linarith

/-- Non-negativity of the exact global suboptimality error `G(x, y)` (`gecco.tex:277`). -/
theorem suboptError_nonneg {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)}
    (hsad : IsStrictGlobalSaddlePoint f xStar yStar)
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hBddY : BddAbove ((fun y' => f (x, y')) '' Set.univ))
    (hBddX : BddBelow ((fun x' => f (x', y)) '' Set.univ)) :
    0 ≤ suboptError f x y := by
  rw [suboptError_def]
  exact suboptErrorOn_nonneg (Set.mem_univ xStar) (Set.mem_univ yStar)
    (fun x' _ => (eq_or_ne x' xStar).elim (fun h => h ▸ le_rfl) (fun h => le_of_lt (hsad.1 x' h)))
    (fun y' _ => (eq_or_ne y' yStar).elim (fun h => h ▸ le_rfl) (fun h => le_of_lt (hsad.2 y' h)))
    (Set.mem_univ x) (Set.mem_univ y) hBddY hBddX

/-- Vanishing of the exact global suboptimality error `G(x, y)` characterizes the strict global
saddle point `(x*, y*)` (`gecco.tex:277`). -/
theorem suboptError_eq_zero_iff {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)}
    (hsad : IsStrictGlobalSaddlePoint f xStar yStar)
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hBddY : BddAbove ((fun y' => f (x, y')) '' Set.univ))
    (hBddX : BddBelow ((fun x' => f (x', y)) '' Set.univ)) :
    suboptError f x y = 0 ↔ x = xStar ∧ y = yStar := by
  rw [suboptError_def]
  exact suboptErrorOn_eq_zero_iff (Set.mem_univ xStar) (Set.mem_univ yStar)
    (fun x' _ => hsad.1 x') (fun y' _ => hsad.2 y')
    (Set.mem_univ x) (Set.mem_univ y) hBddY hBddX

/-! ### Section 4: Core Matrix Identities for Convergence Proofs -/

private lemma posDef_sqrt_isUnit {ℓ : ℕ} {A : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hA : A.PosDef) :
    IsUnit (CFC.sqrt A) :=
  (CStarAlgebra.isStrictlyPositive_iff_isUnit_sqrt_and_eq_sqrt_mul_sqrt.mp
    (Matrix.isStrictlyPositive_iff_posDef.mpr hA)).1

private lemma posDef_sqrt_mul_self {ℓ : ℕ} {A : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hA : A.PosDef) :
    CFC.sqrt A * CFC.sqrt A = A :=
  CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hA.posSemidef)

private lemma neg_matrix_inv {ℓ : ℕ} {A : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hA : IsUnit A.det) :
    (-A)⁻¹ = -A⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  exact Matrix.mul_nonsing_inv A hA

/-- Alternative form of the normalized interaction matrix (`gecco.tex:405, 1964`):
`√G_{x,x} H_{x,x}⁻¹ H_{x,y} (√G_{y,y})⁻¹ = (√G_{x,x})⁻¹ H_{x,y} (-H_{y,y})⁻¹ √G_{y,y}`. -/
theorem interactionMatrix_alt_eq {m n : ℕ}
    {Hxx : Matrix (Fin m) (Fin m) ℝ} {Hyy : Matrix (Fin n) (Fin n) ℝ}
    {Hxy : Matrix (Fin m) (Fin n) ℝ} {Hyx : Matrix (Fin n) (Fin m) ℝ}
    (hHxx : Hxx.PosDef) (hHyy : (-Hyy).PosDef) (hSym : Hxyᵀ = Hyx) :
    let Gxx := Hxx + Hxy * (-Hyy)⁻¹ * Hyx
    let Gyy := (-Hyy) + Hyx * Hxx⁻¹ * Hxy
    CFC.sqrt Gxx * Hxx⁻¹ * Hxy * (CFC.sqrt Gyy)⁻¹ =
      (CFC.sqrt Gxx)⁻¹ * Hxy * (-Hyy)⁻¹ * CFC.sqrt Gyy := by
  intro Gxx Gyy
  have hGxx : Gxx.PosDef := by
    have hinv : (-Hyy)⁻¹.PosSemidef := hHyy.posSemidef.inv
    have hconj : (Hxy * (-Hyy)⁻¹ * Hyx).PosSemidef := by
      rw [← hSym]
      simpa [conjTranspose_eq_transpose_of_trivial] using hinv.mul_mul_conjTranspose_same Hxy
    exact hHxx.add_posSemidef hconj
  have hGyy : Gyy.PosDef := by
    have hinv : Hxx⁻¹.PosSemidef := hHxx.posSemidef.inv
    have hSym' : Hyxᵀ = Hxy := by rw [← hSym, transpose_transpose]
    have hconj : (Hyx * Hxx⁻¹ * Hxy).PosSemidef := by
      rw [← hSym']
      simpa [conjTranspose_eq_transpose_of_trivial] using hinv.mul_mul_conjTranspose_same Hyx
    exact hHyy.add_posSemidef hconj
  have hSx_unit : IsUnit (CFC.sqrt Gxx) := posDef_sqrt_isUnit hGxx
  have hSy_unit : IsUnit (CFC.sqrt Gyy) := posDef_sqrt_isUnit hGyy
  have hSx_sq : CFC.sqrt Gxx * CFC.sqrt Gxx = Gxx := posDef_sqrt_mul_self hGxx
  have hSy_sq : CFC.sqrt Gyy * CFC.sqrt Gyy = Gyy := posDef_sqrt_mul_self hGyy
  have hSx_det : IsUnit (CFC.sqrt Gxx).det := (isUnit_iff_isUnit_det _).mp hSx_unit
  have hSy_det : IsUnit (CFC.sqrt Gyy).det := (isUnit_iff_isUnit_det _).mp hSy_unit
  have hHxx_det : IsUnit Hxx.det := (isUnit_iff_isUnit_det _).mp hHxx.isUnit
  have hHyy_det : IsUnit (-Hyy).det := (isUnit_iff_isUnit_det _).mp hHyy.isUnit
  have hcore : Gxx * Hxx⁻¹ * Hxy = Hxy * (-Hyy)⁻¹ * Gyy := by
    dsimp [Gxx, Gyy]
    have ht1 : (Hxx + Hxy * (-Hyy)⁻¹ * Hyx) * Hxx⁻¹ * Hxy =
        Hxy + Hxy * (-Hyy)⁻¹ * (Hyx * Hxx⁻¹ * Hxy) := by
      rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_nonsing_inv _ hHxx_det, Matrix.one_mul]
      simp only [Matrix.mul_assoc]
    have ht2 : Hxy * (-Hyy)⁻¹ * (-Hyy + Hyx * Hxx⁻¹ * Hxy) =
        Hxy + Hxy * (-Hyy)⁻¹ * (Hyx * Hxx⁻¹ * Hxy) := by
      rw [Matrix.mul_add, Matrix.mul_assoc Hxy (-Hyy)⁻¹ (-Hyy),
        Matrix.nonsing_inv_mul _ hHyy_det, Matrix.mul_one]
    exact ht1.trans ht2.symm
  have hleft : CFC.sqrt Gxx * (CFC.sqrt Gxx * Hxx⁻¹ * Hxy * (CFC.sqrt Gyy)⁻¹) * CFC.sqrt Gyy =
      CFC.sqrt Gxx * ((CFC.sqrt Gxx)⁻¹ * Hxy * (-Hyy)⁻¹ * CFC.sqrt Gyy) * CFC.sqrt Gyy := by
    have hl : CFC.sqrt Gxx * (CFC.sqrt Gxx * Hxx⁻¹ * Hxy * (CFC.sqrt Gyy)⁻¹) * CFC.sqrt Gyy =
        Gxx * Hxx⁻¹ * Hxy := by
      calc
        CFC.sqrt Gxx * (CFC.sqrt Gxx * Hxx⁻¹ * Hxy * (CFC.sqrt Gyy)⁻¹) * CFC.sqrt Gyy
            = CFC.sqrt Gxx * CFC.sqrt Gxx * Hxx⁻¹ * (Hxy * (CFC.sqrt Gyy)⁻¹ * CFC.sqrt Gyy) := by
              simp only [Matrix.mul_assoc]
        _ = Gxx * Hxx⁻¹ * Hxy := by
              rw [hSx_sq, Matrix.nonsing_inv_mul_cancel_right _ _ hSy_det]
    have hr : CFC.sqrt Gxx * ((CFC.sqrt Gxx)⁻¹ * Hxy * (-Hyy)⁻¹ * CFC.sqrt Gyy) * CFC.sqrt Gyy =
        Hxy * (-Hyy)⁻¹ * Gyy := by
      calc
        CFC.sqrt Gxx * ((CFC.sqrt Gxx)⁻¹ * Hxy * (-Hyy)⁻¹ * CFC.sqrt Gyy) * CFC.sqrt Gyy
            = (CFC.sqrt Gxx * ((CFC.sqrt Gxx)⁻¹ * (Hxy * (-Hyy)⁻¹))) *
                (CFC.sqrt Gyy * CFC.sqrt Gyy) := by
              simp only [Matrix.mul_assoc]
        _ = Hxy * (-Hyy)⁻¹ * Gyy := by
              rw [Matrix.mul_nonsing_inv_cancel_left _ _ hSx_det, hSy_sq]
    exact hl.trans (hcore.trans hr.symm)
  calc
    CFC.sqrt Gxx * Hxx⁻¹ * Hxy * (CFC.sqrt Gyy)⁻¹
        = (CFC.sqrt Gxx)⁻¹ *
            ((CFC.sqrt Gxx * (CFC.sqrt Gxx * Hxx⁻¹ * Hxy * (CFC.sqrt Gyy)⁻¹) * CFC.sqrt Gyy) *
              (CFC.sqrt Gyy)⁻¹) := by
          rw [Matrix.mul_nonsing_inv_cancel_right _ _ hSy_det,
            Matrix.nonsing_inv_mul_cancel_left _ _ hSx_det]
    _ = (CFC.sqrt Gxx)⁻¹ *
          ((CFC.sqrt Gxx * ((CFC.sqrt Gxx)⁻¹ * Hxy * (-Hyy)⁻¹ * CFC.sqrt Gyy) * CFC.sqrt Gyy) *
            (CFC.sqrt Gyy)⁻¹) := by rw [hleft]
    _ = (CFC.sqrt Gxx)⁻¹ * Hxy * (-Hyy)⁻¹ * CFC.sqrt Gyy := by
          rw [Matrix.mul_nonsing_inv_cancel_right _ _ hSy_det,
            Matrix.nonsing_inv_mul_cancel_left _ _ hSx_det]

/-- Transpose of `interactionMatrix f xStar yStar` (`gecco.tex:1964-1975`). -/
theorem interactionMatrix_transpose_eq {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)}
    (hHxx : (hessXX f (xStar, yStar)).PosDef)
    (hHyy : (-hessYY f (xStar, yStar)).PosDef)
    (hSym : (hessXY f (xStar, yStar))ᵀ = hessYX f (xStar, yStar)) :
    (interactionMatrix f xStar yStar)ᵀ =
      -CFC.sqrt (schurGYY f xStar yStar) * (hessYY f (xStar, yStar))⁻¹ *
        hessYX f (xStar, yStar) * (CFC.sqrt (schurGXX f xStar yStar))⁻¹ := by
  rw [interactionMatrix_def, schurGXX_def, schurGYY_def, interactionMatrix_alt_eq hHxx hHyy hSym,
    ← schurGXX_def, ← schurGYY_def]
  simp only [transpose_mul, transpose_nonsing_inv, sqrt_transpose, hSym]
  have hHyy_T : (hessYY f (xStar, yStar))ᵀ = hessYY f (xStar, yStar) := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hHyy.isHermitian.neg
  have hunit : IsUnit (hessYY f (xStar, yStar)).det := by
    have hneg_u : IsUnit (-hessYY f (xStar, yStar)).det :=
      (isUnit_iff_isUnit_det _).mp hHyy.isUnit
    rw [Matrix.det_neg] at hneg_u
    exact isUnit_of_mul_isUnit_right hneg_u
  rw [transpose_neg, hHyy_T, neg_matrix_inv hunit]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

private lemma skew_block_norm_sq_le {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (a b : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ‖a • u + b • WithLp.toLp 2 (B *ᵥ v.ofLp)‖ ^ 2 +
      ‖a • v - b • WithLp.toLp 2 (Bᵀ *ᵥ u.ofLp)‖ ^ 2 ≤
      (a ^ 2 + b ^ 2 * ‖B‖ ^ 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  let Bv : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (B *ᵥ v.ofLp)
  let Btu : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Bᵀ *ᵥ u.ofLp)
  have hcross : ⟪u, Bv⟫ = ⟪v, Btu⟫ := by
    simp only [Bv, Btu, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [dotProduct_comm _ u.ofLp, dotProduct_comm _ v.ofLp]
    exact dotProduct_mulVec_transpose B u.ofLp v.ofLp
  have h1 : ‖a • u + b • Bv‖ ^ 2 =
      a ^ 2 * ‖u‖ ^ 2 + 2 * a * b * ⟪u, Bv⟫ + b ^ 2 * ‖Bv‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real]; ring
  have h2 : ‖a • v - b • Btu‖ ^ 2 =
      a ^ 2 * ‖v‖ ^ 2 - 2 * a * b * ⟪v, Btu⟫ + b ^ 2 * ‖Btu‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real]; ring
  have hBv : ‖Bv‖ ≤ ‖B‖ * ‖v‖ := by simpa [Bv] using Matrix.l2_opNorm_mulVec B v
  have hBtu : ‖Btu‖ ≤ ‖B‖ * ‖u‖ := by
    have hnormT : ‖Bᵀ‖ = ‖B‖ := by
      simpa [conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose B
    simpa [Btu, hnormT] using Matrix.l2_opNorm_mulVec Bᵀ u
  have hBv_sq : ‖Bv‖ ^ 2 ≤ ‖B‖ ^ 2 * ‖v‖ ^ 2 := by
    nlinarith [norm_nonneg Bv, norm_nonneg B, norm_nonneg v]
  have hBtu_sq : ‖Btu‖ ^ 2 ≤ ‖B‖ ^ 2 * ‖u‖ ^ 2 := by
    nlinarith [norm_nonneg Btu, norm_nonneg B, norm_nonneg u]
  have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
  calc
    ‖a • u + b • Bv‖ ^ 2 + ‖a • v - b • Btu‖ ^ 2
        = a ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) + b ^ 2 * (‖Bv‖ ^ 2 + ‖Btu‖ ^ 2) := by
          rw [h1, h2, hcross]; ring
    _ ≤ a ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) + b ^ 2 * (‖B‖ ^ 2 * ‖v‖ ^ 2 + ‖B‖ ^ 2 * ‖u‖ ^ 2) := by
          nlinarith
    _ = (a ^ 2 + b ^ 2 * ‖B‖ ^ 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by ring

/-- Spectral norm bound for the main iteration block matrix `F` (`gecco.tex:1966-1975`). -/
theorem block_F_norm_sq_le {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (η : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ‖(1 - η) • u - η • WithLp.toLp 2 (B *ᵥ v.ofLp)‖ ^ 2 +
      ‖(1 - η) • v + η • WithLp.toLp 2 (Bᵀ *ᵥ u.ofLp)‖ ^ 2 ≤
      ((1 - η) ^ 2 + η ^ 2 * ‖B‖ ^ 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  simpa [sub_eq_add_neg, neg_smul, neg_sq] using skew_block_norm_sq_le B (1 - η) (-η) u v

/-- Norm bound for the skew oracle-input vector `(u + B v, v - Bᵀ u)`. -/
theorem oracle_input_norm_sq_le {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ‖u + WithLp.toLp 2 (B *ᵥ v.ofLp)‖ ^ 2 +
      ‖v - WithLp.toLp 2 (Bᵀ *ᵥ u.ofLp)‖ ^ 2 ≤
      (1 + ‖B‖ ^ 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  simpa using skew_block_norm_sq_le B 1 1 u v

/-! ### Section 5: Quadratic Exactness (`gecco.tex:308-310`) -/

/-- A quadratic convex–concave saddle function
`f(x, y) = c + (1/2) (x - x*)ᵀ A (x - x*) + (x - x*)ᵀ B (y - y*) - (1/2) (y - y*)ᵀ C (y - y*)`
(`gecco.tex:308-310`). -/
@[expose] noncomputable def quadSaddle {m n : ℕ} (c : ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  c + (1 / 2 : ℝ) * ((p.1 - xStar).ofLp ⬝ᵥ (A *ᵥ (p.1 - xStar).ofLp))
    + (p.1 - xStar).ofLp ⬝ᵥ (B *ᵥ (p.2 - yStar).ofLp)
    - (1 / 2 : ℝ) * ((p.2 - yStar).ofLp ⬝ᵥ (C *ᵥ (p.2 - yStar).ofLp))

/-- Definitional unfolding lemma for `quadSaddle`. -/
lemma quadSaddle_def {m n : ℕ} (c : ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    quadSaddle c xStar yStar A B C p =
      c + (1 / 2 : ℝ) * ((p.1 - xStar).ofLp ⬝ᵥ (A *ᵥ (p.1 - xStar).ofLp))
        + (p.1 - xStar).ofLp ⬝ᵥ (B *ᵥ (p.2 - yStar).ofLp)
        - (1 / 2 : ℝ) * ((p.2 - yStar).ofLp ⬝ᵥ (C *ᵥ (p.2 - yStar).ofLp)) := rfl

private lemma hasFDerivAt_sub_const {ℓ : ℕ} (z0 z : EuclideanSpace ℝ (Fin ℓ)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin ℓ) => u - z0)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin ℓ))) z := by
  have h : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin ℓ)) - 0 :
      EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin ℓ)) := sub_zero _
  rw [← h]
  exact (hasFDerivAt_id (𝕜 := ℝ) z).sub (hasFDerivAt_const (𝕜 := ℝ) z0 z)

private lemma hasFDerivAt_quadForm {ℓ : ℕ} {M : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hM : M.IsHermitian) (z0 z : EuclideanSpace ℝ (Fin ℓ)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin ℓ) =>
        (1 / 2 : ℝ) * ((u - z0).ofLp ⬝ᵥ (M *ᵥ (u - z0).ofLp)))
      (innerSL ℝ (WithLp.toLp 2 (M *ᵥ (z - z0).ofLp))) z := by
  have hM_T : Mᵀ = M := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hM
  let T : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin ℓ) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) M
  have hT_eq : ∀ u : EuclideanSpace ℝ (Fin ℓ),
      (u - z0).ofLp ⬝ᵥ (M *ᵥ (u - z0).ofLp) = ⟪u - z0, T (u - z0)⟫ := fun u => by
    rw [Matrix.inner_toEuclideanCLM]
  have hT_symm : ∀ u v : EuclideanSpace ℝ (Fin ℓ), ⟪u, T v⟫ = ⟪T u, v⟫ := by
    intro u v
    rw [Matrix.inner_toEuclideanCLM, real_inner_comm, Matrix.inner_toEuclideanCLM]
    rw [dotProduct_mulVec_transpose M u.ofLp v.ofLp, hM_T]
  have hsub := hasFDerivAt_sub_const z0 z
  have hTsub : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin ℓ) => T (u - z0)) T z := by
    have hcomp : T.comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin ℓ))) = T :=
      ContinuousLinearMap.comp_id T
    rw [← hcomp]
    exact T.hasFDerivAt.comp z hsub
  have hhalf := (hsub.inner ℝ hTsub).const_mul (1 / 2 : ℝ)
  have heq : (fun u : EuclideanSpace ℝ (Fin ℓ) =>
      (1 / 2 : ℝ) * ((u - z0).ofLp ⬝ᵥ (M *ᵥ (u - z0).ofLp))) =
      (fun u => (1 / 2 : ℝ) * ⟪u - z0, T (u - z0)⟫) := by
    ext u; rw [hT_eq]
  rw [heq]
  have hTv : T (z - z0) = WithLp.toLp 2 (M *ᵥ (z - z0).ofLp) := by
    ext i; rw [Matrix.ofLp_toEuclideanCLM]
  have hclm : ((1 / 2 : ℝ) • ((fderivInnerCLM ℝ (z - z0, T (z - z0))).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin ℓ))).prod T))) =
      innerSL ℝ (WithLp.toLp 2 (M *ᵥ (z - z0).ofLp)) := by
    ext v
    rw [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply, smul_eq_mul,
      ← hTv, hT_symm (z - z0) v, real_inner_comm v (T (z - z0))]
    ring
  rw [← hclm]
  exact hhalf

private lemma hasFDerivAt_linear_dot {ℓ : ℕ} (a : EuclideanSpace ℝ (Fin ℓ))
    (z0 z : EuclideanSpace ℝ (Fin ℓ)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin ℓ) => (u - z0).ofLp ⬝ᵥ a.ofLp)
      (innerSL ℝ a) z := by
  have heq : (fun u : EuclideanSpace ℝ (Fin ℓ) => (u - z0).ofLp ⬝ᵥ a.ofLp) =
      (fun u => ⟪a, u - z0⟫) := by
    ext u; rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct_comm]
  rw [heq]
  have hcomp : (innerSL ℝ a).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin ℓ))) =
      innerSL ℝ a := ContinuousLinearMap.comp_id _
  rw [← hcomp]
  exact (innerSL ℝ a).hasFDerivAt.comp z (hasFDerivAt_sub_const z0 z)

/-- Partial `x`-gradient of `quadSaddle`. -/
theorem quadSaddle_gradX {m n : ℕ} (c : ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n))
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian)
    (B : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    gradX (quadSaddle c xStar yStar A B C) (x, y) =
      WithLp.toLp 2 (A *ᵥ (x - xStar).ofLp + B *ᵥ (y - yStar).ofLp) := by
  have h1 := hasFDerivAt_quadForm hA xStar x
  have h2 := hasFDerivAt_linear_dot (WithLp.toLp 2 (B *ᵥ (y - yStar).ofLp)) xStar x
  have htot : HasFDerivAt (fun x' => quadSaddle c xStar yStar A B C (x', y))
      (innerSL ℝ (WithLp.toLp 2 (A *ᵥ (x - xStar).ofLp)) +
        innerSL ℝ (WithLp.toLp 2 (B *ᵥ (y - yStar).ofLp))) x := by
    have hc1 := hasFDerivAt_const (𝕜 := ℝ) c x
    have hc2 := hasFDerivAt_const (𝕜 := ℝ)
      ((1 / 2 : ℝ) * ((y - yStar).ofLp ⬝ᵥ (C *ᵥ (y - yStar).ofLp))) x
    have hcomb := ((hc1.add h1).add h2).sub hc2
    have hd_eq : ((0 + innerSL ℝ (WithLp.toLp 2 (A *ᵥ (x - xStar).ofLp)) +
        innerSL ℝ (WithLp.toLp 2 (B *ᵥ (y - yStar).ofLp))) - 0 :
        EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) =
        innerSL ℝ (WithLp.toLp 2 (A *ᵥ (x - xStar).ofLp)) +
          innerSL ℝ (WithLp.toLp 2 (B *ᵥ (y - yStar).ofLp)) := by rw [zero_add, sub_zero]
    rw [hd_eq] at hcomb
    exact hcomb
  ext i
  rw [gradX_ofLp, htot.fderiv, add_apply]
  simp only [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    Pi.add_apply]
  simp [dotProduct]

/-- Partial `y`-gradient of `quadSaddle`. -/
theorem quadSaddle_gradY {m n : ℕ} (c : ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsHermitian)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    gradY (quadSaddle c xStar yStar A B C) (x, y) =
      WithLp.toLp 2 (Bᵀ *ᵥ (x - xStar).ofLp - C *ᵥ (y - yStar).ofLp) := by
  have h1 := hasFDerivAt_quadForm hC yStar y
  have h2 := hasFDerivAt_linear_dot (WithLp.toLp 2 (Bᵀ *ᵥ (x - xStar).ofLp)) yStar y
  have hdot : ∀ y' : EuclideanSpace ℝ (Fin n),
      (x - xStar).ofLp ⬝ᵥ (B *ᵥ (y' - yStar).ofLp) =
      (y' - yStar).ofLp ⬝ᵥ (Bᵀ *ᵥ (x - xStar).ofLp) := fun y' =>
    dotProduct_mulVec_transpose B (x - xStar).ofLp (y' - yStar).ofLp
  have htot : HasFDerivAt (fun y' => quadSaddle c xStar yStar A B C (x, y'))
      (innerSL ℝ (WithLp.toLp 2 (Bᵀ *ᵥ (x - xStar).ofLp)) -
        innerSL ℝ (WithLp.toLp 2 (C *ᵥ (y - yStar).ofLp))) y := by
    have hc1 := hasFDerivAt_const (𝕜 := ℝ)
      (c + (1 / 2 : ℝ) * ((x - xStar).ofLp ⬝ᵥ (A *ᵥ (x - xStar).ofLp))) y
    have hcomb := (hc1.add h2).sub h1
    have hd_eq : (0 + innerSL ℝ (WithLp.toLp 2 (Bᵀ *ᵥ (x - xStar).ofLp)) -
        innerSL ℝ (WithLp.toLp 2 (C *ᵥ (y - yStar).ofLp)) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) =
        innerSL ℝ (WithLp.toLp 2 (Bᵀ *ᵥ (x - xStar).ofLp)) -
          innerSL ℝ (WithLp.toLp 2 (C *ᵥ (y - yStar).ofLp)) := by rw [zero_add]
    rw [hd_eq] at hcomb
    have hfun : (fun y' => quadSaddle c xStar yStar A B C (x, y')) =
        (fun y' => c + (1 / 2 : ℝ) * ((x - xStar).ofLp ⬝ᵥ (A *ᵥ (x - xStar).ofLp)) +
          (y' - yStar).ofLp ⬝ᵥ (WithLp.toLp 2 (Bᵀ *ᵥ (x - xStar).ofLp)).ofLp -
          (1 / 2 : ℝ) * ((y' - yStar).ofLp ⬝ᵥ (C *ᵥ (y' - yStar).ofLp))) := by
      ext y'; simp only [quadSaddle_def]; rw [hdot y']
    rw [hfun]
    exact hcomb
  ext j
  rw [gradY_ofLp, htot.fderiv, sub_apply]
  simp only [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    Pi.sub_apply]
  simp [dotProduct]

private lemma fderiv_toLp_mulVec_sub {ℓ k : ℕ} (M : Matrix (Fin k) (Fin ℓ) ℝ)
    (z0 z : EuclideanSpace ℝ (Fin ℓ)) (d : EuclideanSpace ℝ (Fin k)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin ℓ) =>
        WithLp.toLp 2 (M *ᵥ (u - z0).ofLp) + d)
      ((WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((Matrix.mulVecLin M).toContinuousLinearMap.comp
          (WithLp.linearEquiv 2 ℝ (Fin ℓ →
            ℝ)).toContinuousLinearEquiv.toContinuousLinearMap)) z := by
  let L : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((Matrix.mulVecLin M).toContinuousLinearMap.comp
        (WithLp.linearEquiv 2 ℝ (Fin ℓ → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap)
  have hcomp := (L.hasFDerivAt.comp z (hasFDerivAt_sub_const z0 z)).add
    (hasFDerivAt_const (𝕜 := ℝ) d z)
  have hd_eq : L.comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin ℓ))) + 0 = L := by
    rw [ContinuousLinearMap.comp_id, add_zero]
  rw [hd_eq] at hcomp
  exact hcomp

/-- The `x,x`-Hessian of `quadSaddle` is `A`. -/
theorem quadSaddle_hessXX {m n : ℕ} (c : ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n))
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian)
    (B : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    hessXX (quadSaddle c xStar yStar A B C) p = A := by
  have hfun : (fun x' => gradX (quadSaddle c xStar yStar A B C) (x', p.2)) =
      (fun x' => WithLp.toLp 2 (A *ᵥ (x' - xStar).ofLp) +
        WithLp.toLp 2 (B *ᵥ (p.2 - yStar).ofLp)) := by
    ext x' i; rw [quadSaddle_gradX c xStar yStar hA B C]; rfl
  have hd := fderiv_toLp_mulVec_sub A xStar p.1 (WithLp.toLp 2 (B *ᵥ (p.2 - yStar).ofLp))
  ext i j; rw [hessXX_apply, hfun, hd.fderiv]; simp

/-- The `x,y`-Hessian of `quadSaddle` is `B`. -/
theorem quadSaddle_hessXY {m n : ℕ} (c : ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n))
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian)
    (B : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    hessXY (quadSaddle c xStar yStar A B C) p = B := by
  have hfun : (fun y' => gradX (quadSaddle c xStar yStar A B C) (p.1, y')) =
      (fun y' => WithLp.toLp 2 (B *ᵥ (y' - yStar).ofLp) +
        WithLp.toLp 2 (A *ᵥ (p.1 - xStar).ofLp)) := by
    ext y' i; rw [quadSaddle_gradX c xStar yStar hA B C]; simp [add_comm]
  have hd := fderiv_toLp_mulVec_sub B yStar p.2 (WithLp.toLp 2 (A *ᵥ (p.1 - xStar).ofLp))
  ext i j; rw [hessXY_apply, hfun, hd.fderiv]; simp

/-- The `y,x`-Hessian of `quadSaddle` is `Bᵀ`. -/
theorem quadSaddle_hessYX {m n : ℕ} (c : ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsHermitian)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    hessYX (quadSaddle c xStar yStar A B C) p = Bᵀ := by
  have hfun : (fun x' => gradY (quadSaddle c xStar yStar A B C) (x', p.2)) =
      (fun x' => WithLp.toLp 2 (Bᵀ *ᵥ (x' - xStar).ofLp) +
        (-WithLp.toLp 2 (C *ᵥ (p.2 - yStar).ofLp))) := by
    ext x' i; rw [quadSaddle_gradY c xStar yStar A B hC]; simp [sub_eq_add_neg]
  have hd := fderiv_toLp_mulVec_sub Bᵀ xStar p.1 (-WithLp.toLp 2 (C *ᵥ (p.2 - yStar).ofLp))
  ext i j; rw [hessYX_apply, hfun, hd.fderiv]; simp

/-- The `y,y`-Hessian of `quadSaddle` is `-C`. -/
theorem quadSaddle_hessYY {m n : ℕ} (c : ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsHermitian)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    hessYY (quadSaddle c xStar yStar A B C) p = -C := by
  have hfun : (fun y' => gradY (quadSaddle c xStar yStar A B C) (p.1, y')) =
      (fun y' => WithLp.toLp 2 ((-C) *ᵥ (y' - yStar).ofLp) +
        WithLp.toLp 2 (Bᵀ *ᵥ (p.1 - xStar).ofLp)) := by
    ext y' i; rw [quadSaddle_gradY c xStar yStar A B hC]
    simp [Matrix.neg_mulVec, sub_eq_add_neg, add_comm]
  have hd := fderiv_toLp_mulVec_sub (-C) yStar p.2 (WithLp.toLp 2 (Bᵀ *ᵥ (p.1 - xStar).ofLp))
  ext i j; rw [hessYY_apply, hfun, hd.fderiv]; simp

/-- Exactness of the quadratic approximation `\tilde{G}(x, y) = G(x, y)` for strongly
convex–concave quadratic saddle functions (`gecco.tex:308-310`). -/
theorem quadSaddle_suboptError_eq_approxSuboptError {m n : ℕ} (c : ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n))
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin m) (Fin n) ℝ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hC : C.PosDef)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    suboptError (quadSaddle c xStar yStar A B C) x y =
      approxSuboptError (quadSaddle c xStar yStar A B C) xStar yStar x y := by
  have hA_T : Aᵀ = A := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hA.isHermitian
  have hC_T : Cᵀ = C := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hC.isHermitian
  have hA_det : IsUnit A.det := (isUnit_iff_isUnit_det _).mp hA.isUnit
  have hC_det : IsUnit C.det := (isUnit_iff_isUnit_det _).mp hC.isUnit
  have hGxx : schurGXX (quadSaddle c xStar yStar A B C) xStar yStar = A + B * C⁻¹ * Bᵀ := by
    rw [schurGXX_def, quadSaddle_hessXX c xStar yStar hA.isHermitian B C,
      quadSaddle_hessXY c xStar yStar hA.isHermitian B C,
      quadSaddle_hessYX c xStar yStar A B hC.isHermitian,
      quadSaddle_hessYY c xStar yStar A B hC.isHermitian, neg_neg]
  have hGyy : schurGYY (quadSaddle c xStar yStar A B C) xStar yStar = C + Bᵀ * A⁻¹ * B := by
    rw [schurGYY_def, quadSaddle_hessXX c xStar yStar hA.isHermitian B C,
      quadSaddle_hessXY c xStar yStar hA.isHermitian B C,
      quadSaddle_hessYX c xStar yStar A B hC.isHermitian,
      quadSaddle_hessYY c xStar yStar A B hC.isHermitian, neg_neg]
  let dx := (x - xStar).ofLp
  let yHat : EuclideanSpace ℝ (Fin n) := yStar + WithLp.toLp 2 (C⁻¹ *ᵥ (Bᵀ *ᵥ dx))
  have hmax_id : ∀ y' : EuclideanSpace ℝ (Fin n),
      quadSaddle c xStar yStar A B C (x, y') =
        c + (1 / 2 : ℝ) * (dx ⬝ᵥ ((A + B * C⁻¹ * Bᵀ) *ᵥ dx)) -
          (1 / 2 : ℝ) * ((y' - yHat).ofLp ⬝ᵥ (C *ᵥ (y' - yHat).ofLp)) := by
    intro y'
    let w := (y' - yHat).ofLp
    let s := C⁻¹ *ᵥ (Bᵀ *ᵥ dx)
    have hys : (y' - yStar).ofLp = w + s := by
      ext j
      change y'.ofLp j - yStar.ofLp j =
        (y'.ofLp j - (yStar.ofLp j + (C⁻¹ *ᵥ (Bᵀ *ᵥ dx)) j)) + (C⁻¹ *ᵥ (Bᵀ *ᵥ dx)) j
      ring
    have hCs : C *ᵥ s = Bᵀ *ᵥ dx := by
      simp only [s, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv_cancel_left _ _ hC_det]
    have hdxBs : dx ⬝ᵥ (B *ᵥ s) = dx ⬝ᵥ ((B * C⁻¹ * Bᵀ) *ᵥ dx) := by
      simp only [s, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hdxBw : dx ⬝ᵥ (B *ᵥ w) = w ⬝ᵥ (Bᵀ *ᵥ dx) :=
      dotProduct_mulVec_transpose B dx w
    have hws : w ⬝ᵥ (C *ᵥ s) = w ⬝ᵥ (Bᵀ *ᵥ dx) := by rw [hCs]
    have hsw : s ⬝ᵥ (C *ᵥ w) = w ⬝ᵥ (Bᵀ *ᵥ dx) := by
      rw [dotProduct_mulVec_transpose C s w, hC_T, hCs]
    have hss : s ⬝ᵥ (C *ᵥ s) = dx ⬝ᵥ ((B * C⁻¹ * Bᵀ) *ᵥ dx) := by
      rw [hCs]; exact (dotProduct_mulVec_transpose B dx s).symm.trans hdxBs
    have hquad_y : (w + s) ⬝ᵥ (C *ᵥ (w + s)) =
        w ⬝ᵥ (C *ᵥ w) + 2 * (w ⬝ᵥ (Bᵀ *ᵥ dx)) + dx ⬝ᵥ ((B * C⁻¹ * Bᵀ) *ᵥ dx) := by
      rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hws, hsw, hss]
      ring
    rw [quadSaddle_def, hys, Matrix.mulVec_add, dotProduct_add, hdxBw, hdxBs, hquad_y,
      Matrix.add_mulVec, dotProduct_add]
    ring
  have hmax_le : ∀ y' : EuclideanSpace ℝ (Fin n),
      quadSaddle c xStar yStar A B C (x, y') ≤
        c + (1 / 2 : ℝ) * (dx ⬝ᵥ ((A + B * C⁻¹ * Bᵀ) *ᵥ dx)) := fun y' => by
    rw [hmax_id y']
    have hnn := hC.posSemidef.dotProduct_mulVec_nonneg (y' - yHat).ofLp
    simp only [star_trivial] at hnn
    linarith
  have hsup : sSup ((fun y' => quadSaddle c xStar yStar A B C (x, y')) '' Set.univ) =
      c + (1 / 2 : ℝ) * (dx ⬝ᵥ ((A + B * C⁻¹ * Bᵀ) *ᵥ dx)) := by
    refine le_antisymm
      (csSup_le ⟨quadSaddle c xStar yStar A B C (x, yHat), ⟨yHat, Set.mem_univ _, rfl⟩⟩
        (by rintro _ ⟨y', -, rfl⟩; exact hmax_le y')) ?_
    have hat : quadSaddle c xStar yStar A B C (x, yHat) =
        c + (1 / 2 : ℝ) * (dx ⬝ᵥ ((A + B * C⁻¹ * Bᵀ) *ᵥ dx)) := by
      rw [hmax_id yHat]; simp
    rw [← hat]
    exact le_csSup ⟨_, by rintro _ ⟨y', -, rfl⟩; exact hmax_le y'⟩ ⟨yHat, Set.mem_univ _, rfl⟩
  let dy := (y - yStar).ofLp
  let xHat : EuclideanSpace ℝ (Fin m) := xStar - WithLp.toLp 2 (A⁻¹ *ᵥ (B *ᵥ dy))
  have hmin_id : ∀ x' : EuclideanSpace ℝ (Fin m),
      quadSaddle c xStar yStar A B C (x', y) =
        c - (1 / 2 : ℝ) * (dy ⬝ᵥ ((C + Bᵀ * A⁻¹ * B) *ᵥ dy)) +
          (1 / 2 : ℝ) * ((x' - xHat).ofLp ⬝ᵥ (A *ᵥ (x' - xHat).ofLp)) := by
    intro x'
    let u := (x' - xHat).ofLp
    let r := A⁻¹ *ᵥ (B *ᵥ dy)
    have hxr : (x' - xStar).ofLp = u - r := by
      ext i
      change x'.ofLp i - xStar.ofLp i =
        (x'.ofLp i - (xStar.ofLp i - (A⁻¹ *ᵥ (B *ᵥ dy)) i)) - (A⁻¹ *ᵥ (B *ᵥ dy)) i
      ring
    have hAr : A *ᵥ r = B *ᵥ dy := by
      simp only [r, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv_cancel_left _ _ hA_det]
    have hrBdy : r ⬝ᵥ (B *ᵥ dy) = dy ⬝ᵥ ((Bᵀ * A⁻¹ * B) *ᵥ dy) := by
      rw [dotProduct_mulVec_transpose B r dy]
      simp only [r, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hur : u ⬝ᵥ (A *ᵥ r) = u ⬝ᵥ (B *ᵥ dy) := by rw [hAr]
    have hru : r ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ (B *ᵥ dy) := by
      rw [dotProduct_mulVec_transpose A r u, hA_T, hAr]
    have hrr : r ⬝ᵥ (A *ᵥ r) = dy ⬝ᵥ ((Bᵀ * A⁻¹ * B) *ᵥ dy) := by rw [hAr, hrBdy]
    have hquad_x : (u - r) ⬝ᵥ (A *ᵥ (u - r)) =
        u ⬝ᵥ (A *ᵥ u) - 2 * (u ⬝ᵥ (B *ᵥ dy)) + dy ⬝ᵥ ((Bᵀ * A⁻¹ * B) *ᵥ dy) := by
      rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hur, hru, hrr]
      ring
    rw [quadSaddle_def]
    dsimp only
    rw [hxr, hquad_x, sub_dotProduct, hrBdy, Matrix.add_mulVec, dotProduct_add]
    ring
  have hmin_ge : ∀ x' : EuclideanSpace ℝ (Fin m),
      c - (1 / 2 : ℝ) * (dy ⬝ᵥ ((C + Bᵀ * A⁻¹ * B) *ᵥ dy)) ≤
        quadSaddle c xStar yStar A B C (x', y) := fun x' => by
    rw [hmin_id x']
    have hnn := hA.posSemidef.dotProduct_mulVec_nonneg (x' - xHat).ofLp
    simp only [star_trivial] at hnn
    linarith
  have hinf : sInf ((fun x' => quadSaddle c xStar yStar A B C (x', y)) '' Set.univ) =
      c - (1 / 2 : ℝ) * (dy ⬝ᵥ ((C + Bᵀ * A⁻¹ * B) *ᵥ dy)) := by
    refine le_antisymm ?_
      (le_csInf ⟨quadSaddle c xStar yStar A B C (xHat, y), ⟨xHat, Set.mem_univ _, rfl⟩⟩
        (by rintro _ ⟨x', -, rfl⟩; exact hmin_ge x'))
    have hat : quadSaddle c xStar yStar A B C (xHat, y) =
        c - (1 / 2 : ℝ) * (dy ⬝ᵥ ((C + Bᵀ * A⁻¹ * B) *ᵥ dy)) := by
      rw [hmin_id xHat]; simp
    rw [← hat]
    exact csInf_le ⟨_, by rintro _ ⟨x', -, rfl⟩; exact hmin_ge x'⟩ ⟨xHat, Set.mem_univ _, rfl⟩
  rw [suboptError_def, suboptErrorOn_def, hsup, hinf, approxSuboptError_def, hGxx, hGyy,
    matrixNormSq_def, matrixNormSq_def]
  change c + (1 / 2 : ℝ) * (dx ⬝ᵥ ((A + B * C⁻¹ * Bᵀ) *ᵥ dx)) -
      (c - (1 / 2 : ℝ) * (dy ⬝ᵥ ((C + Bᵀ * A⁻¹ * B) *ᵥ dy))) =
    dx ⬝ᵥ ((A + B * C⁻¹ * Bᵀ) *ᵥ dx) / 2 + dy ⬝ᵥ ((C + Bᵀ * A⁻¹ * B) *ᵥ dy) / 2
  ring

end

end Papers.arxiv_2103_15985
