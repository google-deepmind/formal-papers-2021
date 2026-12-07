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

public import Papers.arxiv_2103_15985.MatrixAnalysis
public import Papers.arxiv_2103_15985.ImplicitResponse

/-!
# Oracle-Approximated Suboptimality Gap and Learning Rate Adaptation Bounds

This module formalizes Section 5.1 (`gecco.tex:553-572`) of Youhei Akimoto, *Saddle Point
Optimization with Approximate Minimization Oracle* (`arXiv:2103.15985v2`):

1. The oracle-approximated suboptimality gap
   `F(x, y) = f(x, M_y(-f(x, ·), y)) - f(M_x(f(·, y), x), y)` (`oracleApproxGap`) and the
   general upper bound `F(x, y) ≤ G(x, y)` for globally strongly convex–concave `C²` functions
   (`oracleApproxGap_le_suboptError`).
2. The sharp repaired two-sided approximation bound for convex–concave quadratics,
   `(1 - max ε_x ε_y · (1 + σ̄²)) G(x, y) ≤ F(x, y) ≤ G(x, y)`
   (`quadSaddle_repaired_subopt_approx_bounds`), correcting the unscaled factor `1 - 2 ε̄`
   stated in Section 5.1, together with the tighter 1D bound `(1 - max ε_x ε_y) G(x, y) ≤ F(x, y)`
   (`quadSaddle_1d_subopt_approx_bounds`).
3. A concrete 2D witness attaining exact equality in the repaired bound
   (`quadSaddle_repaired_subopt_approx_sharp`).
4. The quadratic decay transfer inequality from `F` to `G`
   (`quadSaddle_suboptError_decay_of_oracleApproxGap_decay`).

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2103_15985

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace

public section

/-! ### Section 1: Oracle-Approximated Suboptimality Gap and General Upper Bound -/

/-- Oracle-approximated suboptimality gap
`F(x, y) = f(x, M_y(-f(x, ·), y)) - f(M_x(f(·, y), x), y)` (Section 5.1, `gecco.tex:553`). -/
noncomputable def oracleApproxGap {m n : ℕ}
    (Mx : (EuclideanSpace ℝ (Fin m) → ℝ) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (My : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f (x, My (fun y' => -f (x, y')) y) - f (Mx (fun x' => f (x', y)) x, y)

/-- Definitional unfolding lemma for `oracleApproxGap`. -/
@[simp]
lemma oracleApproxGap_def {m n : ℕ}
    (Mx : (EuclideanSpace ℝ (Fin m) → ℝ) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (My : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    oracleApproxGap Mx My f x y =
      f (x, My (fun y' => -f (x, y')) y) - f (Mx (fun x' => f (x', y)) x, y) := by rfl

/-- For any `C²` globally strongly convex–concave function `f`, the oracle-approximated
suboptimality gap never exceeds the exact suboptimality error:
`F(x, y) ≤ G(x, y)` (Section 5.1, `gecco.tex:555`). -/
theorem oracleApproxGap_le_suboptError {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hf : ContDiff ℝ 2 f) (hscc : IsStrongConvexConcave μ f)
    (Mx : (EuclideanSpace ℝ (Fin m) → ℝ) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (My : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    oracleApproxGap Mx My f x y ≤ suboptError f x y := by
  obtain ⟨⟨xStar, yStar⟩, hsad, _⟩ :=
    exists_unique_global_saddlePoint_of_strongConvexConcave hf hscc
  obtain ⟨xHat, _, _, _, _, hxMin, _⟩ := prop_implicit_global_x hf hscc hsad
  obtain ⟨yHat, _, _, _, _, hyMin, _⟩ := prop_implicit_global_y hf hscc hsad
  have hBddY : BddAbove ((fun y' => f (x, y')) '' Set.univ) := by
    refine ⟨f (x, yHat x), ?_⟩
    rintro _ ⟨y', -, rfl⟩
    by_cases h : y' = yHat x
    · simp [h]
    · exact neg_le_neg_iff.mp ((hyMin x).2 y' (Set.mem_univ _) h).le
  have hBddX : BddBelow ((fun x' => f (x', y)) '' Set.univ) := by
    refine ⟨f (xHat y, y), ?_⟩
    rintro _ ⟨x', -, rfl⟩
    by_cases h : x' = xHat y
    · simp [h]
    · exact ((hxMin y).2 x' (Set.mem_univ _) h).le
  have hsup : f (x, My (fun y' => -f (x, y')) y) ≤ sSup ((fun y' => f (x, y')) '' Set.univ) :=
    le_csSup hBddY ⟨My (fun y' => -f (x, y')) y, Set.mem_univ _, rfl⟩
  have hinf : sInf ((fun x' => f (x', y)) '' Set.univ) ≤ f (Mx (fun x' => f (x', y)) x, y) :=
    csInf_le hBddX ⟨Mx (fun x' => f (x', y)) x, Set.mem_univ _, rfl⟩
  rw [oracleApproxGap_def, suboptError_def, suboptErrorOn_def]
  linarith

/-! ### Section 2: Quadratic Completing-the-Square and Schur-Complement Helpers -/

private lemma dotProduct_mulVec_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) : u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (Mᵀ *ᵥ u) := by
  rw [dotProduct_mulVec, dotProduct_comm _ v, ← mulVec_transpose]

private lemma quadSaddle_schurGXX_eq {m n : ℕ} (c : ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n))
    {A : Matrix (Fin m) (Fin m) ℝ} (B : Matrix (Fin m) (Fin n) ℝ)
    {C : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hC : C.IsHermitian) :
    schurGXX (quadSaddle c xStar yStar A B C) xStar yStar = A + B * C⁻¹ * Bᵀ := by
  rw [schurGXX_def, quadSaddle_hessXX c xStar yStar hA B C, quadSaddle_hessXY c xStar yStar hA B C,
    quadSaddle_hessYX c xStar yStar A B hC, quadSaddle_hessYY c xStar yStar A B hC, neg_neg]

private lemma quadSaddle_schurGYY_eq {m n : ℕ} (c : ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n))
    {A : Matrix (Fin m) (Fin m) ℝ} (B : Matrix (Fin m) (Fin n) ℝ)
    {C : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hC : C.IsHermitian) :
    schurGYY (quadSaddle c xStar yStar A B C) xStar yStar = C + Bᵀ * A⁻¹ * B := by
  rw [schurGYY_def, quadSaddle_hessXX c xStar yStar hA B C, quadSaddle_hessXY c xStar yStar hA B C,
    quadSaddle_hessYX c xStar yStar A B hC, quadSaddle_hessYY c xStar yStar A B hC, neg_neg]

private lemma quadSaddle_schurGXX_posDef {m n : ℕ} (c : ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n))
    {A : Matrix (Fin m) (Fin m) ℝ} (B : Matrix (Fin m) (Fin n) ℝ)
    {C : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hC : C.PosDef) :
    (schurGXX (quadSaddle c xStar yStar A B C) xStar yStar).PosDef :=
  schurGXX_posDef (p := (xStar, yStar))
    (by simpa [quadSaddle_hessXX c xStar yStar hA.isHermitian B C] using hA)
    (by simpa [quadSaddle_hessYY c xStar yStar A B hC.isHermitian] using hC)
    (by rw [quadSaddle_hessXY c xStar yStar hA.isHermitian B C,
      quadSaddle_hessYX c xStar yStar A B hC.isHermitian])

private lemma quadSaddle_schurGYY_posDef {m n : ℕ} (c : ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n))
    {A : Matrix (Fin m) (Fin m) ℝ} (B : Matrix (Fin m) (Fin n) ℝ)
    {C : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hC : C.PosDef) :
    (schurGYY (quadSaddle c xStar yStar A B C) xStar yStar).PosDef :=
  schurGYY_posDef (p := (xStar, yStar))
    (by simpa [quadSaddle_hessXX c xStar yStar hA.isHermitian B C] using hA)
    (by simpa [quadSaddle_hessYY c xStar yStar A B hC.isHermitian] using hC)
    (by rw [quadSaddle_hessXY c xStar yStar hA.isHermitian B C,
      quadSaddle_hessYX c xStar yStar A B hC.isHermitian])

private lemma complete_square_posDef {ℓ : ℕ} {M : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hM : M.PosDef)
    (u r : Fin ℓ → ℝ) :
    (u - r) ⬝ᵥ (M *ᵥ (u - r)) = u ⬝ᵥ (M *ᵥ u) - 2 * (u ⬝ᵥ (M *ᵥ r)) + r ⬝ᵥ (M *ᵥ r) := by
  have hM_T : Mᵀ = M := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hM.isHermitian
  have hur : r ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ (M *ᵥ r) := by rw [dotProduct_mulVec_transpose M r u, hM_T]
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hur]; ring

private lemma quadSaddle_complete_square_y {m n : ℕ} (c : ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef)
    (x : EuclideanSpace ℝ (Fin m)) (y' : EuclideanSpace ℝ (Fin n)) :
    let yHat : EuclideanSpace ℝ (Fin n) := yStar + WithLp.toLp 2 (C⁻¹ *ᵥ (Bᵀ *ᵥ (x - xStar).ofLp))
    quadSaddle c xStar yStar A B C (x, y') =
      c + matrixNormSq (A + B * C⁻¹ * Bᵀ) (x - xStar) / 2 - matrixNormSq C (y' - yHat) / 2 := by
  intro yHat
  have hC_det : IsUnit C.det := (isUnit_iff_isUnit_det _).mp hC.isUnit
  let dx := (x - xStar).ofLp; let w := (y' - yHat).ofLp; let s := C⁻¹ *ᵥ (Bᵀ *ᵥ dx)
  have hys : (y' - yStar).ofLp = w - (-s) := by
    ext j; change y'.ofLp j - yStar.ofLp j =
      (y'.ofLp j - (yStar.ofLp j + (C⁻¹ *ᵥ (Bᵀ *ᵥ dx)) j)) - -(C⁻¹ *ᵥ (Bᵀ *ᵥ dx)) j; ring
  have hCs : C *ᵥ s = Bᵀ *ᵥ dx := by
    simp only [s, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv_cancel_left _ _ hC_det]
  have hdxBs : dx ⬝ᵥ (B *ᵥ s) = dx ⬝ᵥ ((B * C⁻¹ * Bᵀ) *ᵥ dx) := by
    simp only [s, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hquad_y := complete_square_posDef hC w (-s)
  simp only [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, hCs,
    ← dotProduct_mulVec_transpose B dx w, ← dotProduct_mulVec_transpose B dx s, hdxBs] at hquad_y
  rw [quadSaddle_def, matrixNormSq_def, matrixNormSq_def]
  change c + (1 / 2 : ℝ) * (dx ⬝ᵥ (A *ᵥ dx)) + dx ⬝ᵥ (B *ᵥ (y' - yStar).ofLp) -
      (1 / 2 : ℝ) * ((y' - yStar).ofLp ⬝ᵥ (C *ᵥ (y' - yStar).ofLp)) =
    c + (dx ⬝ᵥ ((A + B * C⁻¹ * Bᵀ) *ᵥ dx)) / 2 - (w ⬝ᵥ (C *ᵥ w)) / 2
  rw [hys, Matrix.mulVec_sub, dotProduct_sub, Matrix.mulVec_neg, dotProduct_neg,
    hdxBs, hquad_y, Matrix.add_mulVec, dotProduct_add]; ring

private lemma quadSaddle_complete_square_x {m n : ℕ} (c : ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n))
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    (B : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
    (x' : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    let xHat : EuclideanSpace ℝ (Fin m) := xStar - WithLp.toLp 2 (A⁻¹ *ᵥ (B *ᵥ (y - yStar).ofLp))
    quadSaddle c xStar yStar A B C (x', y) =
      c - matrixNormSq (C + Bᵀ * A⁻¹ * B) (y - yStar) / 2 + matrixNormSq A (x' - xHat) / 2 := by
  intro xHat
  have hA_det : IsUnit A.det := (isUnit_iff_isUnit_det _).mp hA.isUnit
  let dy := (y - yStar).ofLp; let u := (x' - xHat).ofLp; let r := A⁻¹ *ᵥ (B *ᵥ dy)
  have hxr : (x' - xStar).ofLp = u - r := by
    ext i; change x'.ofLp i - xStar.ofLp i =
      (x'.ofLp i - (xStar.ofLp i - (A⁻¹ *ᵥ (B *ᵥ dy)) i)) - (A⁻¹ *ᵥ (B *ᵥ dy)) i; ring
  have hAr : A *ᵥ r = B *ᵥ dy := by
    simp only [r, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv_cancel_left _ _ hA_det]
  have hrBdy : r ⬝ᵥ (B *ᵥ dy) = dy ⬝ᵥ ((Bᵀ * A⁻¹ * B) *ᵥ dy) := by
    rw [dotProduct_mulVec_transpose B r dy]; simp only [r, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hquad_x := complete_square_posDef hA u r
  rw [hAr, hrBdy] at hquad_x
  rw [quadSaddle_def, matrixNormSq_def, matrixNormSq_def]
  change c + (1 / 2 : ℝ) * ((x' - xStar).ofLp ⬝ᵥ (A *ᵥ (x' - xStar).ofLp)) +
      (x' - xStar).ofLp ⬝ᵥ (B *ᵥ dy) - (1 / 2 : ℝ) * (dy ⬝ᵥ (C *ᵥ dy)) =
    c - (dy ⬝ᵥ ((C + Bᵀ * A⁻¹ * B) *ᵥ dy)) / 2 + (u ⬝ᵥ (A *ᵥ u)) / 2
  rw [hxr, hquad_x, sub_dotProduct, hrBdy, Matrix.add_mulVec, dotProduct_add]; ring

private lemma uniqueMinOn_univ_unique {ℓ : ℕ} {g : EuclideanSpace ℝ (Fin ℓ) → ℝ}
    {z₁ z₂ : EuclideanSpace ℝ (Fin ℓ)}
    (h1 : IsUniqueMinOn g Set.univ z₁) (h2 : IsUniqueMinOn g Set.univ z₂) : z₁ = z₂ := by
  by_contra hne; linarith [h1.2 z₂ (Set.mem_univ _) (Ne.symm hne), h2.2 z₁ (Set.mem_univ _) hne]

private lemma quadSaddle_isUniqueMinOn_y {m n : ℕ} (c : ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) (x : EuclideanSpace ℝ (Fin m)) :
    IsUniqueMinOn (fun y' => -quadSaddle c xStar yStar A B C (x, y')) Set.univ
      (yStar + WithLp.toLp 2 (C⁻¹ *ᵥ (Bᵀ *ᵥ (x - xStar).ofLp))) := by
  let yHat : EuclideanSpace ℝ (Fin n) := yStar + WithLp.toLp 2 (C⁻¹ *ᵥ (Bᵀ *ᵥ (x - xStar).ofLp))
  refine ⟨Set.mem_univ _, fun y' _ hne => ?_⟩
  have h1 := quadSaddle_complete_square_y c xStar yStar A B hC x y'
  have h0 := quadSaddle_complete_square_y c xStar yStar A B hC x yHat
  dsimp only [yHat] at h1 h0
  rw [sub_self, matrixNormSq_zero, zero_div, sub_zero] at h0
  have hpos := matrixNormSq_pos hC (sub_ne_zero.mpr hne)
  change -quadSaddle c xStar yStar A B C (x, yHat) < -quadSaddle c xStar yStar A B C (x, y')
  linarith

private lemma quadSaddle_isUniqueMinOn_x {m n : ℕ} (c : ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n))
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    (B : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    IsUniqueMinOn (fun x' => quadSaddle c xStar yStar A B C (x', y)) Set.univ
      (xStar - WithLp.toLp 2 (A⁻¹ *ᵥ (B *ᵥ (y - yStar).ofLp))) := by
  let xHat : EuclideanSpace ℝ (Fin m) := xStar - WithLp.toLp 2 (A⁻¹ *ᵥ (B *ᵥ (y - yStar).ofLp))
  refine ⟨Set.mem_univ _, fun x' _ hne => ?_⟩
  have h1 := quadSaddle_complete_square_x c xStar yStar hA B C x' y
  have h0 := quadSaddle_complete_square_x c xStar yStar hA B C xHat y
  dsimp only [xHat] at h1 h0
  rw [sub_self, matrixNormSq_zero, zero_div, add_zero] at h0
  have hpos := matrixNormSq_pos hA (sub_ne_zero.mpr hne)
  change quadSaddle c xStar yStar A B C (xHat, y) < quadSaddle c xStar yStar A B C (x', y)
  linarith

private lemma quadSaddle_suboptError_sub_oracleApproxGap {m n : ℕ} (c : ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n))
    {A : Matrix (Fin m) (Fin m) ℝ} (B : Matrix (Fin m) (Fin n) ℝ)
    {C : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hC : C.PosDef)
    (Mx : (EuclideanSpace ℝ (Fin m) → ℝ) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (My : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    let f := quadSaddle c xStar yStar A B C
    let xHat : EuclideanSpace ℝ (Fin m) := xStar - WithLp.toLp 2 (A⁻¹ *ᵥ (B *ᵥ (y - yStar).ofLp))
    let yHat : EuclideanSpace ℝ (Fin n) := yStar + WithLp.toLp 2 (C⁻¹ *ᵥ (Bᵀ *ᵥ (x - xStar).ofLp))
    suboptError f x y - oracleApproxGap Mx My f x y =
      matrixNormSq A (Mx (fun x' => f (x', y)) x - xHat) / 2 +
        matrixNormSq C (My (fun y' => -f (x, y')) y - yHat) / 2 := by
  intro f xHat yHat
  have hG : suboptError f x y = matrixNormSq (A + B * C⁻¹ * Bᵀ) (x - xStar) / 2 +
      matrixNormSq (C + Bᵀ * A⁻¹ * B) (y - yStar) / 2 := by
    rw [quadSaddle_suboptError_eq_approxSuboptError c xStar yStar hA hC x y, approxSuboptError_def,
      quadSaddle_schurGXX_eq c xStar yStar B hA.isHermitian hC.isHermitian,
      quadSaddle_schurGYY_eq c xStar yStar B hA.isHermitian hC.isHermitian]
  have hy := quadSaddle_complete_square_y c xStar yStar A B hC x (My (fun y' => -f (x, y')) y)
  have hx := quadSaddle_complete_square_x c xStar yStar hA B C (Mx (fun x' => f (x', y)) x) y
  rw [hG, oracleApproxGap_def]; dsimp only [f] at hy hx ⊢; linarith

private lemma matrixNormSq_le_schurGXX {m n : ℕ} (c : ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n))
    {A : Matrix (Fin m) (Fin m) ℝ} (B : Matrix (Fin m) (Fin n) ℝ)
    {C : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hC : C.PosDef)
    (z : EuclideanSpace ℝ (Fin m)) :
    matrixNormSq A z ≤ matrixNormSq (schurGXX (quadSaddle c xStar yStar A B C) xStar yStar) z := by
  rw [quadSaddle_schurGXX_eq c xStar yStar B hA hC.isHermitian, matrixNormSq_def, matrixNormSq_def,
    Matrix.add_mulVec, dotProduct_add]
  linarith [show 0 ≤ z.ofLp ⬝ᵥ ((B * C⁻¹ * Bᵀ) *ᵥ z.ofLp) from by
    simpa [star_trivial, conjTranspose_eq_transpose_of_trivial] using
      (hC.posSemidef.inv.mul_mul_conjTranspose_same B).dotProduct_mulVec_nonneg z.ofLp]

private lemma matrixNormSq_le_schurGYY {m n : ℕ} (c : ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n))
    {A : Matrix (Fin m) (Fin m) ℝ} (B : Matrix (Fin m) (Fin n) ℝ)
    {C : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hC : C.IsHermitian)
    (w : EuclideanSpace ℝ (Fin n)) :
    matrixNormSq C w ≤ matrixNormSq (schurGYY (quadSaddle c xStar yStar A B C) xStar yStar) w := by
  rw [quadSaddle_schurGYY_eq c xStar yStar B hA.isHermitian hC, matrixNormSq_def, matrixNormSq_def,
    Matrix.add_mulVec, dotProduct_add]
  linarith [show 0 ≤ w.ofLp ⬝ᵥ ((Bᵀ * A⁻¹ * B) *ᵥ w.ofLp) from by
    simpa [star_trivial, conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
      (hA.posSemidef.inv.mul_mul_conjTranspose_same Bᵀ).dotProduct_mulVec_nonneg w.ofLp]

private lemma posDef_sqrt_det_isUnit {ℓ : ℕ} {M : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hM : M.PosDef) :
    IsUnit (CFC.sqrt M).det :=
  (isUnit_iff_isUnit_det _).mp
    (CStarAlgebra.isStrictlyPositive_iff_isUnit_sqrt_and_eq_sqrt_mul_sqrt.mp
      (Matrix.isStrictlyPositive_iff_posDef.mpr hM)).1

private lemma quadSaddle_x_sub_xHat_normSq {m n : ℕ} (c : ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n))
    {A : Matrix (Fin m) (Fin m) ℝ} (B : Matrix (Fin m) (Fin n) ℝ)
    {C : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hC : C.PosDef)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    let f := quadSaddle c xStar yStar A B C
    let Sx := CFC.sqrt (schurGXX f xStar yStar); let Sy := CFC.sqrt (schurGYY f xStar yStar)
    let u := WithLp.toLp 2 (Sx *ᵥ (x - xStar).ofLp); let v := WithLp.toLp 2 (Sy *ᵥ (y - yStar).ofLp)
    let xHat : EuclideanSpace ℝ (Fin m) := xStar - WithLp.toLp 2 (A⁻¹ *ᵥ (B *ᵥ (y - yStar).ofLp))
    matrixNormSq (schurGXX f xStar yStar) (x - xHat) =
      ‖u + WithLp.toLp 2 (interactionMatrix f xStar yStar *ᵥ v.ofLp)‖ ^ 2 := by
  intro f Sx Sy u v xHat
  have hGxx := quadSaddle_schurGXX_posDef c xStar yStar B hA hC
  have hSy_det := posDef_sqrt_det_isUnit (quadSaddle_schurGYY_posDef c xStar yStar B hA hC)
  rw [matrixNormSq_eq_norm_sqrt_sq hGxx.posSemidef]
  have hvec : WithLp.toLp 2 (Sx *ᵥ (x - xHat).ofLp) =
      u + WithLp.toLp 2 (interactionMatrix f xStar yStar *ᵥ v.ofLp) := by
    ext i
    have hdiff : (x - xHat).ofLp = (x - xStar).ofLp + A⁻¹ *ᵥ (B *ᵥ (y - yStar).ofLp) := by
      ext k; simp [xHat]; ring
    have hBint : interactionMatrix f xStar yStar *ᵥ v.ofLp =
        Sx *ᵥ (A⁻¹ *ᵥ (B *ᵥ (y - yStar).ofLp)) := by
      rw [interactionMatrix_def, quadSaddle_hessXX c xStar yStar hA.isHermitian B C,
        quadSaddle_hessXY c xStar yStar hA.isHermitian B C]
      change (Sx * A⁻¹ * B * Sy⁻¹) *ᵥ (Sy *ᵥ (y - yStar).ofLp) = _
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (Sx * A⁻¹ * B) Sy⁻¹ Sy,
        Matrix.nonsing_inv_mul _ hSy_det, Matrix.mul_one, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec]
    change (Sx *ᵥ (x - xHat).ofLp) i = (Sx *ᵥ (x - xStar).ofLp) i + _
    rw [hdiff, Matrix.mulVec_add, hBint]; rfl
  rw [hvec]

private lemma quadSaddle_y_sub_yHat_normSq {m n : ℕ} (c : ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n))
    {A : Matrix (Fin m) (Fin m) ℝ} (B : Matrix (Fin m) (Fin n) ℝ)
    {C : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hC : C.PosDef)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    let f := quadSaddle c xStar yStar A B C
    let Sx := CFC.sqrt (schurGXX f xStar yStar); let Sy := CFC.sqrt (schurGYY f xStar yStar)
    let u := WithLp.toLp 2 (Sx *ᵥ (x - xStar).ofLp); let v := WithLp.toLp 2 (Sy *ᵥ (y - yStar).ofLp)
    let yHat : EuclideanSpace ℝ (Fin n) := yStar + WithLp.toLp 2 (C⁻¹ *ᵥ (Bᵀ *ᵥ (x - xStar).ofLp))
    matrixNormSq (schurGYY f xStar yStar) (y - yHat) =
      ‖v - WithLp.toLp 2 ((interactionMatrix f xStar yStar)ᵀ *ᵥ u.ofLp)‖ ^ 2 := by
  intro f Sx Sy u v yHat
  have hSx_det := posDef_sqrt_det_isUnit (quadSaddle_schurGXX_posDef c xStar yStar B hA hC)
  have hGyy := quadSaddle_schurGYY_posDef c xStar yStar B hA hC
  have hneg : (-C)⁻¹ = -C⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_; rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    exact Matrix.mul_nonsing_inv C ((isUnit_iff_isUnit_det _).mp hC.isUnit)
  have hBT : (interactionMatrix f xStar yStar)ᵀ = Sy * C⁻¹ * Bᵀ * Sx⁻¹ := by
    rw [interactionMatrix_transpose_eq
      (by simpa [f, quadSaddle_hessXX c xStar yStar hA.isHermitian B C] using hA)
      (by simpa [f, quadSaddle_hessYY c xStar yStar A B hC.isHermitian] using hC)
      (by rw [quadSaddle_hessXY c xStar yStar hA.isHermitian B C,
        quadSaddle_hessYX c xStar yStar A B hC.isHermitian]),
      quadSaddle_hessYY c xStar yStar A B hC.isHermitian,
      quadSaddle_hessYX c xStar yStar A B hC.isHermitian, hneg]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]; rfl
  rw [matrixNormSq_eq_norm_sqrt_sq hGyy.posSemidef]
  have hvec : WithLp.toLp 2 (Sy *ᵥ (y - yHat).ofLp) =
      v - WithLp.toLp 2 ((interactionMatrix f xStar yStar)ᵀ *ᵥ u.ofLp) := by
    ext j
    have hdiff : (y - yHat).ofLp = (y - yStar).ofLp - C⁻¹ *ᵥ (Bᵀ *ᵥ (x - xStar).ofLp) := by
      ext k; simp [yHat]; ring
    have hBTu : (interactionMatrix f xStar yStar)ᵀ *ᵥ u.ofLp =
        Sy *ᵥ (C⁻¹ *ᵥ (Bᵀ *ᵥ (x - xStar).ofLp)) := by
      rw [hBT]; change (Sy * C⁻¹ * Bᵀ * Sx⁻¹) *ᵥ (Sx *ᵥ (x - xStar).ofLp) = _
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (Sy * C⁻¹ * Bᵀ) Sx⁻¹ Sx,
        Matrix.nonsing_inv_mul _ hSx_det, Matrix.mul_one, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec]
    change (Sy *ᵥ (y - yHat).ofLp) j = (Sy *ᵥ (y - yStar).ofLp) j - _
    rw [hdiff, Matrix.mulVec_sub, hBTu]; rfl
  rw [hvec]

private lemma quadSaddle_oracleApproxGap_le_suboptError {m n : ℕ} (c : ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n))
    {A : Matrix (Fin m) (Fin m) ℝ} (B : Matrix (Fin m) (Fin n) ℝ)
    {C : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hC : C.PosDef)
    (Mx : (EuclideanSpace ℝ (Fin m) → ℝ) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (My : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    let f := quadSaddle c xStar yStar A B C
    oracleApproxGap Mx My f x y ≤ suboptError f x y := by
  intro f
  have hdiff := quadSaddle_suboptError_sub_oracleApproxGap c xStar yStar B hA hC Mx My x y
  have h1 := matrixNormSq_nonneg hA.posSemidef
    (Mx (fun x' => f (x', y)) x - (xStar - WithLp.toLp 2 (A⁻¹ *ᵥ (B *ᵥ (y - yStar).ofLp))))
  have h2 := matrixNormSq_nonneg hC.posSemidef
    (My (fun y' => -f (x, y')) y - (yStar + WithLp.toLp 2 (C⁻¹ *ᵥ (Bᵀ *ᵥ (x - xStar).ofLp))))
  dsimp only [f] at hdiff h1 h2 ⊢; linarith

/-! ### Section 3: Repaired Quadratic Approximation Bounds and 1D Tight Bound -/

/-- Sharp repaired two-sided approximation bound for convex–concave quadratics (repair of
Section 5.1, `gecco.tex:555`):
`(1 - max ε_x ε_y · (1 + σ̄²)) G(x, y) ≤ F(x, y) ≤ G(x, y)`. -/
theorem quadSaddle_repaired_subopt_approx_bounds {m n : ℕ} (c : ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n))
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin m) (Fin n) ℝ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hC : C.PosDef)
    {εx εy : ℝ}
    {Mx : (EuclideanSpace ℝ (Fin m) → ℝ) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {My : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hMx : IsApproxMinOracle (schurGXX (quadSaddle c xStar yStar A B C) xStar yStar) εx ⊤ Mx)
    (hMy : IsApproxMinOracle (schurGYY (quadSaddle c xStar yStar A B C) xStar yStar) εy ⊤ My)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    (1 - max εx εy * (1 + (barSigma (quadSaddle c xStar yStar A B C) xStar yStar) ^ 2)) *
        suboptError (quadSaddle c xStar yStar A B C) x y ≤
      oracleApproxGap Mx My (quadSaddle c xStar yStar A B C) x y ∧
    oracleApproxGap Mx My (quadSaddle c xStar yStar A B C) x y ≤
      suboptError (quadSaddle c xStar yStar A B C) x y := by
  refine ⟨?_, quadSaddle_oracleApproxGap_le_suboptError c xStar yStar B hA hC Mx My x y⟩
  let f := quadSaddle c xStar yStar A B C
  let Gxx := schurGXX f xStar yStar; let Gyy := schurGYY f xStar yStar
  let u := WithLp.toLp 2 (CFC.sqrt Gxx *ᵥ (x - xStar).ofLp)
  let v := WithLp.toLp 2 (CFC.sqrt Gyy *ᵥ (y - yStar).ofLp)
  let xHat : EuclideanSpace ℝ (Fin m) := xStar - WithLp.toLp 2 (A⁻¹ *ᵥ (B *ᵥ (y - yStar).ofLp))
  let yHat : EuclideanSpace ℝ (Fin n) := yStar + WithLp.toLp 2 (C⁻¹ *ᵥ (Bᵀ *ᵥ (x - xStar).ofLp))
  have hGxx := quadSaddle_schurGXX_posDef c xStar yStar B hA hC
  have hGyy := quadSaddle_schurGYY_posDef c xStar yStar B hA hC
  have hdiff := quadSaddle_suboptError_sub_oracleApproxGap c xStar yStar B hA hC Mx My x y
  have hMx_le := hMx (fun x' => f (x', y)) x xHat
    (by rw [matrixBall_top]; exact quadSaddle_isUniqueMinOn_x c xStar yStar hA B C y)
  have hMy_le := hMy (fun y' => -f (x, y')) y yHat
    (by rw [matrixBall_top]; exact quadSaddle_isUniqueMinOn_y c xStar yStar A B hC x)
  have hA_le := matrixNormSq_le_schurGXX c xStar yStar B hA.isHermitian hC
    (Mx (fun x' => f (x', y)) x - xHat)
  have hC_le := matrixNormSq_le_schurGYY c xStar yStar B hA hC.isHermitian
    (My (fun y' => -f (x, y')) y - yHat)
  have hnorm_sum : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 2 * suboptError f x y := by
    rw [quadSaddle_suboptError_eq_approxSuboptError c xStar yStar hA hC x y, approxSuboptError_def,
      matrixNormSq_eq_norm_sqrt_sq hGxx.posSemidef, matrixNormSq_eq_norm_sqrt_sq hGyy.posSemidef]
    change ‖u‖ ^ 2 + ‖v‖ ^ 2 = 2 * (‖u‖ ^ 2 / 2 + ‖v‖ ^ 2 / 2); ring
  have hskew : matrixNormSq Gxx (x - xHat) + matrixNormSq Gyy (y - yHat) ≤
      (1 + (barSigma f xStar yStar) ^ 2) * (2 * suboptError f x y) := by
    rw [quadSaddle_x_sub_xHat_normSq c xStar yStar B hA hC x y,
      quadSaddle_y_sub_yHat_normSq c xStar yStar B hA hC x y, barSigma_def, ← hnorm_sum]
    exact oracle_input_norm_sq_le (interactionMatrix f xStar yStar) u v
  have h1 := mul_le_mul_of_nonneg_right (le_max_left εx εy)
    (matrixNormSq_nonneg hGxx.posSemidef (x - xHat))
  have h2 := mul_le_mul_of_nonneg_right (le_max_right εx εy)
    (matrixNormSq_nonneg hGyy.posSemidef (y - yHat))
  by_cases hzero : matrixNormSq Gxx (x - xHat) = 0 ∧ matrixNormSq Gyy (y - yHat) = 0
  · have hMx0 : matrixNormSq Gxx (Mx (fun x' => f (x', y)) x - xHat) = 0 :=
      le_antisymm (by rw [hzero.1, mul_zero] at hMx_le; exact hMx_le)
        (matrixNormSq_nonneg hGxx.posSemidef _)
    have hMy0 : matrixNormSq Gyy (My (fun y' => -f (x, y')) y - yHat) = 0 :=
      le_antisymm (by rw [hzero.2, mul_zero] at hMy_le; exact hMy_le)
        (matrixNormSq_nonneg hGyy.posSemidef _)
    have hsub0 : suboptError f x y = 0 := by
      have hx0 : x - xHat = 0 := (matrixNormSq_eq_zero_iff hGxx _).mp hzero.1
      have hy0 : y - yHat = 0 := (matrixNormSq_eq_zero_iff hGyy _).mp hzero.2
      have hxu : ‖u + WithLp.toLp 2 (interactionMatrix f xStar yStar *ᵥ v.ofLp)‖ ^ 2 = 0 := by
        rw [← quadSaddle_x_sub_xHat_normSq c xStar yStar B hA hC x y]; exact hzero.1
      have hyv : ‖v - WithLp.toLp 2 ((interactionMatrix f xStar yStar)ᵀ *ᵥ u.ofLp)‖ ^ 2 = 0 := by
        rw [← quadSaddle_y_sub_yHat_normSq c xStar yStar B hA hC x y]; exact hzero.2
      have hbv := quadSaddle_x_sub_xHat_normSq c xStar yStar B hA hC x y
      have hbu := quadSaddle_y_sub_yHat_normSq c xStar yStar B hA hC x y
      have hsum0 : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ 0 := by
        have hdot :
            inner ℝ u (WithLp.toLp 2 (interactionMatrix f xStar yStar *ᵥ v.ofLp)) =
              inner ℝ v (WithLp.toLp 2 ((interactionMatrix f xStar yStar)ᵀ *ᵥ u.ofLp)) := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          rw [dotProduct_comm (interactionMatrix f xStar yStar *ᵥ v.ofLp),
            Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        have hexp1 : ‖u + WithLp.toLp 2 (interactionMatrix f xStar yStar *ᵥ v.ofLp)‖ ^ 2 =
            ‖u‖ ^ 2 + 2 * inner ℝ u (WithLp.toLp 2 (interactionMatrix f xStar yStar *ᵥ v.ofLp)) +
              ‖WithLp.toLp 2 (interactionMatrix f xStar yStar *ᵥ v.ofLp)‖ ^ 2 :=
          norm_add_sq_real _ _
        have hexp2 : ‖v - WithLp.toLp 2 ((interactionMatrix f xStar yStar)ᵀ *ᵥ u.ofLp)‖ ^ 2 =
            ‖v‖ ^ 2 - 2 * inner ℝ v
              (WithLp.toLp 2 ((interactionMatrix f xStar yStar)ᵀ *ᵥ u.ofLp)) +
              ‖WithLp.toLp 2 ((interactionMatrix f xStar yStar)ᵀ *ᵥ u.ofLp)‖ ^ 2 :=
          norm_sub_sq_real _ _
        nlinarith [sq_nonneg ‖WithLp.toLp 2 (interactionMatrix f xStar yStar *ᵥ v.ofLp)‖,
          sq_nonneg ‖WithLp.toLp 2 ((interactionMatrix f xStar yStar)ᵀ *ᵥ u.ofLp)‖]
      nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖v‖]
    dsimp only [f, Gxx, Gyy, xHat, yHat] at hdiff hA_le hC_le hMx0 hMy0 hsub0 ⊢
    have hA0 := matrixNormSq_nonneg hA.posSemidef (Mx (fun x' => f (x', y)) x - xHat)
    have hC0 := matrixNormSq_nonneg hC.posSemidef (My (fun y' => -f (x, y')) y - yHat)
    dsimp only [f, xHat, yHat] at hA0 hC0
    rw [hsub0] at hdiff ⊢
    rw [mul_zero]
    linarith
  · have hmax_nn : 0 ≤ max εx εy := by
      by_cases hx : matrixNormSq Gxx (x - xHat) = 0
      · have hy_pos : 0 < matrixNormSq Gyy (y - yHat) :=
          lt_of_le_of_ne (matrixNormSq_nonneg hGyy.posSemidef _)
            (Ne.symm (fun hy => hzero ⟨hx, hy⟩))
        have hεy : 0 ≤ εy := by
          have := matrixNormSq_nonneg hGyy.posSemidef (My (fun y' => -f (x, y')) y - yHat)
          nlinarith
        exact le_trans hεy (le_max_right _ _)
      · have hx_pos : 0 < matrixNormSq Gxx (x - xHat) :=
          lt_of_le_of_ne (matrixNormSq_nonneg hGxx.posSemidef _) (Ne.symm hx)
        have hεx : 0 ≤ εx := by
          have := matrixNormSq_nonneg hGxx.posSemidef (Mx (fun x' => f (x', y)) x - xHat)
          nlinarith
        exact le_trans hεx (le_max_left _ _)
    have hstep2 := mul_le_mul_of_nonneg_left hskew hmax_nn
    dsimp only [f, Gxx, Gyy, xHat, yHat] at hdiff hMx_le hMy_le hA_le hC_le h1 h2 hstep2 ⊢; linarith

private lemma posDef_fin1_pos {M : Matrix (Fin 1) (Fin 1) ℝ} (hM : M.PosDef) : 0 < M 0 0 := by
  simpa [dotProduct, Matrix.mulVec] using
    hM.dotProduct_mulVec_pos (x := fun _ : Fin 1 => (1 : ℝ)) (fun h0 => one_ne_zero (congrFun h0 0))

private lemma inv_fin1_apply {M : Matrix (Fin 1) (Fin 1) ℝ} (hM : M.PosDef) :
    M⁻¹ 0 0 = (M 0 0)⁻¹ := by
  have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv M
    ((isUnit_iff_isUnit_det _).mp hM.isUnit)) 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at hmul
  exact eq_inv_of_mul_eq_one_right hmul

private lemma matrixNormSq_fin1 (M : Matrix (Fin 1) (Fin 1) ℝ) (z : EuclideanSpace ℝ (Fin 1)) :
    matrixNormSq M z = M 0 0 * (z.ofLp 0) ^ 2 := by
  rw [matrixNormSq_def]; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one]; ring

/-- Tighter 1D two-sided approximation bound for convex–concave quadratics (`m = n = 1`):
`(1 - max ε_x ε_y) G(x, y) ≤ F(x, y) ≤ G(x, y)`. In 1D the scaling factors
`G_{x,x}^* / A = G_{y,y}^* / C = 1 + σ̄²` cancel exactly. -/
theorem quadSaddle_1d_subopt_approx_bounds (c : ℝ)
    (xStar : EuclideanSpace ℝ (Fin 1)) (yStar : EuclideanSpace ℝ (Fin 1))
    {A B C : Matrix (Fin 1) (Fin 1) ℝ} (hA : A.PosDef) (hC : C.PosDef)
    {εx εy : ℝ}
    {Mx : (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {My : (EuclideanSpace ℝ (Fin 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hMx : IsApproxMinOracle (schurGXX (quadSaddle c xStar yStar A B C) xStar yStar) εx ⊤ Mx)
    (hMy : IsApproxMinOracle (schurGYY (quadSaddle c xStar yStar A B C) xStar yStar) εy ⊤ My)
    (x : EuclideanSpace ℝ (Fin 1)) (y : EuclideanSpace ℝ (Fin 1)) :
    (1 - max εx εy) * suboptError (quadSaddle c xStar yStar A B C) x y ≤
      oracleApproxGap Mx My (quadSaddle c xStar yStar A B C) x y ∧
    oracleApproxGap Mx My (quadSaddle c xStar yStar A B C) x y ≤
      suboptError (quadSaddle c xStar yStar A B C) x y := by
  refine ⟨?_, quadSaddle_oracleApproxGap_le_suboptError c xStar yStar B hA hC Mx My x y⟩
  let f := quadSaddle c xStar yStar A B C
  let Gxx := schurGXX f xStar yStar; let Gyy := schurGYY f xStar yStar
  let xHat : EuclideanSpace ℝ (Fin 1) := xStar - WithLp.toLp 2 (A⁻¹ *ᵥ (B *ᵥ (y - yStar).ofLp))
  let yHat : EuclideanSpace ℝ (Fin 1) := yStar + WithLp.toLp 2 (C⁻¹ *ᵥ (Bᵀ *ᵥ (x - xStar).ofLp))
  have hdiff := quadSaddle_suboptError_sub_oracleApproxGap c xStar yStar B hA hC Mx My x y
  let a : ℝ := A 0 0; let b : ℝ := B 0 0; let d : ℝ := C 0 0
  have ha : 0 < a := posDef_fin1_pos hA; have hd : 0 < d := posDef_fin1_pos hC
  let k : ℝ := 1 + b ^ 2 / (a * d); have hk : 0 < k := by positivity
  have hGxx0 : Gxx 0 0 = k * a := by
    dsimp only [Gxx, f]; rw [quadSaddle_schurGXX_eq c xStar yStar B hA.isHermitian hC.isHermitian]
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply,
      inv_fin1_apply hC]
    change a + b * d⁻¹ * b = (1 + b ^ 2 / (a * d)) * a; field_simp
  have hGyy0 : Gyy 0 0 = k * d := by
    dsimp only [Gyy, f]; rw [quadSaddle_schurGYY_eq c xStar yStar B hA.isHermitian hC.isHermitian]
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply,
      inv_fin1_apply hA]
    change d + b * a⁻¹ * b = (1 + b ^ 2 / (a * d)) * d; field_simp
  have hMx_le := hMx (fun x' => f (x', y)) x xHat
    (by rw [matrixBall_top]; exact quadSaddle_isUniqueMinOn_x c xStar yStar hA B C y)
  have hMy_le := hMy (fun y' => -f (x, y')) y yHat
    (by rw [matrixBall_top]; exact quadSaddle_isUniqueMinOn_y c xStar yStar A B hC x)
  have hA_scale : ∀ z : EuclideanSpace ℝ (Fin 1), matrixNormSq A z = k⁻¹ * matrixNormSq Gxx z :=
    fun z => by rw [matrixNormSq_fin1, matrixNormSq_fin1, hGxx0]; dsimp only [a]; field_simp
  have hC_scale : ∀ w : EuclideanSpace ℝ (Fin 1), matrixNormSq C w = k⁻¹ * matrixNormSq Gyy w :=
    fun w => by rw [matrixNormSq_fin1, matrixNormSq_fin1, hGyy0]; dsimp only [d]; field_simp
  have hsum_id : matrixNormSq Gxx (x - xHat) + matrixNormSq Gyy (y - yHat) =
      k * (2 * suboptError f x y) := by
    rw [quadSaddle_suboptError_eq_approxSuboptError c xStar yStar hA hC x y, approxSuboptError_def,
      matrixNormSq_fin1, matrixNormSq_fin1, matrixNormSq_fin1, matrixNormSq_fin1]
    change Gxx 0 0 * ((x - xHat).ofLp 0) ^ 2 + Gyy 0 0 * ((y - yHat).ofLp 0) ^ 2 =
      k * (2 * (Gxx 0 0 * ((x - xStar).ofLp 0) ^ 2 / 2 +
        Gyy 0 0 * ((y - yStar).ofLp 0) ^ 2 / 2))
    have hx_coord : (x - xHat).ofLp 0 = (x - xStar).ofLp 0 + a⁻¹ * b * (y - yStar).ofLp 0 := by
      change x.ofLp 0 - (xStar.ofLp 0 - (A⁻¹ *ᵥ (B *ᵥ (y - yStar).ofLp)) 0) = _
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, inv_fin1_apply hA]
      change x.ofLp 0 - (xStar.ofLp 0 - a⁻¹ * (b * (y.ofLp 0 - yStar.ofLp 0))) =
        (x.ofLp 0 - xStar.ofLp 0) + a⁻¹ * b * (y.ofLp 0 - yStar.ofLp 0); ring
    have hy_coord : (y - yHat).ofLp 0 = (y - yStar).ofLp 0 - d⁻¹ * b * (x - xStar).ofLp 0 := by
      change y.ofLp 0 - (yStar.ofLp 0 + (C⁻¹ *ᵥ (Bᵀ *ᵥ (x - xStar).ofLp)) 0) = _
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.transpose_apply,
        inv_fin1_apply hC]
      change y.ofLp 0 - (yStar.ofLp 0 + d⁻¹ * (b * (x.ofLp 0 - xStar.ofLp 0))) =
        (y.ofLp 0 - yStar.ofLp 0) - d⁻¹ * b * (x.ofLp 0 - xStar.ofLp 0); ring
    rw [hx_coord, hy_coord, hGxx0, hGyy0]; dsimp only [k]; field_simp; ring
  have h1 := mul_le_mul_of_nonneg_right (le_max_left εx εy)
    (matrixNormSq_nonneg (quadSaddle_schurGXX_posDef c xStar yStar B hA hC).posSemidef (x - xHat))
  have h2 := mul_le_mul_of_nonneg_right (le_max_right εx εy)
    (matrixNormSq_nonneg (quadSaddle_schurGYY_posDef c xStar yStar B hA hC).posSemidef (y - yHat))
  have hsum_le : matrixNormSq Gxx (Mx (fun x' => f (x', y)) x - xHat) +
      matrixNormSq Gyy (My (fun y' => -f (x, y')) y - yHat) ≤
      max εx εy * (k * (2 * suboptError f x y)) := by
    rw [← hsum_id]; dsimp only [Gxx, Gyy, f, xHat, yHat] at hMx_le hMy_le h1 h2 ⊢; linarith
  have hscaled := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hk.le)
  rw [show k⁻¹ * (max εx εy * (k * (2 * suboptError f x y))) =
    2 * (max εx εy * suboptError f x y) by field_simp] at hscaled
  have hdiff' : suboptError f x y - oracleApproxGap Mx My f x y =
      (k⁻¹ * matrixNormSq Gxx (Mx (fun x' => f (x', y)) x - xHat)) / 2 +
        (k⁻¹ * matrixNormSq Gyy (My (fun y' => -f (x, y')) y - yHat)) / 2 := by
    rw [← hA_scale, ← hC_scale]; exact hdiff
  dsimp only [f, xHat, yHat] at hdiff' hscaled ⊢; linarith

/-! ### Section 4: Sharpness Witness in 2D -/

private noncomputable def shiftCoord1Oracle (G : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  @dite _ (∃ zStar, IsUniqueMinOn g Set.univ zStar) (Classical.propDecidable _)
    (fun h => h.choose + Real.sqrt (ε * matrixNormSq G (z - h.choose)) •
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    (fun _ => z)

private lemma shiftCoord1Oracle_apply {G : Matrix (Fin 2) (Fin 2) ℝ} {ε : ℝ}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} {z zStar : EuclideanSpace ℝ (Fin 2)}
    (hmin : IsUniqueMinOn g Set.univ zStar) :
    shiftCoord1Oracle G ε g z = zStar + Real.sqrt (ε * matrixNormSq G (z - zStar)) •
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  have hex : ∃ w, IsUniqueMinOn g Set.univ w := ⟨zStar, hmin⟩
  rw [shiftCoord1Oracle, dite_eq_left (h := Classical.propDecidable _) hex,
    uniqueMinOn_univ_unique hex.choose_spec hmin]

private lemma matrixNormSq_diag2 (d0 d1 : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    matrixNormSq (Matrix.diagonal ![d0, d1]) z = d0 * (z.ofLp 0) ^ 2 + d1 * (z.ofLp 1) ^ 2 := by
  rw [matrixNormSq_def]
  simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]; ring

private lemma shiftCoord1Oracle_isApproxMinOracle {b ε : ℝ} (hε : 0 ≤ ε) :
    IsApproxMinOracle (Matrix.diagonal ![1 + b ^ 2, 1]) ε ⊤
      (shiftCoord1Oracle (Matrix.diagonal ![1 + b ^ 2, 1]) ε) := by
  intro g z zStar hmin
  rw [matrixBall_top] at hmin
  rw [shiftCoord1Oracle_apply hmin, add_sub_cancel_left, matrixNormSq_diag2]
  have hprod_nn : 0 ≤ ε * matrixNormSq (Matrix.diagonal ![1 + b ^ 2, 1]) (z - zStar) :=
    mul_nonneg hε (by rw [matrixNormSq_diag2]; positivity)
  have hc0 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)).ofLp 0 = 0 := by
    simp
  have hc1 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)).ofLp 1 = 1 := by
    simp
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hc0, hc1, mul_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, mul_one, one_mul,
    Real.sq_sqrt hprod_nn, le_rfl]

private lemma l2_opNorm_diag2_b0 {b : ℝ} (hb : 0 < b) : ‖Matrix.diagonal ![b, (0 : ℝ)]‖ = b := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![b, (0 : ℝ)]
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hb.le (fun v => ?_)
    have hsq : ‖WithLp.toLp 2 (B *ᵥ v.ofLp)‖ ^ 2 ≤ (b * ‖v‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
      simp only [B, Fin.sum_univ_two, Matrix.mulVec_diagonal, Matrix.cons_val_zero,
        Matrix.cons_val_one, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg b, sq_nonneg (v.ofLp 1)]
    have hle := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg hb.le (norm_nonneg v))] at hle
  · let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have hle := Matrix.l2_opNorm_mulVec B e0
    have hBe0 : ‖WithLp.toLp 2 (B *ᵥ e0.ofLp)‖ = b := by
      have hsq : ‖WithLp.toLp 2 (B *ᵥ e0.ofLp)‖ ^ 2 = b ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [B, e0, Fin.sum_univ_two, Matrix.mulVec_diagonal]
      have hsq_r := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hb.le] at hsq_r
    have he0 : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [e0]
      have hsq_r := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at hsq_r
    change ‖WithLp.toLp 2 (B *ᵥ e0.ofLp)‖ ≤ ‖B‖ * ‖e0‖ at hle
    rw [hBe0, he0, mul_one] at hle; exact hle

/-- Sharpness witness for `quadSaddle_repaired_subopt_approx_bounds`: for every `b > 0` and
`ε > 0`, there exist a 2D strongly convex–concave quadratic with `σ̄ = b > 0`, valid global
oracles `Mx, My`, and a point `(x0, y0)` with `G(x0, y0) > 0` attaining exact equality
`F(x0, y0) = (1 - max ε ε · (1 + σ̄²)) G(x0, y0)`. -/
theorem quadSaddle_repaired_subopt_approx_sharp {b ε : ℝ} (hb : 0 < b) (hε0 : 0 < ε) :
    ∃ (A B C : Matrix (Fin 2) (Fin 2) ℝ)
      (Mx : (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (My : (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x0 y0 : EuclideanSpace ℝ (Fin 2)),
      let f := quadSaddle 0 0 0 A B C
      A.PosDef ∧ C.PosDef ∧ barSigma f 0 0 = b ∧ 0 < barSigma f 0 0 ∧
      0 < suboptError f x0 y0 ∧ IsApproxMinOracle (schurGXX f 0 0) ε ⊤ Mx ∧
      IsApproxMinOracle (schurGYY f 0 0) ε ⊤ My ∧
      oracleApproxGap Mx My f x0 y0 =
        (1 - max ε ε * (1 + (barSigma f 0 0) ^ 2)) * suboptError f x0 y0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1; let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![b, (0 : ℝ)]
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 + b ^ 2, (1 : ℝ)]
  let f := quadSaddle 0 (0 : EuclideanSpace ℝ (Fin 2)) (0 : EuclideanSpace ℝ (Fin 2)) A B C
  let Mx := shiftCoord1Oracle G ε; let My := shiftCoord1Oracle G ε
  let x0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let y0 : EuclideanSpace ℝ (Fin 2) := 0
  have hA : A.PosDef := Matrix.PosDef.one; have hC : C.PosDef := Matrix.PosDef.one
  have hGxx : schurGXX f 0 0 = G := by
    rw [quadSaddle_schurGXX_eq 0 0 0 B hA.isHermitian hC.isHermitian]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, C, G, sq]
  have hGyy : schurGYY f 0 0 = G := by
    rw [quadSaddle_schurGYY_eq 0 0 0 B hA.isHermitian hC.isHermitian]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, C, G, sq]
  have hBint : interactionMatrix f 0 0 = B := by
    rw [interactionMatrix_def, hGxx, hGyy, quadSaddle_hessXX 0 0 0 hA.isHermitian B C,
      quadSaddle_hessXY 0 0 0 hA.isHermitian B C]
    have h1 : (0 : ℝ) ≤ 1 + b ^ 2 := by positivity
    have hpos : 0 < Real.sqrt (1 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsqrt : CFC.sqrt G = Matrix.diagonal ![Real.sqrt (1 + b ^ 2), 1] := by
      refine (CFC.sqrt_eq_iff _ _
        (Matrix.nonneg_iff_posSemidef.mpr
          (Matrix.posSemidef_diagonal_iff.mpr fun i => by fin_cases i <;> simp [h1]))
        (Matrix.nonneg_iff_posSemidef.mpr
          (Matrix.posSemidef_diagonal_iff.mpr fun i => by
            fin_cases i <;> simp [Real.sqrt_nonneg]))).mpr ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [G, Matrix.mul_apply, Fin.sum_univ_two, Real.mul_self_sqrt h1]
    have hD_inv : (Matrix.diagonal ![Real.sqrt (1 + b ^ 2), (1 : ℝ)])⁻¹ =
        Matrix.diagonal ![(Real.sqrt (1 + b ^ 2))⁻¹, (1 : ℝ)] := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hpos.ne']
    rw [hsqrt, hD_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp
  have hsigma : barSigma f 0 0 = b := by rw [barSigma_def, hBint]; exact l2_opNorm_diag2_b0 hb
  have hGval : suboptError f x0 y0 = (1 + b ^ 2) / 2 := by
    rw [quadSaddle_suboptError_eq_approxSuboptError 0 0 0 hA hC x0 y0, approxSuboptError_def,
      hGxx, hGyy, sub_zero, sub_zero, matrixNormSq_zero, matrixNormSq_diag2]
    simp [x0]
  let xHat : EuclideanSpace ℝ (Fin 2) := 0 - WithLp.toLp 2 (A⁻¹ *ᵥ (B *ᵥ (y0 - 0).ofLp))
  let yHat : EuclideanSpace ℝ (Fin 2) := 0 + WithLp.toLp 2 (C⁻¹ *ᵥ (Bᵀ *ᵥ (x0 - 0).ofLp))
  have hxHat : xHat = 0 := by ext i; simp [xHat, y0]
  have hyHat : yHat = b • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [yHat, x0, C, B]
  have hnx : matrixNormSq G (x0 - xHat) = 1 + b ^ 2 := by
    rw [hxHat, sub_zero, matrixNormSq_diag2]; simp [x0]
  have hny : matrixNormSq G (y0 - yHat) = b ^ 2 * (1 + b ^ 2) := by
    rw [hyHat, matrixNormSq_diag2]; simp [y0]; ring
  have hnorm1 : ∀ s : ℝ, 0 ≤ s → matrixNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (Real.sqrt s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = s := fun s hs => by
    rw [matrixNormSq_def]; simp [dotProduct, Real.mul_self_sqrt hs]
  have hdiff := quadSaddle_suboptError_sub_oracleApproxGap 0 0 0 B hA hC Mx My x0 y0
  have hAx : matrixNormSq A (Mx (fun x' => f (x', y0)) x0 - xHat) = ε * (1 + b ^ 2) := by
    dsimp only [Mx]
    rw [shiftCoord1Oracle_apply (quadSaddle_isUniqueMinOn_x 0 0 0 hA B C y0), add_sub_cancel_left,
      hnx]
    exact hnorm1 _ (by positivity)
  have hCy : matrixNormSq C (My (fun y' => -f (x0, y')) y0 - yHat) =
      ε * (b ^ 2 * (1 + b ^ 2)) := by
    dsimp only [My]
    rw [shiftCoord1Oracle_apply (quadSaddle_isUniqueMinOn_y 0 0 0 A B hC x0), add_sub_cancel_left,
      hny]
    exact hnorm1 _ (by positivity)
  refine ⟨A, B, C, Mx, My, x0, y0, hA, hC, hsigma, hsigma.symm ▸ hb, by rw [hGval]; positivity,
    by rw [hGxx]; exact shiftCoord1Oracle_isApproxMinOracle hε0.le,
    by rw [hGyy]; exact shiftCoord1Oracle_isApproxMinOracle hε0.le, ?_⟩
  dsimp only [f, xHat, yHat] at hdiff hAx hCy
  rw [hAx, hCy, show suboptError (quadSaddle 0 0 0 A B C) x0 y0 = (1 + b ^ 2) / 2 from hGval]
    at hdiff
  rw [show barSigma (quadSaddle 0 0 0 A B C) 0 0 = b from hsigma, max_self,
    show suboptError (quadSaddle 0 0 0 A B C) x0 y0 = (1 + b ^ 2) / 2 from hGval]
  linarith

/-! ### Section 5: Suboptimality Error Decay from Oracle-Approximated Gap Decay -/

/-- Decay transfer from the oracle-approximated gap `F` to the exact suboptimality error `G`
(Section 5.1, `gecco.tex:571-572`): if `c G(x, y) ≤ F(x, y)` with `c > 0`,
`F(x₀, y₀) ≤ G(x₀, y₀)`, `0 ≤ γ̃`, and `F(x, y) ≤ γ̃^{2t} F(x₀, y₀)`, then
`G(x, y) ≤ c⁻¹ γ̃^{2t} G(x₀, y₀)`. -/
private lemma suboptError_le_of_oracleApproxGap_decay {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {Mx : (EuclideanSpace ℝ (Fin m) → ℝ) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {My : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x0 x : EuclideanSpace ℝ (Fin m)} {y0 y : EuclideanSpace ℝ (Fin n)}
    {c γTilde : ℝ} {t : ℕ} (hc : 0 < c)
    (hlower : c * suboptError f x y ≤ oracleApproxGap Mx My f x y)
    (hupper0 : oracleApproxGap Mx My f x0 y0 ≤ suboptError f x0 y0)
    (hγ : 0 ≤ γTilde)
    (hdecay : oracleApproxGap Mx My f x y ≤ γTilde ^ (2 * t) * oracleApproxGap Mx My f x0 y0) :
    suboptError f x y ≤ c⁻¹ * γTilde ^ (2 * t) * suboptError f x0 y0 := by
  have hchain : c * suboptError f x y ≤ γTilde ^ (2 * t) * suboptError f x0 y0 :=
    le_trans hlower (le_trans hdecay (mul_le_mul_of_nonneg_left hupper0 (pow_nonneg hγ (2 * t))))
  have hmul := mul_le_mul_of_nonneg_left hchain (inv_nonneg.mpr hc.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul, ← mul_assoc] at hmul

/-- Instantiated decay transfer for convex–concave quadratics using the sharp repaired constant
`c = 1 - max ε_x ε_y · (1 + σ̄²)` (Section 5.1, `gecco.tex:571-572`). -/
theorem quadSaddle_suboptError_decay_of_oracleApproxGap_decay {m n : ℕ} (c : ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n))
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin m) (Fin n) ℝ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hC : C.PosDef)
    {εx εy γTilde : ℝ} (hγ : 0 ≤ γTilde)
    (hpos : 0 < 1 - max εx εy * (1 + (barSigma (quadSaddle c xStar yStar A B C) xStar yStar) ^ 2))
    {Mx : (EuclideanSpace ℝ (Fin m) → ℝ) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {My : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hMx : IsApproxMinOracle (schurGXX (quadSaddle c xStar yStar A B C) xStar yStar) εx ⊤ Mx)
    (hMy : IsApproxMinOracle (schurGYY (quadSaddle c xStar yStar A B C) xStar yStar) εy ⊤ My)
    {x0 x : EuclideanSpace ℝ (Fin m)} {y0 y : EuclideanSpace ℝ (Fin n)} {t : ℕ}
    (hdecay : oracleApproxGap Mx My (quadSaddle c xStar yStar A B C) x y ≤
      γTilde ^ (2 * t) * oracleApproxGap Mx My (quadSaddle c xStar yStar A B C) x0 y0) :
    suboptError (quadSaddle c xStar yStar A B C) x y ≤
      (1 - max εx εy * (1 + (barSigma (quadSaddle c xStar yStar A B C) xStar yStar) ^ 2))⁻¹ *
        γTilde ^ (2 * t) * suboptError (quadSaddle c xStar yStar A B C) x0 y0 :=
  suboptError_le_of_oracleApproxGap_decay hpos
    (quadSaddle_repaired_subopt_approx_bounds c xStar yStar hA hC hMx hMy x y).1
    (quadSaddle_repaired_subopt_approx_bounds c xStar yStar hA hC hMx hMy x0 y0).2
    hγ hdecay

end

end Papers.arxiv_2103_15985
