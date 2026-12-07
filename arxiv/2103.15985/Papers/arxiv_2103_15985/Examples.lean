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
public import Papers.arxiv_2103_15985.Discussion
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Section 6 Examples and Non-Degenerate Joint-Hypothesis Witnesses

Formalizes Section 6 Examples 1–3 of Akimoto (`arXiv:2103.15985v2`) and unconditional
non-degenerate joint-hypothesis witnesses for `thm_glc_repaired` (`ex2Fun 1 (1/20)`) and
`thm_llc_repaired` (`ex3Fun` at `ex3Z1`). All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2103_15985

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace Topology ContDiff

public section

/-! ### Private Matrix, Norm, and Calculus Helpers -/

private lemma cfc_sqrt_smul_one {m : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    CFC.sqrt (c • (1 : Matrix (Fin m) (Fin m) ℝ)) =
      Real.sqrt c • (1 : Matrix (Fin m) (Fin m) ℝ) :=
  (CFC.sqrt_eq_iff _ _ (Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul hc))
    (Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul (Real.sqrt_nonneg c)))).mpr <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Real.mul_self_sqrt hc]

private lemma inv_smul_one {m : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) :=
  Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

private lemma l2_opNorm_smul_one {m : ℕ} (hm : 0 < m) (c : ℝ) :
    ‖c • (1 : Matrix (Fin m) (Fin m) ℝ)‖ = |c| := by
  have hone : ‖(1 : Matrix (Fin m) (Fin m) ℝ)‖ = 1 := le_antisymm
    (by rw [Matrix.l2_opNorm_def]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
          simp [Matrix.toEuclideanLin])
    (by let e0 : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)
        have h := Matrix.l2_opNorm_mulVec (1 : Matrix (Fin m) (Fin m) ℝ) e0
        have h1 : (EuclideanSpace.equiv (Fin m) ℝ).symm
            ((1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ e0.ofLp) = e0 := by rw [Matrix.one_mulVec]; rfl
        rw [h1, show ‖e0‖ = 1 by simp [e0], mul_one] at h; exact h)
  rw [norm_smul, Real.norm_eq_abs, hone, mul_one]

private lemma scalar_hess_schur_and_barSigma {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) → ℝ}
    {xStar yStar : EuclideanSpace ℝ (Fin m)} {a b c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hHxx : hessXX f (xStar, yStar) = a • 1) (hHxy : hessXY f (xStar, yStar) = b • 1)
    (hHyx : hessYX f (xStar, yStar) = b • 1) (hHyy : hessYY f (xStar, yStar) = (-c) • 1) :
    schurGXX f xStar yStar = (a + b ^ 2 / c) • 1 ∧ schurGYY f xStar yStar = (c + b ^ 2 / a) • 1 ∧
    (0 < m → barSigma f xStar yStar = |b| / Real.sqrt (a * c)) := by
  have hneg : -hessYY f (xStar, yStar) = c • 1 := by rw [hHyy, ← neg_smul, neg_neg]
  have hGxx : schurGXX f xStar yStar = (a + b ^ 2 / c) • 1 := by
    rw [schurGXX_def, hHxx, hHxy, hHyx, hneg, inv_smul_one hc.ne']
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← add_smul]
    congr 1; ring
  have hGyy : schurGYY f xStar yStar = (c + b ^ 2 / a) • 1 := by
    rw [schurGYY_def, hHxx, hHxy, hHyx, hneg, inv_smul_one ha.ne']
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← add_smul]
    congr 1; ring
  refine ⟨hGxx, hGyy, fun hm => ?_⟩
  have hgx : 0 < a + b ^ 2 / c := by positivity
  have hgy : 0 < c + b ^ 2 / a := by positivity
  rw [barSigma_def, interactionMatrix_def, hGxx, hGyy, hHxx, hHxy, inv_smul_one ha.ne',
    cfc_sqrt_smul_one hgx.le, cfc_sqrt_smul_one hgy.le, inv_smul_one (Real.sqrt_ne_zero'.mpr hgy)]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    smul_smul]; rw [l2_opNorm_smul_one hm]
  set r := (Real.sqrt (c + b ^ 2 / a))⁻¹ * (b * (a⁻¹ * Real.sqrt (a + b ^ 2 / c)))
  have hsq : |r| ^ 2 = (|b| / Real.sqrt (a * c)) ^ 2 := by
    rw [sq_abs, div_pow, sq_abs, mul_pow, mul_pow, mul_pow, inv_pow, inv_pow,
      Real.sq_sqrt hgy.le, Real.sq_sqrt hgx.le, Real.sq_sqrt (mul_pos ha hc).le]
    have : a * c + b ^ 2 ≠ 0 := by positivity
    field_simp
  nlinarith [abs_nonneg r, show 0 ≤ |b| / Real.sqrt (a * c) by positivity]

private lemma posDef_fin1_iff (A : Matrix (Fin 1) (Fin 1) ℝ) : A.PosDef ↔ 0 < A 0 0 := by
  refine ⟨fun (hA : A.PosDef) => by
      simpa [dotProduct, Matrix.mulVec] using hA.dotProduct_mulVec_pos
        (x := fun _ : Fin 1 => (1 : ℝ)) (fun h0 => by simpa using congrFun h0 0),
    fun hpos => Matrix.PosDef.of_dotProduct_mulVec_pos
      (by ext i j; fin_cases i; fin_cases j; simp) fun x hx => ?_⟩
  have hx0 : x 0 ≠ 0 := fun h0 => hx (by ext i; fin_cases i; exact h0)
  rw [show star x ⬝ᵥ (A *ᵥ x) =
    A 0 0 * (x 0 * x 0) by simp [dotProduct, Matrix.mulVec, mul_left_comm]]
  exact mul_pos hpos (mul_self_pos.mpr hx0)

private lemma fin1_coord_norm_sq (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ ^ 2 = (u.ofLp 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Finset.univ_unique, Fin.default_eq_zero]

private lemma fin1_quadForm_smul_one (c : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    v.ofLp ⬝ᵥ ((c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ v.ofLp) = c * (v.ofLp 0) ^ 2 := by
  simp [dotProduct, Matrix.mulVec, sq, mul_left_comm]

private lemma fin1_ball_abs_sub_lt {y c : EuclideanSpace ℝ (Fin 1)} {r : ℝ} (hr : 0 < r)
    (hy : y ∈ Metric.ball c r) : |y.ofLp 0 - c.ofLp 0| < r := by
  have h2 := pow_lt_pow_left₀ (by simpa [Metric.mem_ball, dist_eq_norm] using hy : ‖y - c‖ < r)
    (norm_nonneg _) (by norm_num : 2 ≠ 0)
  rw [fin1_coord_norm_sq] at h2; exact (sq_lt_sq.mp (by simpa using h2)).trans_eq (abs_of_pos hr)

private noncomputable def fin1Proj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
    (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap

private lemma hasDerivAt_poly4 (c0 c1 c2 c3 c4 t : ℝ) :
    HasDerivAt (fun s : ℝ => c0 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3 + c4 * s ^ 4)
      (c1 + 2 * c2 * t + 3 * c3 * t ^ 2 + 4 * c4 * t ^ 3) t := by
  have h := ((((hasDerivAt_const t c0).add ((hasDerivAt_id t).const_mul c1)).add
    ((hasDerivAt_pow 2 t).const_mul c2)).add ((hasDerivAt_pow 3 t).const_mul c3)).add
    ((hasDerivAt_pow 4 t).const_mul c4)
  change HasDerivAt (((((fun _ => c0) + fun s => c1 * id s) + fun s => c2 * s ^ 2) +
    fun s => c3 * s ^ 3) + fun s => c4 * s ^ 4) _ t
  convert h using 1; ring

private lemma hasDerivAt_aff (c0 c1 t : ℝ) : HasDerivAt (fun s : ℝ => c0 + c1 * s) c1 t := by
  have h := (hasDerivAt_const t c0).add ((hasDerivAt_id t).const_mul c1)
  change HasDerivAt ((fun _ => c0) + fun s => c1 * id s) _ t; convert h using 1; ring

private lemma fderiv_fin1_eq {f : EuclideanSpace ℝ (Fin 1) → ℝ} {g : ℝ → ℝ} {d : ℝ}
    {x : EuclideanSpace ℝ (Fin 1)} (i : Fin 1) (hf : ∀ u, f u = g (u.ofLp 0))
    (hd : HasDerivAt g d (x.ofLp 0)) : fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) = d := by
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rw [show f = g ∘ fin1Proj from funext hf,
    (hd.comp_hasFDerivAt x fin1Proj.hasFDerivAt).fderiv]; simp [fin1Proj]

private lemma fderiv_fin1_vec_eq {f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {g : ℝ → ℝ} {d : ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hf : ∀ u, (f u).ofLp 0 = g (u.ofLp 0)) (hd : HasDerivAt g d (x.ofLp 0)) :
    (fderiv ℝ f x (EuclideanSpace.single 0 (1 : ℝ))).ofLp 0 = d := by
  let emb : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have heq : f = emb ∘ g ∘ fin1Proj := by ext u k; fin_cases k; simp [emb, fin1Proj, hf u]
  rw [heq, (emb.hasFDerivAt.comp x (hd.comp_hasFDerivAt x fin1Proj.hasFDerivAt)).fderiv]
  simp [emb, fin1Proj]

private lemma fin1_mat_eq_smul {M : Matrix (Fin 1) (Fin 1) ℝ} {c : ℝ} (h : M 0 0 = c) :
    M = c • 1 := by ext i j; fin_cases i; fin_cases j; simpa using h

private lemma quad_exp_lower_bound {r : ℝ} (hr : 0 ≤ r) :
    (1 / 4 : ℝ) ≤ 1 + (1 - r) * Real.exp (-(r / 2)) := by
  have hexp : 1 + r / 2 + (r / 2) ^ 2 / 2 ≤ Real.exp (r / 2) := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      Real.sum_le_exp_of_nonneg (show 0 ≤ r / 2 by linarith) 3
  have hmul : (r - 1) * Real.exp (-(r / 2)) ≤ 3 / 4 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos (r / 2))]
    nlinarith [sq_nonneg (r - 10 / 3)]
  linarith

private lemma norm_sq_eq_dot {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    ‖u‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]; simp

private lemma sqrt_one_div_100 : Real.sqrt (1 / 100 : ℝ) = 1 / 10 := by
  rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-! ### Section 1: Example 1 -/

/-- Example 1 quadratic convex–concave saddle function
`f₁(x, y) = ‖x‖² / 2 + b ⟪x, y⟫ - ‖y‖² / 2`. -/
noncomputable def ex1Fun (m : ℕ) (b : ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖p.1‖ ^ 2 / 2 + b * ⟪p.1, p.2⟫ - ‖p.2‖ ^ 2 / 2

/-- Definitional unfolding lemma for `ex1Fun`. -/
lemma ex1Fun_def (m : ℕ) (b : ℝ) (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    ex1Fun m b p = ‖p.1‖ ^ 2 / 2 + b * ⟪p.1, p.2⟫ - ‖p.2‖ ^ 2 / 2 := by rfl

/-- `ex1Fun m b` coincides with `quadSaddle 0 0 0 1 (b • 1) 1`. -/
theorem ex1Fun_eq_quadSaddle (m : ℕ) (b : ℝ) :
    ex1Fun m b = quadSaddle 0 0 0 (1 : Matrix (Fin m) (Fin m) ℝ) (b • 1) 1 := by
  ext ⟨x, y⟩; rw [ex1Fun_def, quadSaddle_def, norm_sq_eq_dot x, norm_sq_eq_dot y]
  simp only [sub_zero, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    zero_add, show ⟪x, y⟫ = x.ofLp ⬝ᵥ y.ofLp by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct_comm]]; ring

private lemma ex1Fun_contDiff (m : ℕ) (b : ℝ) : ContDiff ℝ 2 (ex1Fun m b) := by
  rw [show ex1Fun m b = fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      ⟪p.1, p.1⟫ / 2 + b * ⟪p.1, p.2⟫ - ⟪p.2, p.2⟫ / 2 by
    ext ⟨x, y⟩; simp only [ex1Fun_def, real_inner_self_eq_norm_sq]]
  exact (((contDiff_fst.inner ℝ contDiff_fst).div_const 2).add
    (contDiff_const.mul (contDiff_fst.inner ℝ contDiff_snd))).sub
    ((contDiff_snd.inner ℝ contDiff_snd).div_const 2)

private lemma ex1Fun_hess (m : ℕ) (b : ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    hessXX (ex1Fun m b) p = 1 ∧ hessXY (ex1Fun m b) p = b • 1 ∧
    hessYX (ex1Fun m b) p = b • 1 ∧ hessYY (ex1Fun m b) p = -1 := by
  rw [ex1Fun_eq_quadSaddle]
  exact ⟨quadSaddle_hessXX 0 0 0 Matrix.isHermitian_one (b • 1) 1 p,
    quadSaddle_hessXY 0 0 0 Matrix.isHermitian_one (b • 1) 1 p,
    by simpa [Matrix.transpose_smul, Matrix.transpose_one] using
      quadSaddle_hessYX 0 0 0 (1 : Matrix (Fin m) (Fin m) ℝ) (b • 1) Matrix.isHermitian_one p,
    quadSaddle_hessYY 0 0 0 (1 : Matrix (Fin m) (Fin m) ℝ) (b • 1) Matrix.isHermitian_one p⟩

/-- Example 1 belongs to `\mathcal{F}` with deviation parameter `δ = 0`. -/
theorem ex1Fun_inGlobalClassF (m : ℕ) (b : ℝ) : InGlobalClassF 0 (ex1Fun m b) 0 0 := by
  have hcd := ex1Fun_contDiff m b
  refine ⟨le_refl 0, zero_lt_one, hcd, ⟨1, (isStrongConvexConcave_iff_hess hcd).mpr
      ⟨zero_lt_one, fun x y v => by
        rw [(ex1Fun_hess m b (x, y)).1, Matrix.one_mulVec, one_mul, norm_sq_eq_dot],
      fun x y w => by
        rw [(ex1Fun_hess m b (x, y)).2.2.2, neg_neg, Matrix.one_mulVec, one_mul,
          norm_sq_eq_dot]⟩⟩, fun x _ y _ => ?_,
    fun x y => by simp [deltaXY_def, (ex1Fun_hess m b _).1, (ex1Fun_hess m b _).2.1],
    fun x y => by simp [deltaYX_def, (ex1Fun_hess m b _).2.2.1, (ex1Fun_hess m b _).2.2.2]⟩
  simp only [Function.curry_apply, ex1Fun_def, norm_zero, inner_zero_left, inner_zero_right,
    mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero]
  linarith [show 0 ≤ ‖x‖ ^ 2 / 2 by positivity, show 0 ≤ ‖y‖ ^ 2 / 2 by positivity]

/-- Greatest singular value `\bar{\sigma} = |b|` for Example 1. -/
theorem ex1Fun_barSigma {m : ℕ} (hm : 0 < m) (b : ℝ) : barSigma (ex1Fun m b) 0 0 = |b| := by
  obtain ⟨h1, h2, h3, h4⟩ := ex1Fun_hess m b (0, 0)
  simpa using (scalar_hess_schur_and_barSigma (a := 1) (b := b) (c := 1) zero_lt_one zero_lt_one
    (by simpa using h1) h2 h3 (by simpa using h4)).2.2 hm

/-- Exact threshold learning rate `\bar{\eta}`, optimal learning rate `\eta^*`, and repaired
optimal convergence rate `\bar{\gamma}^*` for Example 1 at `\bar{\epsilon} = 0`. -/
theorem ex1Fun_exact_params {m : ℕ} (hm : 0 < m) (b : ℝ) :
    etaThreshold (barSigma (ex1Fun m b) 0 0) 0 = 2 / (1 + b ^ 2) ∧
    optimalEta (barSigma (ex1Fun m b) 0 0) 0 = 1 / (1 + b ^ 2) ∧
    repairedOptimalGamma (barSigma (ex1Fun m b) 0 0) 0 = |b| / Real.sqrt (1 + b ^ 2) := by
  rw [ex1Fun_barSigma hm b, etaThreshold_def, optimalEta_zero, repairedOptimalGamma_zero, sq_abs]
  exact ⟨by ring, rfl, rfl⟩

/-! ### Section 2: Example 2 -/

/-- Example 2 globally strongly convex–concave non-quadratic saddle function
`f₂(x, y) = f₁(x, y) - exp(-‖x‖² / 2) + exp(-‖y‖² / 2)`. -/
noncomputable def ex2Fun (m : ℕ) (b : ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) : ℝ :=
  ex1Fun m b p - Real.exp (-(‖p.1‖ ^ 2 / 2)) + Real.exp (-(‖p.2‖ ^ 2 / 2))

/-- Definitional unfolding lemma for `ex2Fun`. -/
lemma ex2Fun_def (m : ℕ) (b : ℝ) (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    ex2Fun m b p =
      ex1Fun m b p - Real.exp (-(‖p.1‖ ^ 2 / 2)) + Real.exp (-(‖p.2‖ ^ 2 / 2)) := by rfl

private noncomputable def ex2HessBlock {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Fin m) ℝ :=
  (1 + Real.exp (-(‖u‖ ^ 2 / 2))) • (1 : Matrix (Fin m) (Fin m) ℝ) -
    Real.exp (-(‖u‖ ^ 2 / 2)) • Matrix.vecMulVec u.ofLp u.ofLp

private lemma hasFDerivAt_half_norm_sq {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin m) => ‖v‖ ^ 2 / 2) (innerSL ℝ u) u := by
  rw [show (fun v : EuclideanSpace ℝ (Fin m) => ‖v‖ ^ 2 / 2) = fun v => (1 / 2 : ℝ) * ⟪v, v⟫ by
    ext v; rw [real_inner_self_eq_norm_sq]; ring]
  have h1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin m) => (1 / 2 : ℝ) * ⟪v, v⟫)
      ((1 / 2 : ℝ) • ((fderivInnerCLM ℝ (u, u)).comp
        ((ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _)))) u :=
    ((hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)).const_mul (1 / 2 : ℝ)
  have hclm : (1 / 2 : ℝ) • ((fderivInnerCLM ℝ (u, u)).comp
      ((ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _))) = innerSL ℝ u := by
    ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply, smul_eq_mul,
      real_inner_comm v u]; ring
  rwa [hclm] at h1

private lemma hasFDerivAt_gauss {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin m) => Real.exp (-(‖v‖ ^ 2 / 2)))
      (Real.exp (-(‖u‖ ^ 2 / 2)) • (-(innerSL ℝ u))) u :=
  show HasFDerivAt (Real.exp ∘ fun v : EuclideanSpace ℝ (Fin m) => -(‖v‖ ^ 2 / 2)) _ u from
    (Real.hasDerivAt_exp (-(‖u‖ ^ 2 / 2))).comp_hasFDerivAt u (hasFDerivAt_half_norm_sq u).neg

private lemma ex2Fun_grad (m : ℕ) (b : ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    gradX (ex2Fun m b) p = p.1 + b • p.2 + Real.exp (-(‖p.1‖ ^ 2 / 2)) • p.1 ∧
    gradY (ex2Fun m b) p = b • p.1 - p.2 - Real.exp (-(‖p.2‖ ^ 2 / 2)) • p.2 := by
  have hlin : ∀ z v : EuclideanSpace ℝ (Fin m),
      HasFDerivAt (fun u => b * ⟪u, z⟫) (innerSL ℝ (b • z)) v := fun z v => by
    convert (innerSL ℝ (b • z)).hasFDerivAt using 1
    ext u; simp [innerSL_apply_apply, real_inner_comm u z]
  constructor
  · have htot : HasFDerivAt (fun x' => ex2Fun m b (x', p.2))
        ((innerSL ℝ p.1 + innerSL ℝ (b • p.2) - 0) -
          Real.exp (-(‖p.1‖ ^ 2 / 2)) • (-(innerSL ℝ p.1)) + 0) p.1 :=
      ((((hasFDerivAt_half_norm_sq p.1).add (hlin p.2 p.1)).sub
        (hasFDerivAt_const (‖p.2‖ ^ 2 / 2) p.1)).sub (hasFDerivAt_gauss p.1)).add
        (hasFDerivAt_const (Real.exp (-(‖p.2‖ ^ 2 / 2))) p.1)
    ext i; rw [gradX_ofLp, htot.fderiv]
    simp [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, sub_neg_eq_add]
  · have htot : HasFDerivAt (fun y' => ex2Fun m b (p.1, y'))
        ((0 + innerSL ℝ (b • p.1) - innerSL ℝ p.2) - 0 +
          Real.exp (-(‖p.2‖ ^ 2 / 2)) • (-(innerSL ℝ p.2))) p.2 :=
      ((((hasFDerivAt_const (‖p.1‖ ^ 2 / 2) p.2).add
        (by simpa only [real_inner_comm p.1] using hlin p.1 p.2)).sub
        (hasFDerivAt_half_norm_sq p.2)).sub
        (hasFDerivAt_const (Real.exp (-(‖p.1‖ ^ 2 / 2))) p.2)).add (hasFDerivAt_gauss p.2)
    ext j; rw [gradY_ofLp, htot.fderiv]
    simp [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, sub_eq_add_neg]

private lemma fderiv_id_add_gauss_smul {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    (fderiv ℝ (fun v : EuclideanSpace ℝ (Fin m) => v + Real.exp (-(‖v‖ ^ 2 / 2)) • v) u
      (EuclideanSpace.single j (1 : ℝ))).ofLp i = ex2HessBlock u i j := by
  have hd : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin m) => v + Real.exp (-(‖v‖ ^ 2 / 2)) • v)
      (ContinuousLinearMap.id ℝ _ + (Real.exp (-(‖u‖ ^ 2 / 2)) • ContinuousLinearMap.id ℝ _ +
        (Real.exp (-(‖u‖ ^ 2 / 2)) • (-(innerSL ℝ u))).smulRight u)) u :=
    (hasFDerivAt_id u).add ((hasFDerivAt_gauss u).smul (hasFDerivAt_id u))
  rw [hd.fderiv]
  simp only [ex2HessBlock, add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, neg_apply, innerSL_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply]
  rw [show (EuclideanSpace.single j (1 : ℝ)).ofLp ⬝ᵥ u.ofLp = u.ofLp j by simp [dotProduct],
    show (EuclideanSpace.single j (1 : ℝ)).ofLp i = if i = j then 1 else 0 by simp]
  split_ifs <;> ring

private lemma ex2Fun_hess (m : ℕ) (b : ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    hessXX (ex2Fun m b) p = ex2HessBlock p.1 ∧ hessYY (ex2Fun m b) p = -ex2HessBlock p.2 ∧
    hessXY (ex2Fun m b) p = b • 1 ∧ hessYX (ex2Fun m b) p = b • 1 := by
  have hsmul : ∀ z : EuclideanSpace ℝ (Fin m),
      HasFDerivAt (fun v : EuclideanSpace ℝ (Fin m) => b • v)
        (b • ContinuousLinearMap.id ℝ _) z := fun z => (hasFDerivAt_id z).const_smul b
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j
  · rw [hessXX_apply, show (fun x' => gradX (ex2Fun m b) (x', p.2)) =
        fun x' => (x' + Real.exp (-(‖x'‖ ^ 2 / 2)) • x') + b • p.2 from
      funext fun x' => by rw [(ex2Fun_grad m b (x', p.2)).1]; abel,
      fderiv_add_const, fderiv_id_add_gauss_smul]
  · rw [hessYY_apply, show (fun y' => gradY (ex2Fun m b) (p.1, y')) =
        fun y' => -(y' + Real.exp (-(‖y'‖ ^ 2 / 2)) • y') + b • p.1 from
      funext fun y' => by rw [(ex2Fun_grad m b (p.1, y')).2]; abel,
      fderiv_add_const, fderiv_fun_neg (𝕜 := ℝ), neg_apply, PiLp.neg_apply,
      fderiv_id_add_gauss_smul, Matrix.neg_apply]
  · rw [hessXY_apply, show (fun y' => gradX (ex2Fun m b) (p.1, y')) =
        fun y' => b • y' + (p.1 + Real.exp (-(‖p.1‖ ^ 2 / 2)) • p.1) from
      funext fun y' => by rw [(ex2Fun_grad m b (p.1, y')).1]; abel,
      fderiv_add_const, (hsmul p.2).fderiv]; simp [Matrix.one_apply]
  · rw [hessYX_apply, show (fun x' => gradY (ex2Fun m b) (x', p.2)) =
        fun x' => b • x' + (-p.2 - Real.exp (-(‖p.2‖ ^ 2 / 2)) • p.2) from
      funext fun x' => by rw [(ex2Fun_grad m b (x', p.2)).2]; abel,
      fderiv_add_const, (hsmul p.1).fderiv]; simp [Matrix.one_apply]

/-- Smoothness (`C²`) of Example 2. -/
theorem ex2Fun_contDiff (m : ℕ) (b : ℝ) : ContDiff ℝ 2 (ex2Fun m b) :=
  ((ex1Fun_contDiff m b).sub (by simpa [real_inner_self_eq_norm_sq] using
      (((contDiff_fst.inner ℝ contDiff_fst).div_const 2).neg).exp)).add
    (by simpa [real_inner_self_eq_norm_sq] using
      (((contDiff_snd.inner ℝ contDiff_snd).div_const 2).neg).exp)

/-- Hessian blocks and Schur complements of Example 2 at the saddle point `(0, 0)`. -/
theorem ex2Fun_hess_at_zero (m : ℕ) (b : ℝ) :
    hessXX (ex2Fun m b) (0, 0) = (2 : ℝ) • 1 ∧ hessYY (ex2Fun m b) (0, 0) = (-2 : ℝ) • 1 ∧
    hessXY (ex2Fun m b) (0, 0) = b • 1 ∧ hessYX (ex2Fun m b) (0, 0) = b • 1 ∧
    schurGXX (ex2Fun m b) 0 0 = ((4 + b ^ 2) / 2) • 1 ∧
    schurGYY (ex2Fun m b) 0 0 = ((4 + b ^ 2) / 2) • 1 := by
  have hb0 : ex2HessBlock (0 : EuclideanSpace ℝ (Fin m)) = (2 : ℝ) • 1 := by
    ext i j; simp [ex2HessBlock, Matrix.one_apply]; split_ifs <;> ring
  obtain ⟨h1, h2, hHxy, hHyx⟩ := ex2Fun_hess m b (0, 0)
  have hHxx : hessXX (ex2Fun m b) (0, 0) = (2 : ℝ) • 1 := h1.trans hb0
  have hHyy : hessYY (ex2Fun m b) (0, 0) = (-2 : ℝ) • 1 := by rw [h2, hb0, neg_smul]
  obtain ⟨hGxx, hGyy, _⟩ := scalar_hess_schur_and_barSigma (a := 2) (b := b) (c := 2)
    (by norm_num) (by norm_num) hHxx hHxy hHyx hHyy
  rw [show (2 + b ^ 2 / 2 : ℝ) = (4 + b ^ 2) / 2 by ring] at hGxx hGyy
  exact ⟨hHxx, hHyy, hHxy, hHyx, hGxx, hGyy⟩

/-- Greatest singular value `\bar{\sigma} = |b| / 2` for Example 2. -/
theorem ex2Fun_barSigma {m : ℕ} (hm : 0 < m) (b : ℝ) : barSigma (ex2Fun m b) 0 0 = |b| / 2 := by
  obtain ⟨hHxx, hHyy, hHxy, hHyx, _, _⟩ := ex2Fun_hess_at_zero m b
  rw [(scalar_hess_schur_and_barSigma (a := 2) (b := b) (c := 2)
    (by norm_num) (by norm_num) hHxx hHxy hHyx hHyy).2.2 hm,
    show (2 * 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma ex2_hess_quad_ge_quarter {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (ex2HessBlock u *ᵥ v.ofLp) := by
  have hvv : Matrix.vecMulVec u.ofLp u.ofLp *ᵥ v.ofLp = ⟪u, v⟫ • u.ofLp := by
    ext i; simp only [Matrix.vecMulVec_mulVec, Pi.smul_apply, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm u.ofLp v.ofLp]; ring
  rw [ex2HessBlock, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    hvv, dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, ← norm_sq_eq_dot, show v.ofLp ⬝ᵥ u.ofLp = ⟪u, v⟫ by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp]
  have hcs : ⟪u, v⟫ ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u v) 2
  nlinarith [(Real.exp_pos (-(‖u‖ ^ 2 / 2))).le, quad_exp_lower_bound (sq_nonneg ‖u‖),
    sq_nonneg ‖v‖]

/-- Example 2 is globally strongly convex–concave (with modulus `μ = 1 / 4`). -/
theorem ex2Fun_isStrongConvexConcave (m : ℕ) (b : ℝ) :
    ∃ μ, IsStrongConvexConcave μ (ex2Fun m b) :=
  ⟨1 / 4, (isStrongConvexConcave_iff_hess (ex2Fun_contDiff m b)).mpr ⟨by norm_num,
    fun x y v => by rw [(ex2Fun_hess m b (x, y)).1]; exact ex2_hess_quad_ge_quarter x v,
    fun x y w => by rw [(ex2Fun_hess m b (x, y)).2.1, neg_neg]; exact ex2_hess_quad_ge_quarter y w⟩⟩

/-- `(0, 0)` is the global saddle point of Example 2. -/
theorem ex2Fun_isGlobalSaddlePoint (m : ℕ) (b : ℝ) :
    IsGlobalSaddlePoint (ex2Fun m b) 0 0 := fun x _ y _ => by
  simp only [Function.curry_apply, ex2Fun_def, ex1Fun_def, norm_zero, inner_zero_left,
    inner_zero_right, mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero,
    add_zero, zero_sub]
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (show 0 ≤ ‖x‖ ^ 2 / 2 by positivity)),
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (show 0 ≤ ‖y‖ ^ 2 / 2 by positivity)),
    show 0 ≤ ‖x‖ ^ 2 / 2 by positivity, show 0 ≤ ‖y‖ ^ 2 / 2 by positivity]

private lemma ex2_conj_schur_cancel {m : ℕ} (b : ℝ) (M : Matrix (Fin m) (Fin m) ℝ) :
    CFC.sqrt (schurGXX (ex2Fun m b) 0 0) * M * (CFC.sqrt (schurGYY (ex2Fun m b) 0 0))⁻¹ = M ∧
    CFC.sqrt (schurGYY (ex2Fun m b) 0 0) * M * (CFC.sqrt (schurGXX (ex2Fun m b) 0 0))⁻¹ = M := by
  obtain ⟨_, _, _, _, hGxx, hGyy⟩ := ex2Fun_hess_at_zero m b
  have hc : 0 < (4 + b ^ 2) / 2 := by positivity
  have hsr : Real.sqrt ((4 + b ^ 2) / 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hc
  constructor <;> rw [hGxx, hGyy, cfc_sqrt_smul_one hc.le, inv_smul_one hsr, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hsr, one_smul]

/-- For every `m > 0` and `b > 0`, the normalized Hessian-ratio deviation of Example 2 strictly
exceeds `b / 2`. -/
theorem ex2Fun_delta_gt_half_b {m : ℕ} (hm : 0 < m) {b : ℝ} (hb : 0 < b) :
    ∃ x : EuclideanSpace ℝ (Fin m),
      b / 2 < ‖CFC.sqrt (schurGXX (ex2Fun m b) 0 0) * deltaXY (ex2Fun m b) 0 0 x 0 *
        (CFC.sqrt (schurGYY (ex2Fun m b) 0 0))⁻¹‖ := by
  let e0 : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)
  refine ⟨(2 : ℝ) • e0, ?_⟩
  rw [(ex2_conj_schur_cancel b _).1]
  obtain ⟨hHxx0, _, hHxy0, _, _, _⟩ := ex2Fun_hess_at_zero m b
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hx_sq : ‖(2 : ℝ) • e0‖ ^ 2 = 4 := by
    rw [norm_smul, he0, Real.norm_of_nonneg (by norm_num)]; norm_num
  let lam : ℝ := 1 - 3 * Real.exp (-2)
  have hlam_pos : 0 < lam := by
    have hq := quad_exp_lower_bound (by norm_num : (0 : ℝ) ≤ 4)
    rw [show -(4 / 2 : ℝ) = -2 by norm_num] at hq; linarith
  have hlam_lt : lam < 1 := by dsimp only [lam]; linarith [Real.exp_pos (-2 : ℝ)]
  have hHxx_e0 : hessXX (ex2Fun m b) ((2 : ℝ) • e0, 0) *ᵥ e0.ofLp = lam • e0.ofLp := by
    rw [(ex2Fun_hess m b ((2 : ℝ) • e0, 0)).1, ex2HessBlock, hx_sq,
      show -(4 / 2 : ℝ) = -2 by norm_num, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      show ((2 : ℝ) • e0).ofLp ⬝ᵥ e0.ofLp = 2 by simp [e0, dotProduct]]
    ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, WithLp.ofLp_smul, lam]; ring
  obtain ⟨_, hscc⟩ := ex2Fun_isStrongConvexConcave m b
  have hdet : IsUnit (hessXX (ex2Fun m b) ((2 : ℝ) • e0, 0)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hessXX_posDef_of_strongConvexOn
      (ex2Fun_contDiff m b).contDiffAt isOpen_univ (Set.mem_univ _) hscc.1
      (hscc.2.1 0 (Set.mem_univ _))).isUnit
  have hinv_e0 : (hessXX (ex2Fun m b) ((2 : ℝ) • e0, 0))⁻¹ *ᵥ e0.ofLp = lam⁻¹ • e0.ofLp := by
    calc _ = (hessXX (ex2Fun m b) ((2 : ℝ) • e0, 0))⁻¹ *ᵥ
            (hessXX (ex2Fun m b) ((2 : ℝ) • e0, 0) *ᵥ (lam⁻¹ • e0.ofLp)) := by
          rw [Matrix.mulVec_smul, hHxx_e0, smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul]
      _ = lam⁻¹ • e0.ofLp := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hdelta_e0 :
      deltaXY (ex2Fun m b) 0 0 ((2 : ℝ) • e0) 0 *ᵥ e0.ofLp = (b * lam⁻¹ - b / 2) • e0.ofLp := by
    rw [deltaXY_def, (ex2Fun_hess m b ((2 : ℝ) • e0, 0)).2.2.1, hHxx0, hHxy0,
      inv_smul_one (by norm_num : (2 : ℝ) ≠ 0), Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, hinv_e0,
      smul_smul, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, ← sub_smul]; congr 1; ring
  have hle := Matrix.l2_opNorm_mulVec (deltaXY (ex2Fun m b) 0 0 ((2 : ℝ) • e0) 0) e0
  rw [he0, mul_one, hdelta_e0, show (EuclideanSpace.equiv (Fin m) ℝ).symm
      ((b * lam⁻¹ - b / 2) • e0.ofLp) = (b * lam⁻¹ - b / 2) • e0 by ext i; simp,
    norm_smul, he0, mul_one, Real.norm_eq_abs] at hle
  exact lt_of_lt_of_le (by nlinarith [(one_lt_inv₀ hlam_pos).mpr hlam_lt])
    (le_trans (le_abs_self _) hle)

/-- For `b = 10` and `m > 0`, Example 2 does not belong to `\mathcal{F}` for any `δ`. -/
theorem ex2Fun_b10_not_inGlobalClassF {m : ℕ} (hm : 0 < m) (δ : ℝ) :
    ¬ InGlobalClassF δ (ex2Fun m 10) 0 0 := fun hF => by
  obtain ⟨x, hx⟩ := ex2Fun_delta_gt_half_b hm (by norm_num : (0 : ℝ) < 10)
  linarith [hF.2.1, hF.2.2.2.2.2.1 x 0]

/-- Exact local convergence parameters of Example 2 at `\bar{\epsilon} = 0`, correcting the
factor-of-2 arithmetic slip in the source formula. -/
theorem ex2Fun_local_exact_params {m : ℕ} (hm : 0 < m) (b : ℝ) :
    etaThreshold (barSigma (ex2Fun m b) 0 0) 0 = 8 / (4 + b ^ 2) ∧
    optimalEta (barSigma (ex2Fun m b) 0 0) 0 = 4 / (4 + b ^ 2) := by
  rw [ex2Fun_barSigma hm b, etaThreshold_def, optimalEta_zero, div_pow, sq_abs]
  simp only [sub_zero, zero_pow (by norm_num : 2 ≠ 0), mul_one]
  constructor <;> (rw [div_eq_div_iff (by positivity) (by positivity)]; ring)

/-- Refutation of the literal Example 2 local-parameter formulas in Section 6.2 (`gecco.tex:1136`):
at `m = 10` and `b = 10` with `\bar{\epsilon} = 0`, the true threshold and optimal step size are
`8 / (4 + 10²)` and `4 / (4 + 10²)`, refuting the printed formulas `4 / (4 + b²)` and
`2 / (4 + b²)`. -/
theorem counterexample_ex2_local_exact_params :
    etaThreshold (barSigma (ex2Fun 10 10) 0 0) 0 ≠ 4 / (4 + (10 : ℝ) ^ 2) ∧
    optimalEta (barSigma (ex2Fun 10 10) 0 0) 0 ≠ 2 / (4 + (10 : ℝ) ^ 2) := by
  obtain ⟨h1, h2⟩ := ex2Fun_local_exact_params (m := 10) (by norm_num) 10
  rw [h1, h2]
  constructor <;> norm_num

/-! ### Section 3: Example 3 -/

/-- Example 3 polynomial saddle function
`f₃(x, y) = 2 x² + 4 x y + y² + (4/3) y³ - (1/4) y⁴`. -/
noncomputable def ex3Fun (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  2 * (p.1.ofLp 0) ^ 2 + 4 * p.1.ofLp 0 * p.2.ofLp 0 + (p.2.ofLp 0) ^ 2 +
    (4 / 3 : ℝ) * (p.2.ofLp 0) ^ 3 - (1 / 4 : ℝ) * (p.2.ofLp 0) ^ 4

/-- Definitional unfolding lemma for `ex3Fun`. -/
lemma ex3Fun_def (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    ex3Fun p = 2 * (p.1.ofLp 0) ^ 2 + 4 * p.1.ofLp 0 * p.2.ofLp 0 + (p.2.ofLp 0) ^ 2 +
      (4 / 3 : ℝ) * (p.2.ofLp 0) ^ 3 - (1 / 4 : ℝ) * (p.2.ofLp 0) ^ 4 := by rfl

/-- First critical point `z₀ = (0, 0)` of Example 3. -/
noncomputable def ex3Z0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := (0, 0)

/-- Second critical point `z₁ = (-2 - √2, 2 + √2)` of Example 3. -/
noncomputable def ex3Z1 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
  (WithLp.toLp 2 ![-2 - Real.sqrt 2], WithLp.toLp 2 ![2 + Real.sqrt 2])

/-- Third critical point `z₂ = (-2 + √2, 2 - √2)` of Example 3. -/
noncomputable def ex3Z2 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
  (WithLp.toLp 2 ![-2 + Real.sqrt 2], WithLp.toLp 2 ![2 - Real.sqrt 2])

/-- Smoothness (`C²`) of Example 3. -/
theorem ex3Fun_contDiff : ContDiff ℝ 2 ex3Fun := by
  have hx : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
      p.1.ofLp 0) := fin1Proj.contDiff.comp contDiff_fst
  have hy : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
      p.2.ofLp 0) := fin1Proj.contDiff.comp contDiff_snd
  exact ((((contDiff_const.mul (hx.pow 2)).add ((contDiff_const.mul hx).mul hy)).add
    (hy.pow 2)).add (contDiff_const.mul (hy.pow 3))).sub (contDiff_const.mul (hy.pow 4))

private lemma ex3Fun_grad (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    gradX ex3Fun p = WithLp.toLp 2 ![4 * p.1.ofLp 0 + 4 * p.2.ofLp 0] ∧
    gradY ex3Fun p = WithLp.toLp 2
      ![4 * p.1.ofLp 0 + 2 * p.2.ofLp 0 + 4 * (p.2.ofLp 0) ^ 2 - (p.2.ofLp 0) ^ 3] := by
  refine ⟨?_, ?_⟩ <;> ext i
  · rw [gradX_ofLp, fderiv_fin1_eq i (fun u => by simp only [ex3Fun_def]; ring)
      (hasDerivAt_poly4
        ((p.2.ofLp 0) ^ 2 + (4 / 3 : ℝ) * (p.2.ofLp 0) ^ 3 - (1 / 4 : ℝ) * (p.2.ofLp 0) ^ 4)
        (4 * p.2.ofLp 0) 2 0 0 (p.1.ofLp 0))]; fin_cases i; simp; ring
  · rw [gradY_ofLp, fderiv_fin1_eq i (fun u => by simp only [ex3Fun_def]; ring)
      (hasDerivAt_poly4 (2 * (p.1.ofLp 0) ^ 2) (4 * p.1.ofLp 0) 1 (4 / 3) (-(1 / 4))
        (p.2.ofLp 0))]; fin_cases i; simp; ring

private lemma ex3Fun_hess (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    hessXX ex3Fun p = (4 : ℝ) • 1 ∧ hessXY ex3Fun p = (4 : ℝ) • 1 ∧
    hessYX ex3Fun p = (4 : ℝ) • 1 ∧
    hessYY ex3Fun p = (2 + 8 * p.2.ofLp 0 - 3 * (p.2.ofLp 0) ^ 2) • 1 :=
  ⟨fin1_mat_eq_smul <| by
      rw [hessXX_apply, fderiv_fin1_vec_eq (fun u => by simp [(ex3Fun_grad (u, p.2)).1]; ring)
        (hasDerivAt_aff (4 * p.2.ofLp 0) 4 (p.1.ofLp 0))],
    fin1_mat_eq_smul <| by
      rw [hessXY_apply, fderiv_fin1_vec_eq (fun u => by simp [(ex3Fun_grad (p.1, u)).1])
        (hasDerivAt_aff (4 * p.1.ofLp 0) 4 (p.2.ofLp 0))],
    fin1_mat_eq_smul <| by
      rw [hessYX_apply, fderiv_fin1_vec_eq (fun u => by simp [(ex3Fun_grad (u, p.2)).2]; ring)
        (hasDerivAt_aff (2 * p.2.ofLp 0 + 4 * (p.2.ofLp 0) ^ 2 - (p.2.ofLp 0) ^ 3) 4 (p.1.ofLp 0))],
    fin1_mat_eq_smul <| by
      rw [hessYY_apply, fderiv_fin1_vec_eq (fun u => by simp [(ex3Fun_grad (p.1, u)).2]; ring)
        (hasDerivAt_poly4 (4 * p.1.ofLp 0) 2 4 (-1) 0 (p.2.ofLp 0))]; ring⟩

/-- Exact classification of critical points of Example 3: `z₀`, `z₁`, and `z₂`. -/
theorem ex3Fun_critical_iff (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    gradX ex3Fun p = 0 ∧ gradY ex3Fun p = 0 ↔ p = ex3Z0 ∨ p = ex3Z1 ∨ p = ex3Z2 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · rintro ⟨hx, hy⟩
    have hx0 : 4 * p.1.ofLp 0 + 4 * p.2.ofLp 0 = 0 := by
      simpa [(ex3Fun_grad p).1] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v.ofLp 0) hx
    have hy0 : 4 * p.1.ofLp 0 + 2 * p.2.ofLp 0 + 4 * (p.2.ofLp 0) ^ 2 - (p.2.ofLp 0) ^ 3 = 0 := by
      simpa [(ex3Fun_grad p).2] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v.ofLp 0) hy
    have hxy : p.1.ofLp 0 = -p.2.ofLp 0 := by linarith
    have hfac : p.2.ofLp 0 * ((p.2.ofLp 0 - (2 + Real.sqrt 2)) *
        (p.2.ofLp 0 - (2 - Real.sqrt 2))) = 0 := by
      linear_combination -hy0 + 4 * hxy - p.2.ofLp 0 * hsq2
    rcases mul_eq_zero.mp hfac with hyz | hrest
    · left; ext i <;> (fin_cases i; simp [ex3Z0, hyz, hxy])
    · rcases mul_eq_zero.mp hrest with hy1 | hy2
      · right; left; have h1 := sub_eq_zero.mp hy1
        refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i; simp [ex3Z1, h1, hxy]); ring
      · right; right; have h2 := sub_eq_zero.mp hy2
        refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i; simp [ex3Z2, h2, hxy]); ring
  · rintro (rfl | rfl | rfl) <;>
      (constructor <;> (ext i; fin_cases i; simp [(ex3Fun_grad _).1, (ex3Fun_grad _).2,
        ex3Z0, ex3Z1, ex3Z2]))
    · ring
    · linear_combination (-2 - Real.sqrt 2) * hsq2
    · ring
    · linear_combination (-2 + Real.sqrt 2) * hsq2

/-- `z₁ = (-2 - √2, 2 + √2)` is a strict `C²` saddle point of Example 3. -/
theorem ex3Fun_z1_isStrictC2SaddlePoint : IsStrictC2SaddlePoint ex3Fun ex3Z1.1 ex3Z1.2 := by
  have hcrit := (ex3Fun_critical_iff ex3Z1).mpr (Or.inr (Or.inl rfl))
  refine ⟨hcrit.1, hcrit.2, by rw [posDef_fin1_iff, (ex3Fun_hess ex3Z1).1]; norm_num, ?_⟩
  rw [posDef_fin1_iff, Matrix.neg_apply, (ex3Fun_hess ex3Z1).2.2.2]
  have hval : -(2 + 8 * ex3Z1.2.ofLp 0 - 3 * (ex3Z1.2.ofLp 0) ^ 2) = 4 * Real.sqrt 2 := by
    simp only [ex3Z1, WithLp.ofLp_toLp, Matrix.cons_val_zero]
    linear_combination 3 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one, hval]
  positivity

private lemma ex3Z1_ball_dev {y : EuclideanSpace ℝ (Fin 1)} (hy : y ∈ Metric.ball ex3Z1.2 (1 / 4)) :
    ∃ d : ℝ, y.ofLp 0 = 2 + Real.sqrt 2 + d ∧ -(1 / 4 : ℝ) < d ∧ d < 1 / 4 :=
  ⟨y.ofLp 0 - (2 + Real.sqrt 2), by ring, abs_lt.mp <| by
    simpa [ex3Z1] using fin1_ball_abs_sub_lt (by norm_num : (0 : ℝ) < 1 / 4) hy⟩

/-- `f₃` is locally strongly convex–concave around `z₁ = (-2 - √2, 2 + √2)`. -/
theorem ex3Fun_z1_isLocallyStrongConvexConcave :
    IsLocallyStrongConvexConcave ex3Fun ex3Z1.1 ex3Z1.2 := by
  refine ⟨Set.univ, Metric.ball ex3Z1.2 (1 / 4), 1, isOpen_univ, Metric.isOpen_ball,
    convex_univ, convex_ball _ _, Set.mem_univ _, Metric.mem_ball_self (by norm_num),
    (isStrongConvexConcaveOn_iff_hess isOpen_univ Metric.isOpen_ball convex_univ
      (convex_ball _ _) ex3Fun_contDiff.contDiffOn).mpr ⟨zero_lt_one, fun x _ y _ v => by
        rw [(ex3Fun_hess (x, y)).1, fin1_coord_norm_sq, fin1_quadForm_smul_one]
        nlinarith [sq_nonneg (v.ofLp 0)], fun x _ y hy w => ?_⟩⟩
  obtain ⟨d, hd, hdl, hdu⟩ := ex3Z1_ball_dev hy
  have hcoeff : 1 ≤ -(2 + 8 * y.ofLp 0 - 3 * (y.ofLp 0) ^ 2) := by
    rw [hd]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      show (1.4 : ℝ) < Real.sqrt 2 by rw [Real.lt_sqrt (by norm_num)]; norm_num, sq_nonneg d]
  rw [(ex3Fun_hess (x, y)).2.2.2, ← neg_smul, fin1_coord_norm_sq, fin1_quadForm_smul_one]
  nlinarith [sq_nonneg (w.ofLp 0)]

/-- `z₁ = (-2 - √2, 2 + √2)` is a local saddle point of Example 3. -/
theorem ex3Fun_z1_isLocalSaddlePoint : IsLocalSaddlePoint ex3Fun ex3Z1.1 ex3Z1.2 := by
  refine ⟨Set.univ, Metric.ball ex3Z1.2 (1 / 4), Filter.univ_mem,
    Metric.ball_mem_nhds _ (by norm_num), fun x _ y hy => ?_⟩
  obtain ⟨d, hd, hdl, hdu⟩ := ex3Z1_ball_dev hy
  have hle_x : ex3Fun ex3Z1 ≤ ex3Fun (x, ex3Z1.2) := by
    have : ex3Fun (x, ex3Z1.2) - ex3Fun ex3Z1 = 2 * (x.ofLp 0 - (-2 - Real.sqrt 2)) ^ 2 := by
      simp only [ex3Fun_def, ex3Z1, Matrix.cons_val_zero]; ring
    linarith [sq_nonneg (x.ofLp 0 - (-2 - Real.sqrt 2))]
  have hle_y : ex3Fun (ex3Z1.1, y) ≤ ex3Fun ex3Z1 := by
    have : ex3Fun (ex3Z1.1, y) - ex3Fun ex3Z1 =
        d ^ 2 * (-2 * Real.sqrt 2 - (2 / 3 + Real.sqrt 2) * d - (1 / 4 : ℝ) * d ^ 2) := by
      simp only [ex3Fun_def, ex3Z1, Matrix.cons_val_zero]; rw [hd]
      linear_combination (-(2 + Real.sqrt 2) * d - (3 / 2 : ℝ) * d ^ 2) *
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [sq_nonneg d,
      show -2 * Real.sqrt 2 - (2 / 3 + Real.sqrt 2) * d - (1 / 4 : ℝ) * d ^ 2 ≤ 0 by
        nlinarith [show (1.4 : ℝ) < Real.sqrt 2 by rw [Real.lt_sqrt (by norm_num)]; norm_num,
          show Real.sqrt 2 < 2 by rw [Real.sqrt_lt' (by norm_num)]; norm_num, sq_nonneg d]]
  exact le_trans hle_y hle_x

private lemma not_localSaddlePoint_of_y_shift
    {z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)} {r0 : ℝ} (hr0 : 0 < r0)
    (h : ∀ t : ℝ, 0 < t → t ≤ r0 → ex3Fun z < ex3Fun (z.1, WithLp.toLp 2 ![z.2.ofLp 0 + t])) :
    ¬ IsLocalSaddlePoint ex3Fun z.1 z.2 := by
  rintro ⟨Ex, Ey, hEx, hEy, hsad⟩
  rcases Metric.mem_nhds_iff.mp hEy with ⟨r, hr, hball⟩
  set t := min (r / 2) r0; have ht_pos : 0 < t := lt_min (half_pos hr) hr0
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![z.2.ofLp 0 + t]
  have hy_mem : y ∈ Ey := hball (by
    rw [Metric.mem_ball, dist_eq_norm, show ‖y - z.2‖ = t by
      rw [← Real.sqrt_sq (norm_nonneg _), fin1_coord_norm_sq]
      simpa [y] using Real.sqrt_sq ht_pos.le]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr))
  have hle : ex3Fun (z.1, y) ≤ ex3Fun z := hsad z.1 (mem_of_mem_nhds hEx) y hy_mem
  linarith [h t ht_pos (min_le_right _ _)]

/-- `z₀ = (0, 0)` is not a local saddle point of Example 3. -/
theorem ex3Fun_z0_not_localSaddlePoint : ¬ IsLocalSaddlePoint ex3Fun ex3Z0.1 ex3Z0.2 :=
  not_localSaddlePoint_of_y_shift zero_lt_one fun t ht0 ht1 => by
    have : ex3Fun (ex3Z0.1, WithLp.toLp 2 ![ex3Z0.2.ofLp 0 + t]) - ex3Fun ex3Z0 =
        t ^ 2 * (1 + (4 / 3 : ℝ) * t - (1 / 4 : ℝ) * t ^ 2) := by simp [ex3Fun_def, ex3Z0]; ring
    linarith [mul_pos (sq_pos_of_pos ht0)
      (show 0 < 1 + (4 / 3 : ℝ) * t - (1 / 4 : ℝ) * t ^ 2 by nlinarith)]

/-- `z₂ = (-2 + √2, 2 - √2)` is not a local saddle point of Example 3. -/
theorem ex3Fun_z2_not_localSaddlePoint : ¬ IsLocalSaddlePoint ex3Fun ex3Z2.1 ex3Z2.2 :=
  not_localSaddlePoint_of_y_shift (by norm_num : (0 : ℝ) < 1 / 2) fun t ht0 ht1 => by
    have : ex3Fun (ex3Z2.1, WithLp.toLp 2 ![ex3Z2.2.ofLp 0 + t]) - ex3Fun ex3Z2 =
        t ^ 2 * (2 * Real.sqrt 2 + (Real.sqrt 2 - 2 / 3) * t - (1 / 4 : ℝ) * t ^ 2) := by
      simp only [ex3Fun_def, ex3Z2, Matrix.cons_val_zero]
      linear_combination (-(2 - Real.sqrt 2) * t - (3 / 2 : ℝ) * t ^ 2) *
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    linarith [mul_pos (sq_pos_of_pos ht0)
      (show 0 < 2 * Real.sqrt 2 + (Real.sqrt 2 - 2 / 3) * t - (1 / 4 : ℝ) * t ^ 2 by
        nlinarith [show (1 : ℝ) < Real.sqrt 2 by rw [Real.lt_sqrt (by norm_num)]; norm_num])]

/-! ### Section 4: Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

private noncomputable def dampedMinOracle {ℓ : ℕ} (A : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (r : WithTop ℝ) (α : ℝ) (g : EuclideanSpace ℝ (Fin ℓ) → ℝ)
    (z : EuclideanSpace ℝ (Fin ℓ)) : EuclideanSpace ℝ (Fin ℓ) := by
  classical
  exact if h : ∃ zStar, IsUniqueMinOn g (matrixBall A z r) zStar then
    (1 - α) • h.choose + α • z else z

private lemma isApproxMinOracle_damped_tenth {ℓ : ℕ} (A : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (r : WithTop ℝ) : IsApproxMinOracle A (1 / 100) r (dampedMinOracle A r (1 / 10)) := by
  intro g z zStar hz; simp only [dampedMinOracle]; split_ifs with h
  · have huniq : h.choose = zStar := by
      by_contra hne
      linarith [h.choose_spec.2 zStar hz.1 (Ne.symm hne), hz.2 h.choose h.choose_spec.1 hne]
    have hsub : (1 - (1 / 10 : ℝ)) • zStar + (1 / 10 : ℝ) • z - zStar =
        (1 / 10 : ℝ) • (z - zStar) := by rw [sub_smul, one_smul, smul_sub]; abel
    rw [huniq, hsub, matrixNormSq_def, WithLp.ofLp_smul, Matrix.mulVec_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, ← matrixNormSq_def]; exact le_of_eq (by ring)
  · exact absurd ⟨zStar, hz⟩ h

private lemma ex2HessBlock_fin1_delta_le (u : EuclideanSpace ℝ (Fin 1)) :
    ‖(ex2HessBlock u)⁻¹ * ((1 / 20 : ℝ) • 1) - ((2 : ℝ) • 1)⁻¹ * ((1 / 20 : ℝ) • 1)‖ ≤ 1 / 4 ∧
    ‖(-ex2HessBlock u)⁻¹ * ((1 / 20 : ℝ) • 1) - ((-2 : ℝ) • 1)⁻¹ * ((1 / 20 : ℝ) • 1)‖ ≤
      1 / 4 := by
  have hblk : ex2HessBlock u = (1 + (1 - (u.ofLp 0) ^ 2) * Real.exp (-((u.ofLp 0) ^ 2 / 2))) • 1 :=
    fin1_mat_eq_smul <| by simp [ex2HessBlock, Matrix.vecMulVec_apply, fin1_coord_norm_sq]; ring
  set c : ℝ := 1 + (1 - (u.ofLp 0) ^ 2) * Real.exp (-((u.ofLp 0) ^ 2 / 2))
  have hc_ge : (1 / 4 : ℝ) ≤ c := quad_exp_lower_bound (sq_nonneg (u.ofLp 0))
  have hc_le : c ≤ 2 := by
    have he1 : Real.exp (-((u.ofLp 0) ^ 2 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    dsimp only [c]; nlinarith [sq_nonneg (u.ofLp 0), Real.exp_pos (-((u.ofLp 0) ^ 2 / 2))]
  have hinv_ge : (2 : ℝ)⁻¹ ≤ c⁻¹ := inv_anti₀ (by linarith) hc_le
  have hinv_le : c⁻¹ ≤ (1 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hc_ge
  norm_num at hinv_le
  have hbd : |(1 / 20 : ℝ) * c⁻¹ - (1 / 20 : ℝ) * (2 : ℝ)⁻¹| ≤ 1 / 4 := by
    rw [abs_of_nonneg (by nlinarith)]; nlinarith
  constructor
  · rw [hblk, inv_smul_one (by linarith : c ≠ 0), inv_smul_one (by norm_num : (2 : ℝ) ≠ 0)]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← sub_smul]
    rw [l2_opNorm_smul_one zero_lt_one]; exact hbd
  · rw [hblk, ← neg_smul, inv_smul_one (by linarith : -c ≠ 0),
      inv_smul_one (by norm_num : (-2 : ℝ) ≠ 0)]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← sub_smul]
    rw [l2_opNorm_smul_one zero_lt_one,
      show (1 / 20 : ℝ) * (-c)⁻¹ - (1 / 20 : ℝ) * (-2 : ℝ)⁻¹ =
        -((1 / 20 : ℝ) * c⁻¹ - (1 / 20 : ℝ) * (2 : ℝ)⁻¹) by simp [inv_neg]; ring, abs_neg]
    exact hbd

/-- Unconditional non-degenerate joint-hypothesis witness for `thm_glc_repaired`, using the
non-quadratic function `ex2Fun 1 (1 / 20)` in `\mathcal{F}` with `δ = 1/4`, `εx = εy = 1/100`,
strictly approximate oracles, and `\bar{\sigma} > 0`. -/
theorem nonvacuity_thm_glc_repaired :
    ∃ (f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ) (δ εx εy η : ℝ)
      (Mx My : (EuclideanSpace ℝ (Fin 1) → ℝ) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      0 < δ ∧ δ < 1 ∧ 0 < εx ∧ 0 < εy ∧ 0 < barSigma f 0 0 ∧ InGlobalClassF δ f 0 0 ∧
      repairedGlobalErr (barSigma f 0 0) (max εx εy) δ < 1 ∧ 0 < η ∧
      η < etaThreshold (barSigma f 0 0) (repairedGlobalErr (barSigma f 0 0) (max εx εy) δ) ∧
      IsApproxMinOracle (schurGXX f 0 0) εx ⊤ Mx ∧ IsApproxMinOracle (schurGYY f 0 0) εy ⊤ My ∧
      hessXX f (0, 0) ≠ hessXX f (WithLp.toLp 2 ![Real.pi], 0) := by
  let f := ex2Fun 1 (1 / 20)
  have hsig_eq : barSigma f 0 0 = 1 / 40 := by rw [ex2Fun_barSigma zero_lt_one]; norm_num
  have hsig_pos : 0 < barSigma f 0 0 := by rw [hsig_eq]; norm_num
  obtain ⟨hHxx0, hHyy0, hHxy0, hHyx0, _, _⟩ := ex2Fun_hess_at_zero 1 (1 / 20)
  have hF : InGlobalClassF (1 / 4) f 0 0 :=
    ⟨by norm_num, by norm_num, ex2Fun_contDiff 1 (1 / 20), ex2Fun_isStrongConvexConcave 1 (1 / 20),
      ex2Fun_isGlobalSaddlePoint 1 (1 / 20),
      fun x y => by
        rw [(ex2_conj_schur_cancel (1 / 20) _).1, deltaXY_def, (ex2Fun_hess 1 (1 / 20) (x, y)).1,
          (ex2Fun_hess 1 (1 / 20) (x, y)).2.2.1, hHxx0, hHxy0]
        exact (ex2HessBlock_fin1_delta_le x).1,
      fun x y => by
        rw [(ex2_conj_schur_cancel (1 / 20) _).2, deltaYX_def, (ex2Fun_hess 1 (1 / 20) (x, y)).2.1,
          (ex2Fun_hess 1 (1 / 20) (x, y)).2.2.2, hHyy0, hHyx0]
        exact (ex2HessBlock_fin1_delta_le y).2⟩
  let ρ : ℝ := repairedGlobalErr (barSigma f 0 0) (max (1 / 100) (1 / 100)) (1 / 4)
  have hρ_nonneg : 0 ≤ ρ := by dsimp only [ρ]; rw [repairedGlobalErr_def]; positivity
  have hρ_lt : ρ < 1 := by
    dsimp only [ρ]; rw [repairedGlobalErr_def, max_self, hsig_eq, sqrt_one_div_100]
    linarith [show Real.sqrt (1 + (1 / 40 : ℝ) ^ 2) < 2 by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num]
  have hnonquad : hessXX f (0, 0) ≠ hessXX f (WithLp.toLp 2 ![Real.pi], 0) := fun heq => by
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0) heq
    rw [hHxx0, (ex2Fun_hess 1 (1 / 20) (WithLp.toLp 2 ![Real.pi], 0)).1] at h00
    simp only [ex2HessBlock, fin1_coord_norm_sq, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, ↓reduceIte, Matrix.vecMulVec_apply, Matrix.cons_val_zero, smul_eq_mul,
      mul_one] at h00
    have hpi2 : (4 : ℝ) ≤ Real.pi * Real.pi := by nlinarith [Real.two_le_pi]
    nlinarith [hpi2, Real.exp_pos (-(Real.pi ^ 2 / 2))]
  exact ⟨f, 1 / 4, 1 / 100, 1 / 100, optimalEta (barSigma f 0 0) ρ,
    dampedMinOracle (schurGXX f 0 0) ⊤ (1 / 10), dampedMinOracle (schurGYY f 0 0) ⊤ (1 / 10),
    by norm_num, by norm_num, by norm_num, by norm_num, hsig_pos, hF, hρ_lt,
    optimalEta_pos hsig_pos.le hρ_nonneg hρ_lt,
    optimalEta_lt_etaThreshold hsig_pos.le hρ_nonneg hρ_lt,
    isApproxMinOracle_damped_tenth _ ⊤, isApproxMinOracle_damped_tenth _ ⊤, hnonquad⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `thm_llc_repaired`, using the
non-globally-convex–concave `ex3Fun` at `ex3Z1`, with `εx = εy = 1/100`, strictly approximate
local oracles, and `\bar{\sigma} > 0`. -/
theorem nonvacuity_thm_llc_repaired :
    ∃ (εx εy η : ℝ)
      (Mx My : ℝ → (EuclideanSpace ℝ (Fin 1) → ℝ) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      0 < εx ∧ 0 < εy ∧ 0 < barSigma ex3Fun ex3Z1.1 ex3Z1.2 ∧ ContDiff ℝ 2 ex3Fun ∧
      IsLocalSaddlePoint ex3Fun ex3Z1.1 ex3Z1.2 ∧
      IsLocallyStrongConvexConcave ex3Fun ex3Z1.1 ex3Z1.2 ∧
      (¬ ∃ μ, IsStrongConvexConcave μ ex3Fun) ∧
      repairedLocalErr (barSigma ex3Fun ex3Z1.1 ex3Z1.2) (max εx εy) < 1 ∧ 0 < η ∧
      η < etaThreshold (barSigma ex3Fun ex3Z1.1 ex3Z1.2)
        (repairedLocalErr (barSigma ex3Fun ex3Z1.1 ex3Z1.2) (max εx εy)) ∧
      (∀ r : ℝ, 0 < r →
        IsApproxMinOracle (schurGXX ex3Fun ex3Z1.1 ex3Z1.2) εx (r : WithTop ℝ) (Mx r)) ∧
      (∀ r : ℝ, 0 < r →
        IsApproxMinOracle (schurGYY ex3Fun ex3Z1.1 ex3Z1.2) εy (r : WithTop ℝ) (My r)) := by
  have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hHyy : hessYY ex3Fun (ex3Z1.1, ex3Z1.2) = (-(4 * Real.sqrt 2)) • 1 := by
    rw [(ex3Fun_hess (ex3Z1.1, ex3Z1.2)).2.2.2]; congr 1
    simp only [ex3Z1, WithLp.ofLp_toLp, Matrix.cons_val_zero]
    linear_combination -3 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsig_eq : barSigma ex3Fun ex3Z1.1 ex3Z1.2 = 4 / Real.sqrt (4 * (4 * Real.sqrt 2)) := by
    rw [(scalar_hess_schur_and_barSigma (xStar := ex3Z1.1) (yStar := ex3Z1.2)
      (a := 4) (b := 4) (c := 4 * Real.sqrt 2) (by norm_num) (by positivity)
      (ex3Fun_hess (ex3Z1.1, ex3Z1.2)).1 (ex3Fun_hess (ex3Z1.1, ex3Z1.2)).2.1
      (ex3Fun_hess (ex3Z1.1, ex3Z1.2)).2.2.1 hHyy).2.2 zero_lt_one,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hsig_pos : 0 < barSigma ex3Fun ex3Z1.1 ex3Z1.2 := by rw [hsig_eq]; positivity
  have hnot_global : ¬ ∃ μ, IsStrongConvexConcave μ ex3Fun := fun ⟨μ, hscc⟩ => by
    rw [isStrongConvexConcave_iff_hess ex3Fun_contDiff] at hscc
    have hw := hscc.2.2 0 0 (WithLp.toLp 2 ![1])
    rw [(ex3Fun_hess (0, 0)).2.2.2, ← neg_smul, fin1_coord_norm_sq, fin1_quadForm_smul_one] at hw
    simp at hw; linarith [hscc.1]
  let ρ : ℝ := repairedLocalErr (barSigma ex3Fun ex3Z1.1 ex3Z1.2) (max (1 / 100) (1 / 100))
  have hρ_nonneg : 0 ≤ ρ := by dsimp only [ρ]; rw [repairedLocalErr_def]; positivity
  have hρ_lt : ρ < 1 := by
    dsimp only [ρ]; rw [repairedLocalErr_def, max_self, hsig_eq, div_pow,
      Real.sq_sqrt (by positivity), sqrt_one_div_100]
    have hfrac : (4 : ℝ) ^ 2 / (4 * (4 * Real.sqrt 2)) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [show (1 : ℝ) < Real.sqrt 2 by rw [Real.lt_sqrt (by norm_num)]; norm_num]
    linarith [show Real.sqrt (1 + (4 : ℝ) ^ 2 / (4 * (4 * Real.sqrt 2))) < 2 by
      rw [Real.sqrt_lt' (by norm_num)]; linarith]
  exact ⟨1 / 100, 1 / 100, optimalEta (barSigma ex3Fun ex3Z1.1 ex3Z1.2) ρ,
    fun r => dampedMinOracle (schurGXX ex3Fun ex3Z1.1 ex3Z1.2) (r : WithTop ℝ) (1 / 10),
    fun r => dampedMinOracle (schurGYY ex3Fun ex3Z1.1 ex3Z1.2) (r : WithTop ℝ) (1 / 10),
    by norm_num, by norm_num, hsig_pos, ex3Fun_contDiff, ex3Fun_z1_isLocalSaddlePoint,
    ex3Fun_z1_isLocallyStrongConvexConcave, hnot_global, hρ_lt,
    optimalEta_pos hsig_pos.le hρ_nonneg hρ_lt,
    optimalEta_lt_etaThreshold hsig_pos.le hρ_nonneg hρ_lt,
    fun r _ => isApproxMinOracle_damped_tenth _ (r : WithTop ℝ),
    fun r _ => isApproxMinOracle_damped_tenth _ (r : WithTop ℝ)⟩

end

end Papers.arxiv_2103_15985
