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

public import Papers.arxiv_2103_15985.Defs
import Papers.arxiv_2103_15985.Calculus
import Papers.arxiv_2103_15985.MatrixAnalysis
import Papers.arxiv_2103_15985.ImplicitResponse
import Mathlib.Topology.Instances.Matrix

/-!
# Global and Local Linear Convergence Theorems

This module proves the global and local linear convergence theorems (Theorems 4.1 and 4.2,
`gecco.tex:401-469`) from Youhei Akimoto, *Saddle Point Optimization
with Approximate Minimization Oracle* (`arXiv:2103.15985v2`), including both the repaired
approximate-oracle rates (`thm_glc_repaired`, `thm_llc_repaired`) and the exact-oracle
specializations matching the literal paper statements (`thm_glc_exact_oracle`,
`thm_llc_exact_oracle`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2103_15985

open Matrix Filter
open scoped Matrix.Norms.L2Operator MatrixOrder Topology RealInnerProductSpace

public section

/-! ### Section 1: Learning-Rate Threshold and Convergence-Rate Algebra -/

/-- Positivity of the learning-rate threshold `\bar{\eta}(σ, ρ)` for `ρ ∈ [0, 1)`. -/
theorem etaThreshold_pos {σ ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    0 < etaThreshold σ ρ := by
  rw [etaThreshold_def]
  exact div_pos (by linarith) (by nlinarith [sq_nonneg σ])

/-- The convergence rate bound `γ(η, σ, ρ)` is strictly less than `1` if and only if
`η < \bar{\eta}(σ, ρ)` (`gecco.tex:428-437, 458-462`). -/
theorem rateBound_lt_one_iff_eta_lt_etaThreshold {η σ ρ : ℝ}
    (hη : 0 < η) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    rateBound η σ ρ < 1 ↔ η < etaThreshold σ ρ := by
  rw [rateBound_def, etaThreshold_def]
  have hden : 0 < 1 + σ ^ 2 - ρ ^ 2 := by nlinarith [sq_nonneg σ]
  constructor
  · intro hlt
    have hsqrt_lt : Real.sqrt ((1 - η) ^ 2 + η ^ 2 * σ ^ 2) < 1 - η * ρ := by linarith
    have h1_pos : 0 < 1 - η * ρ := lt_of_le_of_lt (Real.sqrt_nonneg _) hsqrt_lt
    have hsq : (1 - η) ^ 2 + η ^ 2 * σ ^ 2 < (1 - η * ρ) ^ 2 :=
      (Real.sqrt_lt' h1_pos).mp hsqrt_lt
    have hdiff : 0 < η * (2 * (1 - ρ) - η * (1 + σ ^ 2 - ρ ^ 2)) := by linarith
    exact (lt_div_iff₀ hden).mpr (by linarith [pos_of_mul_pos_right hdiff hη.le])
  · intro hlt
    have hmul : η * (1 + σ ^ 2 - ρ ^ 2) < 2 * (1 - ρ) := (lt_div_iff₀ hden).mp hlt
    have h1_pos : 0 < 1 - η * ρ := by
      have hprod : η * ρ * (1 + σ ^ 2 - ρ ^ 2) ≤ 2 * ρ * (1 - ρ) := by nlinarith [hρ0, hmul]
      have hgap : 0 < (1 - ρ) ^ 2 + σ ^ 2 := by nlinarith [sq_nonneg σ]
      exact pos_of_mul_pos_left (by nlinarith : 0 < (1 - η * ρ) * (1 + σ ^ 2 - ρ ^ 2)) hden.le
    have hsq : (1 - η) ^ 2 + η ^ 2 * σ ^ 2 < (1 - η * ρ) ^ 2 := by
      nlinarith [mul_pos hη (by linarith : 0 < 2 * (1 - ρ) - η * (1 + σ ^ 2 - ρ ^ 2))]
    linarith [(Real.sqrt_lt' h1_pos).mpr hsq]

/-! ### Section 2: One-Step Contraction and Iteration Helpers -/

private lemma posDef_sqrt_isUnit_det {ℓ : ℕ} {A : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hA : A.PosDef) :
    IsUnit (CFC.sqrt A).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp
    (CStarAlgebra.isStrictlyPositive_iff_isUnit_sqrt_and_eq_sqrt_mul_sqrt.mp
      (Matrix.isStrictlyPositive_iff_posDef.mpr hA)).1

private lemma sqrt_add_sq_triangle {m n : ℕ}
    (a₁ a₂ : EuclideanSpace ℝ (Fin m)) (b₁ b₂ : EuclideanSpace ℝ (Fin n)) :
    Real.sqrt (‖a₁ + a₂‖ ^ 2 + ‖b₁ + b₂‖ ^ 2) ≤
      Real.sqrt (‖a₁‖ ^ 2 + ‖b₁‖ ^ 2) + Real.sqrt (‖a₂‖ ^ 2 + ‖b₂‖ ^ 2) := by
  have h1 : 0 ≤ ‖a₁‖ ^ 2 + ‖b₁‖ ^ 2 := by positivity
  have h2 : 0 ≤ ‖a₂‖ ^ 2 + ‖b₂‖ ^ 2 := by positivity
  have hcs : ‖a₁‖ * ‖a₂‖ + ‖b₁‖ * ‖b₂‖ ≤
      Real.sqrt (‖a₁‖ ^ 2 + ‖b₁‖ ^ 2) * Real.sqrt (‖a₂‖ ^ 2 + ‖b₂‖ ^ 2) := by
    rw [← Real.sqrt_mul h1]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (‖a₁‖ * ‖b₂‖ - ‖b₁‖ * ‖a₂‖)])
  have hta : ‖a₁ + a₂‖ ^ 2 ≤ (‖a₁‖ + ‖a₂‖) ^ 2 := by
    nlinarith [norm_add_le a₁ a₂, norm_nonneg (a₁ + a₂), norm_nonneg a₁, norm_nonneg a₂]
  have htb : ‖b₁ + b₂‖ ^ 2 ≤ (‖b₁‖ + ‖b₂‖) ^ 2 := by
    nlinarith [norm_add_le b₁ b₂, norm_nonneg (b₁ + b₂), norm_nonneg b₁, norm_nonneg b₂]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2]
  nlinarith

private lemma iterate_contraction_on {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)}
    {Mx : (EuclideanSpace ℝ (Fin m) → ℝ) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {My : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {η γ : ℝ} {U : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))}
    (hstep : ∀ p ∈ U, oracleStep Mx My η f p ∈ U ∧
      approxSuboptError f xStar yStar
          (oracleStep Mx My η f p).1 (oracleStep Mx My η f p).2 ≤
        γ ^ 2 * approxSuboptError f xStar yStar p.1 p.2)
    {x0 : EuclideanSpace ℝ (Fin m)} {y0 : EuclideanSpace ℝ (Fin n)}
    (h0 : (x0, y0) ∈ U) (t : ℕ) :
    approxSuboptError f xStar yStar
        (oracleIter Mx My η f x0 y0 t).1 (oracleIter Mx My η f x0 y0 t).2 ≤
      γ ^ (2 * t) * approxSuboptError f xStar yStar x0 y0 := by
  suffices h : oracleIter Mx My η f x0 y0 t ∈ U ∧
      approxSuboptError f xStar yStar
          (oracleIter Mx My η f x0 y0 t).1 (oracleIter Mx My η f x0 y0 t).2 ≤
        γ ^ (2 * t) * approxSuboptError f xStar yStar x0 y0 from h.2
  induction t with
  | zero => simp [oracleIter_zero, h0]
  | succ t ih =>
    rw [oracleIter_succ]
    obtain ⟨hU', hle⟩ := hstep _ ih.1
    refine ⟨hU', hle.trans ((mul_le_mul_of_nonneg_left ih.2 (sq_nonneg γ)).trans_eq ?_)⟩
    rw [← mul_assoc, ← pow_add, show 2 + 2 * t = 2 * (t + 1) by omega]

private lemma one_step_contraction {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)}
    {Exx : Set (EuclideanSpace ℝ (Fin m))} {Eyy : Set (EuclideanSpace ℝ (Fin n))}
    {xHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {yHat : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {Mx : (EuclideanSpace ℝ (Fin m) → ℝ) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {My : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {rx ry : WithTop ℝ} {εx εy δ η : ℝ}
    (hf_star : ContDiffAt ℝ 2 f (xStar, yStar))
    (hsad_c2 : IsStrictC2SaddlePoint f xStar yStar)
    (hExx_conv : Convex ℝ Exx) (hEyy_conv : Convex ℝ Eyy)
    (hxStar_Exx : xStar ∈ Exx) (hyStar_Eyy : yStar ∈ Eyy)
    (hxHat_diff : ∀ y' ∈ Eyy, DifferentiableAt ℝ xHat y')
    (hyHat_diff : ∀ x' ∈ Exx, DifferentiableAt ℝ yHat x')
    (hxHat_star : xHat yStar = xStar) (hyHat_star : yHat xStar = yStar)
    (hxHat_jac : ∀ y' ∈ Eyy,
      jacobianMat xHat y' = -(hessXX f (xHat y', y'))⁻¹ * hessXY f (xHat y', y'))
    (hyHat_jac : ∀ x' ∈ Exx,
      jacobianMat yHat x' = -(hessYY f (x', yHat x'))⁻¹ * hessYX f (x', yHat x'))
    (hεx : 0 ≤ εx) (hεy : 0 ≤ εy) (hδ0 : 0 ≤ δ) (hη0 : 0 < η)
    (hMx : IsApproxMinOracle (schurGXX f xStar yStar) εx rx Mx)
    (hMy : IsApproxMinOracle (schurGYY f xStar yStar) εy ry My)
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hx_Exx : x ∈ Exx) (hy_Eyy : y ∈ Eyy)
    (hmin_x : IsUniqueMinOn (fun x' => f (x', y)) (matrixBall (schurGXX f xStar yStar) x rx)
      (xHat y))
    (hmin_y : IsUniqueMinOn (fun y' => -f (x, y')) (matrixBall (schurGYY f xStar yStar) y ry)
      (yHat x))
    (hδ_xy : ∀ y' ∈ segment ℝ yStar y,
      ‖CFC.sqrt (schurGXX f xStar yStar) * deltaXY f xStar yStar (xHat y') y' *
        (CFC.sqrt (schurGYY f xStar yStar))⁻¹‖ ≤ δ)
    (hδ_yx : ∀ x' ∈ segment ℝ xStar x,
      ‖CFC.sqrt (schurGYY f xStar yStar) * deltaYX f xStar yStar x' (yHat x') *
        (CFC.sqrt (schurGXX f xStar yStar))⁻¹‖ ≤ δ) :
    approxSuboptError f xStar yStar
        (oracleStep Mx My η f (x, y)).1 (oracleStep Mx My η f (x, y)).2 ≤
      (rateBound η (barSigma f xStar yStar)
        (repairedGlobalErr (barSigma f xStar yStar) (max εx εy) δ)) ^ 2 *
        approxSuboptError f xStar yStar x y := by
  rcases hsad_c2 with ⟨_, _, hHxx, hHyy⟩
  have hSym := hessXY_transpose_eq_hessYX hf_star
  have hGxx := schurGXX_posDef hHxx hHyy hSym
  have hGyy := schurGYY_posDef hHxx hHyy hSym
  let Sx := CFC.sqrt (schurGXX f xStar yStar)
  let Sy := CFC.sqrt (schurGYY f xStar yStar)
  let B := interactionMatrix f xStar yStar
  let σ := barSigma f xStar yStar
  let εBar := max εx εy
  have hσ_eq : ‖B‖ = σ := (barSigma_def f xStar yStar).symm
  let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Sx *ᵥ (x - xStar).ofLp)
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Sy *ᵥ (y - yStar).ofLp)
  let uHat : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Sx *ᵥ (xHat y - xStar).ofLp)
  let vHat : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Sy *ᵥ (yHat x - yStar).ofLp)
  let xTilde := Mx (fun x' => f (x', y)) x
  let yTilde := My (fun y' => -f (x, y')) y
  let ex : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Sx *ᵥ (xTilde - xHat y).ofLp)
  let ey : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Sy *ᵥ (yTilde - yHat x).ofLp)
  let Bv : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (B *ᵥ v.ofLp)
  let Btu : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Bᵀ *ᵥ u.ofLp)
  let dx := uHat + Bv
  let dy := vHat - Btu
  let u' : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (Sx *ᵥ ((oracleStep Mx My η f (x, y)).1 - xStar).ofLp)
  let v' : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (Sy *ᵥ ((oracleStep Mx My η f (x, y)).2 - yStar).ofLp)
  let R := Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2)
  have hdx_le : ‖dx‖ ≤ δ * ‖v‖ := by
    simpa only [dx, uHat, Bv, B, interactionMatrix_def, v] using
      norm_weighted_xHat_sub_le Sx Sy (posDef_sqrt_isUnit_det hGyy) hEyy_conv hyStar_Eyy hy_Eyy
        hxHat_diff hxHat_star hxHat_jac hδ_xy
  have hdy_le : ‖dy‖ ≤ δ * ‖u‖ := by
    have h := norm_weighted_yHat_sub_le Sx Sy (posDef_sqrt_isUnit_det hGxx) hExx_conv hxStar_Exx
      hx_Exx hyHat_diff hyHat_star hyHat_jac hδ_yx
    have hneg : Sy * (hessYY f (xStar, yStar))⁻¹ * hessYX f (xStar, yStar) * Sx⁻¹ = -Bᵀ := by
      dsimp only [B, Sx, Sy]
      rw [interactionMatrix_transpose_eq hHxx hHyy hSym]; simp only [Matrix.neg_mul, neg_neg]
    have hvec : WithLp.toLp 2 ((Sy * (hessYY f (xStar, yStar))⁻¹ *
        hessYX f (xStar, yStar) * Sx⁻¹) *ᵥ (Sx *ᵥ (x - xStar).ofLp)) = -Btu := by
      rw [hneg]; ext i; simp [Btu, u, Matrix.neg_mulVec]
    rw [hvec, ← sub_eq_add_neg] at h
    exact h
  have hd_norm : Real.sqrt (‖dx‖ ^ 2 + ‖dy‖ ^ 2) ≤ δ * R := by
    have h1 : ‖dx‖ ^ 2 ≤ δ ^ 2 * ‖v‖ ^ 2 := by nlinarith [norm_nonneg dx, norm_nonneg v]
    have h2 : ‖dy‖ ^ 2 ≤ δ ^ 2 * ‖u‖ ^ 2 := by nlinarith [norm_nonneg dy, norm_nonneg u]
    calc Real.sqrt (‖dx‖ ^ 2 + ‖dy‖ ^ 2)
        ≤ Real.sqrt (δ ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) := Real.sqrt_le_sqrt (by linarith)
      _ = δ * R := by rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ0]
  have hdiff_norm : Real.sqrt (‖u - uHat‖ ^ 2 + ‖v - vHat‖ ^ 2) ≤
      (Real.sqrt (1 + σ ^ 2) + δ) * R := by
    rw [show u - uHat = (u + Bv) + (-dx) by simp only [dx]; abel,
      show v - vHat = (v - Btu) + (-dy) by simp only [dy]; abel]
    have htri := sqrt_add_sq_triangle (u + Bv) (-dx) (v - Btu) (-dy)
    have hin : Real.sqrt (‖u + Bv‖ ^ 2 + ‖v - Btu‖ ^ 2) ≤ Real.sqrt (1 + σ ^ 2) * R := by
      have hle := oracle_input_norm_sq_le B u v
      rw [hσ_eq] at hle
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_mul (by positivity) _)
    linarith [show Real.sqrt (‖-dx‖ ^ 2 + ‖-dy‖ ^ 2) ≤ δ * R by simpa only [norm_neg] using hd_norm]
  have hex_sq : ‖ex‖ ^ 2 ≤ εx * ‖u - uHat‖ ^ 2 := by
    have h := hMx (fun x' => f (x', y)) x (xHat y) hmin_x
    rw [matrixNormSq_eq_norm_sqrt_sq hGxx.posSemidef,
      matrixNormSq_eq_norm_sqrt_sq hGxx.posSemidef] at h
    have hsub : WithLp.toLp 2 (Sx *ᵥ (x - xHat y).ofLp) = u - uHat := by
      ext i
      have hvec : (x - xHat y).ofLp = (x - xStar).ofLp - (xHat y - xStar).ofLp := by ext k; simp
      change (Sx *ᵥ (x - xHat y).ofLp) i = _; rw [hvec, Matrix.mulVec_sub]; rfl
    simpa only [ex, xTilde, Sx, hsub] using h
  have hey_sq : ‖ey‖ ^ 2 ≤ εy * ‖v - vHat‖ ^ 2 := by
    have h := hMy (fun y' => -f (x, y')) y (yHat x) hmin_y
    rw [matrixNormSq_eq_norm_sqrt_sq hGyy.posSemidef,
      matrixNormSq_eq_norm_sqrt_sq hGyy.posSemidef] at h
    have hsub : WithLp.toLp 2 (Sy *ᵥ (y - yHat x).ofLp) = v - vHat := by
      ext j
      have hvec : (y - yHat x).ofLp = (y - yStar).ofLp - (yHat x - yStar).ofLp := by ext k; simp
      change (Sy *ᵥ (y - yHat x).ofLp) j = _; rw [hvec, Matrix.mulVec_sub]; rfl
    simpa only [ey, yTilde, Sy, hsub] using h
  have he_norm : Real.sqrt (‖ex‖ ^ 2 + ‖ey‖ ^ 2) ≤
      Real.sqrt εBar * (Real.sqrt (1 + σ ^ 2) + δ) * R := by
    have hsum : ‖ex‖ ^ 2 + ‖ey‖ ^ 2 ≤ (Real.sqrt εBar) ^ 2 * (‖u - uHat‖ ^ 2 + ‖v - vHat‖ ^ 2) := by
      have hx1 : ‖ex‖ ^ 2 ≤ (Real.sqrt εx) ^ 2 * ‖u - uHat‖ ^ 2 := by
        rw [Real.sq_sqrt hεx]; exact hex_sq
      have hy1 : ‖ey‖ ^ 2 ≤ (Real.sqrt εy) ^ 2 * ‖v - vHat‖ ^ 2 := by
        rw [Real.sq_sqrt hεy]; exact hey_sq
      have hsx : (Real.sqrt εx) ^ 2 ≤ (Real.sqrt εBar) ^ 2 := by
        nlinarith [Real.sqrt_le_sqrt (le_max_left εx εy), Real.sqrt_nonneg εx,
          Real.sqrt_nonneg εBar]
      have hsy : (Real.sqrt εy) ^ 2 ≤ (Real.sqrt εBar) ^ 2 := by
        nlinarith [Real.sqrt_le_sqrt (le_max_right εx εy), Real.sqrt_nonneg εy,
          Real.sqrt_nonneg εBar]
      nlinarith [sq_nonneg ‖u - uHat‖, sq_nonneg ‖v - vHat‖]
    calc Real.sqrt (‖ex‖ ^ 2 + ‖ey‖ ^ 2)
        ≤ Real.sqrt ((Real.sqrt εBar) ^ 2 * (‖u - uHat‖ ^ 2 + ‖v - vHat‖ ^ 2)) :=
          Real.sqrt_le_sqrt hsum
      _ = Real.sqrt εBar * Real.sqrt (‖u - uHat‖ ^ 2 + ‖v - vHat‖ ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg _)]
      _ ≤ Real.sqrt εBar * ((Real.sqrt (1 + σ ^ 2) + δ) * R) :=
          mul_le_mul_of_nonneg_left hdiff_norm (Real.sqrt_nonneg _)
      _ = Real.sqrt εBar * (Real.sqrt (1 + σ ^ 2) + δ) * R := by ring
  have hu'_eq : u' = ((1 - η) • u - η • Bv) + (η • dx + η • ex) := by
    have hsub : ((oracleStep Mx My η f (x, y)).1 - xStar).ofLp =
        (1 - η) • (x - xStar).ofLp + η • (xHat y - xStar).ofLp + η • (xTilde - xHat y).ofLp := by
      ext i; rw [oracleStep_fst]; simp [xTilde]; ring
    have hlin : u' = (1 - η) • u + η • uHat + η • ex := by
      ext i; change (Sx *ᵥ ((oracleStep Mx My η f (x, y)).1 - xStar).ofLp) i = _
      rw [hsub, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_smul]; rfl
    rw [hlin]; simp only [dx, smul_add]; abel
  have hv'_eq : v' = ((1 - η) • v + η • Btu) + (η • dy + η • ey) := by
    have hsub : ((oracleStep Mx My η f (x, y)).2 - yStar).ofLp =
        (1 - η) • (y - yStar).ofLp + η • (yHat x - yStar).ofLp + η • (yTilde - yHat x).ofLp := by
      ext j; rw [oracleStep_snd]; simp [yTilde]; ring
    have hlin : v' = (1 - η) • v + η • vHat + η • ey := by
      ext j; change (Sy *ᵥ ((oracleStep Mx My η f (x, y)).2 - yStar).ofLp) j = _
      rw [hsub, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_smul]; rfl
    rw [hlin]; simp only [dy, smul_sub]; abel
  have hR'_le : Real.sqrt (‖u'‖ ^ 2 + ‖v'‖ ^ 2) ≤
      rateBound η σ (repairedGlobalErr σ εBar δ) * R := by
    rw [hu'_eq, hv'_eq]
    have htri1 := sqrt_add_sq_triangle ((1 - η) • u - η • Bv) (η • dx + η • ex)
      ((1 - η) • v + η • Btu) (η • dy + η • ey)
    have htri2 := sqrt_add_sq_triangle (η • dx) (η • ex) (η • dy) (η • ey)
    have hF_le : Real.sqrt (‖(1 - η) • u - η • Bv‖ ^ 2 + ‖(1 - η) • v + η • Btu‖ ^ 2) ≤
        Real.sqrt ((1 - η) ^ 2 + η ^ 2 * σ ^ 2) * R := by
      have hle := block_F_norm_sq_le B η u v
      rw [hσ_eq] at hle
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_mul (by positivity) _)
    have hηd : Real.sqrt (‖η • dx‖ ^ 2 + ‖η • dy‖ ^ 2) = η * Real.sqrt (‖dx‖ ^ 2 + ‖dy‖ ^ 2) := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hη0, mul_pow]
      rw [← mul_add, Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq hη0.le]
    have hηe : Real.sqrt (‖η • ex‖ ^ 2 + ‖η • ey‖ ^ 2) = η * Real.sqrt (‖ex‖ ^ 2 + ‖ey‖ ^ 2) := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hη0, mul_pow]
      rw [← mul_add, Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq hη0.le]
    rw [rateBound_def, repairedGlobalErr_def]
    linarith [mul_le_mul_of_nonneg_left hd_norm hη0.le, mul_le_mul_of_nonneg_left he_norm hη0.le]
  have hsq : ‖u'‖ ^ 2 + ‖v'‖ ^ 2 ≤
      (rateBound η σ (repairedGlobalErr σ εBar δ)) ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    have hpow := mul_self_le_mul_self (Real.sqrt_nonneg _) hR'_le
    rw [Real.mul_self_sqrt (by positivity)] at hpow
    have hR_sq : R * R = ‖u‖ ^ 2 + ‖v‖ ^ 2 := Real.mul_self_sqrt (by positivity)
    nlinarith
  rw [approxSuboptError_def, approxSuboptError_def,
    matrixNormSq_eq_norm_sqrt_sq hGxx.posSemidef, matrixNormSq_eq_norm_sqrt_sq hGyy.posSemidef,
    matrixNormSq_eq_norm_sqrt_sq hGxx.posSemidef, matrixNormSq_eq_norm_sqrt_sq hGyy.posSemidef]
  change (‖u'‖ ^ 2) / 2 + (‖v'‖ ^ 2) / 2 ≤
    (rateBound η σ (repairedGlobalErr σ εBar δ)) ^ 2 * ((‖u‖ ^ 2) / 2 + (‖v‖ ^ 2) / 2)
  linarith

/-! ### Section 3: Theorem 4.1 — Global Linear Convergence -/

/-- Repaired Theorem 4.1 (Global linear convergence, `gecco.tex:401-438`):
for `f ∈ \mathcal{F}(δ)` and global approximate minimization oracles `M_x`, `M_y` with tolerances
`εx, εy ≥ 0` satisfying `ρ_{glc} = δ + √\bar{ε} · (√(1 + \bar{σ}²) + δ) < 1` and
`0 < η < \bar{\eta}(\bar{\sigma}, ρ_{glc})`, the quadratic suboptimality error contracts
geometrically at rate `γ² < 1` from every initial point `(x0, y0)`. -/
theorem thm_glc_repaired {m n : ℕ} {δ εx εy η : ℝ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)}
    {Mx : (EuclideanSpace ℝ (Fin m) → ℝ) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {My : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : InGlobalClassF δ f xStar yStar)
    (hεx : 0 ≤ εx) (hεy : 0 ≤ εy)
    (hMx : IsApproxMinOracle (schurGXX f xStar yStar) εx ⊤ Mx)
    (hMy : IsApproxMinOracle (schurGYY f xStar yStar) εy ⊤ My)
    (hρ : repairedGlobalErr (barSigma f xStar yStar) (max εx εy) δ < 1)
    (hη0 : 0 < η)
    (hη : η < etaThreshold (barSigma f xStar yStar)
      (repairedGlobalErr (barSigma f xStar yStar) (max εx εy) δ)) :
    let γ := rateBound η (barSigma f xStar yStar)
      (repairedGlobalErr (barSigma f xStar yStar) (max εx εy) δ)
    γ < 1 ∧ ∀ (x0 : EuclideanSpace ℝ (Fin m)) (y0 : EuclideanSpace ℝ (Fin n)) (t : ℕ),
      approxSuboptError f xStar yStar
          (oracleIter Mx My η f x0 y0 t).1 (oracleIter Mx My η f x0 y0 t).2 ≤
        γ ^ (2 * t) * approxSuboptError f xStar yStar x0 y0 := by
  intro γ
  rcases hF with ⟨hδ0, _, hf, ⟨μ, hscc⟩, hsad, hboundXY, hboundYX⟩
  have hρ0 : 0 ≤ repairedGlobalErr (barSigma f xStar yStar) (max εx εy) δ := by
    rw [repairedGlobalErr_def]; positivity
  have hsad_c2 := isStrictC2SaddlePoint_of_global hf hsad hscc
  obtain ⟨xHat, hxHat_star, hxHat_cd, _, _, hxHat_min, hxHat_jac⟩ :=
    prop_implicit_global_x hf hscc hsad
  obtain ⟨yHat, hyHat_star, hyHat_cd, _, _, hyHat_min, hyHat_jac⟩ :=
    prop_implicit_global_y hf hscc hsad
  refine ⟨(rateBound_lt_one_iff_eta_lt_etaThreshold hη0 hρ0 hρ).mpr hη, fun x0 y0 t => ?_⟩
  refine iterate_contraction_on (U := Set.univ) (fun ⟨x, y⟩ _ => ⟨Set.mem_univ _, ?_⟩)
    (Set.mem_univ _) t
  exact one_step_contraction hf.contDiffAt hsad_c2 convex_univ convex_univ
    (Set.mem_univ xStar) (Set.mem_univ yStar)
    (fun y' _ => hxHat_cd.differentiable one_ne_zero y')
    (fun x' _ => hyHat_cd.differentiable one_ne_zero x')
    hxHat_star hyHat_star (fun y' _ => hxHat_jac y') (fun x' _ => hyHat_jac x')
    hεx hεy hδ0 hη0 hMx hMy (Set.mem_univ x) (Set.mem_univ y)
    (by simpa [matrixBall_top] using hxHat_min y)
    (by simpa [matrixBall_top] using hyHat_min x)
    (fun y' _ => hboundXY (xHat y') y') (fun x' _ => hboundYX x' (yHat x'))

/-- Exact-oracle Theorem 4.1 (`gecco.tex:401-438`, at `εx = εy = 0`):
for `f ∈ \mathcal{F}(δ)` and exact global minimization oracles `M_x`, `M_y` with
`0 < η < \bar{\eta}(\bar{\sigma}, δ)`, the quadratic suboptimality error contracts
geometrically at rate `γ(η, \bar{\sigma}, δ)² < 1`. -/
theorem thm_glc_exact_oracle {m n : ℕ} {δ η : ℝ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)}
    {Mx : (EuclideanSpace ℝ (Fin m) → ℝ) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {My : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : InGlobalClassF δ f xStar yStar)
    (hMx : IsApproxMinOracle (schurGXX f xStar yStar) 0 ⊤ Mx)
    (hMy : IsApproxMinOracle (schurGYY f xStar yStar) 0 ⊤ My)
    (hη0 : 0 < η)
    (hη : η < etaThreshold (barSigma f xStar yStar) δ) :
    rateBound η (barSigma f xStar yStar) δ < 1 ∧
      ∀ (x0 : EuclideanSpace ℝ (Fin m)) (y0 : EuclideanSpace ℝ (Fin n)) (t : ℕ),
        approxSuboptError f xStar yStar
            (oracleIter Mx My η f x0 y0 t).1 (oracleIter Mx My η f x0 y0 t).2 ≤
          (rateBound η (barSigma f xStar yStar) δ) ^ (2 * t) *
            approxSuboptError f xStar yStar x0 y0 := by
  have hmax : max (0 : ℝ) 0 = 0 := max_self 0
  simpa only [hmax, repairedGlobalErr_zero] using
    thm_glc_repaired hF le_rfl le_rfl hMx hMy
      (by rw [hmax, repairedGlobalErr_zero]; exact hF.2.1) hη0
      (by rw [hmax, repairedGlobalErr_zero]; exact hη)

/-! ### Section 4: Continuity and Metric Helpers for Local Convergence -/

private lemma matrixNorm_add_le {ℓ : ℕ} {A : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hA : A.PosSemidef)
    (a b : EuclideanSpace ℝ (Fin ℓ)) :
    matrixNorm A (a + b) ≤ matrixNorm A a + matrixNorm A b := by
  rw [matrixNorm_eq_norm_sqrt hA, matrixNorm_eq_norm_sqrt hA, matrixNorm_eq_norm_sqrt hA]
  have hlin : WithLp.toLp 2 (CFC.sqrt A *ᵥ (a + b).ofLp) =
      WithLp.toLp 2 (CFC.sqrt A *ᵥ a.ofLp) + WithLp.toLp 2 (CFC.sqrt A *ᵥ b.ofLp) := by
    ext i; simp [Matrix.mulVec_add]
  rw [hlin]; exact norm_add_le _ _

private lemma matrixNorm_neg {ℓ : ℕ} {A : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hA : A.PosSemidef)
    (a : EuclideanSpace ℝ (Fin ℓ)) :
    matrixNorm A (-a) = matrixNorm A a := by
  rw [matrixNorm_eq_norm_sqrt hA, matrixNorm_eq_norm_sqrt hA]
  have hlin : WithLp.toLp 2 (CFC.sqrt A *ᵥ (-a).ofLp) = -WithLp.toLp 2 (CFC.sqrt A *ᵥ a.ofLp) := by
    ext i; simp [Matrix.mulVec_neg]
  rw [hlin, norm_neg]

private lemma matrixNorm_sub_le {ℓ : ℕ} {A : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hA : A.PosSemidef)
    (a b c : EuclideanSpace ℝ (Fin ℓ)) :
    matrixNorm A (a - b) ≤ matrixNorm A (a - c) + matrixNorm A (b - c) := by
  rw [show a - b = (a - c) + (-(b - c)) by abel]
  exact (matrixNorm_add_le hA _ _).trans_eq (by rw [matrixNorm_neg hA])

private lemma matrixNorm_segment_le {ℓ : ℕ} {A : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hA : A.PosSemidef) {zStar z z' : EuclideanSpace ℝ (Fin ℓ)}
    (hz' : z' ∈ segment ℝ zStar z) :
    matrixNorm A (z' - zStar) ≤ matrixNorm A (z - zStar) := by
  rcases hz' with ⟨a, b, ha, hb, hab, rfl⟩
  have hsub : a • zStar + b • z - zStar = b • (z - zStar) := by
    rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]; abel
  rw [hsub, matrixNorm_eq_norm_sqrt hA, matrixNorm_eq_norm_sqrt hA]
  have hlin : WithLp.toLp 2 (CFC.sqrt A *ᵥ (b • (z - zStar)).ofLp) =
      b • WithLp.toLp 2 (CFC.sqrt A *ᵥ (z - zStar).ofLp) := by
    ext i; simp [Matrix.mulVec_smul]
  rw [hlin, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

private lemma continuous_matrixNorm {ℓ : ℕ} {A : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hA : A.PosSemidef) :
    Continuous (matrixNorm A) := by
  have heq : matrixNorm A = fun z => ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A) z‖ := by
    ext z; rw [matrixNorm_eq_norm_sqrt hA]; rfl
  rw [heq]; exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A)).continuous.norm

private lemma continuous_approxSuboptError {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)}
    (hGxx : (schurGXX f xStar yStar).PosSemidef) (hGyy : (schurGYY f xStar yStar).PosSemidef) :
    Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
      approxSuboptError f xStar yStar p.1 p.2) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
      approxSuboptError f xStar yStar p.1 p.2) =
      fun p => matrixNorm (schurGXX f xStar yStar) (p.1 - xStar) ^ 2 / 2 +
        matrixNorm (schurGYY f xStar yStar) (p.2 - yStar) ^ 2 / 2 := by
    ext ⟨x, y⟩; rw [approxSuboptError_def, matrixNorm_sq hGxx, matrixNorm_sq hGyy]
  rw [heq]
  exact ((((continuous_matrixNorm hGxx).comp (continuous_fst.sub continuous_const)).pow 2).div_const
    2).add
    ((((continuous_matrixNorm hGyy).comp (continuous_snd.sub continuous_const)).pow 2).div_const 2)

private lemma exists_matrixBall_subset_of_mem_nhds {ℓ : ℕ}
    {A : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hA : A.PosDef)
    {zStar : EuclideanSpace ℝ (Fin ℓ)} {E : Set (EuclideanSpace ℝ (Fin ℓ))}
    (hE : E ∈ 𝓝 zStar) :
    ∃ r > (0 : ℝ), matrixBall A zStar (r : WithTop ℝ) ⊆ E := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hE
  let S := CFC.sqrt A
  have hS_det : IsUnit S.det := posDef_sqrt_isUnit_det hA
  let C : ℝ := ‖S⁻¹‖ + 1
  have hC : 0 < C := by positivity
  refine ⟨ε / (2 * C), div_pos hε (by linarith), fun z hz => hball ?_⟩
  rw [mem_matrixBall_coe_iff, matrixNorm_eq_norm_sqrt hA.posSemidef] at hz
  have hrec : z - zStar =
      WithLp.toLp 2 (S⁻¹ *ᵥ (WithLp.toLp 2 (S *ᵥ (z - zStar).ofLp)).ofLp) := by
    ext i; change (z - zStar).ofLp i = (S⁻¹ *ᵥ (S *ᵥ (z - zStar).ofLp)) i
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mulVec]
  have hnorm : ‖z - zStar‖ ≤ ‖S⁻¹‖ * ‖WithLp.toLp 2 (S *ᵥ (z - zStar).ofLp)‖ := by
    conv_lhs => rw [hrec]
    exact Matrix.l2_opNorm_mulVec S⁻¹ _
  have hle : ‖z - zStar‖ ≤ C * (ε / (2 * C)) :=
    hnorm.trans ((mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hz hC.le))
  rw [Metric.mem_ball, dist_eq_norm]
  have hval : C * (ε / (2 * C)) = ε / 2 := by field_simp
  linarith

private lemma matrixBall_subset_of_le {ℓ : ℕ} {A : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hA : A.PosSemidef) {zStar z : EuclideanSpace ℝ (Fin ℓ)} {r rBar : ℝ}
    (hr : r ≤ rBar) (hz : matrixNorm A (z - zStar) ≤ rBar) :
    matrixBall A z (r : WithTop ℝ) ⊆ matrixBall A zStar ((2 * rBar : ℝ) : WithTop ℝ) := by
  intro w hw
  rw [mem_matrixBall_coe_iff] at hw ⊢
  rw [show w - zStar = (w - z) + (z - zStar) by abel]
  linarith [matrixNorm_add_le hA (w - z) (z - zStar)]

private lemma continuousAt_matrix_mul {X : Type*} [TopologicalSpace X] {k l r : ℕ}
    {M : X → Matrix (Fin k) (Fin l) ℝ} {N : X → Matrix (Fin l) (Fin r) ℝ} {p : X}
    (hM : ContinuousAt M p) (hN : ContinuousAt N p) :
    ContinuousAt (fun q => M q * N q) p :=
  (continuous_fst.matrix_mul continuous_snd).continuousAt.comp (hM.prodMk hN)

private lemma continuousAt_matrix_inv {X : Type*} [TopologicalSpace X] {ℓ : ℕ}
    {M : X → Matrix (Fin ℓ) (Fin ℓ) ℝ} {p : X}
    (hM : ContinuousAt M p) (hdet : (M p).det ≠ 0) :
    ContinuousAt (fun q => (M q)⁻¹) p := by
  have heq : (fun q => (M q)⁻¹) = fun q => (M q).det⁻¹ • (M q).adjugate := by
    funext q; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact (((continuous_id.matrix_det).continuousAt.comp hM).inv₀ hdet).smul
    ((continuous_id.matrix_adjugate).continuousAt.comp hM)

private lemma continuousAt_deltaXY_norm {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (xStar, yStar)) (hHxx : (hessXX f (xStar, yStar)).PosDef) :
    ContinuousAt (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
      ‖CFC.sqrt (schurGXX f xStar yStar) * deltaXY f xStar yStar p.1 p.2 *
        (CFC.sqrt (schurGYY f xStar yStar))⁻¹‖) (xStar, yStar) := by
  have hdet : (hessXX f (xStar, yStar)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hHxx.isUnit).ne_zero
  have hprod := continuousAt_matrix_mul
    (continuousAt_matrix_inv (continuousAt_hessXX hf) hdet) (continuousAt_hessXY hf)
  have hdelta : ContinuousAt (fun p => deltaXY f xStar yStar p.1 p.2) (xStar, yStar) := by
    rw [show (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
        deltaXY f xStar yStar p.1 p.2) = fun p => (hessXX f p)⁻¹ * hessXY f p -
          (hessXX f (xStar, yStar))⁻¹ * hessXY f (xStar, yStar) from
      funext fun p => deltaXY_def f xStar yStar p.1 p.2]
    exact hprod.sub continuousAt_const
  exact (continuousAt_matrix_mul (continuousAt_matrix_mul continuousAt_const hdelta)
    continuousAt_const).norm

private lemma continuousAt_deltaYX_norm {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (xStar, yStar)) (hHyy : (-hessYY f (xStar, yStar)).PosDef) :
    ContinuousAt (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
      ‖CFC.sqrt (schurGYY f xStar yStar) * deltaYX f xStar yStar p.1 p.2 *
        (CFC.sqrt (schurGXX f xStar yStar))⁻¹‖) (xStar, yStar) := by
  have hdet : (hessYY f (xStar, yStar)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp
      (neg_neg (hessYY f (xStar, yStar)) ▸ hHyy.isUnit.neg)).ne_zero
  have hprod := continuousAt_matrix_mul
    (continuousAt_matrix_inv (continuousAt_hessYY hf) hdet) (continuousAt_hessYX hf)
  have hdelta : ContinuousAt (fun p => deltaYX f xStar yStar p.1 p.2) (xStar, yStar) := by
    rw [show (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
        deltaYX f xStar yStar p.1 p.2) = fun p => (hessYY f p)⁻¹ * hessYX f p -
          (hessYY f (xStar, yStar))⁻¹ * hessYX f (xStar, yStar) from
      funext fun p => deltaYX_def f xStar yStar p.1 p.2]
    exact hprod.sub continuousAt_const
  exact (continuousAt_matrix_mul (continuousAt_matrix_mul continuousAt_const hdelta)
    continuousAt_const).norm

/-! ### Section 5: Theorem 4.2 — Local Linear Convergence -/

private lemma local_nhds_delta_x {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)}
    {Exx : Set (EuclideanSpace ℝ (Fin m))}
    {yHat : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} {ry δ : ℝ}
    (hf : ContDiffAt ℝ 2 f (xStar, yStar))
    (hHyy : (-hessYY f (xStar, yStar)).PosDef)
    (hGyy : (schurGYY f xStar yStar).PosSemidef)
    (hExx_open : IsOpen Exx) (hxStar_Exx : xStar ∈ Exx)
    (hyHat_star : yHat xStar = yStar) (hyHat_contAt : ContinuousAt yHat xStar)
    (hry : 0 < ry) (hδ : 0 < δ) :
    {x | x ∈ Exx ∧ matrixNorm (schurGYY f xStar yStar) (yHat x - yStar) < ry / 2 ∧
      ‖CFC.sqrt (schurGYY f xStar yStar) * deltaYX f xStar yStar x (yHat x) *
        (CFC.sqrt (schurGXX f xStar yStar))⁻¹‖ < δ} ∈ 𝓝 xStar := by
  have ht_y : Tendsto yHat (𝓝 xStar) (𝓝 yStar) := by
    simpa [hyHat_star] using hyHat_contAt.tendsto
  have h2 : {x | matrixNorm (schurGYY f xStar yStar) (yHat x - yStar) < ry / 2} ∈ 𝓝 xStar := by
    have hc : Continuous (fun y => matrixNorm (schurGYY f xStar yStar) (y - yStar)) :=
      (continuous_matrixNorm hGyy).comp (continuous_id.sub continuous_const)
    have ht : Tendsto (fun x => matrixNorm (schurGYY f xStar yStar) (yHat x - yStar))
        (𝓝 xStar) (𝓝 (0 : ℝ)) := by
      have := (hc.continuousAt (x := yStar)).tendsto.comp ht_y
      simpa only [Function.comp_def, sub_self, matrixNorm_zero] using this
    exact ht.eventually (Iio_mem_nhds (half_pos hry))
  have h3 : {x | ‖CFC.sqrt (schurGYY f xStar yStar) * deltaYX f xStar yStar x (yHat x) *
      (CFC.sqrt (schurGXX f xStar yStar))⁻¹‖ < δ} ∈ 𝓝 xStar := by
    have ht_p : Tendsto (fun x => (x, yHat x)) (𝓝 xStar) (𝓝 (xStar, yStar)) := by
      simpa [hyHat_star] using (continuousAt_id.prodMk hyHat_contAt).tendsto
    have ht := (continuousAt_deltaYX_norm hf hHyy).tendsto.comp ht_p
    exact ht.eventually (Iio_mem_nhds (by simpa [deltaYX_self] using hδ))
  exact Filter.inter_mem (hExx_open.mem_nhds hxStar_Exx) (Filter.inter_mem h2 h3)

private lemma local_nhds_delta_y {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)}
    {Eyy : Set (EuclideanSpace ℝ (Fin n))}
    {xHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {rx δ : ℝ}
    (hf : ContDiffAt ℝ 2 f (xStar, yStar))
    (hHxx : (hessXX f (xStar, yStar)).PosDef)
    (hGxx : (schurGXX f xStar yStar).PosSemidef)
    (hEyy_open : IsOpen Eyy) (hyStar_Eyy : yStar ∈ Eyy)
    (hxHat_star : xHat yStar = xStar) (hxHat_contAt : ContinuousAt xHat yStar)
    (hrx : 0 < rx) (hδ : 0 < δ) :
    {y | y ∈ Eyy ∧ matrixNorm (schurGXX f xStar yStar) (xHat y - xStar) < rx / 2 ∧
      ‖CFC.sqrt (schurGXX f xStar yStar) * deltaXY f xStar yStar (xHat y) y *
        (CFC.sqrt (schurGYY f xStar yStar))⁻¹‖ < δ} ∈ 𝓝 yStar := by
  have ht_x : Tendsto xHat (𝓝 yStar) (𝓝 xStar) := by
    simpa [hxHat_star] using hxHat_contAt.tendsto
  have h2 : {y | matrixNorm (schurGXX f xStar yStar) (xHat y - xStar) < rx / 2} ∈ 𝓝 yStar := by
    have hc : Continuous (fun x => matrixNorm (schurGXX f xStar yStar) (x - xStar)) :=
      (continuous_matrixNorm hGxx).comp (continuous_id.sub continuous_const)
    have ht : Tendsto (fun y => matrixNorm (schurGXX f xStar yStar) (xHat y - xStar))
        (𝓝 yStar) (𝓝 (0 : ℝ)) := by
      have := (hc.continuousAt (x := xStar)).tendsto.comp ht_x
      simpa only [Function.comp_def, sub_self, matrixNorm_zero] using this
    exact ht.eventually (Iio_mem_nhds (half_pos hrx))
  have h3 : {y | ‖CFC.sqrt (schurGXX f xStar yStar) * deltaXY f xStar yStar (xHat y) y *
      (CFC.sqrt (schurGYY f xStar yStar))⁻¹‖ < δ} ∈ 𝓝 yStar := by
    have ht_p : Tendsto (fun y => (xHat y, y)) (𝓝 yStar) (𝓝 (xStar, yStar)) := by
      simpa [hxHat_star] using (hxHat_contAt.prodMk continuousAt_id).tendsto
    have ht := (continuousAt_deltaXY_norm hf hHxx).tendsto.comp ht_p
    exact ht.eventually (Iio_mem_nhds (by simpa [deltaXY_self] using hδ))
  exact Filter.inter_mem (hEyy_open.mem_nhds hyStar_Eyy) (Filter.inter_mem h2 h3)

/-- Repaired Theorem 4.2 (Local linear convergence, `gecco.tex:447-469`):
for `f ∈ C²` locally strongly convex–concave around a local saddle point `(x*, y*)` and
tolerances `εx, εy ≥ 0` satisfying `ρ_{llc} = √\bar{ε} · √(1 + \bar{σ}²) < 1` and
`0 < η < \bar{\eta}(\bar{\sigma}, ρ_{llc})`, for every `γ ∈ (\bar{γ}, 1)` there exist
maximal oracle radii `\bar{r}_x, \bar{r}_y > 0` such that for all `r_x ∈ (0, \bar{r}_x)` and
`r_y ∈ (0, \bar{r}_y)` there is a neighborhood `U` of `(x*, y*)` on which the algorithm with
any `(εx, r_x)`- and `(εy, r_y)`-approximate oracles contracts geometrically at rate `γ²`. -/
theorem thm_llc_repaired {m n : ℕ} {εx εy η : ℝ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 2 f)
    (hscc : IsLocallyStrongConvexConcave f xStar yStar)
    (hsad : IsLocalSaddlePoint f xStar yStar)
    (hεx : 0 ≤ εx) (hεy : 0 ≤ εy)
    (hρ : repairedLocalErr (barSigma f xStar yStar) (max εx εy) < 1)
    (hη0 : 0 < η)
    (hη : η < etaThreshold (barSigma f xStar yStar)
      (repairedLocalErr (barSigma f xStar yStar) (max εx εy))) :
    let γBar := rateBound η (barSigma f xStar yStar)
      (repairedLocalErr (barSigma f xStar yStar) (max εx εy))
    γBar < 1 ∧
      ∀ γ ∈ Set.Ioo γBar 1, ∃ rBarX > (0 : ℝ), ∃ rBarY > (0 : ℝ),
        ∀ rx ∈ Set.Ioo (0 : ℝ) rBarX, ∀ ry ∈ Set.Ioo (0 : ℝ) rBarY,
          ∃ U ∈ 𝓝 (xStar, yStar),
            ∀ (Mx : (EuclideanSpace ℝ (Fin m) → ℝ) →
                EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
              (My : (EuclideanSpace ℝ (Fin n) → ℝ) →
                EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
              IsApproxMinOracle (schurGXX f xStar yStar) εx (rx : WithTop ℝ) Mx →
              IsApproxMinOracle (schurGYY f xStar yStar) εy (ry : WithTop ℝ) My →
              ∀ (x0 : EuclideanSpace ℝ (Fin m)) (y0 : EuclideanSpace ℝ (Fin n)),
                (x0, y0) ∈ U → ∀ t : ℕ,
                  approxSuboptError f xStar yStar
                      (oracleIter Mx My η f x0 y0 t).1
                      (oracleIter Mx My η f x0 y0 t).2 ≤
                    γ ^ (2 * t) * approxSuboptError f xStar yStar x0 y0 := by
  intro γBar
  let σ := barSigma f xStar yStar
  let εBar := max εx εy
  have hρ0 : 0 ≤ repairedLocalErr σ εBar := by rw [repairedLocalErr_def]; positivity
  have hγBar_nn : 0 ≤ γBar := by
    change 0 ≤ rateBound η σ (repairedLocalErr σ εBar); rw [rateBound_def]; positivity
  refine ⟨(rateBound_lt_one_iff_eta_lt_etaThreshold hη0 hρ0 hρ).mpr hη, fun γ hγ => ?_⟩
  have hγ_pos : 0 < γ := lt_of_le_of_lt hγBar_nn hγ.1
  have hsad_c2 := isStrictC2SaddlePoint_of_localSaddlePoint hf.contDiffAt hsad hscc
  have hHxx := hsad_c2.2.2.1
  have hHyy := hsad_c2.2.2.2
  have hSym : (hessXY f (xStar, yStar))ᵀ = hessYX f (xStar, yStar) :=
    hessXY_transpose_eq_hessYX hf.contDiffAt
  have hGxx : (schurGXX f xStar yStar).PosDef := schurGXX_posDef hHxx hHyy hSym
  have hGyy : (schurGYY f xStar yStar).PosDef := schurGYY_posDef hHxx hHyy hSym
  obtain ⟨Eyy, Eyx, xHat, hEyy_open, hEyx_open, hEyy_conv, _, hyStar_Eyy, hxStar_Eyx,
    hxHat_star, hxHat_cd, hxHat_cont, _, _, hxHat_min, hxHat_jac⟩ :=
    prop_implicit_local_x hf.contDiffAt hsad_c2 hscc
  obtain ⟨Exx, Exy, yHat, hExx_open, hExy_open, hExx_conv, _, hxStar_Exx, hyStar_Exy,
    hyHat_star, hyHat_cd, hyHat_cont, _, _, hyHat_min, hyHat_jac⟩ :=
    prop_implicit_local_y hf.contDiffAt hsad_c2 hscc
  obtain ⟨Rx, hRx_pos, hRx_sub⟩ :=
    exists_matrixBall_subset_of_mem_nhds hGxx (hEyx_open.mem_nhds hxStar_Eyx)
  obtain ⟨Ry, hRy_pos, hRy_sub⟩ :=
    exists_matrixBall_subset_of_mem_nhds hGyy (hExy_open.mem_nhds hyStar_Exy)
  refine ⟨Rx / 2, half_pos hRx_pos, Ry / 2, half_pos hRy_pos, fun rx hrx ry hry => ?_⟩
  let δ : ℝ := (γ - γBar) / (η * (1 + Real.sqrt εBar))
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hγ.1) (by positivity)
  have hrate_eq : rateBound η σ (repairedGlobalErr σ εBar δ) = γ := by
    have hden_ne : η * (1 + Real.sqrt εBar) ≠ 0 := by positivity
    have hδ_mul : η * (1 + Real.sqrt εBar) * δ = γ - γBar := mul_div_cancel₀ _ hden_ne
    have hγBar_eq : γBar =
        Real.sqrt ((1 - η) ^ 2 + η ^ 2 * σ ^ 2) +
          η * (Real.sqrt εBar * Real.sqrt (1 + σ ^ 2)) := by
      change rateBound η σ (repairedLocalErr σ εBar) = _
      rw [rateBound_def, repairedLocalErr_def]
    rw [rateBound_def, repairedGlobalErr_def]
    linarith
  have hVx_nhds := local_nhds_delta_x hf.contDiffAt hHyy hGyy.posSemidef hExx_open hxStar_Exx
    hyHat_star (hyHat_cont.continuousAt (hExx_open.mem_nhds hxStar_Exx)) hry.1 hδ_pos
  have hVy_nhds := local_nhds_delta_y hf.contDiffAt hHxx hGxx.posSemidef hEyy_open hyStar_Eyy
    hxHat_star (hxHat_cont.continuousAt (hEyy_open.mem_nhds hyStar_Eyy)) hrx.1 hδ_pos
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := exists_matrixBall_subset_of_mem_nhds hGxx hVx_nhds
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := exists_matrixBall_subset_of_mem_nhds hGyy hVy_nhds
  let r : ℝ := min (min r₁ r₂) (min (rx / 2) (ry / 2))
  have hr_pos : 0 < r := lt_min (lt_min hr₁_pos hr₂_pos) (lt_min (half_pos hrx.1) (half_pos hry.1))
  have hr_r1 : r ≤ r₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hr_r2 : r ≤ r₂ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hr_rx : r ≤ rx / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr_ry : r ≤ ry / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  let U : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :=
    {p | approxSuboptError f xStar yStar p.1 p.2 < r ^ 2 / 2}
  have hU_open : IsOpen U :=
    isOpen_Iio.preimage (continuous_approxSuboptError hGxx.posSemidef hGyy.posSemidef)
  have hU_mem : (xStar, yStar) ∈ U := by
    change approxSuboptError f xStar yStar xStar yStar < r ^ 2 / 2
    rw [approxSuboptError_self]; positivity
  refine ⟨U, hU_open.mem_nhds hU_mem, fun Mx My hMx hMy x0 y0 h0 t => ?_⟩
  refine iterate_contraction_on (U := U) ?_ h0 t
  rintro ⟨x, y⟩ hp
  have hlt_U : approxSuboptError f xStar yStar x y < r ^ 2 / 2 := hp
  have hnorm_x : matrixNorm (schurGXX f xStar yStar) (x - xStar) < r := by
    have hsq_x : matrixNorm (schurGXX f xStar yStar) (x - xStar) ^ 2 < r ^ 2 := by
      rw [matrixNorm_sq hGxx.posSemidef]
      have hy_nn := matrixNormSq_nonneg hGyy.posSemidef (y - yStar)
      rw [approxSuboptError_def] at hlt_U; linarith
    nlinarith [matrixNorm_nonneg (schurGXX f xStar yStar) (x - xStar), hr_pos]
  have hnorm_y : matrixNorm (schurGYY f xStar yStar) (y - yStar) < r := by
    have hsq_y : matrixNorm (schurGYY f xStar yStar) (y - yStar) ^ 2 < r ^ 2 := by
      rw [matrixNorm_sq hGyy.posSemidef]
      have hx_nn := matrixNormSq_nonneg hGxx.posSemidef (x - xStar)
      rw [approxSuboptError_def] at hlt_U; linarith
    nlinarith [matrixNorm_nonneg (schurGYY f xStar yStar) (y - yStar), hr_pos]
  have hx_Vx := hr₁_sub ((mem_matrixBall_coe_iff _ _ _ _).mpr (hnorm_x.le.trans hr_r1))
  have hy_Vy := hr₂_sub ((mem_matrixBall_coe_iff _ _ _ _).mpr (hnorm_y.le.trans hr_r2))
  have hball_x_sub : matrixBall (schurGXX f xStar yStar) x (rx : WithTop ℝ) ⊆ Eyx := by
    have h1 := matrixBall_subset_of_le hGxx.posSemidef hrx.2.le
      (hnorm_x.le.trans (hr_rx.trans (by linarith [hrx.1, hrx.2])))
    rw [show (2 * (Rx / 2) : ℝ) = Rx by ring] at h1
    exact h1.trans hRx_sub
  have hball_y_sub : matrixBall (schurGYY f xStar yStar) y (ry : WithTop ℝ) ⊆ Exy := by
    have h1 := matrixBall_subset_of_le hGyy.posSemidef hry.2.le
      (hnorm_y.le.trans (hr_ry.trans (by linarith [hry.1, hry.2])))
    rw [show (2 * (Ry / 2) : ℝ) = Ry by ring] at h1
    exact h1.trans hRy_sub
  have hmin_x : IsUniqueMinOn (fun x' => f (x', y))
      (matrixBall (schurGXX f xStar yStar) x (rx : WithTop ℝ)) (xHat y) :=
    ⟨(mem_matrixBall_coe_iff _ _ _ _).mpr
        (by linarith [matrixNorm_sub_le hGxx.posSemidef (xHat y) x xStar, hy_Vy.2.1]),
      fun x' hx' hne => (hxHat_min y hy_Vy.1).2 x' (hball_x_sub hx') hne⟩
  have hmin_y : IsUniqueMinOn (fun y' => -f (x, y'))
      (matrixBall (schurGYY f xStar yStar) y (ry : WithTop ℝ)) (yHat x) :=
    ⟨(mem_matrixBall_coe_iff _ _ _ _).mpr
        (by linarith [matrixNorm_sub_le hGyy.posSemidef (yHat x) y yStar, hx_Vx.2.1]),
      fun y' hy' hne => (hyHat_min x hx_Vx.1).2 y' (hball_y_sub hy') hne⟩
  have hcontr := one_step_contraction hf.contDiffAt hsad_c2 hExx_conv hEyy_conv
    hxStar_Exx hyStar_Eyy
    (fun y' hy' => (hxHat_cd.contDiffAt (hEyy_open.mem_nhds hy')).differentiableAt one_ne_zero)
    (fun x' hx' => (hyHat_cd.contDiffAt (hExx_open.mem_nhds hx')).differentiableAt one_ne_zero)
    hxHat_star hyHat_star hxHat_jac hyHat_jac hεx hεy hδ_pos.le hη0 hMx hMy
    hx_Vx.1 hy_Vy.1 hmin_x hmin_y
    (fun y' hy' => (hr₂_sub ((mem_matrixBall_coe_iff _ _ _ _).mpr
      ((matrixNorm_segment_le hGyy.posSemidef hy').trans (hnorm_y.le.trans hr_r2)))).2.2.le)
    (fun x' hx' => (hr₁_sub ((mem_matrixBall_coe_iff _ _ _ _).mpr
      ((matrixNorm_segment_le hGxx.posSemidef hx').trans (hnorm_x.le.trans hr_r1)))).2.2.le)
  rw [show rateBound η (barSigma f xStar yStar)
      (repairedGlobalErr (barSigma f xStar yStar) (max εx εy) δ) = γ from hrate_eq] at hcontr
  refine ⟨?_, hcontr⟩
  change approxSuboptError f xStar yStar
    (oracleStep Mx My η f (x, y)).1 (oracleStep Mx My η f (x, y)).2 < r ^ 2 / 2
  have hnn := approxSuboptError_nonneg hGxx hGyy x y
  have hγ2_le : γ ^ 2 ≤ 1 := by nlinarith [hγ_pos, hγ.2]
  nlinarith

/-- Exact-oracle Theorem 4.2 (`gecco.tex:447-469`, at `εx = εy = 0`):
for `f ∈ C²` locally strongly convex–concave around a local saddle point `(x*, y*)` and
`0 < η < \bar{\eta}(\bar{\sigma}, 0)`, for every `γ ∈ (γ(η, \bar{\sigma}, 0), 1)` there exist
maximal oracle radii `\bar{r}_x, \bar{r}_y > 0` such that exact local minimization oracles with
any radii `r_x ∈ (0, \bar{r}_x)` and `r_y ∈ (0, \bar{r}_y)` converge geometrically at rate `γ²`
from a neighborhood `U` of `(x*, y*)`. -/
theorem thm_llc_exact_oracle {m n : ℕ} {η : ℝ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 2 f)
    (hscc : IsLocallyStrongConvexConcave f xStar yStar)
    (hsad : IsLocalSaddlePoint f xStar yStar)
    (hη0 : 0 < η)
    (hη : η < etaThreshold (barSigma f xStar yStar) 0) :
    let γBar := rateBound η (barSigma f xStar yStar) 0
    γBar < 1 ∧
      ∀ γ ∈ Set.Ioo γBar 1, ∃ rBarX > (0 : ℝ), ∃ rBarY > (0 : ℝ),
        ∀ rx ∈ Set.Ioo (0 : ℝ) rBarX, ∀ ry ∈ Set.Ioo (0 : ℝ) rBarY,
          ∃ U ∈ 𝓝 (xStar, yStar),
            ∀ (Mx : (EuclideanSpace ℝ (Fin m) → ℝ) →
                EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
              (My : (EuclideanSpace ℝ (Fin n) → ℝ) →
                EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
              IsApproxMinOracle (schurGXX f xStar yStar) 0 (rx : WithTop ℝ) Mx →
              IsApproxMinOracle (schurGYY f xStar yStar) 0 (ry : WithTop ℝ) My →
              ∀ (x0 : EuclideanSpace ℝ (Fin m)) (y0 : EuclideanSpace ℝ (Fin n)),
                (x0, y0) ∈ U → ∀ t : ℕ,
                  approxSuboptError f xStar yStar
                      (oracleIter Mx My η f x0 y0 t).1
                      (oracleIter Mx My η f x0 y0 t).2 ≤
                    γ ^ (2 * t) * approxSuboptError f xStar yStar x0 y0 := by
  have hmax : max (0 : ℝ) 0 = 0 := max_self 0
  simpa only [hmax, repairedLocalErr_zero] using
    thm_llc_repaired hf hscc hsad le_rfl le_rfl
      (by rw [hmax, repairedLocalErr_zero]; norm_num) hη0
      (by rw [hmax, repairedLocalErr_zero]; exact hη)

end

end Papers.arxiv_2103_15985
