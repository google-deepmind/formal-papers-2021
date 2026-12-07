module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uwe Naumann, "Numerical Stability of
   Tangents and Adjoints of Implicit Functions", arXiv:2106.08714,
   https://arxiv.org/abs/2106.08714. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_08714.NonlinearSystems

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# 1D Counterexample to Unguarded Nonlinear Condition-Number Bounds

Formalizes a concrete 1D strictly convex polynomial counterexample showing that without the
explicit scale-coupling hypotheses `hscale`, `hscaleP`, and `hscaleX`, the unguarded
condition-number product bounds in Eqs. `(3.10)`–`(3.13)` and line 423 of
`paper.tex` (`arXiv:2106.08714`, v1) fail simultaneously even when `n = m = 1`, `∇_x f(x₀, p₀) = 0`,
and every first-, second-, and third-derivative matrix has condition number `κ₂ = 1`.

## Main declarations

- `erratum_nonlinear_cond_counterexample`
-/

public section

open Filter Set
open scoped Topology ContDiff RealInnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2106_08714

private noncomputable def fin1Coord0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0 ∘L
    (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap

private lemma euclidJac_fin1_eq (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (x : EuclideanSpace ℝ (Fin 1)) {a : ℝ}
    (hd : HasFDerivAt (fun y ↦ (g y).ofLp 0) (a • fin1Coord0) x) :
    euclidJac g x = !![a] := by
  have hdiff : DifferentiableAt ℝ g x := by
    have heq : g = fun y ↦ WithLp.toLp 2 fun i ↦ (g y).ofLp i := by ext y i; rfl
    rw [heq]
    exact ((WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearEquiv.differentiableAt).comp
      x (differentiableAt_pi.mpr fun i ↦ by fin_cases i; exact hd.differentiableAt)
  ext i j; fin_cases i; fin_cases j; simp only [Fin.zero_eta]
  rw [euclidJac_apply]
  have hcoord : fderiv ℝ (fun y ↦ (g y).ofLp 0) x (EuclideanSpace.single 0 1) =
      (fderiv ℝ g x (EuclideanSpace.single 0 1)).ofLp 0 := by
    have hproj := ((PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt).comp x hdiff.hasFDerivAt
    exact congrArg (fun L ↦ L (EuclideanSpace.single 0 1)) hproj.fderiv
  rw [← hcoord, hd.fderiv]
  simp [fin1Coord0, EuclideanSpace.single]

/-- Concrete 1D globally strictly convex counterexample showing that without the scale-coupling
hypotheses `hscale`, `hscaleP`, and `hscaleX`, all five unguarded condition-number bounds
(Eqs. `(3.10)`, line 423, `(3.11)`, `(3.12)`, `(3.13)`) fail simultaneously even when `n = m = 1`,
`gradX f x₀ p₀ = 0`, and every first-, second-, and third-derivative matrix has `κ₂ = 1`:
take `f(x, p) = (1/12)(x - 9)⁴ + (1/2) p (x - 9)² - (7/3) x` at `(x₀, p₀) = (10, 2)` with
`ṗ = 1`, `x̄ = 1`, `dx = 1`. -/
theorem erratum_nonlinear_cond_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ := fun qp ↦
      (1 / 12 : ℝ) * (qp.1.ofLp 0 - 9) ^ 4 +
        (1 / 2 : ℝ) * (qp.2.ofLp 0) * (qp.1.ofLp 0 - 9) ^ 2 -
        (7 / 3 : ℝ) * (qp.1.ofLp 0)
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![10]
    let p₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    let pdot : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let xbar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let dx : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let Robj : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun qp ↦ gradX f qp.1 qp.2
    let xdot := symTangent Robj x₀ p₀ pdot
    let z := symAdjointAux Robj x₀ p₀ xbar
    let pbar := symAdjoint Robj x₀ p₀ xbar
    let Mtan := deltaTanHessXX f x₀ p₀ xdot + deltaTanHessXP f x₀ p₀ pdot
    let MadjX := deltaAdjHessXX f x₀ p₀ z
    let MadjP := deltaAdjHessXP f x₀ p₀ z
    StrictConvexOn ℝ Set.univ (fun x' ↦ f (x', p₀)) ∧
      gradX f x₀ p₀ = 0 ∧
      IsMinOn (fun x' ↦ f (x', p₀)) Set.univ x₀ ∧
      IsUnit (hessXX f x₀ p₀) ∧ (hessXX f x₀ p₀).l2CondNumber = 1 ∧
      IsUnit (hessXP f x₀ p₀) ∧ (hessXP f x₀ p₀).l2CondNumber = 1 ∧
      IsUnit Mtan ∧ Mtan.l2CondNumber = 1 ∧
      IsUnit MadjX ∧ MadjX.l2CondNumber = 1 ∧
      IsUnit MadjP ∧ MadjP.l2CondNumber = 1 ∧
      xdot ≠ 0 ∧ z ≠ 0 ∧ pbar ≠ 0 ∧ x₀ ≠ 0 ∧
      (hessXX f x₀ p₀).l2CondNumber * Mtan.l2CondNumber * relErrorNorm x₀ dx <
        relErrorNorm xdot (symTangentStateLinearDelta Robj x₀ p₀ pdot dx) ∧
      (hessXX f x₀ p₀).l2CondNumber * MadjX.l2CondNumber * relErrorNorm x₀ dx <
        relErrorNorm z (symAdjointAuxStateLinearDelta Robj x₀ p₀ xbar dx) ∧
      (MadjP.l2CondNumber +
          (hessXP f x₀ p₀).l2CondNumber * (hessXX f x₀ p₀).l2CondNumber *
            MadjX.l2CondNumber) * relErrorNorm x₀ dx <
        relErrorNorm pbar (symAdjointStateLinearDelta Robj x₀ p₀ xbar dx) := by
  dsimp only
  set f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ := fun qp ↦
    (1 / 12 : ℝ) * (qp.1.ofLp 0 - 9) ^ 4 +
      (1 / 2 : ℝ) * (qp.2.ofLp 0) * (qp.1.ofLp 0 - 9) ^ 2 -
      (7 / 3 : ℝ) * (qp.1.ofLp 0)
  set x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![10]
  set p₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
  set pdot : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  set xbar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  set dx : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hstrict : StrictConvexOn ℝ Set.univ (fun x' ↦ f (x', p₀)) := by
    refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
    have hcoord : u.ofLp 0 ≠ v.ofLp 0 := fun heq ↦ huv <| by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i; exact heq
    set s : ℝ := u.ofLp 0 - 9
    set t : ℝ := v.ofLp 0 - 9
    have hst : s ≠ t := fun h ↦ hcoord (by linarith)
    have hpow4 : (a * s + b * t) ^ 4 ≤ a * s ^ 4 + b * t ^ 4 := by
      have hsq1 : (a * s + b * t) ^ 2 ≤ a * s ^ 2 + b * t ^ 2 := by
        have hd : (a * s ^ 2 + b * t ^ 2) - (a * s + b * t) ^ 2 = a * b * (s - t) ^ 2 := by
          linear_combination -(a * s ^ 2 + b * t ^ 2) * hab
        nlinarith [mul_nonneg ha.le hb.le, sq_nonneg (s - t)]
      have hsq2 : (a * s ^ 2 + b * t ^ 2) ^ 2 ≤ a * (s ^ 2) ^ 2 + b * (t ^ 2) ^ 2 := by
        have hd : (a * (s ^ 2) ^ 2 + b * (t ^ 2) ^ 2) - (a * s ^ 2 + b * t ^ 2) ^ 2 =
            a * b * (s ^ 2 - t ^ 2) ^ 2 := by
          linear_combination -(a * (s ^ 2) ^ 2 + b * (t ^ 2) ^ 2) * hab
        nlinarith [mul_nonneg ha.le hb.le, sq_nonneg (s ^ 2 - t ^ 2)]
      have hsq3 : (a * s + b * t) ^ 4 ≤ (a * s ^ 2 + b * t ^ 2) ^ 2 := by
        rw [show (a * s + b * t) ^ 4 = ((a * s + b * t) ^ 2) ^ 2 by ring]
        nlinarith [sq_nonneg (a * s + b * t)]
      linarith
    have hsq_strict : (a * s + b * t) ^ 2 < a * s ^ 2 + b * t ^ 2 := by
      have hd : (a * s ^ 2 + b * t ^ 2) - (a * s + b * t) ^ 2 = a * b * (s - t) ^ 2 := by
        linear_combination -(a * s ^ 2 + b * t ^ 2) * hab
      have hpos : 0 < a * b * (s - t) ^ 2 :=
        mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hst))
      linarith
    have hsmul_lin : ((a • u + b • v).ofLp 0 - 9) = a * s + b * t := by
      simp [s, t]; linarith
    have hlin_u : f (u, p₀) = (1 / 12 : ℝ) * s ^ 4 + s ^ 2 - (7 / 3 : ℝ) * u.ofLp 0 := by
      simp [f, p₀, s]
    have hlin_v : f (v, p₀) = (1 / 12 : ℝ) * t ^ 4 + t ^ 2 - (7 / 3 : ℝ) * v.ofLp 0 := by
      simp [f, p₀, t]
    have hlin_comb : f (a • u + b • v, p₀) =
        (1 / 12 : ℝ) * (a * s + b * t) ^ 4 + (a * s + b * t) ^ 2 -
          (7 / 3 : ℝ) * (a * u.ofLp 0 + b * v.ofLp 0) := by
      dsimp only [f]
      rw [hsmul_lin]
      simp [p₀]
    dsimp only
    rw [hlin_comb, hlin_u, hlin_v]
    simp only [smul_eq_mul]
    nlinarith [hab]
  have hf_slice_deriv : ∀ (x' p' : EuclideanSpace ℝ (Fin 1)),
      HasFDerivAt (fun y ↦ f (y, p'))
        (((1 / 3 : ℝ) * (x'.ofLp 0 - 9) ^ 3 + p'.ofLp 0 * (x'.ofLp 0 - 9) - 7 / 3) • fin1Coord0)
        x' := by
    intro x' p'
    have heq : (fun y ↦ f (y, p')) = fun y ↦
        (1 / 12 : ℝ) * (fin1Coord0 y - 9) ^ 4 +
          (1 / 2 : ℝ) * (p'.ofLp 0) * (fin1Coord0 y - 9) ^ 2 -
          (7 / 3 : ℝ) * (fin1Coord0 y) := by
      ext y; simp [f, fin1Coord0]
    rw [heq]
    have hl := (fin1Coord0.hasFDerivAt (x := x')).sub_const (9 : ℝ)
    have hd1 := (hl.pow 4).const_mul (1 / 12 : ℝ)
    have hd2 := (hl.pow 2).const_mul ((1 / 2 : ℝ) * p'.ofLp 0)
    have hd3 := (fin1Coord0.hasFDerivAt (x := x')).const_mul (7 / 3 : ℝ)
    convert (hd1.add hd2).sub hd3 using 1
    ext v; simp [fin1Coord0]; ring
  have hgradX : ∀ x' p', gradX f x' p' = WithLp.toLp 2
      ![((1 / 3 : ℝ) * (x'.ofLp 0 - 9) ^ 3 + p'.ofLp 0 * (x'.ofLp 0 - 9) - 7 / 3)] := by
    intro x' p'
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    rw [gradX_apply, (hf_slice_deriv x' p').fderiv]
    simp [fin1Coord0, EuclideanSpace.single]
  have hgrad0 : gradX f x₀ p₀ = 0 := by
    rw [hgradX]; apply WithLp.ofLp_injective 2; ext i; fin_cases i; simp [x₀, p₀]; norm_num
  have hmin0 : IsMinOn (fun x' ↦ f (x', p₀)) Set.univ x₀ :=
    (convex_isMinOn_iff_gradX_eq_zero hstrict.convexOn
      (hf_slice_deriv x₀ p₀).differentiableAt).mpr hgrad0
  have hhessXX_at : ∀ x', hessXX f x' p₀ = !![(x'.ofLp 0 - 9) ^ 2 + 2] := by
    intro x'
    rw [hessXX_def, jacX_def]
    refine euclidJac_fin1_eq _ x' ?_
    have heq : (fun y ↦ (gradX f y p₀).ofLp 0) = fun y ↦
        (1 / 3 : ℝ) * (fin1Coord0 y - 9) ^ 3 + 2 * (fin1Coord0 y - 9) - 7 / 3 := by
      ext y; simp [hgradX, p₀, fin1Coord0]
    rw [heq]
    have hl := (fin1Coord0.hasFDerivAt (x := x')).sub_const (9 : ℝ)
    convert (((hl.pow 3).const_mul (1 / 3 : ℝ)).add (hl.const_mul 2)).sub_const (7 / 3 : ℝ) using 1
    ext v; simp [fin1Coord0]; ring
  have hhessXP_at : ∀ x', hessXP f x' p₀ = !![x'.ofLp 0 - 9] := by
    intro x'
    rw [hessXP_def, jacP_def]
    refine euclidJac_fin1_eq _ p₀ ?_
    have heq : (fun q ↦ (gradX f x' q).ofLp 0) = fun q ↦
        (1 / 3 : ℝ) * (x'.ofLp 0 - 9) ^ 3 + fin1Coord0 q * (x'.ofLp 0 - 9) - 7 / 3 := by
      ext q; simp [hgradX, fin1Coord0]
    rw [heq]
    have hlin := (fin1Coord0.hasFDerivAt (x := p₀)).mul_const (x'.ofLp 0 - 9)
    convert (hlin.const_add ((1 / 3 : ℝ) * (x'.ofLp 0 - 9) ^ 3)).sub_const (7 / 3 : ℝ) using 1
  have hHXX₀ : hessXX f x₀ p₀ = !![(3 : ℝ)] := by
    rw [hhessXX_at]; ext i j; fin_cases i; fin_cases j; simp [x₀]; norm_num
  have hHXP₀ : hessXP f x₀ p₀ = !![(1 : ℝ)] := by
    rw [hhessXP_at]; ext i j; fin_cases i; fin_cases j; simp [x₀]; norm_num
  have hmat1_cond : ∀ (a : ℝ) (ha : a ≠ 0),
      let M : Matrix (Fin 1) (Fin 1) ℝ := !![a]
      IsUnit M ∧ M⁻¹ = !![a⁻¹] ∧ M.l2CondNumber = 1 := by
    intro a ha; dsimp only
    set M : Matrix (Fin 1) (Fin 1) ℝ := !![a]
    have hdet : M.det = a := by simp [M]
    have hunit : IsUnit M := M.isUnit_iff_isUnit_det.mpr (hdet ▸ ha.isUnit)
    have hMinv : M⁻¹ = !![a⁻¹] := Matrix.inv_eq_right_inv <| by
      ext i j; fin_cases i; fin_cases j; simp [M, mul_inv_cancel₀ ha]
    have hdiag_norm : ∀ c : ℝ, ‖(!![c] : Matrix (Fin 1) (Fin 1) ℝ)‖ = |c| := by
      intro c
      have heq : (!![c] : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal ![c] := by
        ext i j; fin_cases i; fin_cases j; simp
      rw [heq, Matrix.l2_opNorm_diagonal]
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg c)).mpr fun i ↦ ?_)
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm ![c] 0)
      fin_cases i; simp [Real.norm_eq_abs]
    have hcond : M.l2CondNumber = 1 := by
      rw [Matrix.l2CondNumber_def, hMinv, hdiag_norm a, hdiag_norm a⁻¹, abs_inv,
        mul_inv_cancel₀ (abs_ne_zero.mpr ha)]
    exact ⟨hunit, hMinv, hcond⟩
  obtain ⟨hunitHXX, hHXXinv, hcondHXX⟩ := hmat1_cond 3 (by norm_num)
  rw [← hHXX₀] at hunitHXX hHXXinv hcondHXX
  obtain ⟨hunitHXP, _, hcondHXP⟩ := hmat1_cond 1 (by norm_num)
  rw [← hHXP₀] at hunitHXP hcondHXP
  have hxdot : symTangent (fun qp ↦ gradX f qp.1 qp.2) x₀ p₀ pdot =
      WithLp.toLp 2 ![-(1 / 3 : ℝ)] := by
    rw [symTangent_gradX_eq, hHXXinv, hHXP₀]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    simp [Matrix.toLpLin_apply, pdot]
  have hz : symAdjointAux (fun qp ↦ gradX f qp.1 qp.2) x₀ p₀ xbar =
      WithLp.toLp 2 ![-(1 / 3 : ℝ)] := by
    have hC2 : ContDiffAt ℝ 2 (fun x' ↦ f (x', p₀)) x₀ := by
      have heq : (fun x' ↦ f (x', p₀)) = fun x' ↦
          (1 / 12 : ℝ) * (fin1Coord0 x' - 9) ^ 4 +
            (fin1Coord0 x' - 9) ^ 2 - (7 / 3 : ℝ) * fin1Coord0 x' := by
        ext x'; simp [f, p₀, fin1Coord0]
      rw [heq]
      fun_prop
    rw [symAdjointAux_gradX_eq hC2, hHXXinv]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    simp [Matrix.toLpLin_apply, xbar]
  have hpbar : symAdjoint (fun qp ↦ gradX f qp.1 qp.2) x₀ p₀ xbar =
      WithLp.toLp 2 ![-(1 / 3 : ℝ)] := by
    rw [symAdjoint_def, hz, jacP_gradX_eq_hessXP, hHXP₀]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    simp [Matrix.toLpLin_apply]
  have hdTanXX : deltaTanHessXX f x₀ p₀ (symTangent (fun qp ↦ gradX f qp.1 qp.2) x₀ p₀ pdot) =
      !![-(2 / 3 : ℝ)] := by
    rw [hxdot]
    have heq : (fun y ↦ ((hessXX f y p₀).toEuclideanLin (WithLp.toLp 2 ![-(1 / 3 : ℝ)])).ofLp 0) =
        fun y ↦ -(1 / 3 : ℝ) * ((fin1Coord0 y - 9) ^ 2 + 2) := by
      ext y; simp [hhessXX_at, Matrix.toLpLin_apply, fin1Coord0]
    have hd : HasFDerivAt
        (fun y ↦ ((hessXX f y p₀).toEuclideanLin (WithLp.toLp 2 ![-(1 / 3 : ℝ)])).ofLp 0)
        ((-(2 / 3 : ℝ)) • fin1Coord0) x₀ := by
      rw [heq]
      have hl := (fin1Coord0.hasFDerivAt (x := x₀)).sub_const (9 : ℝ)
      convert (((hl.pow 2).add_const 2).const_mul (-(1 / 3 : ℝ))) using 1
      ext v; simp [fin1Coord0, x₀]; ring
    ext i k; fin_cases i; fin_cases k; simp only [Fin.zero_eta]
    rw [deltaTanHessXX_apply, hd.fderiv]
    simp [fin1Coord0, EuclideanSpace.single]
  have hdTanXP : deltaTanHessXP f x₀ p₀ pdot = !![(1 : ℝ)] := by
    have heq : (fun y ↦ ((hessXP f y p₀).toEuclideanLin pdot).ofLp 0) =
        fun y ↦ fin1Coord0 y - 9 := by
      ext y; simp [hhessXP_at, Matrix.toLpLin_apply, pdot, fin1Coord0]
    have hd : HasFDerivAt (fun y ↦ ((hessXP f y p₀).toEuclideanLin pdot).ofLp 0)
        ((1 : ℝ) • fin1Coord0) x₀ := by
      rw [heq]
      convert (fin1Coord0.hasFDerivAt (x := x₀)).sub_const (9 : ℝ) using 1
      ext v; simp [fin1Coord0]
    ext i k; fin_cases i; fin_cases k; simp only [Fin.zero_eta]
    rw [deltaTanHessXP_apply, hd.fderiv]
    simp [fin1Coord0, EuclideanSpace.single]
  have hMtan_eq : deltaTanHessXX f x₀ p₀ (symTangent (fun qp ↦ gradX f qp.1 qp.2) x₀ p₀ pdot) +
      deltaTanHessXP f x₀ p₀ pdot = !![(1 / 3 : ℝ)] := by
    rw [hdTanXX, hdTanXP]; ext i j; fin_cases i; fin_cases j; simp; norm_num
  have hdAdjXX : deltaAdjHessXX f x₀ p₀ (symAdjointAux (fun qp ↦ gradX f qp.1 qp.2) x₀ p₀ xbar) =
      !![-(2 / 3 : ℝ)] := by
    have hC2 : ContDiffAt ℝ 2 (fun x' ↦ f (x', p₀)) x₀ := by
      have heq : (fun x' ↦ f (x', p₀)) = fun x' ↦
          (1 / 12 : ℝ) * (fin1Coord0 x' - 9) ^ 4 +
            (fin1Coord0 x' - 9) ^ 2 - (7 / 3 : ℝ) * fin1Coord0 x' := by
        ext x'; simp [f, p₀, fin1Coord0]
      rw [heq]; fun_prop
    rw [deltaAdjHessXX_eq_deltaTanHessXX hC2, hz, ← hxdot, hdTanXX]
  have hdAdjXP : deltaAdjHessXP f x₀ p₀ (symAdjointAux (fun qp ↦ gradX f qp.1 qp.2) x₀ p₀ xbar) =
      !![-(1 / 3 : ℝ)] := by
    rw [hz]
    have heq : (fun y ↦ ((hessXP f y p₀)ᵀ.toEuclideanLin (WithLp.toLp 2 ![-(1 / 3 : ℝ)])).ofLp 0) =
        fun y ↦ -(1 / 3 : ℝ) * (fin1Coord0 y - 9) := by
      ext y; simp [hhessXP_at, Matrix.toLpLin_apply, fin1Coord0]
    have hd : HasFDerivAt
        (fun y ↦ ((hessXP f y p₀)ᵀ.toEuclideanLin (WithLp.toLp 2 ![-(1 / 3 : ℝ)])).ofLp 0)
        ((-(1 / 3 : ℝ)) • fin1Coord0) x₀ := by
      rw [heq]
      convert ((fin1Coord0.hasFDerivAt (x := x₀)).sub_const (9 : ℝ)).const_mul (-(1 / 3 : ℝ))
        using 1
    ext i k; fin_cases i; fin_cases k; simp only [Fin.zero_eta]
    rw [deltaAdjHessXP_apply, hd.fderiv]
    simp [fin1Coord0, EuclideanSpace.single]
  obtain ⟨hunitMtan, _, hcondMtan⟩ := hmat1_cond (1 / 3) (by norm_num)
  rw [← hMtan_eq] at hunitMtan hcondMtan
  obtain ⟨hunitMadjX, _, hcondMadjX⟩ := hmat1_cond (-(2 / 3)) (by norm_num)
  rw [← hdAdjXX] at hunitMadjX hcondMadjX
  obtain ⟨hunitMadjP, _, hcondMadjP⟩ := hmat1_cond (-(1 / 3)) (by norm_num)
  rw [← hdAdjXP] at hunitMadjP hcondMadjP
  have norm_vec1 (u : ℝ) : ‖(WithLp.toLp 2 ![u] : EuclideanSpace ℝ (Fin 1))‖ = |u| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have hx₀_norm : ‖x₀‖ = 10 := by rw [norm_vec1]; norm_num
  have hdx_norm : ‖dx‖ = 1 := by rw [norm_vec1]; norm_num
  have hxdot_norm : ‖symTangent (fun qp ↦ gradX f qp.1 qp.2) x₀ p₀ pdot‖ = 1 / 3 := by
    rw [hxdot, norm_vec1]; norm_num
  have hz_norm : ‖symAdjointAux (fun qp ↦ gradX f qp.1 qp.2) x₀ p₀ xbar‖ = 1 / 3 := by
    rw [hz, norm_vec1]; norm_num
  have hpbar_norm : ‖symAdjoint (fun qp ↦ gradX f qp.1 qp.2) x₀ p₀ xbar‖ = 1 / 3 := by
    rw [hpbar, norm_vec1]; norm_num
  have hd_tan : symTangentStateLinearDelta (fun qp ↦ gradX f qp.1 qp.2) x₀ p₀ pdot dx =
      WithLp.toLp 2 ![-(1 / 9 : ℝ)] := by
    rw [symTangentStateLinearDelta_def, jacX_gradX_eq_hessXX, deltaTanJacX_gradX_eq_deltaTanHessXX,
      deltaTanJacP_gradX_eq_deltaTanHessXP, hHXXinv, hMtan_eq]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    simp [Matrix.toLpLin_apply, dx]; norm_num
  have hd_aux : symAdjointAuxStateLinearDelta (fun qp ↦ gradX f qp.1 qp.2) x₀ p₀ xbar dx =
      WithLp.toLp 2 ![(2 / 9 : ℝ)] := by
    rw [symAdjointAuxStateLinearDelta_def, jacX_gradX_eq_hessXX,
      deltaAdjJacX_gradX_eq_deltaAdjHessXX, hHXX₀,
      show (!![(3 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ)ᵀ = !![(3 : ℝ)] by ext i j; simp,
      ← hHXX₀, hHXXinv, hdAdjXX]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    simp [Matrix.toLpLin_apply, dx]; norm_num
  have hd_adj : symAdjointStateLinearDelta (fun qp ↦ gradX f qp.1 qp.2) x₀ p₀ xbar dx =
      WithLp.toLp 2 ![-(1 / 9 : ℝ)] := by
    rw [symAdjointStateLinearDelta_def, jacX_gradX_eq_hessXX, jacP_gradX_eq_hessXP,
      deltaAdjJacX_gradX_eq_deltaAdjHessXX, deltaAdjJacP_gradX_eq_deltaAdjHessXP,
      hHXX₀, hHXP₀,
      show (!![(3 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ)ᵀ = !![(3 : ℝ)] by ext i j; simp,
      ← hHXX₀, hHXXinv, hdAdjXP, hdAdjXX]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    simp [Matrix.toLpLin_apply, dx, Matrix.vecHead]; norm_num
  have hrel_x : relErrorNorm x₀ dx = 1 / 10 := by
    rw [relErrorNorm_def, hx₀_norm, hdx_norm]
  have hrel_tan : relErrorNorm (symTangent (fun qp ↦ gradX f qp.1 qp.2) x₀ p₀ pdot)
      (symTangentStateLinearDelta (fun qp ↦ gradX f qp.1 qp.2) x₀ p₀ pdot dx) = 1 / 3 := by
    rw [relErrorNorm_def, hxdot_norm, hd_tan, norm_vec1]; norm_num
  have hrel_aux : relErrorNorm (symAdjointAux (fun qp ↦ gradX f qp.1 qp.2) x₀ p₀ xbar)
      (symAdjointAuxStateLinearDelta (fun qp ↦ gradX f qp.1 qp.2) x₀ p₀ xbar dx) = 2 / 3 := by
    rw [relErrorNorm_def, hz_norm, hd_aux, norm_vec1]; norm_num
  have hrel_adj : relErrorNorm (symAdjoint (fun qp ↦ gradX f qp.1 qp.2) x₀ p₀ xbar)
      (symAdjointStateLinearDelta (fun qp ↦ gradX f qp.1 qp.2) x₀ p₀ xbar dx) = 1 / 3 := by
    rw [relErrorNorm_def, hpbar_norm, hd_adj, norm_vec1]; norm_num
  refine ⟨hstrict, hgrad0, hmin0, hunitHXX, hcondHXX, hunitHXP, hcondHXP,
    hunitMtan, hcondMtan, hunitMadjX, hcondMadjX, hunitMadjP, hcondMadjP,
    norm_ne_zero_iff.mp (by rw [hxdot_norm]; norm_num),
    norm_ne_zero_iff.mp (by rw [hz_norm]; norm_num),
    norm_ne_zero_iff.mp (by rw [hpbar_norm]; norm_num),
    norm_ne_zero_iff.mp (by rw [hx₀_norm]; norm_num), ?_, ?_, ?_⟩
  · rw [hcondHXX, hcondMtan, hrel_x, hrel_tan]; norm_num
  · rw [hcondHXX, hcondMadjX, hrel_x, hrel_aux]; norm_num
  · rw [hcondMadjP, hcondHXP, hcondHXX, hcondMadjX, hrel_x, hrel_adj]; norm_num

end Papers.arxiv_2106_08714
