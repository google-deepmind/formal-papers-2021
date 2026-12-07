module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zarif O. Ibragimov, Farrukh Mukhammadiev,
   "On functions whose mean value abscissas are Stolarsky means of endpoints", arXiv:2109.04199,
   https://arxiv.org/abs/2109.04199. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Infinite Differentiability Bootstrap on `(0, ∞)` (Lemma 1)

This module formalizes Lemma 1 of Ibragimov and Mukhammadiev ("On functions whose mean value
abscissas are Stolarsky means of endpoints", `arXiv:2109.04199v2`): every differentiable function
`f : ℝ → ℝ` on `(0, ∞)` satisfying the Stolarsky mean-value functional-differential equation for
some parameter `α : ℝ` is infinitely differentiable (`ContDiffOn ℝ ∞ f (Set.Ioi 0)`).

## Main declarations

* `Papers.arxiv_2109_04199.contDiffOn_Ioi_of_rpow_mean`: `C^∞` bootstrap on `(0, ∞)` for
  `α ≠ 0 ∧ α ≠ 1`, assuming the off-diagonal power-mean relation
  `(y + h) ^ α - y ^ α = α * h * x ^ (α - 1) → f (y + h) - f y = h * deriv f x` for `y, h, x > 0`.
* `Papers.arxiv_2109_04199.contDiffOn_Ioi_of_log_mean`: `C^∞` bootstrap on `(0, ∞)` for
  `α = 0`, assuming `Real.log (y + h) - Real.log y = h / x → f (y + h) - f y = h * deriv f x`.
* `Papers.arxiv_2109_04199.contDiffOn_Ioi_of_identric_mean`: `C^∞` bootstrap on `(0, ∞)` for
  `α = 1`, assuming
  `(y + h) * Real.log (y + h) - y * Real.log y = h * (Real.log x + 1)` implies
  `f (y + h) - f y = h * deriv f x` for `y, h, x > 0`.
* `Papers.arxiv_2109_04199.contDiffOn_Ioi_of_stolarsky_offdiag`: unified `C^∞` bootstrap
  covering all `α : ℝ`.

## Source correspondence

* `main.tex`, Section 2, Lemma 1 (``, lines 217–279):
  proved via the implicit function theorem (`ContDiffAt.implicitFunction`) and global induction on
  differentiability order `k : ℕ` over `(0, ∞)` for all three parameter regimes (`α ∉ {0, 1}`,
  `α = 0`, and `α = 1`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology ContDiff

namespace Papers.arxiv_2109_04199

/-! ### 1. Shared Implicit-Function Bootstrap Step -/

/-- Construct a `ContinuousLinearEquiv` witnessing invertibility of a nonzero map `ℝ →L[ℝ] ℝ`. -/
private lemma clm_isInvertible_of_apply_one_ne_zero {L : ℝ →L[ℝ] ℝ} (hL : L 1 ≠ 0) :
    L.IsInvertible := by
  let e : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun y ↦ L 1 * y
      invFun := fun y ↦ (L 1)⁻¹ * y
      left_inv := fun y ↦ by simp [← mul_assoc, inv_mul_cancel₀ hL]
      right_inv := fun y ↦ by simp [← mul_assoc, mul_inv_cancel₀ hL]
      map_add' := fun y₁ y₂ ↦ mul_add (L 1) y₁ y₂
      map_smul' := fun c y ↦ by simp [smul_eq_mul]; ring
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  refine ⟨e, ?_⟩
  ext
  change L 1 * 1 = L 1
  ring

/-- Given `ψ : ℝ × ℝ → ℝ` smooth near `(x₀, y₀)` with `ψ (x₀, y₀) = 0`, nonzero partial
derivative `∂_y ψ (x₀, y₀) = d_y ≠ 0`, and `f (y + h₀) - f y = h₀ * deriv f x` on `(0, ∞)²`
along `ψ = 0`, if `f` is `C^k` on `(0, ∞)`, then `deriv f` is `C^k` at `x₀`. -/
private lemma contDiffAt_deriv_of_implicit {f : ℝ → ℝ} {k : ℕ} {x₀ y₀ h₀ d_y : ℝ}
    {ψ : ℝ × ℝ → ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hh₀ : 0 < h₀)
    (hf_k : ContDiffOn ℝ k f (Ioi 0))
    (hψ_smooth : ContDiffAt ℝ ∞ ψ (x₀, y₀))
    (hψ_zero : ψ (x₀, y₀) = 0)
    (hψ_dy : HasDerivAt (fun y ↦ ψ (x₀, y)) d_y y₀)
    (hd_y : d_y ≠ 0)
    (hf_eq : ∀ x > 0, ∀ y > 0, ψ (x, y) = 0 → f (y + h₀) - f y = h₀ * deriv f x) :
    ContDiffAt ℝ k (deriv f) x₀ := by
  have hL_apply : (fderiv ℝ ψ (x₀, y₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1 = d_y := by
    have hinr : HasFDerivAt (fun y : ℝ ↦ (x₀, y)) (ContinuousLinearMap.inr ℝ ℝ ℝ) y₀ := by
      refine ((hasFDerivAt_const x₀ y₀).prodMk (hasFDerivAt_id y₀)).congr_fderiv ?_
      ext <;> rfl
    have hcomp := (hψ_smooth.differentiableAt (by simp)).hasFDerivAt.comp y₀ hinr
    exact hcomp.hasDerivAt.unique hψ_dy
  have hinv : (fderiv ℝ ψ (x₀, y₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
    clm_isInvertible_of_apply_one_ne_zero (hL_apply.symm ▸ hd_y)
  let φ : ℝ → ℝ := hψ_smooth.implicitFunction (by simp) hinv
  have hφ_self : φ x₀ = y₀ := hψ_smooth.implicitFunction_apply_self (by simp) hinv
  have hφ_smooth : ContDiffAt ℝ ∞ φ x₀ := hψ_smooth.contDiffAt_implicitFunction (by simp) hinv
  have hφ_ev : ∀ᶠ x in 𝓝 x₀, ψ (x, φ x) = ψ (x₀, y₀) :=
    hψ_smooth.eventually_apply_implicitFunction (by simp) hinv
  have hφ_cont : ContinuousAt φ x₀ := hφ_smooth.continuousAt
  have hx_pos : ∀ᶠ x in 𝓝 x₀, 0 < x := isOpen_Ioi.eventually_mem hx₀
  have hφ_pos : ∀ᶠ x in 𝓝 x₀, 0 < φ x :=
    hφ_cont.eventually (isOpen_Ioi.eventually_mem (hφ_self.symm ▸ hy₀))
  have hderiv_ev : (fun x ↦ h₀⁻¹ * (f (φ x + h₀) - f (φ x))) =ᶠ[𝓝 x₀] deriv f := by
    filter_upwards [hx_pos, hφ_pos, hφ_ev] with x hx hφx hψx
    rw [hψ_zero] at hψx
    have hrel := hf_eq x hx (φ x) hφx hψx
    rw [hrel, ← mul_assoc, inv_mul_cancel₀ hh₀.ne', one_mul]
  have hf_y₀ : ContDiffAt ℝ k f (φ x₀) := by
    rw [hφ_self]
    exact hf_k.contDiffAt (isOpen_Ioi.mem_nhds hy₀)
  have hf_y₀h₀ : ContDiffAt ℝ k f (φ x₀ + h₀) := by
    rw [hφ_self]
    exact hf_k.contDiffAt (isOpen_Ioi.mem_nhds (add_pos hy₀ hh₀))
  have hφ_k : ContDiffAt ℝ k φ x₀ := hφ_smooth.of_le (mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
  have hterm1 : ContDiffAt ℝ k (fun x ↦ f (φ x + h₀)) x₀ :=
    hf_y₀h₀.comp x₀ (hφ_k.add contDiffAt_const)
  have hterm2 : ContDiffAt ℝ k (fun x ↦ f (φ x)) x₀ :=
    hf_y₀.comp x₀ hφ_k
  have hcomb : ContDiffAt ℝ k (fun x ↦ h₀⁻¹ * (f (φ x + h₀) - f (φ x))) x₀ :=
    contDiffAt_const.mul (hterm1.sub hterm2)
  exact hcomb.congr_of_eventuallyEq hderiv_ev.symm

/-- Global induction on `k : ℕ` upgrading `DifferentiableOn ℝ f (Ioi 0)` to `C^∞` on `(0, ∞)`
once each `x₀ > 0` admits a `k`-smoothness bootstrap step for `deriv f`. -/
private lemma contDiffOn_Ioi_of_step {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f (Ioi 0))
    (hstep : ∀ k : ℕ, ContDiffOn ℝ k f (Ioi 0) → ∀ x₀ ∈ Ioi (0 : ℝ), ContDiffAt ℝ k (deriv f) x₀) :
    ContDiffOn ℝ ∞ f (Ioi 0) := by
  rw [contDiffOn_infty]
  intro k
  induction k with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact hf.continuousOn
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨hf, fun h_eq ↦ by simp at h_eq, ?_⟩
    rw [isOpen_Ioi.contDiffOn_iff]
    exact hstep k ih

/-! ### 2. Case `α ≠ 0` and `α ≠ 1` -/

/-- Auxiliary positivity lemma for `(2 ^ α - 1) / α` when `α ≠ 0`. -/
private lemma two_rpow_sub_one_div_pos {α : ℝ} (hα : α ≠ 0) : 0 < (2 ^ α - 1) / α := by
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · have hlt : (2 : ℝ) ^ α < 1 := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hneg
    exact div_pos_of_neg_of_neg (sub_neg.mpr hlt) hneg
  · have hgt : (1 : ℝ) < (2 : ℝ) ^ α := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hpos
    exact div_pos (sub_pos.mpr hgt) hpos

/-- Smoothness bootstrap (`C^∞`) on `(0, ∞)` for the power-mean functional-differential equation
`(α ∉ {0, 1})`. -/
theorem contDiffOn_Ioi_of_rpow_mean {α : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Ioi 0))
    (heq : ∀ y > 0, ∀ h > 0, ∀ x > 0,
      (y + h) ^ α - y ^ α = α * h * x ^ (α - 1) → f (y + h) - f y = h * deriv f x) :
    ContDiffOn ℝ ∞ f (Ioi 0) := by
  refine contDiffOn_Ioi_of_step hf fun k ih x₀ hx₀ ↦ ?_
  let q : ℝ := (2 ^ α - 1) / α
  have hq : 0 < q := two_rpow_sub_one_div_pos hα0
  let c : ℝ := q ^ (1 / (1 - α))
  have hc : 0 < c := Real.rpow_pos_of_pos hq _
  let y₀ : ℝ := c * x₀
  have hy₀ : 0 < y₀ := mul_pos hc hx₀
  let h₀ : ℝ := y₀
  let ψ : ℝ × ℝ → ℝ := fun p ↦ (p.2 + h₀) ^ α - p.2 ^ α - α * h₀ * p.1 ^ (α - 1)
  have hψ_smooth : ContDiffAt ℝ ∞ ψ (x₀, y₀) := by
    have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ (p.2 + h₀) ^ α) (x₀, y₀) :=
      (contDiffAt_snd.add contDiffAt_const).rpow_const_of_ne (by dsimp; linarith)
    have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ p.2 ^ α) (x₀, y₀) :=
      contDiffAt_snd.rpow_const_of_ne hy₀.ne'
    have h3 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ α * h₀ * p.1 ^ (α - 1)) (x₀, y₀) :=
      contDiffAt_const.mul (contDiffAt_fst.rpow_const_of_ne hx₀.ne')
    exact (h1.sub h2).sub h3
  have hc_pow : c ^ (α - 1) = q⁻¹ := by
    dsimp [c]
    rw [← Real.rpow_mul hq.le]
    have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
    rw [show 1 / (1 - α) * (α - 1) = -1 by field_simp [h1α]; ring, Real.rpow_neg_one]
  have hψ_zero : ψ (x₀, y₀) = 0 := by
    dsimp [ψ]
    have hy₀_eq : (y₀ + h₀) ^ α - y₀ ^ α = ((2 : ℝ) ^ α - 1) * y₀ ^ α := by
      have h2y : y₀ + h₀ = (2 : ℝ) * y₀ := by dsimp [h₀]; ring
      rw [h2y, Real.mul_rpow (by norm_num) hy₀.le]
      ring
    have hy₀_rpow : y₀ ^ α = h₀ * (c ^ (α - 1) * x₀ ^ (α - 1)) := by
      have hα_split : α = 1 + (α - 1) := by ring
      calc
        y₀ ^ α = y₀ ^ (1 + (α - 1)) := by rw [← hα_split]
        _ = y₀ * y₀ ^ (α - 1) := by rw [Real.rpow_add hy₀, Real.rpow_one]
        _ = h₀ * (c * x₀) ^ (α - 1) := rfl
        _ = h₀ * (c ^ (α - 1) * x₀ ^ (α - 1)) := by rw [Real.mul_rpow hc.le hx₀.le]
    rw [hy₀_eq, hy₀_rpow, hc_pow]
    have hq_ne : (2 : ℝ) ^ α - 1 ≠ 0 := by
      intro h
      have : ((2 : ℝ) ^ α - 1) / α = 0 := by rw [h, zero_div]
      linarith [hq]
    have hprod : ((2 : ℝ) ^ α - 1) * q⁻¹ = α := by
      dsimp [q]
      field_simp [hα0, hq_ne]
    calc
      ((2 : ℝ) ^ α - 1) * (h₀ * (q⁻¹ * x₀ ^ (α - 1))) - α * h₀ * x₀ ^ (α - 1)
          = (((2 : ℝ) ^ α - 1) * q⁻¹ - α) * h₀ * x₀ ^ (α - 1) := by ring
      _ = 0 := by rw [hprod, sub_self, zero_mul, zero_mul]
  let d_y : ℝ := α * (y₀ + h₀) ^ (α - 1) - α * y₀ ^ (α - 1)
  have hψ_dy : HasDerivAt (fun y ↦ ψ (x₀, y)) d_y y₀ := by
    have hd1 : HasDerivAt (fun y ↦ (y + h₀) ^ α) (α * (y₀ + h₀) ^ (α - 1)) y₀ := by
      simpa using ((hasDerivAt_id y₀).add_const h₀).rpow_const
        (Or.inl (by linarith : y₀ + h₀ ≠ 0))
    have hd2 : HasDerivAt (fun y ↦ y ^ α) (α * y₀ ^ (α - 1)) y₀ := by
      simpa using (hasDerivAt_id y₀).rpow_const (Or.inl hy₀.ne')
    simpa [ψ, d_y] using (hd1.sub hd2).sub_const (α * h₀ * x₀ ^ (α - 1))
  have hd_y : d_y ≠ 0 := by
    have hlt : y₀ < y₀ + h₀ := lt_add_of_pos_right y₀ hy₀
    have hne : (y₀ + h₀) ^ (α - 1) ≠ y₀ ^ (α - 1) := by
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr hα1) with hneg | hpos
      · exact (Real.rpow_lt_rpow_of_neg hy₀ hlt hneg).ne
      · exact (Real.rpow_lt_rpow hy₀.le hlt hpos).ne'
    dsimp [d_y]
    rw [← mul_sub]
    exact mul_ne_zero hα0 (sub_ne_zero.mpr hne)
  refine contDiffAt_deriv_of_implicit hx₀ hy₀ hy₀ ih hψ_smooth hψ_zero hψ_dy hd_y ?_
  intro x hx y hy hxy
  exact heq y hy h₀ hy₀ x hx (sub_eq_zero.mp hxy)

/-! ### 3. Case `α = 0` -/

/-- Smoothness bootstrap (`C^∞`) on `(0, ∞)` for the logarithmic-mean equation (`α = 0`). -/
theorem contDiffOn_Ioi_of_log_mean {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Ioi 0))
    (heq : ∀ y > 0, ∀ h > 0, ∀ x > 0,
      Real.log (y + h) - Real.log y = h / x → f (y + h) - f y = h * deriv f x) :
    ContDiffOn ℝ ∞ f (Ioi 0) := by
  refine contDiffOn_Ioi_of_step hf fun k ih x₀ hx₀ ↦ ?_
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let y₀ : ℝ := Real.log 2 * x₀
  have hy₀ : 0 < y₀ := mul_pos hlog2 hx₀
  let h₀ : ℝ := y₀
  let ψ : ℝ × ℝ → ℝ := fun p ↦ Real.log (p.2 + h₀) - Real.log p.2 - h₀ / p.1
  have hψ_smooth : ContDiffAt ℝ ∞ ψ (x₀, y₀) := by
    have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ Real.log (p.2 + h₀)) (x₀, y₀) :=
      (contDiffAt_snd.add contDiffAt_const).log (by dsimp; linarith)
    have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ Real.log p.2) (x₀, y₀) :=
      contDiffAt_snd.log hy₀.ne'
    have h3 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ h₀ / p.1) (x₀, y₀) :=
      contDiffAt_const.div contDiffAt_fst hx₀.ne'
    exact (h1.sub h2).sub h3
  have hψ_zero : ψ (x₀, y₀) = 0 := by
    dsimp [ψ]
    have h2y : y₀ + h₀ = 2 * y₀ := by dsimp [h₀]; ring
    rw [h2y, Real.log_mul (by norm_num) hy₀.ne']
    have hh_div : h₀ / x₀ = Real.log 2 := by
      dsimp [h₀, y₀]
      field_simp [hx₀.ne']
    rw [hh_div]
    ring
  let d_y : ℝ := (y₀ + h₀)⁻¹ - y₀⁻¹
  have hψ_dy : HasDerivAt (fun y ↦ ψ (x₀, y)) d_y y₀ := by
    have hd1 : HasDerivAt (fun y ↦ Real.log (y + h₀)) ((y₀ + h₀)⁻¹) y₀ := by
      simpa using ((hasDerivAt_id y₀).add_const h₀).log (by linarith : y₀ + h₀ ≠ 0)
    have hd2 : HasDerivAt (fun y ↦ Real.log y) (y₀⁻¹) y₀ := by
      simpa using (hasDerivAt_id y₀).log hy₀.ne'
    simpa [ψ, d_y] using (hd1.sub hd2).sub_const (h₀ / x₀)
  have hd_y : d_y ≠ 0 := by
    dsimp [d_y]
    have hlt : (y₀ + h₀)⁻¹ < y₀⁻¹ := inv_strictAnti₀ hy₀ (lt_add_of_pos_right y₀ hy₀)
    exact sub_ne_zero.mpr hlt.ne
  refine contDiffAt_deriv_of_implicit hx₀ hy₀ hy₀ ih hψ_smooth hψ_zero hψ_dy hd_y ?_
  intro x hx y hy hxy
  exact heq y hy h₀ hy₀ x hx (sub_eq_zero.mp hxy)

/-! ### 4. Case `α = 1` -/

/-- Smoothness bootstrap (`C^∞`) on `(0, ∞)` for the identric-mean equation (`α = 1`). -/
theorem contDiffOn_Ioi_of_identric_mean {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Ioi 0))
    (heq : ∀ y > 0, ∀ h > 0, ∀ x > 0,
      (y + h) * Real.log (y + h) - y * Real.log y = h * (Real.log x + 1) →
        f (y + h) - f y = h * deriv f x) :
    ContDiffOn ℝ ∞ f (Ioi 0) := by
  refine contDiffOn_Ioi_of_step hf fun k ih x₀ hx₀ ↦ ?_
  let y₀ : ℝ := (Real.exp 1 / 4) * x₀
  have hy₀ : 0 < y₀ := mul_pos (div_pos (Real.exp_pos 1) (by norm_num)) hx₀
  let h₀ : ℝ := y₀
  let ψ : ℝ × ℝ → ℝ := fun p ↦
    (p.2 + h₀) * Real.log (p.2 + h₀) - p.2 * Real.log p.2 - h₀ * (Real.log p.1 + 1)
  have hψ_smooth : ContDiffAt ℝ ∞ ψ (x₀, y₀) := by
    have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ (p.2 + h₀) * Real.log (p.2 + h₀)) (x₀, y₀) :=
      (contDiffAt_snd.add contDiffAt_const).mul
        ((contDiffAt_snd.add contDiffAt_const).log (by dsimp; linarith))
    have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ p.2 * Real.log p.2) (x₀, y₀) :=
      contDiffAt_snd.mul (contDiffAt_snd.log hy₀.ne')
    have h3 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ h₀ * (Real.log p.1 + 1)) (x₀, y₀) :=
      contDiffAt_const.mul ((contDiffAt_fst.log hx₀.ne').add contDiffAt_const)
    exact (h1.sub h2).sub h3
  have hψ_zero : ψ (x₀, y₀) = 0 := by
    dsimp [ψ]
    have h2y : y₀ + h₀ = 2 * y₀ := by dsimp [h₀]; ring
    have hlog_y₀ : Real.log y₀ = 1 - 2 * Real.log 2 + Real.log x₀ := by
      dsimp [y₀]
      rw [Real.log_mul (div_pos (Real.exp_pos 1) (by norm_num)).ne' hx₀.ne',
        Real.log_div (Real.exp_pos 1).ne' (by norm_num),
        Real.log_exp, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      ring
    rw [h2y, Real.log_mul (by norm_num) hy₀.ne', hlog_y₀]
    dsimp [h₀]
    ring
  let d_y : ℝ := Real.log (y₀ + h₀) - Real.log y₀
  have hψ_dy : HasDerivAt (fun y ↦ ψ (x₀, y)) d_y y₀ := by
    have hd1 : HasDerivAt (fun y ↦ (y + h₀) * Real.log (y + h₀)) (Real.log (y₀ + h₀) + 1) y₀ := by
      have harg : HasDerivAt (fun y ↦ y + h₀) 1 y₀ := by simpa using (hasDerivAt_id y₀).add_const h₀
      have hlog : HasDerivAt (fun y ↦ Real.log (y + h₀)) (1 / (y₀ + h₀)) y₀ :=
        harg.log (by linarith : y₀ + h₀ ≠ 0)
      refine (harg.mul hlog).congr_deriv ?_
      have hne : y₀ + h₀ ≠ 0 := by linarith
      field_simp [hne]
    have hd2 : HasDerivAt (fun y ↦ y * Real.log y) (Real.log y₀ + 1) y₀ := by
      have hlog : HasDerivAt Real.log (y₀⁻¹) y₀ := Real.hasDerivAt_log hy₀.ne'
      refine ((hasDerivAt_id y₀).mul hlog).congr_deriv ?_
      change 1 * Real.log y₀ + y₀ * y₀⁻¹ = Real.log y₀ + 1
      rw [one_mul, mul_inv_cancel₀ hy₀.ne']
    have hsub := (hd1.sub hd2).sub_const (h₀ * (Real.log x₀ + 1))
    refine hsub.congr_deriv ?_
    dsimp [d_y]
    ring
  have hd_y : d_y ≠ 0 := by
    dsimp [d_y]
    have hlt : y₀ < y₀ + h₀ := lt_add_of_pos_right y₀ hy₀
    exact sub_ne_zero.mpr (Real.log_lt_log hy₀ hlt).ne'
  refine contDiffAt_deriv_of_implicit hx₀ hy₀ hy₀ ih hψ_smooth hψ_zero hψ_dy hd_y ?_
  intro x hx y hy hxy
  exact heq y hy h₀ hy₀ x hx (sub_eq_zero.mp hxy)

/-! ### 5. Unified Lemma 1 Statement -/

/-- Smoothness bootstrap (`C^∞`) on `(0, ∞)`: every differentiable function `f : ℝ → ℝ` on
`(0, ∞)` satisfying the off-diagonal Stolarsky mean-value equation for a parameter `α : ℝ` is
`C^∞` on `(0, ∞)`. -/
theorem contDiffOn_Ioi_of_stolarsky_offdiag (α : ℝ) {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Ioi 0))
    (h_rpow : α ≠ 0 → α ≠ 1 → ∀ y > 0, ∀ h > 0, ∀ x > 0,
      (y + h) ^ α - y ^ α = α * h * x ^ (α - 1) → f (y + h) - f y = h * deriv f x)
    (h_log : α = 0 → ∀ y > 0, ∀ h > 0, ∀ x > 0,
      Real.log (y + h) - Real.log y = h / x → f (y + h) - f y = h * deriv f x)
    (h_identric : α = 1 → ∀ y > 0, ∀ h > 0, ∀ x > 0,
      (y + h) * Real.log (y + h) - y * Real.log y = h * (Real.log x + 1) →
        f (y + h) - f y = h * deriv f x) :
    ContDiffOn ℝ ∞ f (Ioi 0) := by
  by_cases h0 : α = 0
  · exact contDiffOn_Ioi_of_log_mean hf (h_log h0)
  · by_cases h1 : α = 1
    · exact contDiffOn_Ioi_of_identric_mean hf (h_identric h1)
    · exact contDiffOn_Ioi_of_rpow_mean h0 h1 hf (h_rpow h0 h1)

end Papers.arxiv_2109_04199
