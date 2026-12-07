module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ege Coban, Ilmar Gahramanov, Dilara Kosva,
   "Variational symmetries of Lagrangian systems with higher-order derivatives",
   arXiv:2112.13440 (v2), https://arxiv.org/abs/2112.13440, DOI:
   https://doi.org/10.1140/epjp/s13360-023-04241-5. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13440.HighOrder

import PaperLib.Analysis.Calculus.PlanarPartial
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Quartic Higher-Derivative Lagrangian Example (Section 4.2, Part I)

Formalization of `L = \dot{x}^4 + 3 x^2 \ddot{x}^2`, its Euler–Lagrange equation, 8-parameter
symmetry classification, source discrepancies, and integrals `I_1..I_7` under standard Lean axioms.
Cyclic-coordinate reduction is in `Papers.arxiv_2112_13440.QuarticReduction`.

## Main declarations

* `quarticLagrangian`, `eulerLagrange2_quarticLagrangian`,
  `isEulerLagrange2On_quarticLagrangian_iff`.
* `quarticZeta`, `quarticEta`, `quarticGauge`, `quarticGaugeLit`,
  `variationalSymmetryLHS2_quarticLagrangian`, `quartic_eq331_lit_ne_actual`,
  `quartic_eq344_lit_ne_actual`, `variationalSymmetryCond2_quarticFamily`,
  `quarticGaugeLit_not_symmetry`, `quarticSymmetry_classification_on`,
  `quarticSymmetry_classification_pos`.
* `quarticIntegral1`..`quarticIntegral7`, `conservedCharge2_quarticFamily`,
  `quarticIntegral1_const`..`quarticIntegral7_const`.

## Source correspondence & errata

`varsym.tex` (`arXiv:2112.13440v2`, Section 4.2, lines 319–368).
Errata: line 331 omits `-x^2 \dot{x} \partial_x \zeta`; line 344 prints `4 \dot{x}^3 A'/x^2` for
`4 \dot{x}^3 A'/x`; line 353 omits `t` on `36 x \dot{x}` in the `c_4` term.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2112_13440

private lemma qHD0 {f : ℝ → ℝ} {t : ℝ} (h : ContDiffAt ℝ 1 f t) :
    HasDerivAt f (deriv f t) t := (h.differentiableAt one_ne_zero).hasDerivAt
private lemma qHDIter {k m : ℕ} {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ (m : WithTop ℕ∞) f t)
    (hm : k + 1 ≤ m) : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
  rw [iteratedDeriv_succ]
  exact (differentiableAt_iteratedDeriv_of_contDiffAt (hf.of_le (by exact_mod_cast hm))).hasDerivAt
private lemma qHDDeriv {m : ℕ} {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ (m : WithTop ℕ∞) f t)
    (hm : 2 ≤ m) : HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
  simpa only [iteratedDeriv_one] using qHDIter (k := 1) hf hm
private lemma qHDPow (k : ℕ) {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ f s ^ k) ((k : ℝ) * f t ^ (k - 1) * f') t :=
  ((hasDerivAt_pow k (f t)).comp t h).congr_deriv (by ring)
private lemma qPoly1_hd (a b t : ℝ) : HasDerivAt (fun s ↦ a * s + b) a t :=
  (((hasDerivAt_id' t).const_mul a).add_const b).congr_deriv (by simp)
private lemma qPoly2_hd (a b c t : ℝ) :
    HasDerivAt (fun s ↦ a * s ^ 2 + b * s + c) (2 * a * t + b) t :=
  ((((hasDerivAt_pow 2 t).const_mul a).fun_add ((hasDerivAt_id' t).const_mul b)).add_const
    c).congr_deriv (by ring)
private lemma qPoly3_hd (a b c d t : ℝ) :
    HasDerivAt (fun s ↦ a * s ^ 3 + b * s ^ 2 + c * s + d) (3 * a * t ^ 2 + 2 * b * t + c) t :=
  ((((((hasDerivAt_pow 3 t).const_mul a).fun_add ((hasDerivAt_pow 2 t).const_mul b)).fun_add
    ((hasDerivAt_id' t).const_mul c)).add_const d).congr_deriv (by ring))
private lemma qPoly2_derivs (q₀ v₀ a t₀ : ℝ) :
    let x : ℝ → ℝ := fun t ↦ q₀ + v₀ * (t - t₀) + a * (t - t₀) ^ 2 / 2
    x t₀ = q₀ ∧ deriv x t₀ = v₀ ∧ iteratedDeriv 2 x t₀ = a := by
  intro x; have hx' : deriv x = fun t ↦ v₀ + a * (t - t₀) := funext fun t ↦
    (((((hasDerivAt_id' t).sub_const t₀).const_mul v₀).const_add q₀).fun_add
      ((((hasDerivAt_id' t).sub_const t₀).pow 2).const_mul a |>.div_const 2)).deriv.trans (by ring)
  refine ⟨by simp [x], by simp [hx'], ?_⟩; rw [iteratedDeriv_succ, iteratedDeriv_one, hx']
  exact (((hasDerivAt_id' t₀).sub_const t₀).const_mul a |>.const_add v₀).deriv.trans (by ring)
private lemma qPoly3_derivs (a b c d : ℝ) :
    deriv (fun s ↦ a * s ^ 3 + b * s ^ 2 + c * s + d) = (fun s ↦ 3 * a * s ^ 2 + 2 * b * s + c) ∧
    iteratedDeriv 2 (fun s ↦ a * s ^ 3 + b * s ^ 2 + c * s + d) = (fun s ↦ 6 * a * s + 2 * b) ∧
    iteratedDeriv 3 (fun s ↦ a * s ^ 3 + b * s ^ 2 + c * s + d) = fun _ ↦ 6 * a := by
  have h1 : deriv (fun s ↦ a * s ^ 3 + b * s ^ 2 + c * s + d) = fun s ↦ 3 * a * s ^ 2 + 2 * b * s
    + c := funext fun s ↦ (qPoly3_hd a b c d s).deriv
  have h2 : iteratedDeriv 2 (fun s ↦ a * s ^ 3 + b * s ^ 2 + c * s + d) = fun s ↦ 6 * a * s +
    2 * b := funext fun s ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one, h1]; exact
      ((qPoly2_hd (3 * a) (2 * b) c s).congr_deriv (by ring)).deriv
  exact ⟨h1, h2, funext fun s ↦ by rw [iteratedDeriv_succ, h2]; exact (qPoly1_hd _ _ s).deriv⟩

/-! ### 1. Quartic Lagrangian and Euler–Lagrange Equation -/
section QuarticEL
/-- Quartic second-order Lagrangian `L = x' ^ 4 + 3 * x ^ 2 * x'' ^ 2`. -/
noncomputable def quarticLagrangian (J : Fin 3 → Fin 1 → ℝ) (_ : ℝ) : ℝ :=
  J 1 0 ^ 4 + 3 * J 0 0 ^ 2 * J 2 0 ^ 2
/-- Definitional unfolding of `quarticLagrangian`. -/
theorem quarticLagrangian_def : quarticLagrangian =
    fun (J : Fin 3 → Fin 1 → ℝ) (_ : ℝ) ↦ J 1 0 ^ 4 + 3 * J 0 0 ^ 2 * J 2 0 ^ 2 := (rfl)
/-- Pointwise evaluation of `quarticLagrangian`. -/
@[simp] theorem quarticLagrangian_apply (J : Fin 3 → Fin 1 → ℝ) (t : ℝ) :
    quarticLagrangian J t = J 1 0 ^ 4 + 3 * J 0 0 ^ 2 * J 2 0 ^ 2 := (rfl)
/-- Smoothness of `quarticLagrangian`. -/
theorem contDiff_quarticLagrangian : ContDiff ℝ ⊤ (Function.uncurry quarticLagrangian) := by
  simp only [Function.uncurry_def, quarticLagrangian_apply]; fun_prop
/-- Zeroth jet partial derivative of `quarticLagrangian`. -/
@[simp] theorem jetPartial_quarticLagrangian_zero (J : Fin 3 → Fin 1 → ℝ) (t : ℝ) :
    jetPartial quarticLagrangian 0 0 J t = 6 * J 0 0 * J 2 0 ^ 2 := by
  rw [jetPartial_def, show (fun v ↦ quarticLagrangian (patchJet J 0 0 v) t) =
    fun v ↦ J 1 0 ^ 4 + 3 * v ^ 2 * J 2 0 ^ 2 from funext fun v ↦ by simp [patchJet_apply]]
  exact ((((hasDerivAt_pow 2 (J 0 0)).const_mul 3).mul_const (J 2 0 ^ 2)).const_add
    (J 1 0 ^ 4)).deriv.trans (by ring)
/-- First jet partial derivative of `quarticLagrangian`. -/
@[simp] theorem jetPartial_quarticLagrangian_one (J : Fin 3 → Fin 1 → ℝ) (t : ℝ) :
    jetPartial quarticLagrangian 1 0 J t = 4 * J 1 0 ^ 3 := by
  rw [jetPartial_def, show (fun v ↦ quarticLagrangian (patchJet J 1 0 v) t) =
    fun v ↦ v ^ 4 + 3 * J 0 0 ^ 2 * J 2 0 ^ 2 from funext fun v ↦ by simp [patchJet_apply]]
  exact ((hasDerivAt_pow 4 (J 1 0)).add_const _).deriv.trans (by ring)
/-- Second jet partial derivative of `quarticLagrangian`. -/
@[simp] theorem jetPartial_quarticLagrangian_two (J : Fin 3 → Fin 1 → ℝ) (t : ℝ) :
    jetPartial quarticLagrangian 2 0 J t = 6 * J 0 0 ^ 2 * J 2 0 := by
  rw [jetPartial_def, show (fun v ↦ quarticLagrangian (patchJet J 2 0 v) t) =
    fun v ↦ J 1 0 ^ 4 + 3 * J 0 0 ^ 2 * v ^ 2 from funext fun v ↦ by simp [patchJet_apply]]
  exact (((hasDerivAt_pow 2 (J 2 0)).const_mul (3 * J 0 0 ^ 2)).const_add
    (J 1 0 ^ 4)).deriv.trans (by ring)
/-- Time partial derivative of `quarticLagrangian`. -/
@[simp] theorem timePartial_quarticLagrangian (J : Fin 3 → Fin 1 → ℝ) (t : ℝ) :
    timePartial quarticLagrangian J t = 0 := by simp [timePartial_def]
/-- Second-order Euler–Lagrange expression for `quarticLagrangian` along a `C^4` curve `x`. -/
theorem eulerLagrange2_quarticLagrangian {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 4 x t) :
    eulerLagrange2 quarticLagrangian (curve1D x) t 0 = 6 * x t * (3 * iteratedDeriv 2 x t ^ 2 +
      x t * iteratedDeriv 4 x t + 4 * deriv x t * iteratedDeriv 3 x t) := by
  have h0 := qHD0 (hx.of_le (by norm_num)); have h1 := qHDDeriv hx (by norm_num)
  have h2 := qHDIter (k := 2) hx (by norm_num); have h3 := qHDIter (k := 3) hx le_rfl
  have hev : (deriv fun s ↦ 6 * x s ^ 2 * iteratedDeriv 2 x s) =ᶠ[𝓝 t] fun s ↦ 12 * x s *
      deriv x s * iteratedDeriv 2 x s + 6 * x s ^ 2 * iteratedDeriv 3 x s := (hx.eventually
    (by simp)).mono fun s (hs : ContDiffAt ℝ 4 x s) ↦ (((qHDPow 2 (qHD0 (hs.of_le
      (by norm_num)))).const_mul 6).fun_mul (qHDIter (k := 2) hs (by norm_num))).deriv.trans
        (by ring)
  have hd1 : deriv (fun s ↦ jetPartial quarticLagrangian 1 0 (jetVec 2 (curve1D x) s) s) t =
      12 * deriv x t ^ 2 * iteratedDeriv 2 x t := by
    simp_rw [jetPartial_quarticLagrangian_one, jetVec_apply, Fin.val_one, iteratedDeriv_one,
      curve1D_apply]; exact ((qHDPow 3 h1).const_mul 4).deriv.trans (by ring)
  have hd2 : iteratedDeriv 2 (fun s ↦ jetPartial quarticLagrangian 2 0 (jetVec 2 (curve1D x) s)
      s) t = 12 * deriv x t ^ 2 * iteratedDeriv 2 x t + 12 * x t * iteratedDeriv 2 x t ^ 2 +
      24 * x t * deriv x t * iteratedDeriv 3 x t + 6 * x t ^ 2 * iteratedDeriv 4 x t := by
    simp_rw [jetPartial_quarticLagrangian_two, jetVec_apply, Fin.val_zero, Fin.val_two,
      iteratedDeriv_zero, curve1D_apply]; rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
    exact ((((h0.const_mul 12).fun_mul h1).fun_mul h2).fun_add
      (((qHDPow 2 h0).const_mul 6).fun_mul h3)).deriv.trans (by ring)
  rw [eulerLagrange2_def, jetPartial_quarticLagrangian_zero, hd1, hd2]
  simp only [jetVec_apply, Fin.val_zero, Fin.val_two, iteratedDeriv_zero, curve1D_apply]; ring
/-- Characterization of `C^4` Euler–Lagrange solutions for `quarticLagrangian` when `x ≠ 0`. -/
theorem isEulerLagrange2On_quarticLagrangian_iff (I : Set ℝ) (x : ℝ → ℝ)
    (hx_ne : ∀ t ∈ I, x t ≠ 0) : IsEulerLagrange2On quarticLagrangian I (curve1D x) ↔
      (∀ t ∈ I, ContDiffAt ℝ 4 x t) ∧ ∀ t ∈ I, 3 * iteratedDeriv 2 x t ^ 2 +
        x t * iteratedDeriv 4 x t + 4 * deriv x t * iteratedDeriv 3 x t = 0 := by
  rw [isEulerLagrange2On_iff_high, isEulerLagrangeOn_iff]
  have hcd t : ContDiffAt ℝ 4 (curve1D x) t ↔ ContDiffAt ℝ 4 x t := ⟨fun h ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff.contDiffAt.comp t h
      ).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (curve1D_apply x s 0).symm),
    contDiffAt_curve1D⟩
  refine ⟨fun ⟨hr, hel⟩ ↦ ⟨fun t ht ↦ (hcd t).mp (hr t ht), fun t ht ↦ ?_⟩, fun ⟨hr, hel⟩ ↦
    ⟨fun t ht ↦ contDiffAt_curve1D (hr t ht), fun t ht i ↦ by rw [Subsingleton.elim i 0,
      ← eulerLagrange2_eq_high, eulerLagrange2_quarticLagrangian (hr t ht), hel t ht, mul_zero]⟩⟩
  have h0 := hel t ht 0; rw [← eulerLagrange2_eq_high, eulerLagrange2_quarticLagrangian
    ((hcd t).mp (hr t ht)), mul_eq_zero] at h0
  exact h0.resolve_left (mul_ne_zero (by norm_num) (hx_ne t ht))
end QuarticEL

/-! ### 2. Symmetry Family, LHS Splitting, Errata, and Sufficiency -/
section QuarticSymmetry
/-- Eight-parameter infinitesimal time generator `ζ = c₁ t² + c₂ t + c₃`. -/
def quarticZeta (c₁ c₂ c₃ : ℝ) : (Fin 1 → ℝ) → ℝ → ℝ := fun _ t ↦ c₁ * t ^ 2 + c₂ * t + c₃
/-- Definitional unfolding of `quarticZeta`. -/
theorem quarticZeta_def (c₁ c₂ c₃ : ℝ) :
    quarticZeta c₁ c₂ c₃ = fun _ t ↦ c₁ * t ^ 2 + c₂ * t + c₃ := (rfl)
/-- Pointwise evaluation of `quarticZeta`. -/
@[simp] theorem quarticZeta_apply (c₁ c₂ c₃ : ℝ) (q : Fin 1 → ℝ) (t : ℝ) :
    quarticZeta c₁ c₂ c₃ q t = c₁ * t ^ 2 + c₂ * t + c₃ := (rfl)
/-- Eight-parameter infinitesimal space generator `η = (3/4) x (2 c₁ t + c₂) + A(t) / x`. -/
noncomputable def quarticEta (c₁ c₂ c₄ c₅ c₆ c₇ : ℝ) : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) :=
  fun q t _ ↦ (3 / 4 : ℝ) * q 0 * (2 * c₁ * t + c₂) + (c₄ * t ^ 3 + c₅ * t ^ 2 + c₆ * t + c₇) / q 0
/-- Definitional unfolding of `quarticEta`. -/
theorem quarticEta_def (c₁ c₂ c₄ c₅ c₆ c₇ : ℝ) : quarticEta c₁ c₂ c₄ c₅ c₆ c₇ = fun q t _ ↦
    (3 / 4 : ℝ) * q 0 * (2 * c₁ * t + c₂) + (c₄ * t ^ 3 + c₅ * t ^ 2 + c₆ * t + c₇) / q 0 := (rfl)
/-- Pointwise evaluation of `quarticEta`. -/
@[simp] theorem quarticEta_apply (c₁ c₂ c₄ c₅ c₆ c₇ : ℝ) (q : Fin 1 → ℝ) (t : ℝ) (i : Fin 1) :
    quarticEta c₁ c₂ c₄ c₅ c₆ c₇ q t i =
      (3 / 4 : ℝ) * q 0 * (2 * c₁ * t + c₂) + (c₄ * t ^ 3 + c₅ * t ^ 2 + c₆ * t + c₇) / q 0 := (rfl)
/-- Repaired gauge function `G` (including `36 * x * x' * t` in the `c₄` term). -/
noncomputable def quarticGauge (c₁ c₄ c₅ c₆ c₇ : ℝ) : (Fin 2 → Fin 1 → ℝ) → ℝ → ℝ := fun J t ↦
  c₁ * (3 * J 0 0 ^ 2 * J 1 0 ^ 2) + c₄ * (36 * J 0 0 * J 1 0 * t - 18 * J 1 0 ^ 2 * t ^ 2 +
    4 * J 1 0 ^ 3 * t ^ 3 / J 0 0 - 18 * J 0 0 ^ 2) + c₅ * (12 * J 0 0 * J 1 0 - 12 * J 1 0 ^ 2
    * t + 4 * J 1 0 ^ 3 * t ^ 2 / J 0 0) + c₆ * (-6 * J 1 0 ^ 2 + 4 * J 1 0 ^ 3 * t / J 0 0) +
    c₇ * (4 * J 1 0 ^ 3 / J 0 0)
/-- Definitional unfolding of `quarticGauge`. -/
theorem quarticGauge_def (c₁ c₄ c₅ c₆ c₇ : ℝ) : quarticGauge c₁ c₄ c₅ c₆ c₇ = fun J t ↦
    c₁ * (3 * J 0 0 ^ 2 * J 1 0 ^ 2) + c₄ * (36 * J 0 0 * J 1 0 * t - 18 * J 1 0 ^ 2 * t ^ 2 +
    4 * J 1 0 ^ 3 * t ^ 3 / J 0 0 - 18 * J 0 0 ^ 2) + c₅ * (12 * J 0 0 * J 1 0 - 12 * J 1 0 ^ 2
    * t + 4 * J 1 0 ^ 3 * t ^ 2 / J 0 0) + c₆ * (-6 * J 1 0 ^ 2 + 4 * J 1 0 ^ 3 * t / J 0 0) +
    c₇ * (4 * J 1 0 ^ 3 / J 0 0) := (rfl)
/-- Pointwise evaluation of `quarticGauge`. -/
@[simp] theorem quarticGauge_apply (c₁ c₄ c₅ c₆ c₇ : ℝ) (J : Fin 2 → Fin 1 → ℝ) (t : ℝ) :
    quarticGauge c₁ c₄ c₅ c₆ c₇ J t = c₁ * (3 * J 0 0 ^ 2 * J 1 0 ^ 2) + c₄ * (36 * J 0 0 *
      J 1 0 * t - 18 * J 1 0 ^ 2 * t ^ 2 + 4 * J 1 0 ^ 3 * t ^ 3 / J 0 0 - 18 * J 0 0 ^ 2) +
      c₅ * (12 * J 0 0 * J 1 0 - 12 * J 1 0 ^ 2 * t + 4 * J 1 0 ^ 3 * t ^ 2 / J 0 0) +
      c₆ * (-6 * J 1 0 ^ 2 + 4 * J 1 0 ^ 3 * t / J 0 0) + c₇ * (4 * J 1 0 ^ 3 / J 0 0) := (rfl)
/-- Literal printed gauge function (missing `t` on `36 * x * x'`). -/
noncomputable def quarticGaugeLit (c₁ c₄ c₅ c₆ c₇ : ℝ) : (Fin 2 → Fin 1 → ℝ) → ℝ → ℝ :=
  fun J t ↦ c₁ * (3 * J 0 0 ^ 2 * J 1 0 ^ 2) + c₄ * (36 * J 0 0 * J 1 0 - 18 * J 1 0 ^ 2 * t ^ 2
    + 4 * J 1 0 ^ 3 * t ^ 3 / J 0 0 - 18 * J 0 0 ^ 2) + c₅ * (12 * J 0 0 * J 1 0 - 12 * J 1 0 ^ 2
    * t + 4 * J 1 0 ^ 3 * t ^ 2 / J 0 0) + c₆ * (-6 * J 1 0 ^ 2 + 4 * J 1 0 ^ 3 * t / J 0 0) +
    c₇ * (4 * J 1 0 ^ 3 / J 0 0)
/-- Definitional unfolding of `quarticGaugeLit`. -/
theorem quarticGaugeLit_def (c₁ c₄ c₅ c₆ c₇ : ℝ) : quarticGaugeLit c₁ c₄ c₅ c₆ c₇ = fun J t ↦
    c₁ * (3 * J 0 0 ^ 2 * J 1 0 ^ 2) + c₄ * (36 * J 0 0 * J 1 0 - 18 * J 1 0 ^ 2 * t ^ 2 +
    4 * J 1 0 ^ 3 * t ^ 3 / J 0 0 - 18 * J 0 0 ^ 2) + c₅ * (12 * J 0 0 * J 1 0 - 12 * J 1 0 ^ 2
    * t + 4 * J 1 0 ^ 3 * t ^ 2 / J 0 0) + c₆ * (-6 * J 1 0 ^ 2 + 4 * J 1 0 ^ 3 * t / J 0 0) +
    c₇ * (4 * J 1 0 ^ 3 / J 0 0) := (rfl)
/-- Pointwise evaluation of `quarticGaugeLit`. -/
@[simp] theorem quarticGaugeLit_apply (c₁ c₄ c₅ c₆ c₇ : ℝ) (J : Fin 2 → Fin 1 → ℝ) (t : ℝ) :
    quarticGaugeLit c₁ c₄ c₅ c₆ c₇ J t = c₁ * (3 * J 0 0 ^ 2 * J 1 0 ^ 2) + c₄ * (36 * J 0 0 *
      J 1 0 - 18 * J 1 0 ^ 2 * t ^ 2 + 4 * J 1 0 ^ 3 * t ^ 3 / J 0 0 - 18 * J 0 0 ^ 2) +
      c₅ * (12 * J 0 0 * J 1 0 - 12 * J 1 0 ^ 2 * t + 4 * J 1 0 ^ 3 * t ^ 2 / J 0 0) +
      c₆ * (-6 * J 1 0 ^ 2 + 4 * J 1 0 ^ 3 * t / J 0 0) + c₇ * (4 * J 1 0 ^ 3 / J 0 0) := (rfl)
private lemma qCDJet0 {M : ℕ} (k : Fin M) {m : WithTop ℕ∞} {K : Fin M → Fin 1 → ℝ} {t : ℝ} :
    ContDiffAt ℝ m (fun p : (Fin M → Fin 1 → ℝ) × ℝ ↦ p.1 k 0) (K, t) :=
  ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp ((ContinuousLinearMap.proj (R := ℝ) k
    ).comp (ContinuousLinearMap.fst ℝ (Fin M → Fin 1 → ℝ) ℝ))).contDiff.contDiffAt.of_le le_top
/-- Smoothness of `quarticEta` away from `q 0 = 0`. -/
theorem contDiffAt_quarticEta (c₁ c₂ c₄ c₅ c₆ c₇ : ℝ) {m : WithTop ℕ∞} {q : Fin 1 → ℝ} {t : ℝ}
    (hq : q 0 ≠ 0) :
    ContDiffAt ℝ m (Function.uncurry (quarticEta c₁ c₂ c₄ c₅ c₆ c₇)) (q, t) := by
  refine contDiffAt_pi.2 fun _ ↦ ?_
  have hq0 : ContDiffAt ℝ m (fun p : (Fin 1 → ℝ) × ℝ ↦ p.1 0) (q, t) :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ℝ)).contDiff.contDiffAt.of_le le_top
  have ht0 : ContDiffAt ℝ m (fun p : (Fin 1 → ℝ) × ℝ ↦ p.2) (q, t) := contDiffAt_snd
  simp only [Function.uncurry_def, quarticEta_apply]; fun_prop (disch := exact hq)
/-- Smoothness of `quarticGauge + c₀` away from `K 0 0 = 0`. -/
theorem contDiffAt_quarticGauge (c₀ c₁ c₄ c₅ c₆ c₇ : ℝ) {m : WithTop ℕ∞}
    {K : Fin 2 → Fin 1 → ℝ} {t : ℝ} (hK : K 0 0 ≠ 0) : ContDiffAt ℝ m
      (Function.uncurry fun K' s ↦ quarticGauge c₁ c₄ c₅ c₆ c₇ K' s + c₀) (K, t) := by
  have hk0 := qCDJet0 (0 : Fin 2) (m := m) (K := K) (t := t)
  have hk1 := qCDJet0 (1 : Fin 2) (m := m) (K := K) (t := t)
  have ht0 : ContDiffAt ℝ m (fun p : (Fin 2 → Fin 1 → ℝ) × ℝ ↦ p.2) (K, t) := contDiffAt_snd
  simp only [Function.uncurry_def, quarticGauge_apply]; fun_prop (disch := exact hK)
private lemma qVSLHS2_eval (η : (Fin 1 → ℝ) → ℝ → Fin 1 → ℝ) (ζ : (Fin 1 → ℝ) → ℝ → ℝ)
    (x : ℝ → ℝ) (t : ℝ) : variationalSymmetryLHS2 quarticLagrangian η ζ (curve1D x) t =
      (6 * x t * iteratedDeriv 2 x t ^ 2) * η (curve1D x t) t 0 + (4 * deriv x t ^ 3) *
      (deriv (fun s ↦ η (curve1D x s) s 0) t - deriv x t * deriv (fun s ↦ ζ (curve1D x s) s) t)
      + (6 * x t ^ 2 * iteratedDeriv 2 x t) * (iteratedDeriv 2 (fun s ↦ η (curve1D x s) s 0) t -
      deriv x t * iteratedDeriv 2 (fun s ↦ ζ (curve1D x s) s) t - 2 * iteratedDeriv 2 x t *
      deriv (fun s ↦ ζ (curve1D x s) s) t) + (deriv x t ^ 4 + 3 * x t ^ 2 *
      iteratedDeriv 2 x t ^ 2) * deriv (fun s ↦ ζ (curve1D x s) s) t := by
  rw [variationalSymmetryLHS2_def, Fin.sum_univ_one, jetPartial_quarticLagrangian_zero,
    jetPartial_quarticLagrangian_one, jetPartial_quarticLagrangian_two,
    timePartial_quarticLagrangian, quarticLagrangian_apply]
  simp only [jetVec_apply, Fin.val_zero, Fin.val_one, Fin.val_two, iteratedDeriv_zero,
    iteratedDeriv_one, curve1D_apply]; ring
private lemma qCurveDeriv {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f Ω) {x : ℝ → ℝ} {t : ℝ} (ht : (x t, t) ∈ Ω) (hx : ContDiffAt ℝ 1 x t) :
    deriv (fun s ↦ f (x s, s)) t = deriv x t * partialFst f (x t, t) + partialSnd f (x t, t) := by
  simpa [smul_eq_mul] using (hasDerivAt_comp_curve hΩ hf ht (qHD0 hx) (hasDerivAt_id' t)).deriv
private lemma qIter2Comp {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f Ω) {x : ℝ → ℝ} {t : ℝ} (ht : (x t, t) ∈ Ω) (hx : ContDiffAt ℝ 2 x t) :
    iteratedDeriv 2 (fun s ↦ f (x s, s)) t = iteratedDeriv 2 x t * partialFst f (x t, t) +
      deriv x t ^ 2 * partialFst (partialFst f) (x t, t) + 2 * deriv x t *
      partialFst (partialSnd f) (x t, t) + partialSnd (partialSnd f) (x t, t) := by
  have hx0 := qHD0 (hx.of_le one_le_two)
  have hdev : (fun s ↦ deriv (fun r ↦ f (x r, r)) s) =ᶠ[𝓝 t] fun s ↦ deriv x s * partialFst f
      (x s, s) + partialSnd f (x s, s) :=
    Eventually.mono (Filter.inter_mem ((hx.continuousAt.prodMk
      continuous_id.continuousAt).preimage_mem_nhds (hΩ.mem_nhds ht)) (hx.eventually (by simp)))
      fun s ⟨hsΩ, hxs⟩ ↦ qCurveDeriv hΩ (hf.of_le one_le_two) hsΩ (hxs.of_le one_le_two)
  have hfst := hasDerivAt_comp_curve hΩ (hf.partialFst hΩ) ht hx0 (hasDerivAt_id' t)
  have hsnd := hasDerivAt_comp_curve hΩ (hf.partialSnd hΩ) ht hx0 (hasDerivAt_id' t)
  simp only [smul_eq_mul, one_mul] at hfst hsnd; rw [iteratedDeriv_succ, iteratedDeriv_one,
    hdev.deriv_eq, ((qHDDeriv hx le_rfl).fun_mul hfst).fun_add hsnd |>.deriv,
    partialFst_partialSnd_eq_partialSnd_partialFst hΩ hf ht]; ring
/-- Exact quadratic expansion of `variationalSymmetryLHS2 quarticLagrangian` in `x''(t)`. -/
theorem variationalSymmetryLHS2_quarticLagrangian {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {η : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ)} {ζ : (Fin 1 → ℝ) → ℝ → ℝ}
    (hη : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ η (fun _ ↦ p.1) p.2 0) Ω)
    (hζ : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ ζ (fun _ ↦ p.1) p.2) Ω)
    {x : ℝ → ℝ} {t : ℝ} (hxt : (x t, t) ∈ Ω) (hx : ContDiffAt ℝ 2 x t) :
    let ηp : ℝ × ℝ → ℝ := fun p ↦ η (fun _ ↦ p.1) p.2 0
    let ζp : ℝ × ℝ → ℝ := fun p ↦ ζ (fun _ ↦ p.1) p.2
    let v := deriv x t; let a := iteratedDeriv 2 x t
    variationalSymmetryLHS2 quarticLagrangian η ζ (curve1D x) t = 6 * (x t * ηp (x t, t) +
      x t ^ 2 * partialFst ηp (x t, t) - (5 / 2 : ℝ) * x t ^ 2 * v * partialFst ζp (x t, t) -
      (3 / 2 : ℝ) * x t ^ 2 * partialSnd ζp (x t, t)) * a ^ 2 + 6 * x t ^ 2 * ((v ^ 2 *
      partialFst (partialFst ηp) (x t, t) + 2 * v * partialFst (partialSnd ηp) (x t, t) +
      partialSnd (partialSnd ηp) (x t, t)) - v * (v ^ 2 * partialFst (partialFst ζp) (x t, t) +
      2 * v * partialFst (partialSnd ζp) (x t, t) + partialSnd (partialSnd ζp) (x t, t))) * a +
      (4 * v ^ 3 * (v * partialFst ηp (x t, t) + partialSnd ηp (x t, t)) -
        3 * v ^ 4 * (v * partialFst ζp (x t, t) + partialSnd ζp (x t, t))) := by
  intro ηp ζp v a; have hc s : curve1D x s = fun _ ↦ x s := funext (curve1D_apply x s)
  rw [qVSLHS2_eval, hc t, show (fun s ↦ η (curve1D x s) s 0) = fun s ↦ ηp (x s, s) from
    funext fun s ↦ by dsimp [ηp]; rw [hc], show (fun s ↦ ζ (curve1D x s) s) = fun s ↦ ζp (x s, s)
    from funext fun s ↦ by dsimp [ζp]; rw [hc], qCurveDeriv hΩ (hη.of_le one_le_two) hxt
    (hx.of_le one_le_two), qCurveDeriv hΩ (hζ.of_le one_le_two) hxt (hx.of_le one_le_two),
    qIter2Comp hΩ hη hxt hx, qIter2Comp hΩ hζ hxt hx]; dsimp only [v, a]; ring
/-- Erratum: the printed `x''^2` PDE omits `-x^2 v ∂_x ζ`, separated at `ζ = x, η = 0`. -/
theorem quartic_eq331_lit_ne_actual :
    let η : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) := fun _ _ _ ↦ 0
    let ζ : (Fin 1 → ℝ) → ℝ → ℝ := fun q _ ↦ q 0
    let ηp : ℝ × ℝ → ℝ := fun p ↦ η (fun _ ↦ p.1) p.2 0
    let ζp : ℝ × ℝ → ℝ := fun p ↦ ζ (fun _ ↦ p.1) p.2
    let p : ℝ × ℝ := (1, 0); let v : ℝ := 1
    let actualCoeff6 : ℝ := p.1 * ηp p + p.1 ^ 2 * partialFst ηp p - (5 / 2 : ℝ) * p.1 ^ 2 * v *
      partialFst ζp p - (3 / 2 : ℝ) * p.1 ^ 2 * partialSnd ζp p
    let litCoeff6 : ℝ := p.1 * ηp p + p.1 ^ 2 * partialFst ηp p - (3 / 2 : ℝ) * p.1 ^ 2 * (v *
      partialFst ζp p + partialSnd ζp p)
    let lhs := fun a : ℝ ↦ variationalSymmetryLHS2 quarticLagrangian η ζ
      (curve1D fun t ↦ p.1 + v * (t - p.2) + a * (t - p.2) ^ 2 / 2) p.2
    (lhs 1 + lhs (-1) - 2 * lhs 0) / 12 = actualCoeff6 ∧ actualCoeff6 = -(5 / 2 : ℝ) ∧
      litCoeff6 = -(3 / 2 : ℝ) ∧ actualCoeff6 ≠ litCoeff6 := by
  intro η ζ ηp ζp p v actualCoeff6 litCoeff6 lhs
  have hfζ : partialFst ζp p = 1 := by rw [partialFst_def]; simp [ζp, ζ]
  have hsζ : partialSnd ζp p = 0 := by rw [partialSnd_def]; simp [ζp, ζ]
  have hlhs a : lhs a = -15 * a ^ 2 - 3 := by
    obtain ⟨hx0, hx1, hx2⟩ := qPoly2_derivs p.1 v a p.2; dsimp only [lhs]; rw [qVSLHS2_eval]
    simp only [curve1D_apply, η, ζ, deriv_const', iteratedDeriv_const, hx0, hx1, hx2]
    norm_num [p, v]; ring
  have hact : actualCoeff6 = -(5 / 2 : ℝ) := by simp [actualCoeff6, hfζ, hsζ, ηp, η, p, v]
  have hlit : litCoeff6 = -(3 / 2 : ℝ) := by simp [litCoeff6, hfζ, hsζ, ηp, η, p, v]
  refine ⟨?_, hact, hlit, by rw [hact, hlit]; norm_num⟩; rw [hlhs 1, hlhs (-1), hlhs 0, hact]; ring
/-- Erratum: the `x''^0` term has `4 v^3 A'/x` instead of `4 v^3 A'/x^2`. -/
theorem quartic_eq344_lit_ne_actual :
    (∀ {Z A x : ℝ → ℝ} {t : ℝ}, x t ≠ 0 → ContDiffAt ℝ 3 Z t → ContDiffAt ℝ 2 A t →
      ContDiffAt ℝ 2 x t → iteratedDeriv 2 x t = 0 →
      let ζ : (Fin 1 → ℝ) → ℝ → ℝ := fun _ s ↦ Z s
      let η : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) := fun q s _ ↦ (3 / 4 : ℝ) * q 0 * deriv Z s +
        A s / q 0
      variationalSymmetryLHS2 quarticLagrangian η ζ (curve1D x) t =
        3 * x t * deriv x t ^ 3 * iteratedDeriv 2 Z t + 4 * deriv x t ^ 3 / x t * deriv A t -
          4 * deriv x t ^ 4 / x t ^ 2 * A t) ∧
    (let Z : ℝ → ℝ := fun _ ↦ 0; let A : ℝ → ℝ := fun t ↦ t; let x : ℝ → ℝ := fun t ↦ 2 + t
     let ζ : (Fin 1 → ℝ) → ℝ → ℝ := fun _ s ↦ Z s
     let η : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) := fun q s _ ↦ (3 / 4 : ℝ) * q 0 * deriv Z s +
       A s / q 0
     let actual0 := variationalSymmetryLHS2 quarticLagrangian η ζ (curve1D x) 0
     let lit0 := 3 * x 0 * deriv x 0 ^ 3 * iteratedDeriv 2 Z 0 +
       4 * deriv x 0 ^ 3 / x 0 ^ 2 * deriv A 0 - 4 * deriv x 0 ^ 4 / x 0 ^ 2 * A 0
     actual0 = 2 ∧ lit0 = 1 ∧ actual0 ≠ lit0) := by
  refine ⟨fun {Z A x t} hxne hZ hA hx hxx ↦ ?_, ?_⟩
  · intro ζ η; have hx0 := qHD0 (hx.of_le one_le_two)
    have hηd := ((hx0.const_mul (3 / 4 : ℝ)).fun_mul (qHDDeriv hZ (by norm_num))).fun_add
      ((qHD0 (hA.of_le one_le_two)).fun_div hx0 hxne)
    rw [qVSLHS2_eval, hxx, show (fun s ↦ η (curve1D x s) s 0) = fun s ↦ (3 / 4 : ℝ) * x s *
      deriv Z s + A s / x s from funext fun s ↦ by dsimp [η]; rw [curve1D_apply],
      show (fun s ↦ ζ (curve1D x s) s) = Z from rfl, hηd.deriv]
    dsimp [η]; rw [curve1D_apply]; field_simp [hxne]; ring
  · intro Z A x ζ η actual0 lit0
    have hx2 : iteratedDeriv 2 x 0 = 0 := by rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv x = fun _ ↦ (1 : ℝ) from funext fun _ ↦ by simp [x]]; simp
    have hηd : deriv (fun s ↦ η (curve1D x s) s 0) 0 = 1 / 2 := by
      rw [show (fun s ↦ η (curve1D x s) s 0) = fun s ↦ s / (2 + s) from funext fun s ↦ by
        simp [η, curve1D_apply, Z, A, x]]
      exact (((hasDerivAt_id' 0).fun_div ((hasDerivAt_id' 0).const_add 2)
        (by norm_num)).deriv).trans (by norm_num)
    have hact : actual0 = 2 := by
      dsimp [actual0]; rw [qVSLHS2_eval, hx2, hηd]; simp [ζ, Z, x]; norm_num
    have hlit : lit0 = 1 := by simp [lit0, x, Z, A]; norm_num
    exact ⟨hact, hlit, by rw [hact, hlit]; norm_num⟩
private lemma qFamily_hasDerivAt_eta (c₁ c₂ c₄ c₅ c₆ c₇ : ℝ) {x : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) (hxne : x t ≠ 0) :
    HasDerivAt (fun s ↦ quarticEta c₁ c₂ c₄ c₅ c₆ c₇ (curve1D x s) s 0)
      ((3 / 4 : ℝ) * deriv x t * (2 * c₁ * t + c₂) + (3 / 2 : ℝ) * c₁ * x t +
        ((3 * c₄ * t ^ 2 + 2 * c₅ * t + c₆) * x t -
          (c₄ * t ^ 3 + c₅ * t ^ 2 + c₆ * t + c₇) * deriv x t) / x t ^ 2) t := by
  have hx0 := qHD0 (hx.of_le one_le_two); simp_rw [quarticEta_apply, curve1D_apply]
  exact (((hx0.const_mul (3 / 4 : ℝ)).fun_mul (qPoly1_hd (2 * c₁) c₂ t)).fun_add
    ((qPoly3_hd c₄ c₅ c₆ c₇ t).fun_div hx0 hxne)).congr_deriv (by ring)
/-- Sufficiency: the 8-parameter symmetry family satisfies `VariationalSymmetryCond2`. -/
theorem variationalSymmetryCond2_quarticFamily (c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ : ℝ) (I : Set ℝ)
    {x : ℝ → ℝ} (hx : ∀ t ∈ I, ContDiffAt ℝ 2 x t ∧ x t ≠ 0) :
    VariationalSymmetryCond2 quarticLagrangian (quarticEta c₁ c₂ c₄ c₅ c₆ c₇)
      (quarticZeta c₁ c₂ c₃) (fun J t ↦ quarticGauge c₁ c₄ c₅ c₆ c₇ J t + c₀) I (curve1D x) := by
  rw [variationalSymmetryCond2_iff]; intro t ht; obtain ⟨hx2, hxne⟩ := hx t ht
  obtain ⟨hZd, hZdd, _⟩ := qPoly3_derivs 0 c₁ c₂ c₃
  let A s := c₄ * s ^ 3 + c₅ * s ^ 2 + c₆ * s + c₇
  let A1 s := 3 * c₄ * s ^ 2 + 2 * c₅ * s + c₆; let A2 s := 6 * c₄ * s + 2 * c₅
  have hη_ev : (deriv fun s ↦ quarticEta c₁ c₂ c₄ c₅ c₆ c₇ (curve1D x s) s 0) =ᶠ[𝓝 t] fun s ↦
      (3 / 4 : ℝ) * deriv x s * (2 * c₁ * s + c₂) + (3 / 2 : ℝ) * c₁ * x s +
        (A1 s * x s - A s * deriv x s) / x s ^ 2 := ((hx2.eventually (by simp)).and
    (hx2.continuousAt.eventually_ne hxne)).mono fun s ⟨hs, hsne⟩ ↦
      (qFamily_hasDerivAt_eta c₁ c₂ c₄ c₅ c₆ c₇ hs hsne).deriv
  have hx0 := qHD0 (hx2.of_le one_le_two); have hx1 := qHDDeriv hx2 le_rfl
  have hA1d : HasDerivAt A1 (A2 t) t := (qPoly2_hd (3 * c₄) (2 * c₅) c₆ t).congr_deriv (by ring)
  have hηdd : iteratedDeriv 2 (fun s ↦ quarticEta c₁ c₂ c₄ c₅ c₆ c₇ (curve1D x s) s 0) t =
      (3 / 4 : ℝ) * iteratedDeriv 2 x t * (2 * c₁ * t + c₂) + 3 * c₁ * deriv x t +
        (A2 t * x t ^ 2 - 2 * A1 t * x t * deriv x t - A t * x t * iteratedDeriv 2 x t +
          2 * A t * deriv x t ^ 2) / x t ^ 3 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hη_ev.deriv_eq, (((((hx1.const_mul
      (3 / 4 : ℝ)).fun_mul (qPoly1_hd (2 * c₁) c₂ t)).fun_add (hx0.const_mul ((3 / 2 : ℝ) *
      c₁))).fun_add (((hA1d.fun_mul hx0).fun_sub ((qPoly3_hd c₄ c₅ c₆ c₇ t).fun_mul hx1)).fun_div
      (qHDPow 2 hx0) (pow_ne_zero 2 hxne))).deriv)]; dsimp only [A, A1, A2]; field_simp [hxne]; ring
  have hGd := ((((qHDPow 2 hx0).fun_mul (qHDPow 2 hx1)).const_mul (3 * c₁)).fun_add
    (((((hx0.fun_mul hx1).fun_mul (qPoly1_hd (6 * c₄) (2 * c₅) t)).const_mul 6).fun_sub
      (((qHDPow 2 hx1).fun_mul hA1d).const_mul 6)).fun_add (((((qHDPow 3 hx1).fun_mul
      (qPoly3_hd c₄ c₅ c₆ c₇ t)).const_mul 4).fun_div hx0 hxne).fun_sub
      ((qHDPow 2 hx0).const_mul (18 * c₄))))).add_const c₀
  have hGd_eq : (fun s ↦ quarticGauge c₁ c₄ c₅ c₆ c₇ (jetTrunc 2 (jetVec 2 (curve1D x) s)) s +
      c₀) = fun s ↦ 3 * c₁ * (x s ^ 2 * deriv x s ^ 2) + (6 * (x s * deriv x s * A2 s) -
      6 * (deriv x s ^ 2 * A1 s) + (4 * (deriv x s ^ 3 * A s) / x s - 18 * c₄ * x s ^ 2)) +
      c₀ := funext fun s ↦ by
    simp [quarticGauge_apply, jetTrunc_apply, jetVec_apply, curve1D_apply, A, A1, A2]; ring
  rw [← hGd_eq] at hGd; rw [qVSLHS2_eval, hGd.deriv, show (fun s ↦ quarticZeta c₁ c₂ c₃
      (curve1D x s) s) = fun s ↦ 0 * s ^ 3 + c₁ * s ^ 2 + c₂ * s + c₃ from funext fun s ↦ by simp,
    hZd, hZdd, mem_of_mem_nhds hη_ev, hηdd]
  simp only [curve1D_apply, quarticEta_apply]; dsimp only [A, A1, A2]; field_simp [hxne]; ring
/-- Erratum: the literal printed gauge function `quarticGaugeLit` fails symmetry for `c₄ ≠ 0`. -/
theorem quarticGaugeLit_not_symmetry (c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ : ℝ) (hc₄ : c₄ ≠ 0) :
    ¬ VariationalSymmetryCond2 quarticLagrangian (quarticEta c₁ c₂ c₄ c₅ c₆ c₇)
        (quarticZeta c₁ c₂ c₃) (fun J t ↦ quarticGaugeLit c₁ c₄ c₅ c₆ c₇ J t + c₀)
        (Set.Ioi 0) (curve1D fun t ↦ 1 + t) := by
  intro hLit; let x : ℝ → ℝ := fun t ↦ 1 + t
  have hxcd : ContDiff ℝ ⊤ x := contDiff_const.add contDiff_id
  have hAct := (variationalSymmetryCond2_iff _ _ _ _ _ _).mp
    (variationalSymmetryCond2_quarticFamily c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ (Set.Ioi 0) (x := x)
      fun t ht ↦ ⟨hxcd.contDiffAt.of_le le_top, by dsimp [x]; linarith [Set.mem_Ioi.mp ht]⟩)
    1 zero_lt_one
  have heq := ((variationalSymmetryCond2_iff _ _ _ _ _ _).mp hLit 1 zero_lt_one).symm.trans hAct
  have hG_d : DifferentiableAt ℝ (fun s ↦ quarticGauge c₁ c₄ c₅ c₆ c₇
      (jetTrunc 2 (jetVec 2 (curve1D x) s)) s + c₀) 1 := ((contDiffAt_quarticGauge c₀ c₁ c₄ c₅ c₆
    c₇ (m := 2) (by simp [jetTrunc_apply, jetVec_apply, curve1D_apply, x])).comp₂
    (contDiffAt_jetTrunc_jetVec (N := 2) (m := 2) (contDiffAt_curve1D
    (hxcd.contDiffAt.of_le le_top))) contDiffAt_id).differentiableAt (by norm_num)
  have hlit_eq : (fun s ↦ quarticGaugeLit c₁ c₄ c₅ c₆ c₇ (jetTrunc 2 (jetVec 2 (curve1D x) s)) s
      + c₀) = fun s ↦ (quarticGauge c₁ c₄ c₅ c₆ c₇ (jetTrunc 2 (jetVec 2 (curve1D x) s)) s + c₀)
      + 36 * c₄ * (1 - s ^ 2) := funext fun s ↦ by
    have hdx : deriv x s = 1 := by simp [x]
    simp [jetTrunc_apply, jetVec_apply, curve1D_apply, hdx, x]; ring
  have hd_lit := hG_d.hasDerivAt.fun_add
    (((hasDerivAt_const 1 (1 : ℝ)).fun_sub (hasDerivAt_pow 2 1)).const_mul (36 * c₄))
  rw [← hlit_eq] at hd_lit; rw [hd_lit.deriv] at heq; norm_num at heq; exact hc₄ heq
end QuarticSymmetry

/-! ### 3. Full Classification of Quartic Variational Symmetries -/
section QuarticClassification
private def qJet2 (q v : ℝ) : Fin 2 → Fin 1 → ℝ := fun k _ ↦ if k = 0 then q else v
private lemma patchJet_qJet2 (q v u : ℝ) :
    patchJet (qJet2 q v) 0 0 u = qJet2 u v ∧ patchJet (qJet2 q v) 1 0 u = qJet2 q u :=
  ⟨by ext k i; fin_cases k <;> fin_cases i <;> simp [qJet2, patchJet_apply],
   by ext k i; fin_cases k <;> fin_cases i <;> simp [qJet2, patchJet_apply]⟩
private lemma jetTrunc_jv1 (x : ℝ → ℝ) (s : ℝ) :
    jetTrunc 2 (jetVec 2 (curve1D x) s) = qJet2 (x s) (deriv x s) := by
  ext k i; fin_cases k <;> fin_cases i <;> simp [qJet2, jetTrunc_apply, jetVec_apply, curve1D_apply]
private lemma contDiff_qJet2 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ qJet2 p.1 p.2) :=
  contDiff_pi.2 fun k ↦ contDiff_pi.2 fun _ ↦ by
    fin_cases k <;> [simpa [qJet2] using contDiff_fst; simpa [qJet2] using contDiff_snd]
private lemma qEvI {I : Set ℝ} (hI : IsOpen I) {t : ℝ} (ht : t ∈ I) {f g : ℝ → ℝ}
    (h : ∀ s ∈ I, f s = g s) : f =ᶠ[𝓝 t] g := eventuallyEq_iff_exists_mem.mpr ⟨I, hI.mem_nhds ht, h⟩
private lemma qZeroQuad {A B C : ℝ} (h : ∀ a : ℝ, A * a ^ 2 + B * a + C = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have h0 := h 0; have h1 := h 1; have hm1 := h (-1); norm_num at h0 h1 hm1
  exact ⟨by linarith, by linarith, h0⟩
private lemma qZeroQuartic {A B C D E : ℝ}
    (h : ∀ v : ℝ, A * v ^ 4 + B * v ^ 3 + C * v ^ 2 + D * v + E = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 ∧ E = 0 := by
  have h0 := h 0; have h1 := h 1; have hm1 := h (-1); have h2 := h 2; have hm2 := h (-2)
  norm_num at h0 h1 hm1 h2 hm2; exact ⟨by linarith, by linarith, by linarith, by linarith, h0⟩
private lemma qIsConst {I : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I) {f : ℝ → ℝ}
    (hf : ∀ t ∈ I, HasDerivAt f 0 t) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) : f t₁ = f t₂ :=
  hI.is_const_of_deriv_eq_zero hIc.isPreconnected (fun s hs ↦
    (hf s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ (hf s hs).deriv) ht₁ ht₂
private lemma qIntEq {I : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    {f g g' : ℝ → ℝ} (hf : ∀ t ∈ I, HasDerivAt f (g' t) t)
    (hg : ∀ t ∈ I, HasDerivAt g (g' t) t) {t : ℝ} (ht : t ∈ I) : f t - g t = f t₀ - g t₀ :=
  qIsConst hI hIc (fun s hs ↦ ((hf s hs).fun_sub (hg s hs)).congr_deriv (sub_self _)) ht ht₀
private lemma qTwoDistinctSq {J : Set ℝ} (hJ : IsOpen J) (hJne : J.Nonempty)
    (hJ0 : ∀ q ∈ J, q ≠ 0) : ∃ q₁ q₂ : ℝ, q₁ ∈ J ∧ q₂ ∈ J ∧ q₁ ^ 2 ≠ q₂ ^ 2 := by
  obtain ⟨q₁, hq₁⟩ := hJne; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hJ q₁ hq₁
  let δ := min (r / 2) (|q₁| / 2)
  have hδ : 0 < δ := lt_min (half_pos hr) (half_pos (abs_pos.mpr (hJ0 q₁ hq₁)))
  refine ⟨q₁, if 0 < q₁ then q₁ + δ else q₁ - δ, hq₁, hball ?_,
    by split_ifs <;> nlinarith [hJ0 q₁ hq₁]⟩
  rw [Metric.mem_ball, Real.dist_eq]; split_ifs <;> simp only [add_sub_cancel_left,
    sub_sub_cancel_left, abs_neg, abs_of_pos hδ] <;> linarith [min_le_left (r / 2) (|q₁| / 2)]
private lemma qCD_succ {k : ℕ} {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ}
    (hf1 : ContDiffOn ℝ 1 f I) (hdf : ContDiffOn ℝ k (deriv f) I) :
    ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f I := by
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen hI]
  exact ⟨hf1.differentiableOn one_ne_zero, fun h ↦ absurd h WithTop.coe_ne_top, hdf⟩
private lemma qCD_add2 {k : ℕ} {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f I)
    (hdf : ContDiffOn ℝ 1 (iteratedDeriv (k + 1) f) I) :
    ContDiffOn ℝ ((k + 2 : ℕ) : WithTop ℕ∞) f I := by
  induction k generalizing f with
  | zero => exact qCD_succ hI hf (by simpa [iteratedDeriv_one] using hdf)
  | succ k ih =>
    have hf' := (contDiffOn_succ_iff_deriv_of_isOpen hI).mp
      (by simpa only [Nat.cast_add, Nat.cast_one] using hf) |>.2.2
    exact qCD_succ hI (hf.of_le (by exact_mod_cast (by omega : 1 ≤ k + 2)))
      (ih hf' (by simpa [iteratedDeriv_succ'] using hdf))
private lemma qPoly3_of_iter4_zero {I : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I) {t₀ : ℝ}
    (ht₀ : t₀ ∈ I) {A : ℝ → ℝ} (hA : ContDiffOn ℝ 4 A I)
    (h4 : ∀ t ∈ I, iteratedDeriv 4 A t = 0) :
    ∃ c₄ c₅ c₆ c₇ : ℝ, ∀ t ∈ I, A t = c₄ * t ^ 3 + c₅ * t ^ 2 + c₆ * t + c₇ := by
  let c₄ := iteratedDeriv 3 A t₀ / 6
  have h3 t (ht : t ∈ I) : iteratedDeriv 3 A t = 6 * c₄ := by
    have := qIsConst hI hIc (fun s hs ↦ (h4 s hs) ▸ qHDIter (k := 3)
      (hA.contDiffAt (hI.mem_nhds hs)) le_rfl) ht ht₀; dsimp [c₄]; linarith
  let c₅ := (iteratedDeriv 2 A t₀ - 6 * c₄ * t₀) / 2
  have h2 t (ht : t ∈ I) : iteratedDeriv 2 A t = 6 * c₄ * t + 2 * c₅ := by
    have := qIntEq hI hIc ht₀ (g := fun s ↦ 6 * c₄ * s) (g' := fun _ ↦ 6 * c₄) (fun s hs ↦
      (h3 s hs) ▸ qHDIter (k := 2) (hA.contDiffAt (hI.mem_nhds hs)) (by norm_num)) (fun s _ ↦
        ((hasDerivAt_id' s).const_mul (6 * c₄)).congr_deriv (mul_one _)) ht
    dsimp [c₅] at *; linarith
  let c₆ := deriv A t₀ - 3 * c₄ * t₀ ^ 2 - 2 * c₅ * t₀
  have h1 t (ht : t ∈ I) : deriv A t = 3 * c₄ * t ^ 2 + 2 * c₅ * t + c₆ := by
    have := qIntEq hI hIc ht₀ (g := fun s ↦ 3 * c₄ * s ^ 2 + 2 * c₅ * s + 0)
      (g' := fun s ↦ 6 * c₄ * s + 2 * c₅) (fun s hs ↦ (h2 s hs) ▸ qHDDeriv (hA.contDiffAt
        (hI.mem_nhds hs)) (by norm_num)) (fun s _ ↦ (qPoly2_hd (3 * c₄) (2 * c₅) 0 s).congr_deriv
          (by ring)) ht; dsimp [c₆] at *; linarith
  refine ⟨c₄, c₅, c₆, A t₀ - c₄ * t₀ ^ 3 - c₅ * t₀ ^ 2 - c₆ * t₀, fun t ht ↦ ?_⟩
  linarith [qIntEq hI hIc ht₀ (g := fun s ↦ c₄ * s ^ 3 + c₅ * s ^ 2 + c₆ * s + 0)
    (g' := fun s ↦ 3 * c₄ * s ^ 2 + 2 * c₅ * s + c₆) (fun s hs ↦ (h1 s hs) ▸ qHD0
      ((hA.contDiffAt (hI.mem_nhds hs)).of_le (by norm_num)))
    (fun s _ ↦ qPoly3_hd c₄ c₅ c₆ 0 s) ht]
private noncomputable def qGP (Z A : ℝ → ℝ) (q v t : ℝ) : ℝ := (3 / 2 : ℝ) * q ^ 2 * v ^ 2 *
  iteratedDeriv 2 Z t + (9 / 2 : ℝ) * q ^ 3 * v * iteratedDeriv 3 Z t + 6 * q * v *
  iteratedDeriv 2 A t - 6 * v ^ 2 * deriv A t + 4 * v ^ 3 * A t / q
private lemma qGP_hd_v (Z A : ℝ → ℝ) (q₀ v t : ℝ) : HasDerivAt (fun u ↦ qGP Z A q₀ u t)
    (3 * q₀ ^ 2 * v * iteratedDeriv 2 Z t + (9 / 2 : ℝ) * q₀ ^ 3 * iteratedDeriv 3 Z t +
      6 * q₀ * iteratedDeriv 2 A t - 12 * v * deriv A t + 12 * v ^ 2 * A t / q₀) v := by
  dsimp only [qGP]; exact (((((((hasDerivAt_pow 2 v).const_mul ((3 / 2 : ℝ) * q₀ ^ 2)).mul_const
    _).fun_add (((hasDerivAt_id' v).const_mul ((9 / 2 : ℝ) * q₀ ^ 3)).mul_const _)).fun_add
    (((hasDerivAt_id' v).const_mul (6 * q₀)).mul_const _)).fun_sub (((hasDerivAt_pow 2 v).const_mul
    6).mul_const _)).fun_add (((hasDerivAt_pow 3 v).const_mul 4).mul_const _ |>.div_const q₀)
    ).congr_deriv (by ring)
private lemma qGP_hd_q (Z A : ℝ → ℝ) {q₀ : ℝ} (hq₀ : q₀ ≠ 0) (v₀ t₀ : ℝ) :
    HasDerivAt (fun u ↦ qGP Z A u v₀ t₀) (3 * q₀ * v₀ ^ 2 * iteratedDeriv 2 Z t₀ + (27 / 2 : ℝ) *
      q₀ ^ 2 * v₀ * iteratedDeriv 3 Z t₀ + 6 * v₀ * iteratedDeriv 2 A t₀ - 4 * v₀ ^ 3 * A t₀ /
      q₀ ^ 2) q₀ := by
  dsimp only [qGP]; exact ((((((((hasDerivAt_pow 2 q₀).const_mul (3 / 2 : ℝ)).mul_const
    _).mul_const _).fun_add ((((hasDerivAt_pow 3 q₀).const_mul (9 / 2 : ℝ)).mul_const _).mul_const
    _)).fun_add ((((hasDerivAt_id' q₀).const_mul 6).mul_const _).mul_const _)).sub_const _).fun_add
    ((hasDerivAt_const q₀ _).fun_div (hasDerivAt_id' q₀) hq₀)).congr_deriv
      (by field_simp [hq₀]; ring)
private lemma qGP_hd_t {Z A : ℝ → ℝ} {t₀ : ℝ} (hZ : ContDiffAt ℝ 4 Z t₀)
    (hA : ContDiffAt ℝ 3 A t₀) (q₀ v₀ : ℝ) : HasDerivAt (fun s ↦ qGP Z A q₀ v₀ s)
    ((3 / 2 : ℝ) * q₀ ^ 2 * v₀ ^ 2 * iteratedDeriv 3 Z t₀ + (9 / 2 : ℝ) * q₀ ^ 3 * v₀ *
      iteratedDeriv 4 Z t₀ + 6 * q₀ * v₀ * iteratedDeriv 3 A t₀ - 6 * v₀ ^ 2 *
      iteratedDeriv 2 A t₀ + 4 * v₀ ^ 3 * deriv A t₀ / q₀) t₀ := by
  dsimp only [qGP]; exact (((((qHDIter (k := 2) hZ (by norm_num)).const_mul _).fun_add
    ((qHDIter (k := 3) hZ le_rfl).const_mul _)).fun_add ((qHDIter (k := 2) hA le_rfl).const_mul
    _)).fun_sub ((qHDDeriv hA (by norm_num)).const_mul _)).fun_add
    (((qHD0 (hA.of_le (by norm_num))).const_mul _).div_const q₀)
/-- Necessity and full symmetry classification on nonempty open convex `J`, `I` (`0 ∉ J`). -/
theorem quarticSymmetry_classification_on {J I : Set ℝ}
    (hJ : IsOpen J) (hJc : Convex ℝ J) (hJne : J.Nonempty) (hJ0 : ∀ q ∈ J, q ≠ 0)
    (hI : IsOpen I) (hIc : Convex ℝ I) (hIne : I.Nonempty)
    {η : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ)} {ζ : (Fin 1 → ℝ) → ℝ → ℝ}
    {G : (Fin 2 → Fin 1 → ℝ) → ℝ → ℝ}
    (hη : ContDiffOn ℝ 2 (Function.uncurry fun q s ↦ η q s) ({q : Fin 1 → ℝ | q 0 ∈ J} ×ˢ I))
    (hζ : ContDiffOn ℝ 2 (Function.uncurry ζ) ({q : Fin 1 → ℝ | q 0 ∈ J} ×ˢ I))
    (hG : ContDiffOn ℝ 2 (Function.uncurry G) ({K : Fin 2 → Fin 1 → ℝ | K 0 0 ∈ J} ×ˢ I))
    (hSym : ∀ q₀ ∈ J, ∀ v₀ a, ∀ t₀ ∈ I, ∃ U, IsOpen U ∧ t₀ ∈ U ∧ U ⊆ I ∧
      (∀ t ∈ U, q₀ + v₀ * (t - t₀) + a * (t - t₀) ^ 2 / 2 ∈ J) ∧
      VariationalSymmetryCond2 quarticLagrangian η ζ G U
        (curve1D fun t ↦ q₀ + v₀ * (t - t₀) + a * (t - t₀) ^ 2 / 2)) :
    ∃ c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ : ℝ,
      (∀ q : Fin 1 → ℝ, q 0 ∈ J → ∀ t ∈ I, ζ q t = quarticZeta c₁ c₂ c₃ q t) ∧
      (∀ q : Fin 1 → ℝ, q 0 ∈ J → ∀ t ∈ I, η q t = quarticEta c₁ c₂ c₄ c₅ c₆ c₇ q t) ∧
      (∀ K : Fin 2 → Fin 1 → ℝ, K 0 0 ∈ J → ∀ t ∈ I,
        G K t = quarticGauge c₁ c₄ c₅ c₆ c₇ K t + c₀) := by
  let ηp : ℝ × ℝ → ℝ := fun p ↦ η (fun _ ↦ p.1) p.2 0
  let ζp : ℝ × ℝ → ℝ := fun p ↦ ζ (fun _ ↦ p.1) p.2
  let Ω := J ×ˢ I; have hΩ : IsOpen Ω := hJ.prod hI
  have hpl : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ ((fun _ : Fin 1 ↦ p.1), p.2)) Ω :=
    ((contDiff_pi.2 fun _ ↦ contDiff_fst).prodMk contDiff_snd).contDiffOn
  have hηp_cd : ContDiffOn ℝ 2 ηp Ω := ((ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff.comp_contDiffOn hη).comp (hpl.of_le le_top) fun _ h ↦ h
  have hζp_cd : ContDiffOn ℝ 2 ζp Ω := hζ.comp (hpl.of_le le_top) fun _ h ↦ h
  have hGcdAt K (hK : K 0 0 ∈ J) {t} (ht : t ∈ I) : ContDiffAt ℝ 2 (Function.uncurry G) (K, t) :=
    hG.contDiffAt (((hJ.preimage (by fun_prop)).prod hI).mem_nhds ⟨hK, ht⟩)
  have hCoeffs q₀ v₀ (hq₀ : q₀ ∈ J) {t₀} (ht₀ : t₀ ∈ I) :
      (6 * (q₀ * ηp (q₀, t₀) + q₀ ^ 2 * partialFst ηp (q₀, t₀) - (5 / 2 : ℝ) * q₀ ^ 2 * v₀ *
        partialFst ζp (q₀, t₀) - (3 / 2 : ℝ) * q₀ ^ 2 * partialSnd ζp (q₀, t₀)) = 0) ∧
      (6 * q₀ ^ 2 * ((v₀ ^ 2 * partialFst (partialFst ηp) (q₀, t₀) + 2 * v₀ * partialFst
        (partialSnd ηp) (q₀, t₀) + partialSnd (partialSnd ηp) (q₀, t₀)) - v₀ * (v₀ ^ 2 *
        partialFst (partialFst ζp) (q₀, t₀) + 2 * v₀ * partialFst (partialSnd ζp) (q₀, t₀) +
        partialSnd (partialSnd ζp) (q₀, t₀))) - jetPartial G 1 0 (qJet2 q₀ v₀) t₀ = 0) ∧
      (4 * v₀ ^ 3 * (v₀ * partialFst ηp (q₀, t₀) + partialSnd ηp (q₀, t₀)) - 3 * v₀ ^ 4 *
        (v₀ * partialFst ζp (q₀, t₀) + partialSnd ζp (q₀, t₀)) - (timePartial G (qJet2 q₀ v₀) t₀
        + jetPartial G 0 0 (qJet2 q₀ v₀) t₀ * v₀) = 0) := by
    refine qZeroQuad fun a ↦ ?_; let x := fun t ↦ q₀ + v₀ * (t - t₀) + a * (t - t₀) ^ 2 / 2
    obtain ⟨hx0, hx1, hx2⟩ := qPoly2_derivs q₀ v₀ a t₀
    have hx0' : x t₀ = q₀ := hx0; have hx1' : deriv x t₀ = v₀ := hx1
    have hx2' : iteratedDeriv 2 x t₀ = a := hx2
    obtain ⟨U, _, ht₀U, _, _, hcondU⟩ := hSym q₀ hq₀ v₀ a t₀ ht₀
    have hcond := (variationalSymmetryCond2_iff quarticLagrangian η ζ G U (curve1D x)).mp hcondU
      t₀ ht₀U
    have hlhs := variationalSymmetryLHS2_quarticLagrangian hΩ hηp_cd hζp_cd (x := x) (t := t₀)
      (by rw [hx0']; exact ⟨hq₀, ht₀⟩) (by dsimp [x]; fun_prop)
    have hGL := ((hGcdAt (qJet2 q₀ v₀) (by simp [qJet2, hq₀]) ht₀).of_le
      one_le_two).differentiableAt one_ne_zero |>.hasFDerivAt
    rw [show qJet2 q₀ v₀ = jetTrunc 2 (jetVec 2 (curve1D x) t₀) from by
      rw [jetTrunc_jv1, hx0', hx1']] at hGL
    have hGd := (hasDerivAt_jet_comp hGL
      (hasDerivAt_jetTrunc_jetVec (contDiffAt_curve1D (by dsimp [x]; fun_prop)))).deriv
    rw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one, jetTrunc_jv1] at hGd
    simp only [Fin.val_zero, Fin.val_one, Nat.zero_add, iteratedDeriv_one, curve1D_apply, hx0',
      hx1', hx2'] at hGd hlhs
    rw [hlhs, hGd] at hcond; dsimp only [ηp, ζp] at hcond ⊢; linarith
  have hζ_fst : ∀ p ∈ Ω, partialFst ζp p = 0 := fun ⟨q₀, t₀⟩ ⟨hq₀, ht₀⟩ ↦ by
    have h0 := (hCoeffs q₀ 0 hq₀ ht₀).1; have h1 := (hCoeffs q₀ 1 hq₀ ht₀).1
    exact (mul_eq_zero.mp (by linarith : 15 * q₀ ^ 2 * partialFst ζp (q₀, t₀) = 0)).resolve_left
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 (hJ0 q₀ hq₀)))
  obtain ⟨q₁, q₂, hq₁, hq₂, hqsq⟩ := qTwoDistinctSq hJ hJne hJ0
  have hq₁0 := hJ0 q₁ hq₁; have hq₂0 := hJ0 q₂ hq₂; let Z t := ζp (q₁, t)
  have hζ_eq q₀ (hq₀ : q₀ ∈ J) t (ht : t ∈ I) : ζp (q₀, t) = Z t :=
    eq_of_partialFst_eq_zero hJ hJc hI (hζp_cd.of_le one_le_two) hζ_fst hq₀ hq₁ ht
  have hsnd_Z : EqOn (partialSnd ζp) (fun p ↦ deriv Z p.2) Ω := fun ⟨q₀, t₀⟩ ⟨hq₀, ht₀⟩ ↦ by
    rw [partialSnd_def]; exact (qEvI hI ht₀ fun s hs ↦ hζ_eq q₀ hq₀ s hs).deriv_eq
  have hdZ_cd1 : ContDiffOn ℝ 1 (deriv Z) I := ((hζp_cd.partialSnd hΩ).comp ((contDiffOn_const
    (c := q₁)).prodMk contDiffOn_id) fun t ht ↦ ⟨hq₁, ht⟩).congr fun t ht ↦
      (hsnd_Z (x := (q₁, t)) ⟨hq₁, ht⟩).symm
  let H : ℝ × ℝ → ℝ := fun p ↦ p.1 * ηp p - (3 / 4 : ℝ) * p.1 ^ 2 * deriv Z p.2
  have hH_fst : ∀ p ∈ Ω, partialFst H p = 0 := fun ⟨q₀, t₀⟩ ⟨hq₀, ht₀⟩ ↦ by
    have h0 := (hCoeffs q₀ 0 hq₀ ht₀).1; rw [hsnd_Z ⟨hq₀, ht₀⟩] at h0; dsimp only at h0
    have hd := ((hasDerivAt_id' q₀).fun_mul ((hηp_cd.of_le one_le_two).differentiableAt_fst hΩ
      le_rfl (p := (q₀, t₀)) ⟨hq₀, ht₀⟩).hasDerivAt).fun_sub
      (((hasDerivAt_pow 2 q₀).const_mul (3 / 4 : ℝ)).mul_const (deriv Z t₀))
    rw [partialFst_def, show (fun u ↦ H (u, t₀)) = _ from rfl, hd.deriv]
    exact (mul_eq_zero.mp (by linarith : q₀ * (1 * ηp (q₀, t₀) + q₀ * partialFst ηp (q₀, t₀) -
      (3 / 4 : ℝ) * ((2 : ℕ) * q₀ ^ (2 - 1)) * deriv Z t₀) = 0)).resolve_left (hJ0 q₀ hq₀)
  let A t := H (q₁, t)
  have hη_eq q₀ (hq₀ : q₀ ∈ J) t (ht : t ∈ I) :
      ηp (q₀, t) = (3 / 4 : ℝ) * q₀ * deriv Z t + A t / q₀ := by
    have hHeq := eq_of_partialFst_eq_zero hJ hJc hI ((contDiffOn_fst.mul
      (hηp_cd.of_le one_le_two)).sub ((contDiffOn_const.mul (contDiffOn_fst.pow 2)).mul
      (hdZ_cd1.comp contDiffOn_snd fun _ hp ↦ hp.2))) hH_fst hq₀ hq₁ ht
    dsimp [A, H] at hHeq ⊢; have hq₀0 := hJ0 q₀ hq₀; field_simp [hq₀0]; linarith
  have hη_sl q (hq : q ∈ J) : ContDiffOn ℝ 2 (fun t ↦ q * ηp (q, t)) I := contDiffOn_const.mul
    (hηp_cd.comp ((contDiffOn_const (c := q)).prodMk contDiffOn_id) fun t ht ↦ ⟨hq, ht⟩)
  have hdZ_cd2 : ContDiffOn ℝ 2 (deriv Z) I := (((hη_sl q₂ hq₂).sub (hη_sl q₁ hq₁)).div_const
      ((3 / 4 : ℝ) * (q₂ ^ 2 - q₁ ^ 2))).congr fun t ht ↦ by
    have hden := mul_ne_zero (by norm_num : (3 / 4 : ℝ) ≠ 0) (sub_ne_zero.mpr hqsq.symm)
    rw [hη_eq q₂ hq₂ t ht, hη_eq q₁ hq₁ t ht]; field_simp [hq₁0, hq₂0, hden]; ring
  have hZ_cd3 : ContDiffOn ℝ 3 Z I := qCD_succ hI (hζp_cd.comp ((contDiffOn_const
    (c := q₁)).prodMk contDiffOn_id) (fun t ht ↦ ⟨hq₁, ht⟩) |>.of_le one_le_two) hdZ_cd2
  have hA_cd2 : ContDiffOn ℝ 2 A I := ((hη_sl q₁ hq₁).sub ((contDiffOn_const (c := (3 / 4 : ℝ) *
    q₁ ^ 2)).mul hdZ_cd2)).congr fun _ _ ↦ by dsimp [A, H]
  have hη_f : EqOn (partialFst ηp) (fun p ↦ (3 / 4 : ℝ) * deriv Z p.2 - A p.2 / p.1 ^ 2) Ω :=
    fun ⟨q, t⟩ ⟨hq, ht⟩ ↦ by rw [partialFst_def, (qEvI hJ hq fun u hu ↦ hη_eq u hu t ht).deriv_eq,
      ((((hasDerivAt_id' q).const_mul (3 / 4 : ℝ)).mul_const (deriv Z t)).fun_add
      ((hasDerivAt_const q (A t)).fun_div (hasDerivAt_id' q) (hJ0 q hq))).deriv]; ring
  have hη_s : EqOn (partialSnd ηp) (fun p ↦ (3 / 4 : ℝ) * p.1 * iteratedDeriv 2 Z p.2 +
      deriv A p.2 / p.1) Ω := fun ⟨q, t⟩ ⟨hq, ht⟩ ↦ by
    rw [partialSnd_def, (qEvI hI ht fun s hs ↦ hη_eq q hq s hs).deriv_eq]
    exact (((qHDDeriv (hZ_cd3.contDiffAt (hI.mem_nhds ht)) (by norm_num)).const_mul
      ((3 / 4 : ℝ) * q)).fun_add ((qHD0 ((hA_cd2.of_le one_le_two).contDiffAt
        (hI.mem_nhds ht))).div_const q)).deriv
  have hG_deriv_v q₀ (hq₀ : q₀ ∈ J) v₀ t₀ (ht₀ : t₀ ∈ I) : jetPartial G 1 0 (qJet2 q₀ v₀) t₀ =
      3 * q₀ ^ 2 * v₀ * iteratedDeriv 2 Z t₀ + (9 / 2 : ℝ) * q₀ ^ 3 * iteratedDeriv 3 Z t₀ +
        6 * q₀ * iteratedDeriv 2 A t₀ - 12 * v₀ * deriv A t₀ + 12 * v₀ ^ 2 * A t₀ / q₀ := by
    have hp0 : (q₀, t₀) ∈ Ω := ⟨hq₀, ht₀⟩; have hq₀0 := hJ0 q₀ hq₀
    have h1 := (hCoeffs q₀ v₀ hq₀ ht₀).2.1
    have hη_ff : partialFst (partialFst ηp) (q₀, t₀) = 2 * A t₀ / q₀ ^ 3 := by
      rw [partialFst_congrOn hΩ hp0 hη_f, partialFst_def]; dsimp only
      rw [((hasDerivAt_const q₀ _).fun_sub ((hasDerivAt_const q₀ _).fun_div (hasDerivAt_pow 2 q₀)
        (pow_ne_zero 2 hq₀0))).deriv]; field_simp [hq₀0]; ring
    have hη_fs : partialFst (partialSnd ηp) (q₀, t₀) =
        (3 / 4 : ℝ) * iteratedDeriv 2 Z t₀ - deriv A t₀ / q₀ ^ 2 := by
      rw [partialFst_congrOn hΩ hp0 hη_s, partialFst_def]; dsimp only
      rw [((((hasDerivAt_id' q₀).const_mul (3 / 4 : ℝ)).mul_const _).fun_add
        ((hasDerivAt_const q₀ _).fun_div (hasDerivAt_id' q₀) hq₀0)).deriv]
      field_simp [hq₀0]; ring
    have hη_ss : partialSnd (partialSnd ηp) (q₀, t₀) =
        (3 / 4 : ℝ) * q₀ * iteratedDeriv 3 Z t₀ + iteratedDeriv 2 A t₀ / q₀ := by
      rw [partialSnd_congrOn hΩ hp0 hη_s, partialSnd_def]; dsimp only
      exact (((qHDIter (k := 2) (hZ_cd3.contDiffAt (hI.mem_nhds ht₀)) le_rfl).const_mul
        ((3 / 4 : ℝ) * q₀)).fun_add ((qHDDeriv (hA_cd2.contDiffAt (hI.mem_nhds ht₀))
          le_rfl).div_const q₀)).deriv
    rw [partialFst_congrOn hΩ hp0 hζ_fst, partialFst_const, partialFst_congrOn hΩ hp0 hsnd_Z,
      partialFst_comp_snd, partialSnd_congrOn hΩ hp0 hsnd_Z, partialSnd_comp_snd,
      show (q₀, t₀).2 = t₀ from rfl, show deriv (deriv Z) t₀ = iteratedDeriv 2 Z t₀ by
        rw [iteratedDeriv_succ, iteratedDeriv_one], hη_ff, hη_fs, hη_ss] at h1
    field_simp [hq₀0] at h1 ⊢; linarith
  have hG10_cd1 q₀ (hq₀ : q₀ ∈ J) : ContDiffOn ℝ 1 (fun t ↦ jetPartial G 1 0 (qJet2 q₀ 0) t / q₀)
      I := (hI.contDiffOn_iff.mpr fun t ht ↦ (contDiffAt_jetPartial (m := 1) (hGcdAt (qJet2 q₀ 0)
    (by simp [qJet2, hq₀]) ht) 1 0).comp t (contDiffAt_const.prodMk contDiffAt_id)).div_const q₀
  have hd3Z_cd1 : ContDiffOn ℝ 1 (iteratedDeriv 3 Z) I :=
    (((hG10_cd1 q₂ hq₂).sub (hG10_cd1 q₁ hq₁)).div_const
      ((9 / 2 : ℝ) * (q₂ ^ 2 - q₁ ^ 2))).congr fun t ht ↦ by
    have hden9 := mul_ne_zero (by norm_num : (9 / 2 : ℝ) ≠ 0) (sub_ne_zero.mpr hqsq.symm)
    rw [hG_deriv_v q₂ hq₂ 0 t ht, hG_deriv_v q₁ hq₁ 0 t ht]; field_simp [hq₁0, hq₂0, hden9]; ring
  have hZ_cd4 := qCD_add2 hI hZ_cd3 hd3Z_cd1
  have hA_cd3 := qCD_add2 hI hA_cd2 ((((hG10_cd1 q₁ hq₁).sub ((contDiffOn_const (c := (9 / 2 : ℝ) *
    q₁ ^ 2)).mul hd3Z_cd1)).div_const 6).congr fun t ht ↦ by
      rw [hG_deriv_v q₁ hq₁ 0 t ht]; field_simp [hq₁0]; ring)
  let B : ℝ × ℝ → ℝ := fun p ↦ G (qJet2 p.1 0) p.2
  have hB_cd2 : ContDiffOn ℝ 2 B Ω := hG.comp (((contDiff_qJet2.comp (contDiff_fst.prodMk
    contDiff_const)).prodMk contDiff_snd).contDiffOn.of_le le_top) fun _ hp ↦ ⟨by simp [qJet2,
    hp.1], hp.2⟩
  have hG_formula q₀ (hq₀ : q₀ ∈ J) v₀ t (ht : t ∈ I) :
      G (qJet2 q₀ v₀) t = qGP Z A q₀ v₀ t + B (q₀, t) := by
    have hc := qIsConst isOpen_univ convex_univ (fun v _ ↦ by
      have hGd : HasDerivAt (fun u ↦ G (qJet2 q₀ u) t) (jetPartial G 1 0 (qJet2 q₀ v) t) v := by
        refine ((((hGcdAt (qJet2 q₀ v) (by simp [qJet2, hq₀]) ht).of_le
          one_le_two).differentiableAt one_ne_zero).comp v ((contDiff_qJet2.comp
            ((contDiff_const (c := q₀)).prodMk contDiff_id)).prodMk (contDiff_const (c := t))
            |>.contDiffAt.differentiableAt (x := v) (by simp))).hasDerivAt.congr_deriv ?_
        rw [jetPartial_def]; simp_rw [(patchJet_qJet2 q₀ v _).2]; rfl
      exact (hGd.fun_sub (qGP_hd_v Z A q₀ v t)).congr_deriv
        (by rw [hG_deriv_v q₀ hq₀ v t ht]; ring)) (t₁ := v₀) (t₂ := 0) trivial trivial
    simp only [qGP, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
      add_zero, sub_zero, zero_div] at hc; dsimp only [qGP]; linarith
  have hQ0 q₀ (hq₀ : q₀ ∈ J) t₀ (ht₀ : t₀ ∈ I) : iteratedDeriv 3 Z t₀ = 0 ∧
      (-(9 / 2 : ℝ) * q₀ ^ 3 * iteratedDeriv 4 Z t₀ - 6 * q₀ * iteratedDeriv 3 A t₀ -
        partialFst B (q₀, t₀) = 0) ∧ partialSnd B (q₀, t₀) = 0 := by
    have hq₀0 := hJ0 q₀ hq₀; have h2q := mul_ne_zero two_ne_zero (pow_ne_zero 2 hq₀0)
    have hB1 := ((hB_cd2.of_le one_le_two).differentiableAt_fst hΩ le_rfl (p := (q₀, t₀))
      ⟨hq₀, ht₀⟩).hasDerivAt
    have hB2 := ((hB_cd2.of_le one_le_two).differentiableAt_snd hΩ le_rfl (p := (q₀, t₀))
      ⟨hq₀, ht₀⟩).hasDerivAt
    obtain ⟨_, _, hC, hD, hE⟩ := qZeroQuartic (A := 0) (B := 0) (C := -30 * q₀ ^ 4 *
      iteratedDeriv 3 Z t₀) (D := -9 * q₀ ^ 5 * iteratedDeriv 4 Z t₀ - 12 * q₀ ^ 3 *
      iteratedDeriv 3 A t₀ - 2 * q₀ ^ 2 * partialFst B (q₀, t₀)) (E := -2 * q₀ ^ 2 *
      partialSnd B (q₀, t₀)) fun v₀ ↦ by
        have h0 := (hCoeffs q₀ v₀ hq₀ ht₀).2.2
        have hGt : timePartial G (qJet2 q₀ v₀) t₀ = (3 / 2 : ℝ) * q₀ ^ 2 * v₀ ^ 2 *
            iteratedDeriv 3 Z t₀ + (9 / 2 : ℝ) * q₀ ^ 3 * v₀ * iteratedDeriv 4 Z t₀ + 6 * q₀ *
            v₀ * iteratedDeriv 3 A t₀ - 6 * v₀ ^ 2 * iteratedDeriv 2 A t₀ + 4 * v₀ ^ 3 *
            deriv A t₀ / q₀ + partialSnd B (q₀, t₀) := by
          rw [timePartial_def, (qEvI hI ht₀ fun s hs ↦ hG_formula q₀ hq₀ v₀ s hs).deriv_eq]
          exact (((qGP_hd_t (hZ_cd4.contDiffAt (hI.mem_nhds ht₀)) (hA_cd3.contDiffAt
            (hI.mem_nhds ht₀)) q₀ v₀).fun_add hB2).deriv).trans (by rw [← partialSnd_def])
        have hGq : jetPartial G 0 0 (qJet2 q₀ v₀) t₀ = 3 * q₀ * v₀ ^ 2 * iteratedDeriv 2 Z t₀ +
            (27 / 2 : ℝ) * q₀ ^ 2 * v₀ * iteratedDeriv 3 Z t₀ + 6 * v₀ * iteratedDeriv 2 A t₀ -
            4 * v₀ ^ 3 * A t₀ / q₀ ^ 2 + partialFst B (q₀, t₀) := by
          rw [jetPartial_def, show qJet2 q₀ v₀ 0 0 = q₀ from rfl, (qEvI hJ hq₀ fun u hu ↦ by
            rw [(patchJet_qJet2 q₀ v₀ u).1, hG_formula u hu v₀ t₀ ht₀]).deriv_eq]
          exact (((qGP_hd_q Z A hq₀0 v₀ t₀).fun_add hB1).deriv).trans (by rw [← partialFst_def])
        rw [hη_f ⟨hq₀, ht₀⟩, hη_s ⟨hq₀, ht₀⟩, hζ_fst (q₀, t₀) ⟨hq₀, ht₀⟩, hsnd_Z ⟨hq₀, ht₀⟩, hGt,
          hGq] at h0; field_simp [hq₀0] at h0; linear_combination h0
    exact ⟨(mul_eq_zero.mp hC).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 4 hq₀0)),
      (mul_eq_zero.mp (by linear_combination hD : 2 * q₀ ^ 2 * (-(9 / 2 : ℝ) * q₀ ^ 3 *
        iteratedDeriv 4 Z t₀ - 6 * q₀ * iteratedDeriv 3 A t₀ - partialFst B (q₀, t₀)) = 0)
        ).resolve_left h2q,
      (mul_eq_zero.mp (by linear_combination -hE : 2 * q₀ ^ 2 * partialSnd B (q₀, t₀) = 0)
        ).resolve_left h2q⟩
  have hZ3_zero t (ht : t ∈ I) : iteratedDeriv 3 Z t = 0 := (hQ0 q₁ hq₁ t ht).1
  have hZ4_zero t (ht : t ∈ I) : iteratedDeriv 4 Z t = 0 := by
    rw [iteratedDeriv_succ, (qEvI hI ht hZ3_zero).deriv_eq, deriv_const]
  have hB_fst q₀ (hq₀ : q₀ ∈ J) t (ht : t ∈ I) : partialFst B (q₀, t) =
      -6 * q₀ * iteratedDeriv 3 A t := by
    have hD := (hQ0 q₀ hq₀ t ht).2.1; rw [hZ4_zero t ht] at hD; linarith
  have hB_snd q₀ (hq₀ : q₀ ∈ J) t (ht : t ∈ I) : partialSnd B (q₀, t) = 0 := (hQ0 q₀ hq₀ t ht).2.2
  have hA_cd4 : ContDiffOn ℝ 4 A I := qCD_add2 hI hA_cd3 ((((hB_cd2.partialFst hΩ).comp
    ((contDiffOn_const (c := q₁)).prodMk contDiffOn_id) fun t ht ↦ ⟨hq₁, ht⟩).div_const
    (-6 * q₁)).congr fun t ht ↦ by
      dsimp only [Function.comp_apply, id_eq]; rw [hB_fst q₁ hq₁ t ht]; field_simp [hq₁0])
  have hA4_zero t (ht : t ∈ I) : iteratedDeriv 4 A t = 0 := by
    have hsym := partialFst_partialSnd_eq_partialSnd_partialFst hΩ hB_cd2 (p := (q₁, t)) ⟨hq₁, ht⟩
    rw [partialSnd_congrOn hΩ ⟨hq₁, ht⟩ (fun p hp ↦ hB_fst p.1 hp.1 p.2 hp.2),
      partialFst_congrOn hΩ ⟨hq₁, ht⟩ (fun p hp ↦ hB_snd p.1 hp.1 p.2 hp.2), partialFst_const,
      show partialSnd (fun p : ℝ × ℝ ↦ -6 * p.1 * iteratedDeriv 3 A p.2) (q₁, t) = -6 * q₁ *
        iteratedDeriv 4 A t from by rw [partialSnd_def]; exact (qHDIter (k := 3)
          (hA_cd4.contDiffAt (hI.mem_nhds ht)) le_rfl |>.const_mul (-6 * q₁)).deriv] at hsym
    exact (mul_eq_zero.mp hsym.symm).resolve_left (mul_ne_zero (by norm_num) hq₁0)
  obtain ⟨t_anc, ht_anc⟩ := hIne
  obtain ⟨c₁', c₁, c₂, c₃, hZ_p0⟩ := qPoly3_of_iter4_zero hI hIc ht_anc hZ_cd4 hZ4_zero
  have hc1' : c₁' = 0 := by
    have h := ((qEvI hI ht_anc hZ_p0).iteratedDeriv_eq 3).symm.trans (hZ3_zero t_anc ht_anc)
    rw [(qPoly3_derivs c₁' c₁ c₂ c₃).2.2] at h; linarith
  have hZ_poly t (ht : t ∈ I) : Z t = c₁ * t ^ 2 + c₂ * t + c₃ := by rw [hZ_p0 t ht, hc1']; ring
  obtain ⟨c₄, c₅, c₆, c₇, hA_poly⟩ := qPoly3_of_iter4_zero hI hIc ht_anc hA_cd4 hA4_zero
  have hZ_ev t (ht : t ∈ I) : Z =ᶠ[𝓝 t] fun s ↦ 0 * s ^ 3 + c₁ * s ^ 2 + c₂ * s + c₃ :=
    qEvI hI ht fun s hs ↦ by rw [hZ_poly s hs]; ring
  have hA_ev t (ht : t ∈ I) : A =ᶠ[𝓝 t] fun s ↦ c₄ * s ^ 3 + c₅ * s ^ 2 + c₆ * s + c₇ :=
    qEvI hI ht hA_poly
  obtain ⟨hZd, hZdd, _⟩ := qPoly3_derivs 0 c₁ c₂ c₃
  obtain ⟨hAd, hAdd, hAddd⟩ := qPoly3_derivs c₄ c₅ c₆ c₇
  let B' : ℝ × ℝ → ℝ := fun p ↦ B p + 18 * c₄ * p.1 ^ 2
  have hB'_eq p (hp : p ∈ Ω) : B' p = B' (q₁, t_anc) :=
    eq_const_of_partialFst_partialSnd_eq_zero hJ hJc hI hIc ((hB_cd2.of_le one_le_two).add
      ((contDiffOn_const (c := 18 * c₄)).mul (contDiffOn_fst.pow 2))) (fun q hq ↦ by
        rw [(hB_cd2.of_le one_le_two).partialFst_add ((contDiffOn_const (c := 18 * c₄)).mul
          (contDiffOn_fst.pow 2) |>.of_le le_top) hΩ hq, hB_fst q.1 hq.1 q.2 hq.2,
          (hA_ev q.2 hq.2).iteratedDeriv_eq 3, hAddd, partialFst_def]; dsimp only
        rw [((hasDerivAt_pow 2 q.1).const_mul (18 * c₄)).deriv]; ring)
      (fun q hq ↦ by
        rw [(hB_cd2.of_le one_le_two).partialSnd_add ((contDiffOn_const (c := 18 * c₄)).mul
          (contDiffOn_fst.pow 2) |>.of_le le_top) hΩ hq, hB_snd q.1 hq.1 q.2 hq.2, partialSnd_def]
        simp) hp ⟨hq₁, ht_anc⟩
  refine ⟨B' (q₁, t_anc), c₁, c₂, c₃, c₄, c₅, c₆, c₇, fun q hq t ht ↦ ?_,
    fun q hq t ht ↦ ?_, fun K hK t ht ↦ ?_⟩
  · rw [show q = fun _ ↦ q 0 from funext fun i ↦ by rw [Subsingleton.elim i 0], quarticZeta_apply]
    exact (hζ_eq (q 0) hq t ht).trans (hZ_poly t ht)
  · ext i; fin_cases i; dsimp
    nth_rw 1 [show q = fun _ ↦ q 0 from funext fun j ↦ by rw [Subsingleton.elim j 0]]
    change ηp (q 0, t) = _; rw [quarticEta_apply, hη_eq (q 0) hq t ht, (hZ_ev t ht).deriv_eq,
      hZd, hA_poly t ht]; ring
  · conv_lhs =>
      rw [show K = qJet2 (K 0 0) (K 1 0) from by ext k i; fin_cases k <;> fin_cases i <;> rfl]
    rw [hG_formula (K 0 0) hK (K 1 0) t ht]; dsimp only [qGP]
    rw [(hZ_ev t ht).iteratedDeriv_eq 2, hZdd, hZ3_zero t ht, (hA_ev t ht).iteratedDeriv_eq 2,
      hAdd, (hA_ev t ht).deriv_eq, hAd, hA_poly t ht, show B (K 0 0, t) = B' (q₁, t_anc) - 18 *
        c₄ * K 0 0 ^ 2 from by linarith [hB'_eq (K 0 0, t) ⟨hK, ht⟩], quarticGauge_apply]
    have hK0 := hJ0 (K 0 0) hK; field_simp [hK0]; ring
/-- Full symmetry classification on `(Set.Ioi 0) ×ˢ Set.univ`. -/
theorem quarticSymmetry_classification_pos
    {η : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ)} {ζ : (Fin 1 → ℝ) → ℝ → ℝ}
    {G : (Fin 2 → Fin 1 → ℝ) → ℝ → ℝ}
    (hη : ContDiffOn ℝ 2 (Function.uncurry fun q s ↦ η q s)
      ({q : Fin 1 → ℝ | 0 < q 0} ×ˢ Set.univ))
    (hζ : ContDiffOn ℝ 2 (Function.uncurry ζ) ({q : Fin 1 → ℝ | 0 < q 0} ×ˢ Set.univ))
    (hG : ContDiffOn ℝ 2 (Function.uncurry G) ({K : Fin 2 → Fin 1 → ℝ | 0 < K 0 0} ×ˢ Set.univ))
    (hSym : ∀ q₀ : ℝ, 0 < q₀ → ∀ v₀ a t₀ : ℝ, ∃ U, IsOpen U ∧ t₀ ∈ U ∧
      (∀ t ∈ U, 0 < q₀ + v₀ * (t - t₀) + a * (t - t₀) ^ 2 / 2) ∧
      VariationalSymmetryCond2 quarticLagrangian η ζ G U
        (curve1D fun t ↦ q₀ + v₀ * (t - t₀) + a * (t - t₀) ^ 2 / 2)) :
    ∃ c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ : ℝ,
      (∀ q : Fin 1 → ℝ, 0 < q 0 → ∀ t : ℝ, ζ q t = quarticZeta c₁ c₂ c₃ q t) ∧
      (∀ q : Fin 1 → ℝ, 0 < q 0 → ∀ t : ℝ, η q t = quarticEta c₁ c₂ c₄ c₅ c₆ c₇ q t) ∧
      (∀ K : Fin 2 → Fin 1 → ℝ, 0 < K 0 0 → ∀ t : ℝ,
        G K t = quarticGauge c₁ c₄ c₅ c₆ c₇ K t + c₀) := by
  obtain ⟨c₀, c₁, c₂, c₃, c₄, c₅, c₆, c₇, h1, h2, h3⟩ := quarticSymmetry_classification_on
    isOpen_Ioi (convex_Ioi 0) ⟨1, zero_lt_one⟩ (fun _ hq ↦ ne_of_gt hq) isOpen_univ convex_univ
    Set.univ_nonempty hη hζ hG fun q₀ hq₀ v₀ a t₀ _ ↦ by
      obtain ⟨U, h1, h2, h3, h4⟩ := hSym q₀ hq₀ v₀ a t₀; exact ⟨U, h1, h2, subset_univ U, h3, h4⟩
  exact ⟨c₀, c₁, c₂, c₃, c₄, c₅, c₆, c₇, fun q hq t ↦ h1 q hq t trivial,
    fun q hq t ↦ h2 q hq t trivial, fun K hK t ↦ h3 K hK t trivial⟩
end QuarticClassification

/-! ### 4. Seven Integrals of Motion and Conservation Theorems -/
section QuarticIntegrals
/-- First integral of motion `I_1`. -/
noncomputable def quarticIntegral1 (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  3 * x t ^ 3 * iteratedDeriv 2 x t - x t ^ 2 * deriv x t ^ 2 + (2 * x t * deriv x t ^ 3 - 7 *
    x t ^ 2 * deriv x t * iteratedDeriv 2 x t - 3 * x t ^ 3 * iteratedDeriv 3 x t) * t +
    (-(deriv x t ^ 4) - x t ^ 2 * iteratedDeriv 2 x t ^ 2 + 4 * x t * deriv x t ^ 2 *
      iteratedDeriv 2 x t + 2 * x t ^ 2 * deriv x t * iteratedDeriv 3 x t) * t ^ 2
/-- Definitional unfolding of `quarticIntegral1`. -/
theorem quarticIntegral1_def : quarticIntegral1 = fun x t ↦
    3 * x t ^ 3 * iteratedDeriv 2 x t - x t ^ 2 * deriv x t ^ 2 + (2 * x t * deriv x t ^ 3 - 7 *
      x t ^ 2 * deriv x t * iteratedDeriv 2 x t - 3 * x t ^ 3 * iteratedDeriv 3 x t) * t +
      (-(deriv x t ^ 4) - x t ^ 2 * iteratedDeriv 2 x t ^ 2 + 4 * x t * deriv x t ^ 2 *
        iteratedDeriv 2 x t + 2 * x t ^ 2 * deriv x t * iteratedDeriv 3 x t) * t ^ 2 := (rfl)
/-- Pointwise evaluation of `quarticIntegral1`. -/
@[simp] theorem quarticIntegral1_apply (x : ℝ → ℝ) (t : ℝ) : quarticIntegral1 x t =
    3 * x t ^ 3 * iteratedDeriv 2 x t - x t ^ 2 * deriv x t ^ 2 + (2 * x t * deriv x t ^ 3 - 7 *
      x t ^ 2 * deriv x t * iteratedDeriv 2 x t - 3 * x t ^ 3 * iteratedDeriv 3 x t) * t +
      (-(deriv x t ^ 4) - x t ^ 2 * iteratedDeriv 2 x t ^ 2 + 4 * x t * deriv x t ^ 2 *
        iteratedDeriv 2 x t + 2 * x t ^ 2 * deriv x t * iteratedDeriv 3 x t) * t ^ 2 := (rfl)
/-- Second integral of motion `I_2`. -/
noncomputable def quarticIntegral2 (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * x t * deriv x t ^ 3 - 7 * x t ^ 2 * deriv x t * iteratedDeriv 2 x t - 3 * x t ^ 3 *
    iteratedDeriv 3 x t + (-2 * deriv x t ^ 4 - 2 * x t ^ 2 * iteratedDeriv 2 x t ^ 2 + 8 * x t *
      deriv x t ^ 2 * iteratedDeriv 2 x t + 4 * x t ^ 2 * deriv x t * iteratedDeriv 3 x t) * t
/-- Definitional unfolding of `quarticIntegral2`. -/
theorem quarticIntegral2_def : quarticIntegral2 = fun x t ↦
    2 * x t * deriv x t ^ 3 - 7 * x t ^ 2 * deriv x t * iteratedDeriv 2 x t - 3 * x t ^ 3 *
      iteratedDeriv 3 x t + (-2 * deriv x t ^ 4 - 2 * x t ^ 2 * iteratedDeriv 2 x t ^ 2 + 8 * x t *
        deriv x t ^ 2 * iteratedDeriv 2 x t + 4 * x t ^ 2 * deriv x t * iteratedDeriv 3 x t) * t :=
  (rfl)
/-- Pointwise evaluation of `quarticIntegral2`. -/
@[simp] theorem quarticIntegral2_apply (x : ℝ → ℝ) (t : ℝ) : quarticIntegral2 x t =
    2 * x t * deriv x t ^ 3 - 7 * x t ^ 2 * deriv x t * iteratedDeriv 2 x t - 3 * x t ^ 3 *
      iteratedDeriv 3 x t + (-2 * deriv x t ^ 4 - 2 * x t ^ 2 * iteratedDeriv 2 x t ^ 2 + 8 * x t *
        deriv x t ^ 2 * iteratedDeriv 2 x t + 4 * x t ^ 2 * deriv x t * iteratedDeriv 3 x t) * t :=
  (rfl)
/-- Third integral of motion `I_3`. -/
noncomputable def quarticIntegral3 (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(deriv x t ^ 4) - x t ^ 2 * iteratedDeriv 2 x t ^ 2 + 4 * x t * deriv x t ^ 2 *
    iteratedDeriv 2 x t + 2 * x t ^ 2 * deriv x t * iteratedDeriv 3 x t
/-- Definitional unfolding of `quarticIntegral3`. -/
theorem quarticIntegral3_def : quarticIntegral3 = fun x t ↦
    -(deriv x t ^ 4) - x t ^ 2 * iteratedDeriv 2 x t ^ 2 + 4 * x t * deriv x t ^ 2 *
      iteratedDeriv 2 x t + 2 * x t ^ 2 * deriv x t * iteratedDeriv 3 x t := (rfl)
/-- Pointwise evaluation of `quarticIntegral3`. -/
@[simp] theorem quarticIntegral3_apply (x : ℝ → ℝ) (t : ℝ) : quarticIntegral3 x t =
    -(deriv x t ^ 4) - x t ^ 2 * iteratedDeriv 2 x t ^ 2 + 4 * x t * deriv x t ^ 2 *
      iteratedDeriv 2 x t + 2 * x t ^ 2 * deriv x t * iteratedDeriv 3 x t := (rfl)
/-- Fourth integral of motion `I_4`. -/
noncomputable def quarticIntegral4 (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  3 * x t ^ 2 - 6 * x t * deriv x t * t + (3 * deriv x t ^ 2 + 3 * x t * iteratedDeriv 2 x t) *
    t ^ 2 + (-x t * iteratedDeriv 3 x t - 3 * deriv x t * iteratedDeriv 2 x t) * t ^ 3
/-- Definitional unfolding of `quarticIntegral4`. -/
theorem quarticIntegral4_def : quarticIntegral4 = fun x t ↦
    3 * x t ^ 2 - 6 * x t * deriv x t * t + (3 * deriv x t ^ 2 + 3 * x t * iteratedDeriv 2 x t) *
      t ^ 2 + (-x t * iteratedDeriv 3 x t - 3 * deriv x t * iteratedDeriv 2 x t) * t ^ 3 := (rfl)
/-- Pointwise evaluation of `quarticIntegral4`. -/
@[simp] theorem quarticIntegral4_apply (x : ℝ → ℝ) (t : ℝ) : quarticIntegral4 x t =
    3 * x t ^ 2 - 6 * x t * deriv x t * t + (3 * deriv x t ^ 2 + 3 * x t * iteratedDeriv 2 x t) *
      t ^ 2 + (-x t * iteratedDeriv 3 x t - 3 * deriv x t * iteratedDeriv 2 x t) * t ^ 3 := (rfl)
/-- Fifth integral of motion `I_5`. -/
noncomputable def quarticIntegral5 (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  -2 * x t * deriv x t + (2 * deriv x t ^ 2 + 2 * x t * iteratedDeriv 2 x t) * t +
    (-x t * iteratedDeriv 3 x t - 3 * deriv x t * iteratedDeriv 2 x t) * t ^ 2
/-- Definitional unfolding of `quarticIntegral5`. -/
theorem quarticIntegral5_def : quarticIntegral5 = fun x t ↦
    -2 * x t * deriv x t + (2 * deriv x t ^ 2 + 2 * x t * iteratedDeriv 2 x t) * t +
      (-x t * iteratedDeriv 3 x t - 3 * deriv x t * iteratedDeriv 2 x t) * t ^ 2 := (rfl)
/-- Pointwise evaluation of `quarticIntegral5`. -/
@[simp] theorem quarticIntegral5_apply (x : ℝ → ℝ) (t : ℝ) : quarticIntegral5 x t =
    -2 * x t * deriv x t + (2 * deriv x t ^ 2 + 2 * x t * iteratedDeriv 2 x t) * t +
      (-x t * iteratedDeriv 3 x t - 3 * deriv x t * iteratedDeriv 2 x t) * t ^ 2 := (rfl)
/-- Sixth integral of motion `I_6`. -/
noncomputable def quarticIntegral6 (x : ℝ → ℝ) (t : ℝ) : ℝ := deriv x t ^ 2 + x t *
  iteratedDeriv 2 x t + (-3 * deriv x t * iteratedDeriv 2 x t - x t * iteratedDeriv 3 x t) * t
/-- Definitional unfolding of `quarticIntegral6`. -/
theorem quarticIntegral6_def : quarticIntegral6 = fun x t ↦ deriv x t ^ 2 + x t *
    iteratedDeriv 2 x t + (-3 * deriv x t * iteratedDeriv 2 x t - x t * iteratedDeriv 3 x t) * t :=
  (rfl)
/-- Pointwise evaluation of `quarticIntegral6`. -/
@[simp] theorem quarticIntegral6_apply (x : ℝ → ℝ) (t : ℝ) : quarticIntegral6 x t = deriv x t ^ 2 +
    x t * iteratedDeriv 2 x t + (-3 * deriv x t * iteratedDeriv 2 x t - x t * iteratedDeriv 3 x t)
    * t := (rfl)
/-- Seventh integral of motion `I_7`. -/
noncomputable def quarticIntegral7 (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  3 * deriv x t * iteratedDeriv 2 x t + x t * iteratedDeriv 3 x t
/-- Definitional unfolding of `quarticIntegral7`. -/
theorem quarticIntegral7_def : quarticIntegral7 = fun x t ↦
    3 * deriv x t * iteratedDeriv 2 x t + x t * iteratedDeriv 3 x t := (rfl)
/-- Pointwise evaluation of `quarticIntegral7`. -/
@[simp] theorem quarticIntegral7_apply (x : ℝ → ℝ) (t : ℝ) : quarticIntegral7 x t =
    3 * deriv x t * iteratedDeriv 2 x t + x t * iteratedDeriv 3 x t := (rfl)
/-- Exact evaluation of `conservedCharge2` for the 8-parameter quartic symmetry family. -/
theorem conservedCharge2_quarticFamily (c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ : ℝ) {x : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 3 x t) (hxne : x t ≠ 0) :
    conservedCharge2 quarticLagrangian (quarticEta c₁ c₂ c₄ c₅ c₆ c₇) (quarticZeta c₁ c₂ c₃)
        (fun J s ↦ quarticGauge c₁ c₄ c₅ c₆ c₇ J s + c₀) (curve1D x) t =
      3 * c₁ * quarticIntegral1 x t + (3 / 2 : ℝ) * c₂ * quarticIntegral2 x t +
        3 * c₃ * quarticIntegral3 x t + 6 * c₄ * quarticIntegral4 x t +
        6 * c₅ * quarticIntegral5 x t + 6 * c₆ * quarticIntegral6 x t -
        6 * c₇ * quarticIntegral7 x t - c₀ := by
  have hx0 := qHD0 (hx.of_le (by norm_num)); have hx1 := qHDDeriv hx (by norm_num)
  have hZ_d : HasDerivAt (fun s ↦ quarticZeta c₁ c₂ c₃ (curve1D x s) s) (2 * c₁ * t + c₂) t := by
    simp only [quarticZeta_apply]; exact qPoly2_hd c₁ c₂ c₃ t
  have hη_d := qFamily_hasDerivAt_eta c₁ c₂ c₄ c₅ c₆ c₇ (hx.of_le (by norm_num)) hxne
  have hjp2_d : deriv (fun s ↦ jetPartial quarticLagrangian 2 0 (jetVec 2 (curve1D x) s) s) t =
      12 * x t * deriv x t * iteratedDeriv 2 x t + 6 * x t ^ 2 * iteratedDeriv 3 x t := by
    simp_rw [jetPartial_quarticLagrangian_two, jetVec_apply, Fin.val_zero, Fin.val_two,
      iteratedDeriv_zero, curve1D_apply]
    exact (((qHDPow 2 hx0).const_mul 6).fun_mul (qHDIter (k := 2) hx le_rfl)).deriv.trans (by ring)
  rw [conservedCharge2_def, Fin.sum_univ_one, jetPartial_quarticLagrangian_one,
    jetPartial_quarticLagrangian_two, show deriv (fun s ↦ evoChar (quarticEta c₁ c₂ c₄ c₅ c₆ c₇)
      (quarticZeta c₁ c₂ c₃) (curve1D x) s 0) t = deriv (fun s ↦ quarticEta c₁ c₂ c₄ c₅ c₆ c₇
      (curve1D x s) s 0 - deriv x s * quarticZeta c₁ c₂ c₃ (curve1D x s) s) t from congrArg
        (deriv · t) (funext fun s ↦ by rw [evoChar_def]; simp only [curve1D_apply]),
    (hη_d.fun_sub (hx1.fun_mul hZ_d)).deriv, hjp2_d, evoChar_def, quarticZeta_apply,
    quarticEta_apply, quarticLagrangian_apply, quarticGauge_apply]
  simp [jetTrunc_apply, jetVec_apply, curve1D_apply]; field_simp [hxne]; ring
private lemma qIC (c₁ c₂ c₃ c₄ c₅ c₆ c₇ : ℝ) {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    {x : ℝ → ℝ} (hEL : IsEulerLagrange2On quarticLagrangian I (curve1D x))
    (hxne : ∀ t ∈ I, x t ≠ 0) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    3 * c₁ * quarticIntegral1 x t₁ + (3 / 2 : ℝ) * c₂ * quarticIntegral2 x t₁ + 3 * c₃ *
      quarticIntegral3 x t₁ + 6 * c₄ * quarticIntegral4 x t₁ + 6 * c₅ * quarticIntegral5 x t₁ +
      6 * c₆ * quarticIntegral6 x t₁ - 6 * c₇ * quarticIntegral7 x t₁ = 3 * c₁ *
      quarticIntegral1 x t₂ + (3 / 2 : ℝ) * c₂ * quarticIntegral2 x t₂ + 3 * c₃ *
      quarticIntegral3 x t₂ + 6 * c₄ * quarticIntegral4 x t₂ + 6 * c₅ * quarticIntegral5 x t₂ +
      6 * c₆ * quarticIntegral6 x t₂ - 6 * c₇ * quarticIntegral7 x t₂ := by
  have hx := (isEulerLagrange2On_quarticLagrangian_iff I x hxne).mp hEL |>.1
  have hζcd : ContDiff ℝ ⊤ (Function.uncurry (quarticZeta c₁ c₂ c₃)) := by
    simp only [Function.uncurry_def, quarticZeta_apply]; fun_prop
  have hconst := conservedCharge2_const hI hIc hEL (variationalSymmetryCond2_quarticFamily 0 c₁ c₂
      c₃ c₄ c₅ c₆ c₇ I fun t ht ↦ ⟨(hx t ht).of_le (by norm_num), hxne t ht⟩)
    (fun _ _ ↦ contDiff_quarticLagrangian.contDiffAt.of_le le_top)
    (fun t ht ↦ contDiffAt_quarticEta c₁ c₂ c₄ c₅ c₆ c₇ (by simp [curve1D_apply, hxne t ht]))
    (fun _ _ ↦ hζcd.contDiffAt.of_le le_top) (fun t ht ↦ contDiffAt_quarticGauge 0 c₁ c₄ c₅ c₆
      c₇ (by simp [jetTrunc_apply, jetVec_apply, curve1D_apply, hxne t ht])) ht₁ ht₂
  rw [conservedCharge2_quarticFamily 0 c₁ c₂ c₃ c₄ c₅ c₆ c₇ ((hx t₁ ht₁).of_le (by norm_num))
    (hxne t₁ ht₁), conservedCharge2_quarticFamily 0 c₁ c₂ c₃ c₄ c₅ c₆ c₇ ((hx t₂ ht₂).of_le
    (by norm_num)) (hxne t₂ ht₂)] at hconst; linarith
/-- Conservation of `quarticIntegral1` along `C^4` EL solutions with `x ≠ 0`. -/
theorem quarticIntegral1_const {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I) {x : ℝ → ℝ}
    (hEL : IsEulerLagrange2On quarticLagrangian I (curve1D x)) (hxne : ∀ t ∈ I, x t ≠ 0)
    {t₁ t₂} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) : quarticIntegral1 x t₁ = quarticIntegral1 x t₂ := by
  linarith [qIC 1 0 0 0 0 0 0 hI hIc hEL hxne ht₁ ht₂]
/-- Conservation of `quarticIntegral2` along `C^4` EL solutions with `x ≠ 0`. -/
theorem quarticIntegral2_const {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I) {x : ℝ → ℝ}
    (hEL : IsEulerLagrange2On quarticLagrangian I (curve1D x)) (hxne : ∀ t ∈ I, x t ≠ 0)
    {t₁ t₂} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) : quarticIntegral2 x t₁ = quarticIntegral2 x t₂ := by
  linarith [qIC 0 1 0 0 0 0 0 hI hIc hEL hxne ht₁ ht₂]
/-- Conservation of `quarticIntegral3` along `C^4` EL solutions with `x ≠ 0`. -/
theorem quarticIntegral3_const {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I) {x : ℝ → ℝ}
    (hEL : IsEulerLagrange2On quarticLagrangian I (curve1D x)) (hxne : ∀ t ∈ I, x t ≠ 0)
    {t₁ t₂} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) : quarticIntegral3 x t₁ = quarticIntegral3 x t₂ := by
  linarith [qIC 0 0 1 0 0 0 0 hI hIc hEL hxne ht₁ ht₂]
/-- Conservation of `quarticIntegral4` along `C^4` EL solutions with `x ≠ 0`. -/
theorem quarticIntegral4_const {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I) {x : ℝ → ℝ}
    (hEL : IsEulerLagrange2On quarticLagrangian I (curve1D x)) (hxne : ∀ t ∈ I, x t ≠ 0)
    {t₁ t₂} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) : quarticIntegral4 x t₁ = quarticIntegral4 x t₂ := by
  linarith [qIC 0 0 0 1 0 0 0 hI hIc hEL hxne ht₁ ht₂]
/-- Conservation of `quarticIntegral5` along `C^4` EL solutions with `x ≠ 0`. -/
theorem quarticIntegral5_const {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I) {x : ℝ → ℝ}
    (hEL : IsEulerLagrange2On quarticLagrangian I (curve1D x)) (hxne : ∀ t ∈ I, x t ≠ 0)
    {t₁ t₂} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) : quarticIntegral5 x t₁ = quarticIntegral5 x t₂ := by
  linarith [qIC 0 0 0 0 1 0 0 hI hIc hEL hxne ht₁ ht₂]
/-- Conservation of `quarticIntegral6` along `C^4` EL solutions with `x ≠ 0`. -/
theorem quarticIntegral6_const {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I) {x : ℝ → ℝ}
    (hEL : IsEulerLagrange2On quarticLagrangian I (curve1D x)) (hxne : ∀ t ∈ I, x t ≠ 0)
    {t₁ t₂} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) : quarticIntegral6 x t₁ = quarticIntegral6 x t₂ := by
  linarith [qIC 0 0 0 0 0 1 0 hI hIc hEL hxne ht₁ ht₂]
/-- Conservation of `quarticIntegral7` along `C^4` EL solutions with `x ≠ 0`. -/
theorem quarticIntegral7_const {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I) {x : ℝ → ℝ}
    (hEL : IsEulerLagrange2On quarticLagrangian I (curve1D x)) (hxne : ∀ t ∈ I, x t ≠ 0)
    {t₁ t₂} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) : quarticIntegral7 x t₁ = quarticIntegral7 x t₂ := by
  linarith [qIC 0 0 0 0 0 0 1 hI hIc hEL hxne ht₁ ht₂]
end QuarticIntegrals

end Papers.arxiv_2112_13440
