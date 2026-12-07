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

public import Papers.arxiv_2112_13440.ChernSimons
public import Papers.arxiv_2112_13440.CyclicMomentum

import PaperLib.Analysis.Calculus.PlanarPartial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Chern–Simons-like System: Integrals, Erratum, and Polar Cyclic Reduction (Section 4.3, Part II)

Eight conserved integrals `I_1..I_8`, conservation theorems, sign/variable erratum in eq. `(436)`
(`I_7`), polar coordinate cyclic reduction (`csPolarLagrangian`), Ostrogradsky conjugate momentum
recovering `I_2` (`conjugateMomentum2_transformed_eq_conservedCharge2`), and a joint non-vacuity
witness (`varsym.tex:428–459`).

## Main declarations

* Integrals & erratum: `Papers.arxiv_2112_13440.csIntegral1` .. `csIntegral8`,
  `Papers.arxiv_2112_13440.csIntegral7Lit`, `csIntegral7Lit_not_conserved`,
  `Papers.arxiv_2112_13440.conservedCharge2_csFamily`,
  `Papers.arxiv_2112_13440.csIntegral1_const` .. `csIntegral8_const`.
* Polar cyclic reduction: `Papers.arxiv_2112_13440.csPolarCoordX`, `csPolarCoordT`,
  `Papers.arxiv_2112_13440.csPolarCoord_generators`,
  `Papers.arxiv_2112_13440.csPolarLagrangian`,
  `Papers.arxiv_2112_13440.csPolarLagrangian_eq_transformed`,
  `Papers.arxiv_2112_13440.isCyclicCoord2_csPolarLagrangian`,
  `Papers.arxiv_2112_13440.csPolarMomentum_eq`,
  `Papers.arxiv_2112_13440.csPolarMomentum_eq_csIntegral2`,
  `Papers.arxiv_2112_13440.csPolarMomentum_eq_conservedCharge2_transformed`,
  `Papers.arxiv_2112_13440.csPolarMomentum_const`.
* Joint witness: `Papers.arxiv_2112_13440.cs_nonvacuity_witness`.

## Source correspondence & errata

`varsym.tex` (`arXiv:2112.13440v2`, lines `428–459`): eqs.
`(430)–(437)` (`I_1..I_8`), `(441)`, `(445)`, `(449)`, `(455)–(457)`. Erratum (`436`): printed
`I_7` has `+m(-x + \dot{x} t)` instead of `+m(-y + \dot{y} t)` (`csIntegral7Lit_not_conserved`).
-/

public section
open Filter Set
open scoped ContDiff Topology
namespace Papers.arxiv_2112_13440

private lemma red2_hd_it {k m : ℕ} {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ (m : WithTop ℕ∞) f t)
    (hm : k + 1 ≤ m) : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
  rw [iteratedDeriv_succ]
  exact (differentiableAt_iteratedDeriv_of_contDiffAt (hf.of_le (by exact_mod_cast hm))).hasDerivAt

private lemma red2_hd_deriv {m : ℕ} {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ (m : WithTop ℕ∞) f t)
    (hm : 2 ≤ m) : HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
  simpa only [iteratedDeriv_one] using red2_hd_it (k := 1) hf hm

private lemma red2_trig_derivs (om a b : ℝ) :
    let sc := fun s ↦ a * Real.sin (om * s) + b * Real.cos (om * s)
    deriv sc = (fun s ↦ -b * om * Real.sin (om * s) + a * om * Real.cos (om * s)) ∧
    iteratedDeriv 2 sc = (fun s ↦ -a * om ^ 2 * Real.sin (om * s) -
      b * om ^ 2 * Real.cos (om * s)) ∧
    iteratedDeriv 3 sc = (fun s ↦ b * om ^ 3 * Real.sin (om * s) -
      a * om ^ 3 * Real.cos (om * s)) := by
  intro sc
  have hd (u v : ℝ) : deriv (fun s ↦ u * Real.sin (om * s) + v * Real.cos (om * s)) =
      fun s ↦ (-v * om) * Real.sin (om * s) + (u * om) * Real.cos (om * s) := funext fun s ↦
    (((((Real.hasDerivAt_sin (om * s)).comp s ((hasDerivAt_id' s).const_mul om)).const_mul
      u).fun_add (((Real.hasDerivAt_cos (om * s)).comp s ((hasDerivAt_id' s).const_mul
      om)).const_mul v)).congr_deriv (by ring)).deriv
  have h1 : deriv sc = fun s ↦ -b * om * Real.sin (om * s) + a * om * Real.cos (om * s) := by
    dsimp [sc]; rw [hd]
  have h2 : iteratedDeriv 2 sc = fun s ↦
      -a * om ^ 2 * Real.sin (om * s) - b * om ^ 2 * Real.cos (om * s) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1, hd]; ext; ring
  have h3 : iteratedDeriv 3 sc = fun s ↦
      b * om ^ 3 * Real.sin (om * s) - a * om ^ 3 * Real.cos (om * s) := by
    rw [iteratedDeriv_succ, h2, show (fun s ↦ -a * om ^ 2 * Real.sin (om * s) -
      b * om ^ 2 * Real.cos (om * s)) = fun s ↦ (-a * om ^ 2) * Real.sin (om * s) +
      (-b * om ^ 2) * Real.cos (om * s) from funext fun _ ↦ by ring, hd]
    ext; ring
  exact ⟨h1, h2, h3⟩

private lemma red2_lin_derivs (a b c d : ℝ) :
    let f : ℝ → ℝ := fun s ↦ a * Real.cos s + b * Real.sin s + c * s + d
    deriv f = (fun s ↦ b * Real.cos s - a * Real.sin s + c) ∧
    iteratedDeriv 2 f = (fun s ↦ -a * Real.cos s - b * Real.sin s) ∧
    iteratedDeriv 3 f = (fun s ↦ a * Real.sin s - b * Real.cos s) := by
  have hd (u v w k : ℝ) : deriv (fun s ↦ u * Real.cos s + v * Real.sin s + w * s + k) =
      fun s ↦ v * Real.cos s + (-u) * Real.sin s + 0 * s + w := funext fun s ↦
    ((((((Real.hasDerivAt_cos s).const_mul u).fun_add ((Real.hasDerivAt_sin s).const_mul
      v)).fun_add ((hasDerivAt_id' s).const_mul w)).add_const k).congr_deriv (by ring)).deriv
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd]
  exact ⟨by ext; ring, by ext; ring, by ext; ring⟩

private lemma red2_polar_derivs {x' y' : ℝ → ℝ} {t : ℝ}
    (hx' : ContDiffAt ℝ 2 x' t) (hy' : ContDiffAt ℝ 2 y' t) :
    deriv (fun s ↦ y' s * Real.sin (x' s)) t =
      deriv y' t * Real.sin (x' t) + y' t * Real.cos (x' t) * deriv x' t ∧
    deriv (fun s ↦ y' s * Real.cos (x' s)) t =
      deriv y' t * Real.cos (x' t) - y' t * Real.sin (x' t) * deriv x' t ∧
    iteratedDeriv 2 (fun s ↦ y' s * Real.sin (x' s)) t =
      iteratedDeriv 2 y' t * Real.sin (x' t) + 2 * deriv y' t * deriv x' t * Real.cos (x' t) +
        y' t * iteratedDeriv 2 x' t * Real.cos (x' t) - y' t * deriv x' t ^ 2 * Real.sin (x' t) ∧
    iteratedDeriv 2 (fun s ↦ y' s * Real.cos (x' s)) t =
      iteratedDeriv 2 y' t * Real.cos (x' t) - 2 * deriv y' t * deriv x' t * Real.sin (x' t) -
        y' t * iteratedDeriv 2 x' t * Real.sin (x' t) -
          y' t * deriv x' t ^ 2 * Real.cos (x' t) := by
  have hd_sin s (hxs : ContDiffAt ℝ 1 x' s) (hys : ContDiffAt ℝ 1 y' s) :
      HasDerivAt (fun r ↦ y' r * Real.sin (x' r))
        (deriv y' s * Real.sin (x' s) + y' s * Real.cos (x' s) * deriv x' s) s :=
    (((hys.differentiableAt one_ne_zero).hasDerivAt).fun_mul
      ((Real.hasDerivAt_sin (x' s)).comp s (hxs.differentiableAt one_ne_zero).hasDerivAt)
      ).congr_deriv (by simp only [Function.comp_apply]; ring)
  have hd_cos s (hxs : ContDiffAt ℝ 1 x' s) (hys : ContDiffAt ℝ 1 y' s) :
      HasDerivAt (fun r ↦ y' r * Real.cos (x' r))
        (deriv y' s * Real.cos (x' s) - y' s * Real.sin (x' s) * deriv x' s) s :=
    (((hys.differentiableAt one_ne_zero).hasDerivAt).fun_mul
      ((Real.hasDerivAt_cos (x' s)).comp s (hxs.differentiableAt one_ne_zero).hasDerivAt)
      ).congr_deriv (by simp only [Function.comp_apply]; ring)
  have hev_sin : deriv (fun r ↦ y' r * Real.sin (x' r)) =ᶠ[𝓝 t] fun s ↦
      deriv y' s * Real.sin (x' s) + y' s * Real.cos (x' s) * deriv x' s := by
    filter_upwards [hx'.eventually (by simp), hy'.eventually (by simp)] with s hxs hys
    exact (hd_sin s (hxs.of_le one_le_two) (hys.of_le one_le_two)).deriv
  have hev_cos : deriv (fun r ↦ y' r * Real.cos (x' r)) =ᶠ[𝓝 t] fun s ↦
      deriv y' s * Real.cos (x' s) - y' s * Real.sin (x' s) * deriv x' s := by
    filter_upwards [hx'.eventually (by simp), hy'.eventually (by simp)] with s hxs hys
    exact (hd_cos s (hxs.of_le one_le_two) (hys.of_le one_le_two)).deriv
  have hdx0 := (hx'.of_le one_le_two).differentiableAt one_ne_zero |>.hasDerivAt
  have hdy0 := (hy'.of_le one_le_two).differentiableAt one_ne_zero |>.hasDerivAt
  have hdx1 := red2_hd_deriv hx' le_rfl
  have hdy1 := red2_hd_deriv hy' le_rfl
  have hsin_d := (Real.hasDerivAt_sin (x' t)).comp t hdx0
  have hcos_d := (Real.hasDerivAt_cos (x' t)).comp t hdx0
  refine ⟨(hd_sin t (hx'.of_le one_le_two) (hy'.of_le one_le_two)).deriv,
    (hd_cos t (hx'.of_le one_le_two) (hy'.of_le one_le_two)).deriv, ?_, ?_⟩
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hev_sin.deriv_eq]
    exact (((hdy1.fun_mul hsin_d).fun_add ((hdy0.fun_mul hcos_d).fun_mul hdx1)).congr_deriv
      (by simp only [Function.comp_apply]; ring)).deriv
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hev_cos.deriv_eq]
    exact (((hdy1.fun_mul hcos_d).fun_sub ((hdy0.fun_mul hsin_d).fun_mul hdx1)).congr_deriv
      (by simp only [Function.comp_apply]; ring)).deriv

/-! ### 1. Eight Conserved Integrals and Sign/Variable Erratum `(436)` -/
section ChernSimonsIntegrals

/-- First integral of motion `I₁ = λ(x'y'' - y'x'') - (m/2)(x'² + y'²)`. -/
noncomputable def csIntegral1 (lam m : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  lam * (deriv x t * iteratedDeriv 2 y t - deriv y t * iteratedDeriv 2 x t) -
    (m / 2) * (deriv x t ^ 2 + deriv y t ^ 2)
/-- Definitional unfolding of `csIntegral1`. -/
theorem csIntegral1_def (lam m : ℝ) (x y : ℝ → ℝ) : csIntegral1 lam m x y = fun t ↦
    lam * (deriv x t * iteratedDeriv 2 y t - deriv y t * iteratedDeriv 2 x t) -
      (m / 2) * (deriv x t ^ 2 + deriv y t ^ 2) := (rfl)
/-- Pointwise evaluation of `csIntegral1`. -/
@[simp] theorem csIntegral1_apply (lam m : ℝ) (x y : ℝ → ℝ) (t : ℝ) : csIntegral1 lam m x y t =
    lam * (deriv x t * iteratedDeriv 2 y t - deriv y t * iteratedDeriv 2 x t) -
      (m / 2) * (deriv x t ^ 2 + deriv y t ^ 2) := (rfl)

/-- Second integral of motion `I₂ = λ(x'²/2 + y'²/2 - x x'' - y y'') + m(x'y - y'x)`. -/
noncomputable def csIntegral2 (lam m : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  lam * (deriv x t ^ 2 / 2 + deriv y t ^ 2 / 2 - x t * iteratedDeriv 2 x t -
    y t * iteratedDeriv 2 y t) + m * (deriv x t * y t - deriv y t * x t)
/-- Definitional unfolding of `csIntegral2`. -/
theorem csIntegral2_def (lam m : ℝ) (x y : ℝ → ℝ) : csIntegral2 lam m x y = fun t ↦
    lam * (deriv x t ^ 2 / 2 + deriv y t ^ 2 / 2 - x t * iteratedDeriv 2 x t -
      y t * iteratedDeriv 2 y t) + m * (deriv x t * y t - deriv y t * x t) := (rfl)
/-- Pointwise evaluation of `csIntegral2`. -/
@[simp] theorem csIntegral2_apply (lam m : ℝ) (x y : ℝ → ℝ) (t : ℝ) : csIntegral2 lam m x y t =
    lam * (deriv x t ^ 2 / 2 + deriv y t ^ 2 / 2 - x t * iteratedDeriv 2 x t -
      y t * iteratedDeriv 2 y t) + m * (deriv x t * y t - deriv y t * x t) := (rfl)

/-- Third integral of motion `I₃ = λ(y'' sin((m/λ)t) + x'' cos((m/λ)t))`. -/
noncomputable def csIntegral3 (lam m : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  lam * (iteratedDeriv 2 y t * Real.sin (m / lam * t) +
    iteratedDeriv 2 x t * Real.cos (m / lam * t))
/-- Definitional unfolding of `csIntegral3`. -/
theorem csIntegral3_def (lam m : ℝ) (x y : ℝ → ℝ) : csIntegral3 lam m x y = fun t ↦
    lam * (iteratedDeriv 2 y t * Real.sin (m / lam * t) +
      iteratedDeriv 2 x t * Real.cos (m / lam * t)) := (rfl)
/-- Pointwise evaluation of `csIntegral3`. -/
@[simp] theorem csIntegral3_apply (lam m : ℝ) (x y : ℝ → ℝ) (t : ℝ) : csIntegral3 lam m x y t =
    lam * (iteratedDeriv 2 y t * Real.sin (m / lam * t) +
      iteratedDeriv 2 x t * Real.cos (m / lam * t)) := (rfl)

/-- Fourth integral of motion `I₄ = λ(y'' cos((m/λ)t) - x'' sin((m/λ)t))`. -/
noncomputable def csIntegral4 (lam m : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  lam * (iteratedDeriv 2 y t * Real.cos (m / lam * t) -
    iteratedDeriv 2 x t * Real.sin (m / lam * t))
/-- Definitional unfolding of `csIntegral4`. -/
theorem csIntegral4_def (lam m : ℝ) (x y : ℝ → ℝ) : csIntegral4 lam m x y = fun t ↦
    lam * (iteratedDeriv 2 y t * Real.cos (m / lam * t) -
      iteratedDeriv 2 x t * Real.sin (m / lam * t)) := (rfl)
/-- Pointwise evaluation of `csIntegral4`. -/
@[simp] theorem csIntegral4_apply (lam m : ℝ) (x y : ℝ → ℝ) (t : ℝ) : csIntegral4 lam m x y t =
    lam * (iteratedDeriv 2 y t * Real.cos (m / lam * t) -
      iteratedDeriv 2 x t * Real.sin (m / lam * t)) := (rfl)

/-- Fifth integral of motion `I₅ = λ(y' - y'' t) + m(-x + x' t)`. -/
noncomputable def csIntegral5 (lam m : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  lam * (deriv y t - iteratedDeriv 2 y t * t) + m * (-x t + deriv x t * t)
/-- Definitional unfolding of `csIntegral5`. -/
theorem csIntegral5_def (lam m : ℝ) (x y : ℝ → ℝ) : csIntegral5 lam m x y = fun t ↦
    lam * (deriv y t - iteratedDeriv 2 y t * t) + m * (-x t + deriv x t * t) := (rfl)
/-- Pointwise evaluation of `csIntegral5`. -/
@[simp] theorem csIntegral5_apply (lam m : ℝ) (x y : ℝ → ℝ) (t : ℝ) : csIntegral5 lam m x y t =
    lam * (deriv y t - iteratedDeriv 2 y t * t) + m * (-x t + deriv x t * t) := (rfl)

/-- Sixth integral of motion `I₆ = -λ y'' + m x'`. -/
noncomputable def csIntegral6 (lam m : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  -lam * iteratedDeriv 2 y t + m * deriv x t
/-- Definitional unfolding of `csIntegral6`. -/
theorem csIntegral6_def (lam m : ℝ) (x y : ℝ → ℝ) : csIntegral6 lam m x y = fun t ↦
    -lam * iteratedDeriv 2 y t + m * deriv x t := (rfl)
/-- Pointwise evaluation of `csIntegral6`. -/
@[simp] theorem csIntegral6_apply (lam m : ℝ) (x y : ℝ → ℝ) (t : ℝ) : csIntegral6 lam m x y t =
    -lam * iteratedDeriv 2 y t + m * deriv x t := (rfl)

/-- Literal printed seventh expression in eq. `(436)`: `λ(-x' + x'' t) + m(-x + x' t)`. -/
noncomputable def csIntegral7Lit (lam m : ℝ) (x _ : ℝ → ℝ) (t : ℝ) : ℝ :=
  lam * (-deriv x t + iteratedDeriv 2 x t * t) + m * (-x t + deriv x t * t)
/-- Definitional unfolding of `csIntegral7Lit`. -/
theorem csIntegral7Lit_def (lam m : ℝ) (x y : ℝ → ℝ) : csIntegral7Lit lam m x y = fun t ↦
    lam * (-deriv x t + iteratedDeriv 2 x t * t) + m * (-x t + deriv x t * t) := (rfl)
/-- Pointwise evaluation of `csIntegral7Lit`. -/
@[simp] theorem csIntegral7Lit_apply (lam m : ℝ) (x y : ℝ → ℝ) (t : ℝ) : csIntegral7Lit lam m x y
    t = lam * (-deriv x t + iteratedDeriv 2 x t * t) + m * (-x t + deriv x t * t) := (rfl)

/-- Repaired seventh integral of motion `I₇ = λ(-x' + x'' t) + m(-y + y' t)`. -/
noncomputable def csIntegral7 (lam m : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  lam * (-deriv x t + iteratedDeriv 2 x t * t) + m * (-y t + deriv y t * t)
/-- Definitional unfolding of `csIntegral7`. -/
theorem csIntegral7_def (lam m : ℝ) (x y : ℝ → ℝ) : csIntegral7 lam m x y = fun t ↦
    lam * (-deriv x t + iteratedDeriv 2 x t * t) + m * (-y t + deriv y t * t) := (rfl)
/-- Pointwise evaluation of `csIntegral7`. -/
@[simp] theorem csIntegral7_apply (lam m : ℝ) (x y : ℝ → ℝ) (t : ℝ) : csIntegral7 lam m x y t =
    lam * (-deriv x t + iteratedDeriv 2 x t * t) + m * (-y t + deriv y t * t) := (rfl)

/-- Eighth integral of motion `I₈ = λ x'' + m y'`. -/
noncomputable def csIntegral8 (lam m : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  lam * iteratedDeriv 2 x t + m * deriv y t
/-- Definitional unfolding of `csIntegral8`. -/
theorem csIntegral8_def (lam m : ℝ) (x y : ℝ → ℝ) : csIntegral8 lam m x y = fun t ↦
    lam * iteratedDeriv 2 x t + m * deriv y t := (rfl)
/-- Pointwise evaluation of `csIntegral8`. -/
@[simp] theorem csIntegral8_apply (lam m : ℝ) (x y : ℝ → ℝ) (t : ℝ) : csIntegral8 lam m x y t =
    lam * iteratedDeriv 2 x t + m * deriv y t := (rfl)

/-- **Erratum (`varsym.tex:436`)**: for every `lam ≠ 0, m ≠ 0`, `x(t) = cos((m/λ)t)`,
`y(t) = sin((m/λ)t)` solves the Euler–Lagrange equations, yet the printed expression
`csIntegral7Lit` takes different values at `t = π λ / m` and `t = 0`. -/
theorem csIntegral7Lit_not_conserved {lam m : ℝ} (hlam : lam ≠ 0) (hm : m ≠ 0) :
    let x : ℝ → ℝ := fun t ↦ Real.cos (m / lam * t)
    let y : ℝ → ℝ := fun t ↦ Real.sin (m / lam * t)
    IsEulerLagrange2On (csLagrangian lam m) Set.univ (curve2D x y) ∧
      csIntegral7Lit lam m x y (Real.pi * lam / m) ≠ csIntegral7Lit lam m x y 0 := by
  intro x y; set om := m / lam
  obtain ⟨hx1, hx2, hx3⟩ := red2_trig_derivs om 0 1
  obtain ⟨hy1, hy2, hy3⟩ := red2_trig_derivs om 1 0
  have hx0 : (fun s ↦ 0 * Real.sin (om * s) + 1 * Real.cos (om * s)) = x := by ext; simp [x, om]
  have hy0 : (fun s ↦ 1 * Real.sin (om * s) + 0 * Real.cos (om * s)) = y := by ext; simp [y, om]
  rw [hx0] at hx1 hx2 hx3; rw [hy0] at hy1 hy2 hy3
  refine ⟨(isEulerLagrange2On_csLagrangian_iff lam m Set.univ x y).mpr ⟨fun _ _ ↦
    ⟨by dsimp [x]; fun_prop, by dsimp [y]; fun_prop⟩, fun t _ ↦ ?_⟩, fun h ↦ ?_⟩
  · rw [hx2, hx3, hy2, hy3]; constructor <;>
      · dsimp [om]; field_simp [hlam]; ring
  · rw [csIntegral7Lit_apply, csIntegral7Lit_apply, hx1, hx2] at h
    have hpi : om * (Real.pi * lam / m) = Real.pi := by dsimp [om]; field_simp [hlam, hm]
    simp only [x, show m / lam = om from rfl, hpi, Real.sin_pi, Real.cos_pi, mul_zero,
      Real.sin_zero, Real.cos_zero] at h
    have hval : lam * (om ^ 2 * (Real.pi * lam / m)) + m = -m := by linarith
    have hmul : m * (Real.pi + 2) = 0 := by
      have hterm : lam * ((m / lam) ^ 2 * (Real.pi * lam / m)) = m * Real.pi := by
        field_simp [hlam, hm]
      dsimp [om] at hval; linarith
    linarith [Real.pi_pos, (mul_eq_zero.mp hmul).resolve_left hm]

/-- Exact evaluation of `conservedCharge2` for the 8-parameter symmetry family. -/
theorem conservedCharge2_csFamily {lam : ℝ} (hlam : lam ≠ 0)
    (m c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ : ℝ) {x y : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) (hy : ContDiffAt ℝ 2 y t) :
    conservedCharge2 (csLagrangian lam m) (csEta lam m c₂ c₃ c₄ c₅ c₆ c₇ c₈) (csZeta c₁)
        (fun J s ↦ csGauge lam m c₃ c₄ c₅ c₇ J s + c₀) (curve2D x y) t =
      c₁ * csIntegral1 lam m x y t + c₂ * csIntegral2 lam m x y t -
      c₃ * csIntegral3 lam m x y t - c₄ * csIntegral4 lam m x y t +
      c₅ * csIntegral5 lam m x y t + c₆ * csIntegral6 lam m x y t +
      c₇ * csIntegral7 lam m x y t + c₈ * csIntegral8 lam m x y t - c₀ := by
  set om := m / lam
  have hx0 := (hx.differentiableAt (by norm_num)).hasDerivAt
  have hy0 := (hy.differentiableAt (by norm_num)).hasDerivAt
  have hx1 := red2_hd_deriv hx le_rfl; have hy1 := red2_hd_deriv hy le_rfl
  have hs : HasDerivAt (fun s ↦ Real.sin (om * s)) (Real.cos (om * t) * om) t :=
    ((Real.hasDerivAt_sin (om * t)).comp t ((hasDerivAt_id' t).const_mul om)).congr_deriv
      (by ring)
  have hc : HasDerivAt (fun s ↦ Real.cos (om * s)) (-Real.sin (om * t) * om) t :=
    ((Real.hasDerivAt_cos (om * t)).comp t ((hasDerivAt_id' t).const_mul om)).congr_deriv
      (by ring)
  have hevo0 : (fun s ↦ evoChar (csEta lam m c₂ c₃ c₄ c₅ c₆ c₇ c₈) (csZeta c₁) (curve2D x y) s
      0) = fun s ↦ c₂ * y s + c₃ * Real.sin (om * s) + c₄ * Real.cos (om * s) + c₅ * s + c₆ -
        deriv x s * c₁ := funext fun s ↦ by
    simp [evoChar_def, curve2D_apply_one, om]
  have hevo1 : (fun s ↦ evoChar (csEta lam m c₂ c₃ c₄ c₅ c₆ c₇ c₈) (csZeta c₁) (curve2D x y) s
      1) = fun s ↦ -c₂ * x s - c₃ * Real.cos (om * s) + c₄ * Real.sin (om * s) + c₇ * s + c₈ -
        deriv y s * c₁ := funext fun s ↦ by
    simp [evoChar_def, curve2D_apply_zero, om]
  have hdevo0 : deriv (fun s ↦ evoChar (csEta lam m c₂ c₃ c₄ c₅ c₆ c₇ c₈) (csZeta c₁)
      (curve2D x y) s 0) t = c₂ * deriv y t + c₃ * (Real.cos (om * t) * om) -
        c₄ * (Real.sin (om * t) * om) + c₅ - iteratedDeriv 2 x t * c₁ := by
    rw [hevo0, ((((((hy0.const_mul c₂).fun_add (hs.const_mul c₃)).fun_add
      (hc.const_mul c₄)).fun_add ((hasDerivAt_id' t).const_mul c₅)).add_const c₆).fun_sub
      (hx1.mul_const c₁)).deriv]; ring
  have hdevo1 : deriv (fun s ↦ evoChar (csEta lam m c₂ c₃ c₄ c₅ c₆ c₇ c₈) (csZeta c₁)
      (curve2D x y) s 1) t = -c₂ * deriv x t + c₃ * (Real.sin (om * t) * om) +
        c₄ * (Real.cos (om * t) * om) + c₇ - iteratedDeriv 2 y t * c₁ := by
    rw [hevo1, ((((((hx0.const_mul (-c₂)).fun_sub (hc.const_mul c₃)).fun_add
      (hs.const_mul c₄)).fun_add ((hasDerivAt_id' t).const_mul c₇)).add_const c₈).fun_sub
      (hy1.mul_const c₁)).deriv]; ring
  have hdjp20 : deriv (fun s ↦ jetPartial (csLagrangian lam m) 2 0 (jetVec 2 (curve2D x y) s) s)
      t = (lam / 2) * iteratedDeriv 2 y t := by
    rw [show (fun s ↦ jetPartial (csLagrangian lam m) 2 0 (jetVec 2 (curve2D x y) s) s) =
      fun s ↦ (lam / 2) * deriv y s from funext fun s ↦ by
        simp [jetVec_apply, curve2D_apply_one]]
    exact (hy1.const_mul (lam / 2)).deriv
  have hdjp21 : deriv (fun s ↦ jetPartial (csLagrangian lam m) 2 1 (jetVec 2 (curve2D x y) s) s)
      t = -(lam / 2) * iteratedDeriv 2 x t := by
    rw [show (fun s ↦ jetPartial (csLagrangian lam m) 2 1 (jetVec 2 (curve2D x y) s) s) =
      fun s ↦ -(lam / 2) * deriv x s from funext fun s ↦ by
        simp [jetVec_apply, curve2D_apply_zero]]
    exact (hx1.const_mul (-(lam / 2))).deriv
  rw [conservedCharge2_def, Fin.sum_univ_two, hdevo0, hdevo1, hdjp20, hdjp21, congrFun hevo0 t,
    congrFun hevo1 t]
  simp only [csZeta_apply, csLagrangian_apply, jetPartial_csLagrangian_one_zero,
    jetPartial_csLagrangian_one_one, jetPartial_csLagrangian_two_zero,
    jetPartial_csLagrangian_two_one, csGauge_apply, csIntegral1_apply, csIntegral2_apply,
    csIntegral3_apply, csIntegral4_apply, csIntegral5_apply, csIntegral6_apply, csIntegral7_apply,
    csIntegral8_apply, jetTrunc_apply, jetVec_apply, Fin.castSucc_zero, Fin.castSucc_one,
    Fin.val_zero, Fin.val_one, Fin.val_two, iteratedDeriv_zero, iteratedDeriv_one,
    curve2D_apply_zero, curve2D_apply_one, om]
  generalize Real.sin (m / lam * t) = S, Real.cos (m / lam * t) = C; field_simp [hlam]; ring

private lemma cs_integral_family_const {lam : ℝ} (hlam : lam ≠ 0) (m c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ : ℝ)
    {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I) {x y : ℝ → ℝ}
    (hEL : IsEulerLagrange2On (csLagrangian lam m) I (curve2D x y)) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I)
    (ht₂ : t₂ ∈ I) :
    let val t := c₁ * csIntegral1 lam m x y t + c₂ * csIntegral2 lam m x y t -
      c₃ * csIntegral3 lam m x y t - c₄ * csIntegral4 lam m x y t +
      c₅ * csIntegral5 lam m x y t + c₆ * csIntegral6 lam m x y t +
      c₇ * csIntegral7 lam m x y t + c₈ * csIntegral8 lam m x y t
    val t₁ = val t₂ := by
  have hreg := ((isEulerLagrange2On_csLagrangian_iff lam m I x y).mp hEL).1
  have hη : ContDiff ℝ 2 (Function.uncurry fun q s ↦ csEta lam m c₂ c₃ c₄ c₅ c₆ c₇ c₈ q s) :=
    contDiff_pi.2 fun i ↦ by
      fin_cases i <;> dsimp [Function.uncurry_def]
      · simp only [csEta_apply_zero]
        exact ((((contDiff_const (c := c₂).mul ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp
          contDiff_fst)).add (contDiff_const (c := c₃).mul (Real.contDiff_sin.comp
          (contDiff_const (c := m / lam).mul contDiff_snd)))).add (contDiff_const (c := c₄).mul
          (Real.contDiff_cos.comp (contDiff_const (c := m / lam).mul contDiff_snd)))).add
          (contDiff_const (c := c₅).mul contDiff_snd)).add contDiff_const
      · simp only [csEta_apply_one]
        exact ((((contDiff_const (c := -c₂).mul ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp
          contDiff_fst)).sub (contDiff_const (c := c₃).mul (Real.contDiff_cos.comp
          (contDiff_const (c := m / lam).mul contDiff_snd)))).add (contDiff_const (c := c₄).mul
          (Real.contDiff_sin.comp (contDiff_const (c := m / lam).mul contDiff_snd)))).add
          (contDiff_const (c := c₇).mul contDiff_snd)).add contDiff_const
  have hζ : ContDiff ℝ 2 (Function.uncurry (csZeta c₁)) := by rw [csZeta_def]; fun_prop
  have hG : ContDiff ℝ 1 (Function.uncurry fun J t ↦ csGauge lam m c₃ c₄ c₅ c₇ J t + (0 : ℝ)) := by
    simp only [Function.uncurry_def, csGauge_def]; fun_prop
  have hc := conservedCharge2_const hI hIc hEL (cs_variationalSymmetryCond2_family hlam m 0 c₁ c₂ c₃
    c₄ c₅ c₆ c₇ c₈ I (fun t ht ↦ (hreg t ht).1.of_le (by norm_num))
    (fun t ht ↦ (hreg t ht).2.of_le (by norm_num)))
    (fun _ _ ↦ (contDiff_csLagrangian lam m).contDiffAt.of_le le_top)
    (fun _ _ ↦ hη.contDiffAt) (fun _ _ ↦ hζ.contDiffAt) (fun _ _ ↦ hG.contDiffAt) ht₁ ht₂
  rw [conservedCharge2_csFamily hlam m 0 c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ ((hreg t₁ ht₁).1.of_le
    (by norm_num)) ((hreg t₁ ht₁).2.of_le (by norm_num)), conservedCharge2_csFamily hlam m 0 c₁ c₂
    c₃ c₄ c₅ c₆ c₇ c₈ ((hreg t₂ ht₂).1.of_le (by norm_num)) ((hreg t₂ ht₂).2.of_le
    (by norm_num))] at hc
  dsimp only; linarith

/-- Conservation of `csIntegral1` along any `C⁴` Euler–Lagrange solution (`lam ≠ 0`). -/
theorem csIntegral1_const {lam m : ℝ} (hlam : lam ≠ 0) {I : Set ℝ} (hI : IsOpen I)
    (hIc : IsPreconnected I) {x y : ℝ → ℝ}
    (hEL : IsEulerLagrange2On (csLagrangian lam m) I (curve2D x y))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    csIntegral1 lam m x y t₁ = csIntegral1 lam m x y t₂ := by
  simpa using cs_integral_family_const hlam m 1 0 0 0 0 0 0 0 hI hIc hEL ht₁ ht₂
/-- Conservation of `csIntegral2` along any `C⁴` Euler–Lagrange solution (`lam ≠ 0`). -/
theorem csIntegral2_const {lam m : ℝ} (hlam : lam ≠ 0) {I : Set ℝ} (hI : IsOpen I)
    (hIc : IsPreconnected I) {x y : ℝ → ℝ}
    (hEL : IsEulerLagrange2On (csLagrangian lam m) I (curve2D x y))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    csIntegral2 lam m x y t₁ = csIntegral2 lam m x y t₂ := by
  simpa using cs_integral_family_const hlam m 0 1 0 0 0 0 0 0 hI hIc hEL ht₁ ht₂
/-- Conservation of `csIntegral3` along any `C⁴` Euler–Lagrange solution (`lam ≠ 0`). -/
theorem csIntegral3_const {lam m : ℝ} (hlam : lam ≠ 0) {I : Set ℝ} (hI : IsOpen I)
    (hIc : IsPreconnected I) {x y : ℝ → ℝ}
    (hEL : IsEulerLagrange2On (csLagrangian lam m) I (curve2D x y))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    csIntegral3 lam m x y t₁ = csIntegral3 lam m x y t₂ := by
  have h := cs_integral_family_const hlam m 0 0 1 0 0 0 0 0 hI hIc hEL ht₁ ht₂
  dsimp only at h; linarith
/-- Conservation of `csIntegral4` along any `C⁴` Euler–Lagrange solution (`lam ≠ 0`). -/
theorem csIntegral4_const {lam m : ℝ} (hlam : lam ≠ 0) {I : Set ℝ} (hI : IsOpen I)
    (hIc : IsPreconnected I) {x y : ℝ → ℝ}
    (hEL : IsEulerLagrange2On (csLagrangian lam m) I (curve2D x y))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    csIntegral4 lam m x y t₁ = csIntegral4 lam m x y t₂ := by
  have h := cs_integral_family_const hlam m 0 0 0 1 0 0 0 0 hI hIc hEL ht₁ ht₂
  dsimp only at h; linarith
/-- Conservation of `csIntegral5` along any `C⁴` Euler–Lagrange solution (`lam ≠ 0`). -/
theorem csIntegral5_const {lam m : ℝ} (hlam : lam ≠ 0) {I : Set ℝ} (hI : IsOpen I)
    (hIc : IsPreconnected I) {x y : ℝ → ℝ}
    (hEL : IsEulerLagrange2On (csLagrangian lam m) I (curve2D x y))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    csIntegral5 lam m x y t₁ = csIntegral5 lam m x y t₂ := by
  simpa using cs_integral_family_const hlam m 0 0 0 0 1 0 0 0 hI hIc hEL ht₁ ht₂
/-- Conservation of `csIntegral6` along any `C⁴` Euler–Lagrange solution (`lam ≠ 0`). -/
theorem csIntegral6_const {lam m : ℝ} (hlam : lam ≠ 0) {I : Set ℝ} (hI : IsOpen I)
    (hIc : IsPreconnected I) {x y : ℝ → ℝ}
    (hEL : IsEulerLagrange2On (csLagrangian lam m) I (curve2D x y))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    csIntegral6 lam m x y t₁ = csIntegral6 lam m x y t₂ := by
  simpa using cs_integral_family_const hlam m 0 0 0 0 0 1 0 0 hI hIc hEL ht₁ ht₂
/-- Conservation of repaired `csIntegral7` along any `C⁴` Euler–Lagrange solution (`lam ≠ 0`). -/
theorem csIntegral7_const {lam m : ℝ} (hlam : lam ≠ 0) {I : Set ℝ} (hI : IsOpen I)
    (hIc : IsPreconnected I) {x y : ℝ → ℝ}
    (hEL : IsEulerLagrange2On (csLagrangian lam m) I (curve2D x y))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    csIntegral7 lam m x y t₁ = csIntegral7 lam m x y t₂ := by
  simpa using cs_integral_family_const hlam m 0 0 0 0 0 0 1 0 hI hIc hEL ht₁ ht₂
/-- Conservation of `csIntegral8` along any `C⁴` Euler–Lagrange solution (`lam ≠ 0`). -/
theorem csIntegral8_const {lam m : ℝ} (hlam : lam ≠ 0) {I : Set ℝ} (hI : IsOpen I)
    (hIc : IsPreconnected I) {x y : ℝ → ℝ}
    (hEL : IsEulerLagrange2On (csLagrangian lam m) I (curve2D x y))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    csIntegral8 lam m x y t₁ = csIntegral8 lam m x y t₂ := by
  simpa using cs_integral_family_const hlam m 0 0 0 0 0 0 0 1 hI hIc hEL ht₁ ht₂

end ChernSimonsIntegrals

/-! ### 2. Polar Coordinate Cyclic Reduction (`c₂ = 1`) -/
section PolarReduction

/-- Polar spatial coordinate map `(x', y') ↦ (y' sin x', y' cos x')`. -/
noncomputable def csPolarCoordX (q' : Fin 2 → ℝ) (_ : ℝ) : Fin 2 → ℝ :=
  ![q' 1 * Real.sin (q' 0), q' 1 * Real.cos (q' 0)]
/-- Definitional unfolding of `csPolarCoordX`. -/
theorem csPolarCoordX_def : csPolarCoordX = fun (q' : Fin 2 → ℝ) (_ : ℝ) ↦
    ![q' 1 * Real.sin (q' 0), q' 1 * Real.cos (q' 0)] := (rfl)
/-- Zero-th component evaluation of `csPolarCoordX`. -/
@[simp] theorem csPolarCoordX_apply_zero (q' : Fin 2 → ℝ) (t' : ℝ) :
    csPolarCoordX q' t' 0 = q' 1 * Real.sin (q' 0) := (rfl)
/-- First component evaluation of `csPolarCoordX`. -/
@[simp] theorem csPolarCoordX_apply_one (q' : Fin 2 → ℝ) (t' : ℝ) :
    csPolarCoordX q' t' 1 = q' 1 * Real.cos (q' 0) := (rfl)
/-- Smoothness of `Function.uncurry csPolarCoordX`. -/
theorem contDiff_csPolarCoordX : ContDiff ℝ ⊤ (Function.uncurry csPolarCoordX) := by
  refine contDiff_pi.2 fun i ↦ ?_; fin_cases i <;> dsimp [Function.uncurry_def, csPolarCoordX]
  · exact ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp contDiff_fst).mul
      (Real.contDiff_sin.comp ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_fst))
  · exact ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp contDiff_fst).mul
      (Real.contDiff_cos.comp ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_fst))

/-- Polar time coordinate map `(q', t') ↦ t'`. -/
def csPolarCoordT (_ : Fin 2 → ℝ) (t' : ℝ) : ℝ := t'
/-- Definitional unfolding of `csPolarCoordT`. -/
theorem csPolarCoordT_def : csPolarCoordT = fun (_ : Fin 2 → ℝ) (t' : ℝ) ↦ t' := (rfl)
/-- Pointwise evaluation of `csPolarCoordT`. -/
@[simp] theorem csPolarCoordT_apply (q' : Fin 2 → ℝ) (t' : ℝ) : csPolarCoordT q' t' = t' := (rfl)
/-- Smoothness of `Function.uncurry csPolarCoordT`. -/
theorem contDiff_csPolarCoordT : ContDiff ℝ ⊤ (Function.uncurry csPolarCoordT) := by
  simp only [Function.uncurry_def, csPolarCoordT_def]; fun_prop

private lemma csPolar_sp00 (q' : Fin 2 → ℝ) (t' : ℝ) :
    spacePartial (fun q s ↦ csPolarCoordX q s 0) 0 q' t' = q' 1 * Real.cos (q' 0) := by
  rw [spacePartial_def, show (fun v ↦ csPolarCoordX (Function.update q' 0 v) t' 0) = fun v ↦
    q' 1 * Real.sin v from funext fun v ↦ by simp]
  exact ((Real.hasDerivAt_sin (q' 0)).const_mul (q' 1)).deriv
private lemma csPolar_sp01 (q' : Fin 2 → ℝ) (t' : ℝ) :
    spacePartial (fun q s ↦ csPolarCoordX q s 0) 1 q' t' = Real.sin (q' 0) := by
  rw [spacePartial_def, show (fun v ↦ csPolarCoordX (Function.update q' 1 v) t' 0) = fun v ↦
    v * Real.sin (q' 0) from funext fun v ↦ by simp]
  exact (((hasDerivAt_id' (q' 1)).mul_const (Real.sin (q' 0))).deriv).trans (one_mul _)
private lemma csPolar_sp10 (q' : Fin 2 → ℝ) (t' : ℝ) :
    spacePartial (fun q s ↦ csPolarCoordX q s 1) 0 q' t' = -q' 1 * Real.sin (q' 0) := by
  rw [spacePartial_def, show (fun v ↦ csPolarCoordX (Function.update q' 0 v) t' 1) = fun v ↦
    q' 1 * Real.cos v from funext fun v ↦ by simp]
  exact (((Real.hasDerivAt_cos (q' 0)).const_mul (q' 1)).congr_deriv (by ring)).deriv
private lemma csPolar_sp11 (q' : Fin 2 → ℝ) (t' : ℝ) :
    spacePartial (fun q s ↦ csPolarCoordX q s 1) 1 q' t' = Real.cos (q' 0) := by
  rw [spacePartial_def, show (fun v ↦ csPolarCoordX (Function.update q' 1 v) t' 1) = fun v ↦
    v * Real.cos (q' 0) from funext fun v ↦ by simp]
  exact (((hasDerivAt_id' (q' 1)).mul_const (Real.cos (q' 0))).deriv).trans (one_mul _)
private lemma csPolar_spT (k : Fin 2) (q' : Fin 2 → ℝ) (t' : ℝ) :
    spacePartial csPolarCoordT k q' t' = 0 := by rw [spacePartial_def]; simp

/-- Generator match (`varsym.tex:441`): `∂x/∂x' = y`, `∂y/∂x' = -x`, `∂t/∂x' = 0` (`c₂ = 1`). -/
theorem csPolarCoord_generators (lam m : ℝ) (q' : Fin 2 → ℝ) (t' : ℝ) :
    (fun i : Fin 2 ↦ spacePartial (fun q s ↦ csPolarCoordX q s i) 0 q' t') =
        csEta lam m 1 0 0 0 0 0 0 (csPolarCoordX q' t') (csPolarCoordT q' t') ∧
      spacePartial csPolarCoordT 0 q' t' =
        csZeta 0 (csPolarCoordX q' t') (csPolarCoordT q' t') := by
  refine ⟨funext fun i ↦ ?_, by rw [csPolar_spT, csZeta_apply]⟩
  fin_cases i <;> dsimp <;> [rw [csPolar_sp00]; rw [csPolar_sp10]] <;> simp

/-- Polar-transformed Chern–Simons Lagrangian (`varsym.tex:449`). -/
noncomputable def csPolarLagrangian (lam m : ℝ) (J' : Fin 3 → Fin 2 → ℝ) (_ : ℝ) : ℝ :=
  (lam / 2) * (J' 1 0 ^ 3 * J' 0 1 ^ 2 + 2 * J' 1 0 * J' 1 1 ^ 2 + J' 2 0 * J' 1 1 * J' 0 1 -
    J' 1 0 * J' 2 1 * J' 0 1) + (m / 2) * (J' 1 1 ^ 2 + J' 1 0 ^ 2 * J' 0 1 ^ 2)
/-- Definitional unfolding of `csPolarLagrangian`. -/
theorem csPolarLagrangian_def (lam m : ℝ) : csPolarLagrangian lam m = fun J' _ ↦
    (lam / 2) * (J' 1 0 ^ 3 * J' 0 1 ^ 2 + 2 * J' 1 0 * J' 1 1 ^ 2 + J' 2 0 * J' 1 1 * J' 0 1 -
      J' 1 0 * J' 2 1 * J' 0 1) + (m / 2) * (J' 1 1 ^ 2 + J' 1 0 ^ 2 * J' 0 1 ^ 2) := (rfl)
/-- Pointwise evaluation of `csPolarLagrangian`. -/
@[simp] theorem csPolarLagrangian_apply (lam m : ℝ) (J' : Fin 3 → Fin 2 → ℝ) (t' : ℝ) :
    csPolarLagrangian lam m J' t' = (lam / 2) * (J' 1 0 ^ 3 * J' 0 1 ^ 2 +
      2 * J' 1 0 * J' 1 1 ^ 2 + J' 2 0 * J' 1 1 * J' 0 1 - J' 1 0 * J' 2 1 * J' 0 1) +
      (m / 2) * (J' 1 1 ^ 2 + J' 1 0 ^ 2 * J' 0 1 ^ 2) := (rfl)
/-- Smoothness of `Function.uncurry (csPolarLagrangian lam m)`. -/
theorem contDiff_csPolarLagrangian (lam m : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (csPolarLagrangian lam m)) := by
  simp only [Function.uncurry_def, csPolarLagrangian_def]; fun_prop

private lemma red2_jp_cubic {lam m : ℝ} {J' : Fin 3 → Fin 2 → ℝ} {k : Fin 3} {i : Fin 2}
    {t' : ℝ} (a b c d : ℝ)
    (h : ∀ u, csPolarLagrangian lam m (patchJet J' k i u) t' =
      a * u ^ 3 + b * u ^ 2 + c * u + d) :
    jetPartial (csPolarLagrangian lam m) k i J' t' =
      3 * a * J' k i ^ 2 + 2 * b * J' k i + c := by
  rw [jetPartial_def, funext h]
  exact ((((((hasDerivAt_pow 3 (J' k i)).const_mul a).fun_add
    ((hasDerivAt_pow 2 (J' k i)).const_mul b)).fun_add
    ((hasDerivAt_id' (J' k i)).const_mul c)).add_const d).congr_deriv (by ring)).deriv

/-- `x'`-position jet partial of `csPolarLagrangian` vanishes (`x'` is cyclic). -/
@[simp] theorem jetPartial_csPolarLagrangian_zero_zero (lam m : ℝ) (J' : Fin 3 → Fin 2 → ℝ)
    (t' : ℝ) : jetPartial (csPolarLagrangian lam m) 0 0 J' t' = 0 := by
  rw [jetPartial_def, csPolarLagrangian_def]; simp [patchJet_apply]
/-- `y'`-position jet partial of `csPolarLagrangian`. -/
@[simp] theorem jetPartial_csPolarLagrangian_zero_one (lam m : ℝ) (J' : Fin 3 → Fin 2 → ℝ)
    (t' : ℝ) : jetPartial (csPolarLagrangian lam m) 0 1 J' t' =
      lam * (J' 1 0 ^ 3 * J' 0 1) + (lam / 2) * (J' 2 0 * J' 1 1 - J' 1 0 * J' 2 1) +
        m * (J' 1 0 ^ 2 * J' 0 1) :=
  (red2_jp_cubic 0 ((lam / 2) * J' 1 0 ^ 3 + (m / 2) * J' 1 0 ^ 2)
    ((lam / 2) * (J' 2 0 * J' 1 1 - J' 1 0 * J' 2 1))
    ((lam / 2) * (2 * J' 1 0 * J' 1 1 ^ 2) + (m / 2) * J' 1 1 ^ 2) fun _ ↦ by
      simp [patchJet_apply]; ring).trans (by ring)
/-- `x'`-velocity jet partial of `csPolarLagrangian`. -/
@[simp] theorem jetPartial_csPolarLagrangian_one_zero (lam m : ℝ) (J' : Fin 3 → Fin 2 → ℝ)
    (t' : ℝ) : jetPartial (csPolarLagrangian lam m) 1 0 J' t' =
      (lam / 2) * (3 * J' 1 0 ^ 2 * J' 0 1 ^ 2 + 2 * J' 1 1 ^ 2 - J' 2 1 * J' 0 1) +
        m * J' 1 0 * J' 0 1 ^ 2 :=
  (red2_jp_cubic ((lam / 2) * J' 0 1 ^ 2) ((m / 2) * J' 0 1 ^ 2)
    ((lam / 2) * (2 * J' 1 1 ^ 2 - J' 2 1 * J' 0 1))
    ((lam / 2) * (J' 2 0 * J' 1 1 * J' 0 1) + (m / 2) * J' 1 1 ^ 2) fun _ ↦ by
      simp [patchJet_apply]; ring).trans (by ring)
/-- `y'`-velocity jet partial of `csPolarLagrangian`. -/
@[simp] theorem jetPartial_csPolarLagrangian_one_one (lam m : ℝ) (J' : Fin 3 → Fin 2 → ℝ)
    (t' : ℝ) : jetPartial (csPolarLagrangian lam m) 1 1 J' t' =
      (lam / 2) * (4 * J' 1 0 * J' 1 1 + J' 2 0 * J' 0 1) + m * J' 1 1 :=
  (red2_jp_cubic 0 (lam * J' 1 0 + m / 2) ((lam / 2) * (J' 2 0 * J' 0 1))
    ((lam / 2) * (J' 1 0 ^ 3 * J' 0 1 ^ 2 - J' 1 0 * J' 2 1 * J' 0 1) +
      (m / 2) * (J' 1 0 ^ 2 * J' 0 1 ^ 2)) fun _ ↦ by
      simp [patchJet_apply]; ring).trans (by ring)
/-- `x'`-acceleration jet partial of `csPolarLagrangian`. -/
@[simp] theorem jetPartial_csPolarLagrangian_two_zero (lam m : ℝ) (J' : Fin 3 → Fin 2 → ℝ)
    (t' : ℝ) : jetPartial (csPolarLagrangian lam m) 2 0 J' t' =
      (lam / 2) * (J' 1 1 * J' 0 1) :=
  (red2_jp_cubic 0 0 ((lam / 2) * (J' 1 1 * J' 0 1))
    ((lam / 2) * (J' 1 0 ^ 3 * J' 0 1 ^ 2 + 2 * J' 1 0 * J' 1 1 ^ 2 - J' 1 0 * J' 2 1 * J' 0 1) +
      (m / 2) * (J' 1 1 ^ 2 + J' 1 0 ^ 2 * J' 0 1 ^ 2)) fun _ ↦ by
      simp [patchJet_apply]; ring).trans (by ring)
/-- `y'`-acceleration jet partial of `csPolarLagrangian`. -/
@[simp] theorem jetPartial_csPolarLagrangian_two_one (lam m : ℝ) (J' : Fin 3 → Fin 2 → ℝ)
    (t' : ℝ) : jetPartial (csPolarLagrangian lam m) 2 1 J' t' =
      -(lam / 2) * (J' 1 0 * J' 0 1) :=
  (red2_jp_cubic 0 0 (-(lam / 2) * (J' 1 0 * J' 0 1))
    ((lam / 2) * (J' 1 0 ^ 3 * J' 0 1 ^ 2 + 2 * J' 1 0 * J' 1 1 ^ 2 + J' 2 0 * J' 1 1 * J' 0 1) +
      (m / 2) * (J' 1 1 ^ 2 + J' 1 0 ^ 2 * J' 0 1 ^ 2)) fun _ ↦ by
      simp [patchJet_apply]; ring).trans (by ring)
/-- Time partial of `csPolarLagrangian` vanishes. -/
@[simp] theorem timePartial_csPolarLagrangian (lam m : ℝ) (J' : Fin 3 → Fin 2 → ℝ) (t' : ℝ) :
    timePartial (csPolarLagrangian lam m) J' t' = 0 := by
  rw [timePartial_def, csPolarLagrangian_def]; simp

private lemma csPolar_td (q' v' : Fin 2 → ℝ) (u : ℝ) :
    coordTimeDeriv csPolarCoordT q' v' u = 1 := by
  rw [coordTimeDeriv_def, Fin.sum_univ_two, csPolar_spT, csPolar_spT]; simp
private lemma csPolar_vel0 (K : Fin 2 → Fin 2 → ℝ) (u : ℝ) :
    coordVel1 csPolarCoordX csPolarCoordT K u 0 =
      K 0 1 * Real.cos (K 0 0) * K 1 0 + Real.sin (K 0 0) * K 1 1 := by
  rw [coordVel1_apply, coordSpaceDeriv_eq_coordTimeDeriv, coordTimeDeriv_def, Fin.sum_univ_two,
    csPolar_sp00, csPolar_sp01, csPolar_td]; simp
private lemma csPolar_vel1 (K : Fin 2 → Fin 2 → ℝ) (u : ℝ) :
    coordVel1 csPolarCoordX csPolarCoordT K u 1 =
      -K 0 1 * Real.sin (K 0 0) * K 1 0 + Real.cos (K 0 0) * K 1 1 := by
  rw [coordVel1_apply, coordSpaceDeriv_eq_coordTimeDeriv, coordTimeDeriv_def, Fin.sum_univ_two,
    csPolar_sp10, csPolar_sp11, csPolar_td]; simp
private lemma csPolar_acc0 (J' : Fin 3 → Fin 2 → ℝ) (t' : ℝ) :
    coordAcc csPolarCoordX csPolarCoordT J' t' 0 =
      (J' 2 1 - J' 0 1 * J' 1 0 ^ 2) * Real.sin (J' 0 0) +
        (J' 0 1 * J' 2 0 + 2 * J' 1 0 * J' 1 1) * Real.cos (J' 0 0) := by
  let V : (Fin 2 → Fin 2 → ℝ) → ℝ → ℝ := fun K u ↦ coordVel1 csPolarCoordX csPolarCoordT K u 0
  have hV K u : V K u = K 0 1 * Real.cos (K 0 0) * K 1 0 + Real.sin (K 0 0) * K 1 1 :=
    csPolar_vel0 K u
  have hT K u : timePartial V K u = 0 := by rw [timePartial_def, funext (hV K)]; simp
  have jp00 K u : jetPartial V 0 0 K u =
      -K 0 1 * Real.sin (K 0 0) * K 1 0 + Real.cos (K 0 0) * K 1 1 := by
    rw [jetPartial_def, show (fun v ↦ V (patchJet K 0 0 v) u) = fun v ↦
      K 0 1 * Real.cos v * K 1 0 + Real.sin v * K 1 1 from funext fun v ↦ by
        rw [hV]; simp [patchJet_apply]]
    exact (((((Real.hasDerivAt_cos _).const_mul _).mul_const _).fun_add
      ((Real.hasDerivAt_sin _).mul_const _)).congr_deriv (by ring)).deriv
  have jp01 K u : jetPartial V 0 1 K u = Real.cos (K 0 0) * K 1 0 := by
    rw [jetPartial_def, show (fun v ↦ V (patchJet K 0 1 v) u) = fun v ↦
      v * Real.cos (K 0 0) * K 1 0 + Real.sin (K 0 0) * K 1 1 from funext fun v ↦ by
        rw [hV]; simp [patchJet_apply]]
    exact (((((hasDerivAt_id' _).mul_const _).mul_const _).add_const _).congr_deriv (by ring)).deriv
  have jp10 K u : jetPartial V 1 0 K u = K 0 1 * Real.cos (K 0 0) := by
    rw [jetPartial_def, show (fun v ↦ V (patchJet K 1 0 v) u) = fun v ↦
      K 0 1 * Real.cos (K 0 0) * v + Real.sin (K 0 0) * K 1 1 from funext fun v ↦ by
        rw [hV]; simp [patchJet_apply]]
    exact ((((hasDerivAt_id' _).const_mul _).add_const _).congr_deriv (by ring)).deriv
  have jp11 K u : jetPartial V 1 1 K u = Real.sin (K 0 0) := by
    rw [jetPartial_def, show (fun v ↦ V (patchJet K 1 1 v) u) = fun v ↦
      K 0 1 * Real.cos (K 0 0) * K 1 0 + Real.sin (K 0 0) * v from funext fun v ↦ by
        rw [hV]; simp [patchJet_apply]]
    exact ((((hasDerivAt_id' _).const_mul _).const_add _).congr_deriv (by ring)).deriv
  rw [coordAcc_apply, csPolar_td, div_one, totalDeriv1_def, Fin.sum_univ_two, Fin.sum_univ_two]
  change timePartial V _ _ + (jetPartial V 0 0 _ _ * _ + jetPartial V 0 1 _ _ * _) +
    (jetPartial V 1 0 _ _ * _ + jetPartial V 1 1 _ _ * _) = _
  rw [hT, jp00, jp01, jp10, jp11]; simp [jetTrunc_apply]; ring
private lemma csPolar_acc1 (J' : Fin 3 → Fin 2 → ℝ) (t' : ℝ) :
    coordAcc csPolarCoordX csPolarCoordT J' t' 1 =
      (J' 2 1 - J' 0 1 * J' 1 0 ^ 2) * Real.cos (J' 0 0) -
        (J' 0 1 * J' 2 0 + 2 * J' 1 0 * J' 1 1) * Real.sin (J' 0 0) := by
  let V : (Fin 2 → Fin 2 → ℝ) → ℝ → ℝ := fun K u ↦ coordVel1 csPolarCoordX csPolarCoordT K u 1
  have hV K u : V K u = -K 0 1 * Real.sin (K 0 0) * K 1 0 + Real.cos (K 0 0) * K 1 1 :=
    csPolar_vel1 K u
  have hT K u : timePartial V K u = 0 := by rw [timePartial_def, funext (hV K)]; simp
  have jp00 K u : jetPartial V 0 0 K u =
      -K 0 1 * Real.cos (K 0 0) * K 1 0 - Real.sin (K 0 0) * K 1 1 := by
    rw [jetPartial_def, show (fun v ↦ V (patchJet K 0 0 v) u) = fun v ↦
      -K 0 1 * Real.sin v * K 1 0 + Real.cos v * K 1 1 from funext fun v ↦ by
        rw [hV]; simp [patchJet_apply]]
    exact (((((Real.hasDerivAt_sin _).const_mul _).mul_const _).fun_add
      ((Real.hasDerivAt_cos _).mul_const _)).congr_deriv (by ring)).deriv
  have jp01 K u : jetPartial V 0 1 K u = -Real.sin (K 0 0) * K 1 0 := by
    rw [jetPartial_def, show (fun v ↦ V (patchJet K 0 1 v) u) = fun v ↦
      -v * Real.sin (K 0 0) * K 1 0 + Real.cos (K 0 0) * K 1 1 from funext fun v ↦ by
        rw [hV]; simp [patchJet_apply]]
    exact ((((((hasDerivAt_id' _).neg).mul_const _).mul_const _).add_const _).congr_deriv
      (by ring)).deriv
  have jp10 K u : jetPartial V 1 0 K u = -K 0 1 * Real.sin (K 0 0) := by
    rw [jetPartial_def, show (fun v ↦ V (patchJet K 1 0 v) u) = fun v ↦
      -K 0 1 * Real.sin (K 0 0) * v + Real.cos (K 0 0) * K 1 1 from funext fun v ↦ by
        rw [hV]; simp [patchJet_apply]]
    exact ((((hasDerivAt_id' _).const_mul _).add_const _).congr_deriv (by ring)).deriv
  have jp11 K u : jetPartial V 1 1 K u = Real.cos (K 0 0) := by
    rw [jetPartial_def, show (fun v ↦ V (patchJet K 1 1 v) u) = fun v ↦
      -K 0 1 * Real.sin (K 0 0) * K 1 0 + Real.cos (K 0 0) * v from funext fun v ↦ by
        rw [hV]; simp [patchJet_apply]]
    exact ((((hasDerivAt_id' _).const_mul _).const_add _).congr_deriv (by ring)).deriv
  rw [coordAcc_apply, csPolar_td, div_one, totalDeriv1_def, Fin.sum_univ_two, Fin.sum_univ_two]
  change timePartial V _ _ + (jetPartial V 0 0 _ _ * _ + jetPartial V 0 1 _ _ * _) +
    (jetPartial V 1 0 _ _ * _ + jetPartial V 1 1 _ _ * _) = _
  rw [hT, jp00, jp01, jp10, jp11]; simp [jetTrunc_apply]; ring

/-- Polar Lagrangian `csPolarLagrangian` equals `transformedLagrangian2 (csLagrangian lam m)` under
polar coordinates `(csPolarCoordX, csPolarCoordT)`. -/
theorem csPolarLagrangian_eq_transformed (lam m : ℝ) (J' : Fin 3 → Fin 2 → ℝ) (t' : ℝ) :
    csPolarLagrangian lam m J' t' =
      transformedLagrangian2 (csLagrangian lam m) csPolarCoordX csPolarCoordT J' t' := by
  rw [transformedLagrangian2_def, csLagrangian_apply, coordJet2_one, coordJet2_two, csPolar_td,
    mul_one, csPolar_vel0, csPolar_vel1, csPolar_acc0, csPolar_acc1, csPolarLagrangian_apply]
  simp only [jetTrunc_apply, Fin.castSucc_zero, Fin.castSucc_one]
  linear_combination ((lam / 2) * (J' 1 0 ^ 3 * J' 0 1 ^ 2 + 2 * J' 1 0 * J' 1 1 ^ 2 +
    J' 2 0 * J' 1 1 * J' 0 1 - J' 1 0 * J' 2 1 * J' 0 1) +
    (m / 2) * (J' 1 1 ^ 2 + J' 1 0 ^ 2 * J' 0 1 ^ 2)) * (Real.sin_sq_add_cos_sq (J' 0 0)).symm

/-- Cyclic coordinate property: `x'` is cyclic in `csPolarLagrangian`. -/
theorem isCyclicCoord2_csPolarLagrangian (lam m : ℝ) :
    IsCyclicCoord2 (csPolarLagrangian lam m) 0 :=
  (isCyclicCoord2_iff _ _).mpr (jetPartial_csPolarLagrangian_zero_zero lam m)

/-- Explicit polar conjugate momentum of `csPolarLagrangian` along `x'` (recovering `I₂` at
`varsym.tex:455–457`): `(λ/2)(3 x'̇² y'² + y'̇² - 2 y' y'̈) + m x'̇ y'²`. -/
theorem csPolarMomentum_eq (lam m : ℝ) {x' y' : ℝ → ℝ} {t' : ℝ} (hy' : ContDiffAt ℝ 2 y' t') :
    conjugateMomentum2 (csPolarLagrangian lam m) (curve2D x' y') t' 0 =
      (lam / 2) * (3 * deriv x' t' ^ 2 * y' t' ^ 2 + deriv y' t' ^ 2 -
        2 * y' t' * iteratedDeriv 2 y' t') + m * deriv x' t' * y' t' ^ 2 := by
  rw [conjugateMomentum2_def, jetPartial_csPolarLagrangian_one_zero,
    show (fun s ↦ jetPartial (csPolarLagrangian lam m) 2 0 (jetVec 2 (curve2D x' y') s) s) =
      fun s ↦ (lam / 2) * (deriv y' s * y' s) from funext fun s ↦ by
        simp [jetVec_apply, curve2D_apply_one, iteratedDeriv_one],
    (((red2_hd_deriv hy' le_rfl).fun_mul ((hy'.of_le one_le_two).differentiableAt
      one_ne_zero).hasDerivAt).const_mul (lam / 2)).deriv]
  simp only [jetVec_apply, Fin.val_zero, Fin.val_one, Fin.val_two, iteratedDeriv_zero,
    iteratedDeriv_one, curve2D_apply_zero, curve2D_apply_one]; ring

/-- Direct identification of polar conjugate momentum with the angular momentum integral `I₂`
(`varsym.tex:457`) along any `C²` curve `(x', y')`. -/
theorem csPolarMomentum_eq_csIntegral2 (lam m : ℝ) {x' y' : ℝ → ℝ} {t' : ℝ}
    (hx' : ContDiffAt ℝ 2 x' t') (hy' : ContDiffAt ℝ 2 y' t') :
    conjugateMomentum2 (csPolarLagrangian lam m) (curve2D x' y') t' 0 =
      csIntegral2 lam m (fun s ↦ y' s * Real.sin (x' s)) (fun s ↦ y' s * Real.cos (x' s)) t' := by
  obtain ⟨hdx, hdy, hddx, hddy⟩ := red2_polar_derivs hx' hy'
  rw [csPolarMomentum_eq lam m hy', csIntegral2_apply, hdx, hdy, hddx, hddy]
  linear_combination ((lam / 2) * (3 * deriv x' t' ^ 2 * y' t' ^ 2 + deriv y' t' ^ 2 -
    2 * y' t' * iteratedDeriv 2 y' t') + m * deriv x' t' * y' t' ^ 2) *
    (Real.sin_sq_add_cos_sq (x' t')).symm

/-- Bridge via `conjugateMomentum2_transformed_eq_conservedCharge2` (`CyclicMomentum`):
polar conjugate momentum equals the Rund–Trautman charge `conservedCharge2` of rotation
(`c₂ = 1`) on `C³` curves. -/
theorem csPolarMomentum_eq_conservedCharge2_transformed (lam m : ℝ) {x' y' : ℝ → ℝ} {t' : ℝ}
    (hx' : ContDiffAt ℝ 3 x' t') (hy' : ContDiffAt ℝ 3 y' t') :
    conjugateMomentum2 (csPolarLagrangian lam m) (curve2D x' y') t' 0 =
      conservedCharge2 (csLagrangian lam m) (csEta lam m 1 0 0 0 0 0 0) (csZeta 0) (fun _ _ ↦ 0)
        (curve2D (fun s ↦ y' s * Real.sin (x' s)) (fun s ↦ y' s * Real.cos (x' s))) t' := by
  have hL_eq : csPolarLagrangian lam m =
      transformedLagrangian2 (csLagrangian lam m) csPolarCoordX csPolarCoordT :=
    funext₂ (csPolarLagrangian_eq_transformed lam m)
  rw [hL_eq]
  have hcomp_eq : ∀ r, curve2D (fun s ↦ y' s * Real.sin (x' s)) (fun s ↦ y' s * Real.cos (x' s))
      (csPolarCoordT (curve2D x' y' r) r) = csPolarCoordX (curve2D x' y' r) r := fun r ↦ by
    ext i; fin_cases i <;> simp [csPolarCoordX, csPolarCoordT, curve2D_apply_zero,
      curve2D_apply_one]
  have hcm := conjugateMomentum2_transformed_eq_conservedCharge2 (L := csLagrangian lam m)
    (x_tr := csPolarCoordX) (t_tr := csPolarCoordT) (η := csEta lam m 1 0 0 0 0 0 0)
    (ζ := csZeta 0) (x' := curve2D x' y')
    (x := curve2D (fun s ↦ y' s * Real.sin (x' s)) (fun s ↦ y' s * Real.cos (x' s))) (u := t') 0
    (contDiff_csPolarCoordX.contDiffAt.of_le le_top)
    (contDiff_csPolarCoordT.contDiffAt.of_le le_top) (contDiffAt_curve2D hx' hy')
    (by rw [csPolar_td]; exact one_ne_zero)
    (Eventually.of_forall hcomp_eq)
    ((contDiff_csLagrangian lam m).contDiffAt.of_le le_top)
    (Eventually.of_forall fun r ↦ by
      rw [hcomp_eq r]; exact (csPolarCoord_generators lam m (curve2D x' y' r) r).1.symm)
    (Eventually.of_forall fun r ↦ by
      rw [hcomp_eq r]; exact (csPolarCoord_generators lam m (curve2D x' y' r) r).2.symm)
  simpa only [csPolarCoordT_apply] using hcm

/-- Conservation of polar conjugate momentum along any `C⁴` polar Euler–Lagrange solution. -/
theorem csPolarMomentum_const (lam m : ℝ) {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    {x' y' : ℝ → ℝ} (hEL : IsEulerLagrange2On (csPolarLagrangian lam m) I (curve2D x' y'))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    conjugateMomentum2 (csPolarLagrangian lam m) (curve2D x' y') t₁ 0 =
      conjugateMomentum2 (csPolarLagrangian lam m) (curve2D x' y') t₂ 0 :=
  conjugateMomentum2_const_of_cyclic hI hIc hEL 0 (isCyclicCoord2_csPolarLagrangian lam m)
    (fun _ _ ↦ (contDiff_csPolarLagrangian lam m).contDiffAt.of_le le_top) ht₁ ht₂

end PolarReduction

/-! ### 3. Joint Non-Vacuity Witness -/
section NonVacuity

/-- **Joint non-vacuity witness** (`lam = 1, m = 1`):
1. `x(t) = 2 cos t + sin t + t + 1`, `y(t) = 2 sin t - cos t + 3 t + 3` solves the Cartesian E–L
   equations, satisfies the 8-parameter symmetry condition, and makes all eight integrals `I₁..I₈`
   equal to nonzero constants `(-5/2, 15/2, -2, 1, 2, 1, -4, 3)`.
2. Polar trajectory `(x'_p(t) = -t, y'_p(t) = 1)` solves the polar E–L equations, pushes forward to
   `(-sin t, cos t)` solving the Cartesian E–L equations, and satisfies `p'_0 = I₂ = 1/2 ≠ 0`. -/
theorem cs_nonvacuity_witness :
    let x : ℝ → ℝ := fun t ↦ 2 * Real.cos t + Real.sin t + t + 1
    let y : ℝ → ℝ := fun t ↦ 2 * Real.sin t - Real.cos t + 3 * t + 3
    let x'_p : ℝ → ℝ := fun t ↦ -t
    let y'_p : ℝ → ℝ := fun _ ↦ 1
    IsEulerLagrange2On (csLagrangian 1 1) Set.univ (curve2D x y) ∧
      VariationalSymmetryCond2 (csLagrangian 1 1) (csEta 1 1 1 1 1 1 1 1 1) (csZeta 1)
        (fun J t ↦ csGauge 1 1 1 1 1 1 J t + 1) Set.univ (curve2D x y) ∧
      (∀ t : ℝ, csIntegral1 1 1 x y t = -(5 / 2) ∧ csIntegral2 1 1 x y t = 15 / 2 ∧
        csIntegral3 1 1 x y t = -2 ∧ csIntegral4 1 1 x y t = 1 ∧
        csIntegral5 1 1 x y t = 2 ∧ csIntegral6 1 1 x y t = 1 ∧
        csIntegral7 1 1 x y t = -4 ∧ csIntegral8 1 1 x y t = 3) ∧
      IsEulerLagrange2On (csPolarLagrangian 1 1) Set.univ (curve2D x'_p y'_p) ∧
      IsEulerLagrange2On (csLagrangian 1 1) Set.univ
        (curve2D (fun t ↦ y'_p t * Real.sin (x'_p t)) (fun t ↦ y'_p t * Real.cos (x'_p t))) ∧
      ∀ t : ℝ, conjugateMomentum2 (csPolarLagrangian 1 1) (curve2D x'_p y'_p) t 0 = 1 / 2 ∧
        csIntegral2 1 1 (fun s ↦ y'_p s * Real.sin (x'_p s))
          (fun s ↦ y'_p s * Real.cos (x'_p s)) t = 1 / 2 := by
  intro x y x'_p y'_p
  obtain ⟨hx1, hx2, hx3⟩ := red2_lin_derivs 2 1 1 1
  obtain ⟨hy1, hy2, hy3⟩ := red2_lin_derivs (-1) 2 3 3
  have hx_eq : (fun s ↦ 2 * Real.cos s + 1 * Real.sin s + 1 * s + 1) = x := by ext; simp [x]
  have hy_eq : (fun s ↦ -1 * Real.cos s + 2 * Real.sin s + 3 * s + 3) = y := by
    ext; simp [y]; ring
  rw [hx_eq] at hx1 hx2 hx3; rw [hy_eq] at hy1 hy2 hy3
  have hx_cd t : ContDiffAt ℝ 4 x t := by dsimp [x]; fun_prop
  have hy_cd t : ContDiffAt ℝ 4 y t := by dsimp [y]; fun_prop
  have hEL : IsEulerLagrange2On (csLagrangian 1 1) Set.univ (curve2D x y) :=
    (isEulerLagrange2On_csLagrangian_iff 1 1 Set.univ x y).mpr
      ⟨fun t _ ↦ ⟨hx_cd t, hy_cd t⟩, fun t _ ↦ by rw [hx2, hx3, hy2, hy3]; constructor <;> ring⟩
  have hSym := cs_variationalSymmetryCond2_family one_ne_zero 1 1 1 1 1 1 1 1 1 1 Set.univ
    (fun t _ ↦ (hx_cd t).of_le (by norm_num)) (fun t _ ↦ (hy_cd t).of_le (by norm_num))
  have hInt t : csIntegral1 1 1 x y t = -(5 / 2) ∧ csIntegral2 1 1 x y t = 15 / 2 ∧
      csIntegral3 1 1 x y t = -2 ∧ csIntegral4 1 1 x y t = 1 ∧
      csIntegral5 1 1 x y t = 2 ∧ csIntegral6 1 1 x y t = 1 ∧
      csIntegral7 1 1 x y t = -4 ∧ csIntegral8 1 1 x y t = 3 := by
    rw [csIntegral1_const one_ne_zero isOpen_univ convex_univ.isPreconnected hEL (mem_univ t)
        (mem_univ 0),
      csIntegral2_const one_ne_zero isOpen_univ convex_univ.isPreconnected hEL (mem_univ t)
        (mem_univ 0),
      csIntegral3_const one_ne_zero isOpen_univ convex_univ.isPreconnected hEL (mem_univ t)
        (mem_univ 0),
      csIntegral4_const one_ne_zero isOpen_univ convex_univ.isPreconnected hEL (mem_univ t)
        (mem_univ 0),
      csIntegral5_const one_ne_zero isOpen_univ convex_univ.isPreconnected hEL (mem_univ t)
        (mem_univ 0),
      csIntegral6_const one_ne_zero isOpen_univ convex_univ.isPreconnected hEL (mem_univ t)
        (mem_univ 0),
      csIntegral7_const one_ne_zero isOpen_univ convex_univ.isPreconnected hEL (mem_univ t)
        (mem_univ 0),
      csIntegral8_const one_ne_zero isOpen_univ convex_univ.isPreconnected hEL (mem_univ t)
        (mem_univ 0)]
    simp only [csIntegral1_apply, csIntegral2_apply, csIntegral3_apply, csIntegral4_apply,
      csIntegral5_apply, csIntegral6_apply, csIntegral7_apply, csIntegral8_apply, hx1, hx2, hy1,
      hy2]
    norm_num [x, y]
  have hx'p1 : deriv x'_p = fun _ ↦ -1 := funext fun t ↦ by
    simp [x'_p]
  have hx'p2 : iteratedDeriv 2 x'_p = fun _ ↦ 0 := funext fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hx'p1]; simp
  have hy'p1 : deriv y'_p = fun _ ↦ 0 := funext fun _ ↦ by simp [y'_p]
  have hy'p2 : iteratedDeriv 2 y'_p = fun _ ↦ 0 := funext fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hy'p1]; simp
  have hEL_p : IsEulerLagrange2On (csPolarLagrangian 1 1) Set.univ (curve2D x'_p y'_p) := by
    rw [isEulerLagrange2On_iff_high, isEulerLagrangeOn_iff]
    refine ⟨fun t _ ↦ contDiffAt_curve2D (by dsimp [x'_p]; fun_prop)
      (by dsimp [y'_p]; fun_prop), fun t _ i ↦ ?_⟩
    rw [← eulerLagrange2_eq_high, eulerLagrange2_def]
    fin_cases i <;> dsimp
    · rw [jetPartial_csPolarLagrangian_zero_zero, show (fun s ↦ jetPartial (csPolarLagrangian 1 1)
        1 0 (jetVec 2 (curve2D x'_p y'_p) s) s) = fun _ ↦ (1 / 2 : ℝ) from funext fun s ↦ by
          simp [jetVec_apply, curve2D_apply_one, iteratedDeriv_one, y'_p, hx'p1, hy'p1, hy'p2]
          ring,
        show (fun s ↦ jetPartial (csPolarLagrangian 1 1) 2 0 (jetVec 2 (curve2D x'_p y'_p) s) s) =
          fun _ ↦ (0 : ℝ) from funext fun s ↦ by
          simp [jetVec_apply, curve2D_apply_one, iteratedDeriv_one, hy'p1]]
      simp
    · rw [show jetPartial (csPolarLagrangian 1 1) 0 1 (jetVec 2 (curve2D x'_p y'_p) t) t = 0 by
          simp [jetVec_apply, curve2D_apply_one, iteratedDeriv_one, y'_p, hx'p1, hy'p1, hx'p2,
            hy'p2]; ring,
        show (fun s ↦ jetPartial (csPolarLagrangian 1 1) 1 1 (jetVec 2 (curve2D x'_p y'_p) s) s) =
          fun _ ↦ (0 : ℝ) from funext fun s ↦ by
          simp [jetVec_apply, curve2D_apply_one, iteratedDeriv_one, y'_p, hx'p1, hy'p1, hx'p2],
        show (fun s ↦ jetPartial (csPolarLagrangian 1 1) 2 1 (jetVec 2 (curve2D x'_p y'_p) s) s) =
          fun _ ↦ (1 / 2 : ℝ) from funext fun s ↦ by
          simp [jetVec_apply, curve2D_apply_one, iteratedDeriv_one, y'_p, hx'p1],
        deriv_const, iteratedDeriv_const]
      simp
  let xp : ℝ → ℝ := fun t ↦ y'_p t * Real.sin (x'_p t)
  let yp : ℝ → ℝ := fun t ↦ y'_p t * Real.cos (x'_p t)
  have hxp_eq : xp = fun t ↦ -Real.sin t := funext fun t ↦ by simp [xp, x'_p, y'_p]
  have hyp_eq : yp = Real.cos := funext fun t ↦ by simp [yp, x'_p, y'_p]
  obtain ⟨hdxp, hdxp2, hdxp3⟩ := red2_trig_derivs 1 (-1) 0
  obtain ⟨hdyp, hdyp2, hdyp3⟩ := red2_trig_derivs 1 0 1
  have hxp_sc : (fun s ↦ -1 * Real.sin (1 * s) + 0 * Real.cos (1 * s)) = xp := by
    rw [hxp_eq]; ext; simp
  have hyp_sc : (fun s ↦ 0 * Real.sin (1 * s) + 1 * Real.cos (1 * s)) = yp := by
    rw [hyp_eq]; ext; simp
  rw [hxp_sc] at hdxp hdxp2 hdxp3; rw [hyp_sc] at hdyp hdyp2 hdyp3
  have hEL_push : IsEulerLagrange2On (csLagrangian 1 1) Set.univ (curve2D xp yp) :=
    (isEulerLagrange2On_csLagrangian_iff 1 1 Set.univ xp yp).mpr
      ⟨fun t _ ↦ ⟨by dsimp [xp, x'_p, y'_p]; fun_prop, by dsimp [yp, x'_p, y'_p]; fun_prop⟩,
       fun t _ ↦ by rw [hdxp2, hdxp3, hdyp2, hdyp3]; constructor <;> ring⟩
  refine ⟨hEL, hSym, hInt, hEL_p, hEL_push, fun t ↦ ?_⟩
  have hm : conjugateMomentum2 (csPolarLagrangian 1 1) (curve2D x'_p y'_p) t 0 = 1 / 2 := by
    rw [csPolarMomentum_eq 1 1 (by dsimp [y'_p]; fun_prop), hx'p1, hy'p1, hy'p2]
    dsimp [y'_p]; ring
  refine ⟨hm, ?_⟩
  rw [← csPolarMomentum_eq_csIntegral2 1 1 (by dsimp [x'_p]; fun_prop)
    (by dsimp [y'_p]; fun_prop), hm]

end NonVacuity

end Papers.arxiv_2112_13440
