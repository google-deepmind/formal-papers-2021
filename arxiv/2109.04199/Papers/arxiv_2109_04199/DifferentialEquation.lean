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
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Third-Order Stolarsky ODE Classification and Second-Order Mean Asymptotics

This module establishes two analytical pillars used in the proof of the main theorem of
Zarif O. Ibragimov and Farrukh Mukhammadiev,
"On functions whose mean value abscissas are Stolarsky means of endpoints"
(`arXiv:2109.04199v2`):

1. **Complete solution space of the third-order Euler-type ODE** (`\eqref{simple.ODE}`, Section 2):
   On `(0, ∞)`, a `C^3` function `f` satisfying
   `iteratedDeriv 3 f t - ((α - 2) / t) * iteratedDeriv 2 f t = 0` for all `t > 0`
   (`IsStolarskyODESol α f`) has `iteratedDeriv 2 f t = A * t ^ (α - 2)` for some constant `A`,
   yielding:
   - `exists_eq_rpow_of_isStolarskyODESol` when `α ≠ 0` and `α ≠ 1`:
     `f x = c₁ * x ^ α + c₂ * x + c₃` on `(0, ∞)`;
   - `exists_eq_rpow_mul_log_of_isStolarskyODESol` when `α = 0` or `α = 1`:
     `f x = c₁ * x ^ α * Real.log x + c₂ * x + c₃` on `(0, ∞)`.

2. **Reduction of the Stolarsky mean-value FDE to the third-order ODE via `r → 0⁺` asymptotics**:
   Using direct second-order Taylor asymptotics of
   `M t (t + r) = t + r / 2 + ((α - 2) / (24 * t)) * r ^ 2 + o(r ^ 2)`
   for `r ↘ 0`, `isStolarskyODESol_of_mean_expansion` deduces `IsStolarskyODESol α f` cleanly for
   every `α ∈ ℝ` (including `α = 0, 1, 2`). The second-order right-limit expansion is proved
   uniformly for all three branches of the Stolarsky mean:
   - `tendsto_stolarskyMean_of_ne_zero_of_ne_one` (`α ≠ 0`, `α ≠ 1`);
   - `tendsto_stolarskyMean_zero` (`α = 0`);
   - `tendsto_stolarskyMean_one` (`α = 1`).

## Main declarations

- `IsStolarskyODESol`, `isStolarskyODESol_def`, `isStolarskyODESol_iff`
- `exists_iteratedDeriv_two_eq_mul_rpow`
- `exists_eq_rpow_of_isStolarskyODESol`
- `exists_eq_rpow_mul_log_of_isStolarskyODESol`
- `isStolarskyODESol_of_mean_expansion`
- `isStolarskyODESol_of_mean_expansion_eventually`
- `tendsto_stolarskyMean_of_ne_zero_of_ne_one`
- `tendsto_stolarskyMean_zero`
- `tendsto_stolarskyMean_one`
- `paper_eqn_func_1_counterexample`
- `paper_repaired_S_eq_zero_at_two`

## Source correspondence

- `\eqref{simple.ODE}` (`main.tex` line 381): `IsStolarskyODESol`
- Span classification (`main.tex` lines 385–396):
  `exists_eq_rpow_of_isStolarskyODESol`, `exists_eq_rpow_mul_log_of_isStolarskyODESol`
- Asymptotic limit to `\eqref{simple.ODE}` (`main.tex` lines 329–383):
  `isStolarskyODESol_of_mean_expansion` and the three `tendsto_stolarskyMean_*` theorems.
- Intermediate identity `\eqref{eqn.func.1}` and `S(r, t)` denominator (`main.tex` lines 329–378):
  `paper_eqn_func_1_counterexample`, `paper_repaired_S_eq_zero_at_two`.

## Formalization Notes

In `arXiv:2109.04199v2` (`main.tex`, Section 2, *Proof of Theorem 1*,
lines 329–378), the intermediate identity `\eqref{eqn.func.1}` and the accompanying definitions and
`o(1)` asymptotics of `S(r, t)` and `T(r, t)` contain sign and exponent discrepancies:
- `paper_eqn_func_1_counterexample` exhibits a genuine solution `f x = x ^ (3 : ℝ)` at `α = 3`,
  `t = 1`, `r = 1` (with `S(1, 1) = 22 ≠ 0`) where the printed left-hand side of
  `\eqref{eqn.func.1}` equals `3` while the printed right-hand side equals `41 / 33`.
- `paper_repaired_S_eq_zero_at_two` shows that even after reversing the sign of the second term in
  `S(r, t)` to match the stated `α * (α - 1) ^ 2 * (α - 2) / 12 * t ^ (2 * α - 5) + o(1)`
  expansion (line 365), the repaired denominator vanishes identically for all `r > 0`, `t > 0` when
  `α = 2` (which satisfies `α ∉ {0, 1}`).
- The main statements (Lemma 1, Theorem 1, and Corollary 2) remain completely valid;
  `isStolarskyODESol_of_mean_expansion` together with `tendsto_stolarskyMean_*` supplies a direct,
  division-free derivation of `\eqref{simple.ODE}` valid for every `α ∈ ℝ`.
-/

@[expose] public section

namespace Papers.arxiv_2109_04199

open scoped Topology
open Filter Set

/-! ### Part 1: Complete Solution Space of the Third-Order ODE -/

/-- A function `f : ℝ → ℝ` satisfies the third-order Euler-type ODE on `(0, ∞)` with parameter
`α : ℝ` if `f'''(t) - ((α - 2) / t) * f''(t) = 0` for all `t > 0`. -/
def IsStolarskyODESol (α : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ t > 0, iteratedDeriv 3 f t - (α - 2) / t * iteratedDeriv 2 f t = 0

/-- Definitional unfolding lemma for `IsStolarskyODESol`. -/
theorem isStolarskyODESol_def {α : ℝ} {f : ℝ → ℝ} :
    IsStolarskyODESol α f =
      (∀ t > 0, iteratedDeriv 3 f t - (α - 2) / t * iteratedDeriv 2 f t = 0) :=
  rfl

/-- Characterization of `IsStolarskyODESol`. -/
@[simp, grind =]
theorem isStolarskyODESol_iff {α : ℝ} {f : ℝ → ℝ} :
    IsStolarskyODESol α f ↔
      ∀ t > 0, iteratedDeriv 3 f t - (α - 2) / t * iteratedDeriv 2 f t = 0 :=
  Iff.rfl

private theorem contDiffAt_of_contDiffOn_Ioi {n : WithTop ℕ∞} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ n f (Set.Ioi 0)) {t : ℝ} (ht : 0 < t) :
    ContDiffAt ℝ n f t :=
  hf.contDiffAt (isOpen_Ioi.mem_nhds ht)

private theorem contDiffAt_deriv_of_contDiffAt {m : ℕ} {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ (m + 1 : ℕ) f t) : ContDiffAt ℝ m (deriv f) t :=
  hf.derivWithin (m := (m : WithTop ℕ∞)) le_rfl

private theorem eq_affine_of_iteratedDeriv_two_eq_zero {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (Set.Ioi 0))
    (hw2 : ∀ t > 0, iteratedDeriv 2 w t = 0) :
    ∃ c₂ c₃ : ℝ, ∀ x > 0, w x = c₂ * x + c₃ := by
  have hdiff_deriv : DifferentiableOn ℝ (deriv w) (Set.Ioi 0) := by
    intro t ht
    have hct : ContDiffAt ℝ 2 w t := contDiffAt_of_contDiffOn_Ioi hw ht
    have hct1 : ContDiffAt ℝ 1 (deriv w) t := contDiffAt_deriv_of_contDiffAt (m := 1) hct
    exact (hct1.differentiableAt one_ne_zero).differentiableWithinAt
  have hderiv_zero : Set.EqOn (deriv (deriv w)) 0 (Set.Ioi 0) := by
    intro t ht
    have h2 : iteratedDeriv 2 w t = 0 := hw2 t ht
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h2
    exact h2
  obtain ⟨c₂, hc₂⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    hdiff_deriv hderiv_zero
  have hdiff_w : DifferentiableOn ℝ (fun x ↦ w x - c₂ * x) (Set.Ioi 0) := by
    intro t ht
    have hct : ContDiffAt ℝ 2 w t := contDiffAt_of_contDiffOn_Ioi hw ht
    have hwt : DifferentiableAt ℝ w t := hct.differentiableAt (by norm_num)
    exact (hwt.sub (differentiableAt_id.const_mul c₂)).differentiableWithinAt
  have hderiv_w_zero : Set.EqOn (deriv (fun x ↦ w x - c₂ * x)) 0 (Set.Ioi 0) := by
    intro t ht
    have hct : ContDiffAt ℝ 2 w t := contDiffAt_of_contDiffOn_Ioi hw ht
    have hwt : DifferentiableAt ℝ w t := hct.differentiableAt (by norm_num)
    have hlin : HasDerivAt (fun x : ℝ ↦ c₂ * x) c₂ t := by
      simpa using (hasDerivAt_id t).const_mul c₂
    have hsub : HasDerivAt (fun x ↦ w x - c₂ * x) (deriv w t - c₂) t :=
      hwt.hasDerivAt.fun_sub hlin
    rw [hsub.deriv, hc₂ t ht, sub_self]
    rfl
  obtain ⟨c₃, hc₃⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    hdiff_w hderiv_w_zero
  refine ⟨c₂, c₃, fun x hx ↦ ?_⟩
  have h : w x - c₂ * x = c₃ := hc₃ x hx
  linarith

/-- For any `α : ℝ`, every `C^3` solution `f` of `IsStolarskyODESol α f` on `(0, ∞)` satisfies
`iteratedDeriv 2 f t = A * t ^ (α - 2)` on `(0, ∞)` for a constant `A : ℝ`. -/
theorem exists_iteratedDeriv_two_eq_mul_rpow {α : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioi 0)) (hode : IsStolarskyODESol α f) :
    ∃ A : ℝ, ∀ t > 0, iteratedDeriv 2 f t = A * t ^ (α - 2) := by
  let u : ℝ → ℝ := iteratedDeriv 2 f
  let g : ℝ → ℝ := fun t ↦ t ^ (2 - α) * u t
  have hdiff_u : ∀ t > 0, DifferentiableAt ℝ u t := by
    intro t ht
    have hct : ContDiffAt ℝ 3 f t := contDiffAt_of_contDiffOn_Ioi hf ht
    have hct1 : ContDiffAt ℝ 1 u t := by
      have h1 : ContDiffAt ℝ 2 (deriv f) t := contDiffAt_deriv_of_contDiffAt (m := 2) hct
      have h2 : ContDiffAt ℝ 1 (deriv (deriv f)) t := contDiffAt_deriv_of_contDiffAt (m := 1) h1
      simpa [u, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] using h2
    exact hct1.differentiableAt one_ne_zero
  have hhasDeriv_g : ∀ t > 0, HasDerivAt g 0 t := by
    intro t ht
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (2 - α)) ((2 - α) * t ^ (2 - α - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    have hu : HasDerivAt u (iteratedDeriv 3 f t) t := by
      simpa [u, show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ] using (hdiff_u t ht).hasDerivAt
    have hmul := hpow.mul hu
    convert hmul using 1
    have hode_t : iteratedDeriv 3 f t - (α - 2) / t * u t = 0 := hode t ht
    have hpow_eq : t ^ (2 - α - 1) = t ^ (2 - α) / t := by
      rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg_one, div_eq_mul_inv]
    rw [hpow_eq]
    have ht0 : t ≠ 0 := ht.ne'
    have h3 : iteratedDeriv 3 f t = (α - 2) / t * u t := sub_eq_zero.mp hode_t
    rw [h3]
    field_simp
    ring
  have hdiff_g : DifferentiableOn ℝ g (Set.Ioi 0) :=
    fun t ht ↦ (hhasDeriv_g t ht).differentiableAt.differentiableWithinAt
  have hderiv_g_zero : Set.EqOn (deriv g) 0 (Set.Ioi 0) :=
    fun t ht ↦ (hhasDeriv_g t ht).deriv
  obtain ⟨A, hA⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    hdiff_g hderiv_g_zero
  refine ⟨A, fun t ht ↦ ?_⟩
  have hg : t ^ (2 - α) * u t = A := hA t ht
  have hmul := congrArg (fun z ↦ t ^ (α - 2) * z) hg
  rw [← mul_assoc, ← Real.rpow_add ht, show (α - 2) + (2 - α) = 0 from by ring,
    Real.rpow_zero, one_mul] at hmul
  rw [mul_comm]
  exact hmul

/-- When `α ≠ 0` and `α ≠ 1`, every `C^3` solution `f` of `IsStolarskyODESol α f` on `(0, ∞)`
belongs to `span {1, x, x ^ α}` on `(0, ∞)`. -/
theorem exists_eq_rpow_of_isStolarskyODESol {α : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioi 0)) (hode : IsStolarskyODESol α f) :
    ∃ c₁ c₂ c₃ : ℝ, ∀ x > 0, f x = c₁ * x ^ α + c₂ * x + c₃ := by
  obtain ⟨A, hA⟩ := exists_iteratedDeriv_two_eq_mul_rpow hf hode
  let c₁ : ℝ := A / (α * (α - 1))
  let P : ℝ → ℝ := fun x ↦ c₁ * x ^ α
  have hP_cont : ContDiffOn ℝ 3 P (Set.Ioi 0) := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    exact (contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hx0)).contDiffWithinAt
  have hP2 : ∀ t > 0, iteratedDeriv 2 P t = A * t ^ (α - 2) := by
    intro t ht
    have h1 : ∀ y > 0, deriv P y = c₁ * α * y ^ (α - 1) := by
      intro y hy
      have hd : HasDerivAt P (c₁ * (α * y ^ (α - 1))) y :=
        (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).const_mul c₁
      rw [hd.deriv]
      ring
    have hev : deriv P =ᶠ[𝓝 t] fun y ↦ c₁ * α * y ^ (α - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with y hy using h1 y hy
    have hd2 : deriv (deriv P) t = deriv (fun y ↦ c₁ * α * y ^ (α - 1)) t := hev.deriv_eq
    have hd2' : HasDerivAt (fun y : ℝ ↦ c₁ * α * y ^ (α - 1))
        (c₁ * α * ((α - 1) * t ^ (α - 1 - 1))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul (c₁ * α)
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd2, hd2'.deriv]
    rw [show α - 1 - 1 = α - 2 from by ring]
    have hα1' : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
    dsimp only [c₁]
    field_simp
  let w : ℝ → ℝ := fun x ↦ f x - P x
  have hw_cont : ContDiffOn ℝ 2 w (Set.Ioi 0) :=
    (hf.sub hP_cont).of_le (by norm_num)
  have hw2 : ∀ t > 0, iteratedDeriv 2 w t = 0 := by
    intro t ht
    have hft : ContDiffAt ℝ 2 f t := (contDiffAt_of_contDiffOn_Ioi hf ht).of_le (by norm_num)
    have hPt : ContDiffAt ℝ 2 P t := (contDiffAt_of_contDiffOn_Ioi hP_cont ht).of_le (by norm_num)
    change iteratedDeriv 2 (f - P) t = 0
    rw [iteratedDeriv_sub hft hPt, hA t ht, hP2 t ht, sub_self]
  obtain ⟨c₂, c₃, hw_eq⟩ := eq_affine_of_iteratedDeriv_two_eq_zero hw_cont hw2
  refine ⟨c₁, c₂, c₃, fun x hx ↦ ?_⟩
  have h := hw_eq x hx
  dsimp only [w, P] at h
  linarith

/-- When `α = 0` or `α = 1`, every `C^3` solution `f` of `IsStolarskyODESol α f` on `(0, ∞)`
belongs to `span {1, x, x ^ α * Real.log x}` on `(0, ∞)`. -/
theorem exists_eq_rpow_mul_log_of_isStolarskyODESol {α : ℝ} (hα : α = 0 ∨ α = 1) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioi 0)) (hode : IsStolarskyODESol α f) :
    ∃ c₁ c₂ c₃ : ℝ, ∀ x > 0, f x = c₁ * x ^ α * Real.log x + c₂ * x + c₃ := by
  obtain ⟨A, hA⟩ := exists_iteratedDeriv_two_eq_mul_rpow hf hode
  rcases hα with rfl | rfl
  · let P : ℝ → ℝ := fun x ↦ (-A) * Real.log x
    have hP_cont : ContDiffOn ℝ 3 P (Set.Ioi 0) := by
      intro x hx
      exact (contDiffAt_const.mul (contDiffAt_id.log hx.ne')).contDiffWithinAt
    have hP2 : ∀ t > 0, iteratedDeriv 2 P t = A * t ^ ((0 : ℝ) - 2) := by
      intro t ht
      have h1 : ∀ y > 0, deriv P y = (-A) * y⁻¹ := by
        intro y hy
        exact ((Real.hasDerivAt_log hy.ne').const_mul (-A)).deriv
      have hev : deriv P =ᶠ[𝓝 t] fun y ↦ (-A) * y⁻¹ := by
        filter_upwards [isOpen_Ioi.mem_nhds ht] with y hy using h1 y hy
      have hd2 : deriv (deriv P) t = deriv (fun y ↦ (-A) * y⁻¹) t := hev.deriv_eq
      have hd2' : HasDerivAt (fun y : ℝ ↦ (-A) * y⁻¹) ((-A) * (-(t ^ 2)⁻¹)) t :=
        (hasDerivAt_inv ht.ne').const_mul (-A)
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd2, hd2'.deriv]
      rw [show (0 : ℝ) - 2 = -2 from by ring, Real.rpow_neg ht.le,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast]
      ring
    let w : ℝ → ℝ := fun x ↦ f x - P x
    have hw_cont : ContDiffOn ℝ 2 w (Set.Ioi 0) := (hf.sub hP_cont).of_le (by norm_num)
    have hw2 : ∀ t > 0, iteratedDeriv 2 w t = 0 := by
      intro t ht
      have hft : ContDiffAt ℝ 2 f t := (contDiffAt_of_contDiffOn_Ioi hf ht).of_le (by norm_num)
      have hPt : ContDiffAt ℝ 2 P t := (contDiffAt_of_contDiffOn_Ioi hP_cont ht).of_le (by norm_num)
      change iteratedDeriv 2 (f - P) t = 0
      rw [iteratedDeriv_sub hft hPt, hA t ht, hP2 t ht, sub_self]
    obtain ⟨c₂, c₃, hw_eq⟩ := eq_affine_of_iteratedDeriv_two_eq_zero hw_cont hw2
    refine ⟨-A, c₂, c₃, fun x hx ↦ ?_⟩
    have h := hw_eq x hx
    dsimp only [w, P] at h
    rw [Real.rpow_zero, mul_one]
    linarith
  · let P : ℝ → ℝ := fun x ↦ A * x * Real.log x
    have hP_cont : ContDiffOn ℝ 3 P (Set.Ioi 0) := by
      intro x hx
      exact ((contDiffAt_const.mul contDiffAt_id).mul
        (contDiffAt_id.log hx.ne')).contDiffWithinAt
    have hP2 : ∀ t > 0, iteratedDeriv 2 P t = A * t ^ ((1 : ℝ) - 2) := by
      intro t ht
      have h1 : ∀ y > 0, deriv P y = A * Real.log y + A := by
        intro y hy
        have hmul : HasDerivAt (fun z ↦ A * z * Real.log z)
            (A * 1 * Real.log y + (A * y) * y⁻¹) y :=
          ((hasDerivAt_id y).const_mul A).fun_mul (Real.hasDerivAt_log hy.ne')
        rw [hmul.deriv, mul_one, mul_assoc, mul_inv_cancel₀ hy.ne', mul_one]
      have hev : deriv P =ᶠ[𝓝 t] fun y ↦ A * Real.log y + A := by
        filter_upwards [isOpen_Ioi.mem_nhds ht] with y hy using h1 y hy
      have hd2 : deriv (deriv P) t = deriv (fun y ↦ A * Real.log y + A) t := hev.deriv_eq
      have hd2' : HasDerivAt (fun y : ℝ ↦ A * Real.log y + A) (A * t⁻¹) t := by
        simpa using ((Real.hasDerivAt_log ht.ne').const_mul A).add_const A
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd2, hd2'.deriv]
      rw [show (1 : ℝ) - 2 = -1 from by ring, Real.rpow_neg_one]
    let w : ℝ → ℝ := fun x ↦ f x - P x
    have hw_cont : ContDiffOn ℝ 2 w (Set.Ioi 0) := (hf.sub hP_cont).of_le (by norm_num)
    have hw2 : ∀ t > 0, iteratedDeriv 2 w t = 0 := by
      intro t ht
      have hft : ContDiffAt ℝ 2 f t := (contDiffAt_of_contDiffOn_Ioi hf ht).of_le (by norm_num)
      have hPt : ContDiffAt ℝ 2 P t := (contDiffAt_of_contDiffOn_Ioi hP_cont ht).of_le (by norm_num)
      change iteratedDeriv 2 (f - P) t = 0
      rw [iteratedDeriv_sub hft hPt, hA t ht, hP2 t ht, sub_self]
    obtain ⟨c₂, c₃, hw_eq⟩ := eq_affine_of_iteratedDeriv_two_eq_zero hw_cont hw2
    refine ⟨A, c₂, c₃, fun x hx ↦ ?_⟩
    have h := hw_eq x hx
    dsimp only [w, P] at h
    rw [Real.rpow_one]
    linarith

/-! ### Part 2: Asymptotic Reduction to the Third-Order ODE -/

private theorem taylor_isLittleO_of_contDiffAt {f : ℝ → ℝ} {x₀ : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ n f x₀) :
    (fun x ↦ f x - ∑ k ∈ Finset.range (n + 1),
      ((Nat.factorial k : ℝ)⁻¹ * (x - x₀) ^ k) * iteratedDeriv k f x₀) =o[𝓝 x₀]
      fun x ↦ (x - x₀) ^ n := by
  obtain ⟨U, hU, hfU⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  let s : Set ℝ := Metric.ball x₀ δ
  have hs_open : IsOpen s := Metric.isOpen_ball
  have hxs : x₀ ∈ s := Metric.mem_ball_self hδ
  have hfs : ContDiffOn ℝ n f s := hfU.mono hball
  have ho : (fun x ↦ f x - taylorWithinEval f n s x₀ x) =o[𝓝[s] x₀] fun x ↦ (x - x₀) ^ n :=
    taylor_isLittleO (convex_ball x₀ δ) hxs hfs
  rw [nhdsWithin_eq_nhds.mpr (hs_open.mem_nhds hxs)] at ho
  refine ho.congr_left fun x ↦ ?_
  rw [taylor_within_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_eq_mul, iteratedDerivWithin_of_isOpen hs_open hxs]

private theorem taylor_order_two_at {f : ℝ → ℝ} {x₀ : ℝ} (hf : ContDiffAt ℝ 2 f x₀) :
    (fun y ↦ f y - (f x₀ + deriv f x₀ * (y - x₀) +
      (iteratedDeriv 2 f x₀ / 2) * (y - x₀) ^ 2)) =o[𝓝 x₀]
      fun y ↦ (y - x₀) ^ 2 := by
  have ho := taylor_isLittleO_of_contDiffAt hf
  refine ho.congr_left fun y ↦ ?_
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
    Nat.cast_one, inv_one, pow_zero, mul_one, iteratedDeriv_zero, Nat.factorial_one, pow_one,
    iteratedDeriv_one, Nat.factorial_two, Nat.cast_ofNat]
  ring

private theorem taylor_order_three_at {f : ℝ → ℝ} {x₀ : ℝ} (hf : ContDiffAt ℝ 3 f x₀) :
    (fun y ↦ f y - (f x₀ + deriv f x₀ * (y - x₀) +
      (iteratedDeriv 2 f x₀ / 2) * (y - x₀) ^ 2 +
      (iteratedDeriv 3 f x₀ / 6) * (y - x₀) ^ 3)) =o[𝓝 x₀]
      fun y ↦ (y - x₀) ^ 3 := by
  have ho := taylor_isLittleO_of_contDiffAt hf
  refine ho.congr_left fun y ↦ ?_
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
    Nat.cast_one, inv_one, pow_zero, mul_one, iteratedDeriv_zero, Nat.factorial_one, pow_one,
    iteratedDeriv_one, Nat.factorial_two, Nat.cast_ofNat]
  norm_num [Nat.factorial]
  ring

private theorem isStolarskyODESol_at_of_mean_expansion {α t : ℝ} {f c : ℝ → ℝ}
    (ht : 0 < t)
    (hf : ContDiffAt ℝ 3 f t)
    (hfde : ∀ᶠ r in 𝓝[>] 0, f (t + r) - f t = r * deriv f (c r))
    (hc_lim : Tendsto (fun r ↦ (c r - t - r / 2) / r ^ 2) (𝓝[>] 0)
      (𝓝 ((α - 2) / (24 * t)))) :
    iteratedDeriv 3 f t - (α - 2) / t * iteratedDeriv 2 f t = 0 := by
  let L : ℝ := (α - 2) / (24 * t)
  have hc_div : Tendsto (fun r ↦ (c r - t) / r) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun r ↦ ((c r - t - r / 2) / r ^ 2) * r + 1 / 2) (𝓝[>] 0)
        (𝓝 (L * 0 + 1 / 2)) :=
      (hc_lim.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)).add tendsto_const_nhds
    rw [mul_zero, zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    field_simp
    ring
  have hc_sub_zero : Tendsto (fun r ↦ c r - t) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun r ↦ ((c r - t) / r) * r) (𝓝[>] 0) (𝓝 ((1 / 2) * 0)) :=
      hc_div.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    field_simp
  have hc_tend : Tendsto c (𝓝[>] 0) (𝓝 t) := by
    have h1 : Tendsto (fun r ↦ t + (c r - t)) (𝓝[>] 0) (𝓝 (t + 0)) :=
      tendsto_const_nhds.add hc_sub_zero
    rw [add_zero] at h1
    refine h1.congr fun r ↦ by ring
  have htr_tend : Tendsto (fun r : ℝ ↦ t + r) (𝓝[>] 0) (𝓝 t) := by
    have h1 : Tendsto (fun r : ℝ ↦ t + r) (𝓝[>] 0) (𝓝 (t + 0)) :=
      tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    simpa only [add_zero] using h1
  have hlhs_o : (fun r ↦ f (t + r) - (f t + deriv f t * r +
      (iteratedDeriv 2 f t / 2) * r ^ 2 + (iteratedDeriv 3 f t / 6) * r ^ 3)) =o[𝓝[>] 0]
      fun r ↦ r ^ 3 := by
    have ho := (taylor_order_three_at hf).comp_tendsto htr_tend
    refine ho.congr (fun r ↦ ?_) (fun r ↦ ?_) <;> simp
  have hlhs_lim : Tendsto (fun r ↦ ((f (t + r) - f t) / r - deriv f t -
      (iteratedDeriv 2 f t / 2) * r) / r ^ 2) (𝓝[>] 0)
      (𝓝 (iteratedDeriv 3 f t / 6)) := by
    have hdiv := hlhs_o.tendsto_div_nhds_zero
    have h2 : Tendsto (fun r ↦ (f (t + r) - (f t + deriv f t * r +
        (iteratedDeriv 2 f t / 2) * r ^ 2 + (iteratedDeriv 3 f t / 6) * r ^ 3)) / r ^ 3 +
        iteratedDeriv 3 f t / 6) (𝓝[>] 0) (𝓝 (0 + iteratedDeriv 3 f t / 6)) :=
      hdiv.add tendsto_const_nhds
    rw [zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    field_simp
    ring
  have hderiv_cont : ContDiffAt ℝ 2 (deriv f) t := contDiffAt_deriv_of_contDiffAt (m := 2) hf
  have hrhs_o : (fun r ↦ deriv f (c r) - (deriv f t + iteratedDeriv 2 f t * (c r - t) +
      (iteratedDeriv 3 f t / 2) * (c r - t) ^ 2)) =o[𝓝[>] 0]
      fun r ↦ (c r - t) ^ 2 := by
    have ho := (taylor_order_two_at hderiv_cont).comp_tendsto hc_tend
    refine ho.congr (fun r ↦ ?_) (fun r ↦ ?_)
    · simp [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ']
    · rfl
  have hsq_O : (fun r ↦ (c r - t) ^ 2) =O[𝓝[>] 0] fun r ↦ r ^ 2 := by
    have hdiv_sq : Tendsto (fun r ↦ (c r - t) ^ 2 / r ^ 2) (𝓝[>] 0) (𝓝 ((1 / 2) ^ 2)) := by
      simpa [div_pow] using hc_div.pow 2
    have hO : (fun r ↦ (c r - t) ^ 2 / r ^ 2) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) :=
      hdiv_sq.isBigO_one ℝ
    have hO2 := hO.mul (Asymptotics.isBigO_refl (fun r ↦ r ^ 2) (𝓝[>] 0))
    refine hO2.congr' ?_ (Eventually.of_forall fun _ ↦ by simp)
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    field_simp
  have hrhs_o2 : (fun r ↦ deriv f (c r) - (deriv f t + iteratedDeriv 2 f t * (c r - t) +
      (iteratedDeriv 3 f t / 2) * (c r - t) ^ 2)) =o[𝓝[>] 0]
      fun r ↦ r ^ 2 :=
    hrhs_o.trans_isBigO hsq_O
  have hrhs_rem : Tendsto (fun r ↦ (deriv f (c r) - (deriv f t +
      iteratedDeriv 2 f t * (c r - t) + (iteratedDeriv 3 f t / 2) * (c r - t) ^ 2)) / r ^ 2)
      (𝓝[>] 0) (𝓝 0) :=
    hrhs_o2.tendsto_div_nhds_zero
  have hrhs_lim : Tendsto (fun r ↦ (deriv f (c r) - deriv f t -
      (iteratedDeriv 2 f t / 2) * r) / r ^ 2) (𝓝[>] 0)
      (𝓝 (iteratedDeriv 2 f t * L + iteratedDeriv 3 f t / 8)) := by
    have hcomb : Tendsto (fun r ↦ (deriv f (c r) - (deriv f t +
        iteratedDeriv 2 f t * (c r - t) + (iteratedDeriv 3 f t / 2) * (c r - t) ^ 2)) / r ^ 2 +
        iteratedDeriv 2 f t * ((c r - t - r / 2) / r ^ 2) +
        (iteratedDeriv 3 f t / 2) * ((c r - t) / r) ^ 2) (𝓝[>] 0)
        (𝓝 (0 + iteratedDeriv 2 f t * L + (iteratedDeriv 3 f t / 2) * (1 / 2) ^ 2)) :=
      (hrhs_rem.add (tendsto_const_nhds.mul hc_lim)).add (tendsto_const_nhds.mul (hc_div.pow 2))
    rw [zero_add, show (iteratedDeriv 3 f t / 2) * (1 / 2 : ℝ) ^ 2 = iteratedDeriv 3 f t / 8
      from by ring] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    field_simp
    ring
  have heq : (fun r ↦ ((f (t + r) - f t) / r - deriv f t -
      (iteratedDeriv 2 f t / 2) * r) / r ^ 2) =ᶠ[𝓝[>] 0]
      (fun r ↦ (deriv f (c r) - deriv f t - (iteratedDeriv 2 f t / 2) * r) / r ^ 2) := by
    filter_upwards [hfde, self_mem_nhdsWithin] with r hfe hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    rw [hfe, mul_div_cancel_left₀ _ hr0]
  have huniq : iteratedDeriv 3 f t / 6 = iteratedDeriv 2 f t * L + iteratedDeriv 3 f t / 8 :=
    tendsto_nhds_unique_of_eventuallyEq hlhs_lim hrhs_lim heq
  dsimp only [L] at huniq
  have ht0 : t ≠ 0 := ht.ne'
  field_simp at huniq ⊢
  linarith

/-- Pointwise/eventual version: if `f` is `C^3` on `(0, ∞)` and satisfies
`f (t + r) - f t = r * deriv f (M t (t + r))` for small `r > 0`, where `M t (t + r)` admits the
second-order asymptotic expansion `t + r / 2 + ((α - 2) / (24 * t)) * r ^ 2 + o(r ^ 2)` as
`r → 0⁺`, then `f` solves the third-order Stolarsky ODE `IsStolarskyODESol α f`. -/
theorem isStolarskyODESol_of_mean_expansion_eventually {α : ℝ} {f : ℝ → ℝ} {M : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioi 0))
    (hfde : ∀ t > 0, ∀ᶠ r in 𝓝[>] 0, f (t + r) - f t = r * deriv f (M t (t + r)))
    (hM : ∀ t > 0, Tendsto (fun r ↦ (M t (t + r) - t - r / 2) / r ^ 2) (𝓝[>] 0)
      (𝓝 ((α - 2) / (24 * t)))) :
    IsStolarskyODESol α f := fun t ht ↦
  isStolarskyODESol_at_of_mean_expansion ht (contDiffAt_of_contDiffOn_Ioi hf ht) (hfde t ht)
    (hM t ht)

/-- Global FDE version: if `f` is `C^3` on `(0, ∞)` and satisfies
`f b - f a = (b - a) * deriv f (M a b)` for all `a, b > 0`, where `M t (t + r)` admits the
second-order asymptotic expansion `t + r / 2 + ((α - 2) / (24 * t)) * r ^ 2 + o(r ^ 2)` as
`r → 0⁺`, then `f` solves `IsStolarskyODESol α f`. -/
theorem isStolarskyODESol_of_mean_expansion {α : ℝ} {f : ℝ → ℝ} {M : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioi 0))
    (hfde : ∀ a > 0, ∀ b > 0, f b - f a = (b - a) * deriv f (M a b))
    (hM : ∀ t > 0, Tendsto (fun r ↦ (M t (t + r) - t - r / 2) / r ^ 2) (𝓝[>] 0)
      (𝓝 ((α - 2) / (24 * t)))) :
    IsStolarskyODESol α f := by
  refine isStolarskyODESol_of_mean_expansion_eventually hf (fun t ht ↦ ?_) hM
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h := hfde t ht (t + r) (add_pos ht hr)
  simpa [add_sub_cancel_left] using h

/-! ### Part 3: Second-Order Right-Limit Asymptotics of the Stolarsky Means -/

private theorem tendsto_homog_scale {t L : ℝ} (ht : 0 < t) {m : ℝ → ℝ}
    (hm : Tendsto (fun u ↦ (m u - 1 - u / 2) / u ^ 2) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun r ↦ (t * m (r / t) - t - r / 2) / r ^ 2) (𝓝[>] 0) (𝓝 (L / t)) := by
  have hu : Tendsto (fun r ↦ r / t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hdiv : Tendsto (fun r : ℝ ↦ r / t) (𝓝[>] 0) (𝓝 (0 / t)) :=
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).div_const t
      simpa only [zero_div] using hdiv
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact div_pos hr ht
  have h1 : Tendsto (fun r ↦ ((m (r / t) - 1 - (r / t) / 2) / (r / t) ^ 2) / t)
      (𝓝[>] 0) (𝓝 (L / t)) :=
    (hm.comp hu).div_const t
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have ht0 : t ≠ 0 := ht.ne'
  have hr0 : r ≠ 0 := ne_of_gt hr
  field_simp

private theorem tendsto_taylor_comp {ψ : ℝ → ℝ} {w : ℝ → ℝ} {a₁ a₂ b₁ b₂ : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ 0)
    (hψ0 : ψ 0 = 1) (hψ1 : deriv ψ 0 = b₁) (hψ2 : iteratedDeriv 2 ψ 0 = 2 * b₂)
    (hw_o : (fun u ↦ w u - (a₁ * u + a₂ * u ^ 2)) =o[𝓝[>] 0] fun u ↦ u ^ 2) :
    Tendsto (fun u ↦ (ψ (w u) - 1 - (b₁ * a₁) * u) / u ^ 2) (𝓝[>] 0)
      (𝓝 (b₁ * a₂ + b₂ * a₁ ^ 2)) := by
  have hw_div : Tendsto (fun u ↦ w u / u) (𝓝[>] 0) (𝓝 a₁) := by
    have hrem : Tendsto (fun u ↦ (w u - (a₁ * u + a₂ * u ^ 2)) / u ^ 2) (𝓝[>] 0) (𝓝 0) :=
      hw_o.tendsto_div_nhds_zero
    have h1 : Tendsto (fun u ↦ ((w u - (a₁ * u + a₂ * u ^ 2)) / u ^ 2) * u + a₁ + a₂ * u)
        (𝓝[>] 0) (𝓝 (0 * 0 + a₁ + a₂ * 0)) :=
      ((hrem.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)).add tendsto_const_nhds).add
        (tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))
    rw [mul_zero, zero_add, mul_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 : u ≠ 0 := ne_of_gt hu
    field_simp
    ring
  have hw_zero : Tendsto w (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun u ↦ (w u / u) * u) (𝓝[>] 0) (𝓝 (a₁ * 0)) :=
      hw_div.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 : u ≠ 0 := ne_of_gt hu
    field_simp
  have hw_quad : Tendsto (fun u ↦ (w u - a₁ * u) / u ^ 2) (𝓝[>] 0) (𝓝 a₂) := by
    have hrem := hw_o.tendsto_div_nhds_zero
    have h1 : Tendsto (fun u ↦ (w u - (a₁ * u + a₂ * u ^ 2)) / u ^ 2 + a₂) (𝓝[>] 0)
        (𝓝 (0 + a₂)) :=
      hrem.add tendsto_const_nhds
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 : u ≠ 0 := ne_of_gt hu
    field_simp
    ring
  have hψ_o : (fun u ↦ ψ (w u) - (1 + b₁ * w u + b₂ * (w u) ^ 2)) =o[𝓝[>] 0]
      fun u ↦ (w u) ^ 2 := by
    have ho := (taylor_order_two_at hψ).comp_tendsto hw_zero
    refine ho.congr (fun u ↦ ?_) (fun u ↦ ?_)
    · simp only [Function.comp_def, sub_zero, hψ0, hψ1, hψ2]
      ring
    · simp
  have hw_sq_O : (fun u ↦ (w u) ^ 2) =O[𝓝[>] 0] fun u ↦ u ^ 2 := by
    have hdiv_sq : Tendsto (fun u ↦ (w u) ^ 2 / u ^ 2) (𝓝[>] 0) (𝓝 (a₁ ^ 2)) := by
      simpa [div_pow] using hw_div.pow 2
    have hO : (fun u ↦ (w u) ^ 2 / u ^ 2) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) :=
      hdiv_sq.isBigO_one ℝ
    have hO2 := hO.mul (Asymptotics.isBigO_refl (fun u ↦ u ^ 2) (𝓝[>] 0))
    refine hO2.congr' ?_ (Eventually.of_forall fun _ ↦ by simp)
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 : u ≠ 0 := ne_of_gt hu
    field_simp
  have hψ_o2 := (hψ_o.trans_isBigO hw_sq_O).tendsto_div_nhds_zero
  have hcomb : Tendsto (fun u ↦ (ψ (w u) - (1 + b₁ * w u + b₂ * (w u) ^ 2)) / u ^ 2 +
      b₁ * ((w u - a₁ * u) / u ^ 2) + b₂ * (w u / u) ^ 2) (𝓝[>] 0)
      (𝓝 (0 + b₁ * a₂ + b₂ * a₁ ^ 2)) :=
    (hψ_o2.add (tendsto_const_nhds.mul hw_quad)).add (tendsto_const_nhds.mul (hw_div.pow 2))
  rw [zero_add] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu0 : u ≠ 0 := ne_of_gt hu
  field_simp
  ring

private theorem taylor_sub_div_isLittleO {φ : ℝ → ℝ} {c₁ c₂ c₃ : ℝ}
    (hφ : ContDiffAt ℝ 3 φ 0)
    (hφ0 : φ 0 = 0) (hφ1 : deriv φ 0 = c₁)
    (hφ2 : iteratedDeriv 2 φ 0 = 2 * c₂) (hφ3 : iteratedDeriv 3 φ 0 = 6 * c₃) (hc1 : c₁ ≠ 0) :
    (fun u ↦ (φ u / (c₁ * u) - 1) - ((c₂ / c₁) * u + (c₃ / c₁) * u ^ 2)) =o[𝓝[>] 0]
      fun u ↦ u ^ 2 := by
  have ho := ((taylor_order_three_at hφ).mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).tendsto_div_nhds_zero
  have ho' : Tendsto (fun u ↦ (φ u - (c₁ * u + c₂ * u ^ 2 + c₃ * u ^ 3)) / u ^ 3)
      (𝓝[>] 0) (𝓝 0) := by
    refine ho.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u _
    simp [hφ0, hφ1, hφ2, hφ3]
  have hdiv : Tendsto (fun u ↦ ((φ u - (c₁ * u + c₂ * u ^ 2 + c₃ * u ^ 3)) / u ^ 3) / c₁)
      (𝓝[>] 0) (𝓝 (0 / c₁)) :=
    ho'.div_const c₁
  rw [zero_div] at hdiv
  refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with u hu h0
    exact absurd h0 (pow_ne_zero 2 hu.ne')
  · refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 : u ≠ 0 := ne_of_gt hu
    field_simp
    ring

private theorem tendsto_unit_stolarsky_ne {α : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    Tendsto (fun u ↦ ((((1 + u) ^ α - 1) / (α * u)) ^ (1 / (α - 1)) - 1 - u / 2) / u ^ 2)
      (𝓝[>] 0) (𝓝 ((α - 2) / 24)) := by
  let φ : ℝ → ℝ := fun v ↦ (1 + v) ^ α - 1
  let w : ℝ → ℝ := fun u ↦ φ u / (α * u) - 1
  let p : ℝ := 1 / (α - 1)
  let ψ : ℝ → ℝ := fun z ↦ (1 + z) ^ p
  have hφ : ContDiffAt ℝ 3 φ 0 := by
    have h1 : (1 + id (0 : ℝ)) ≠ 0 := by norm_num
    exact ((contDiffAt_const.add contDiffAt_id).rpow_const_of_ne h1).sub contDiffAt_const
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ_deriv : ∀ v, -1 < v → deriv φ v = α * (1 + v) ^ (α - 1) := by
    intro v hv
    have hv1 : 1 + v ≠ 0 := by linarith
    have hd : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ α - 1) (1 * α * (1 + v) ^ (α - 1)) v := by
      simpa using ((hasDerivAt_id v).const_add 1 |>.rpow_const (Or.inl hv1)).sub_const 1
    simpa [φ] using hd.deriv
  have hφ1 : deriv φ 0 = α := by simpa using hφ_deriv 0 (by norm_num)
  have hφ_d2 : ∀ v, -1 < v →
      iteratedDeriv 2 φ v = α * (α - 1) * (1 + v) ^ (α - 2) := by
    intro v hv
    have hev : deriv φ =ᶠ[𝓝 v] fun x ↦ α * (1 + x) ^ (α - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds hv] with x hx using hφ_deriv x hx
    have hv1 : 1 + v ≠ 0 := by linarith
    have hd : HasDerivAt (fun x : ℝ ↦ α * (1 + x) ^ (α - 1))
        (α * (1 * (α - 1) * (1 + v) ^ (α - 1 - 1))) v :=
      (((hasDerivAt_id v).const_add 1).rpow_const (Or.inl hv1)).const_mul α
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
      hd.deriv, show α - 1 - 1 = α - 2 from by ring]
    ring
  have hφ2 : iteratedDeriv 2 φ 0 = 2 * (α * (α - 1) / 2) := by
    rw [hφ_d2 0 (by norm_num)]
    norm_num
    ring
  have hφ3 : iteratedDeriv 3 φ 0 = 6 * (α * (α - 1) * (α - 2) / 6) := by
    have hev : iteratedDeriv 2 φ =ᶠ[𝓝 0] fun x ↦ α * (α - 1) * (1 + x) ^ (α - 2) := by
      filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (-1 : ℝ) < 0)] with x hx using
        hφ_d2 x hx
    have hd : HasDerivAt (fun x : ℝ ↦ α * (α - 1) * (1 + x) ^ (α - 2))
        (α * (α - 1) * (1 * (α - 2) * (1 + (0 : ℝ)) ^ (α - 2 - 1))) 0 :=
      (((hasDerivAt_id 0).const_add 1).rpow_const
        (Or.inl (by norm_num : (1 + (0 : ℝ)) ≠ 0))).const_mul (α * (α - 1))
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hev.deriv_eq, hd.deriv]
    norm_num
    ring
  have hw_o : (fun u ↦ w u - (((α - 1) / 2) * u + ((α - 1) * (α - 2) / 6) * u ^ 2)) =o[𝓝[>] 0]
      fun u ↦ u ^ 2 := by
    have ho := taylor_sub_div_isLittleO hφ hφ0 hφ1 hφ2 hφ3 hα0
    refine ho.congr_left fun u ↦ ?_
    dsimp only [w]
    field_simp
  have hψ : ContDiffAt ℝ 2 ψ 0 :=
    (contDiffAt_const.add contDiffAt_id).rpow_const_of_ne (by norm_num : (1 + id (0 : ℝ)) ≠ 0)
  have hψ0 : ψ 0 = 1 := by simp [ψ]
  have hψ_deriv : ∀ z, -1 < z → deriv ψ z = p * (1 + z) ^ (p - 1) := by
    intro z hz
    have hz1 : 1 + z ≠ 0 := by linarith
    have hd : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ p) (1 * p * (1 + z) ^ (p - 1)) z :=
      ((hasDerivAt_id z).const_add 1).rpow_const (Or.inl hz1)
    simpa [ψ] using hd.deriv
  have hψ1 : deriv ψ 0 = p := by simpa using hψ_deriv 0 (by norm_num)
  have hψ2 : iteratedDeriv 2 ψ 0 = 2 * (p * (p - 1) / 2) := by
    have hev : deriv ψ =ᶠ[𝓝 0] fun x ↦ p * (1 + x) ^ (p - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (-1 : ℝ) < 0)] with x hx using
        hψ_deriv x hx
    have hd : HasDerivAt (fun x : ℝ ↦ p * (1 + x) ^ (p - 1))
        (p * (1 * (p - 1) * (1 + (0 : ℝ)) ^ (p - 1 - 1))) 0 :=
      (((hasDerivAt_id 0).const_add 1).rpow_const
        (Or.inl (by norm_num : (1 + (0 : ℝ)) ≠ 0))).const_mul p
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
      hd.deriv]
    norm_num
    ring
  have hlim := tendsto_taylor_comp hψ hψ0 hψ1 hψ2 hw_o
  have hα1' : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
  have hbp : p * ((α - 1) / 2) = 1 / 2 := by
    dsimp only [p]
    field_simp
  have hlim_val : p * ((α - 1) * (α - 2) / 6) +
      (p * (p - 1) / 2) * ((α - 1) / 2) ^ 2 = (α - 2) / 24 := by
    dsimp only [p]
    field_simp
    ring
  rw [hbp, hlim_val] at hlim
  refine hlim.congr fun u ↦ ?_
  dsimp only [ψ, w, φ, p]
  ring_nf

/-- Second-order right-limit expansion of the Stolarsky mean `S_α(t, t + r)` for `α ≠ 0`, `α ≠ 1`:
`(S_α(t, t + r) - t - r / 2) / r ^ 2 → (α - 2) / (24 * t)` as `r → 0⁺`. -/
theorem tendsto_stolarskyMean_of_ne_zero_of_ne_one {α t : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    (ht : 0 < t) :
    Tendsto (fun r ↦ ((((t + r) ^ α - t ^ α) / (α * r)) ^ (1 / (α - 1)) - t - r / 2) / r ^ 2)
      (𝓝[>] 0) (𝓝 ((α - 2) / (24 * t))) := by
  have h := tendsto_homog_scale ht (tendsto_unit_stolarsky_ne hα0 hα1)
  rw [show (α - 2) / 24 / t = (α - 2) / (24 * t) from by ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have ht0 : t ≠ 0 := ht.ne'
  have htr : 0 < t + r := add_pos ht hr
  have h1u : 0 < 1 + r / t := add_pos zero_lt_one (div_pos hr ht)
  have hnum : (t + r) ^ α - t ^ α = t ^ α * ((1 + r / t) ^ α - 1) := by
    have htr_eq : t + r = t * (1 + r / t) := by field_simp
    rw [htr_eq, Real.mul_rpow ht.le h1u.le]
    ring
  have hquot : ((t + r) ^ α - t ^ α) / (α * r) =
      t ^ (α - 1) * (((1 + r / t) ^ α - 1) / (α * (r / t))) := by
    rw [hnum, Real.rpow_sub ht, Real.rpow_one]
    field_simp
  have hpos_quot : 0 ≤ ((1 + r / t) ^ α - 1) / (α * (r / t)) := by
    have hu : 0 < r / t := div_pos hr ht
    have h1u_gt : 1 < 1 + r / t := lt_add_of_pos_right 1 hu
    rcases lt_or_gt_of_ne hα0 with hα_neg | hα_pos
    · have hpow_lt : (1 + r / t) ^ α < 1 := Real.rpow_lt_one_of_one_lt_of_neg h1u_gt hα_neg
      have hden_neg : α * (r / t) < 0 := mul_neg_of_neg_of_pos hα_neg hu
      exact (div_nonneg_of_nonpos (sub_nonpos.mpr hpow_lt.le) hden_neg.le)
    · have hpow_gt : 1 < (1 + r / t) ^ α := Real.one_lt_rpow h1u_gt hα_pos
      have hden_pos : 0 < α * (r / t) := mul_pos hα_pos hu
      exact div_nonneg (sub_nonneg.mpr hpow_gt.le) hden_pos.le
  rw [hquot, Real.mul_rpow (Real.rpow_nonneg ht.le _) hpos_quot, ← Real.rpow_mul ht.le]
  have hα1' : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
  rw [mul_one_div_cancel hα1', Real.rpow_one]

private theorem tendsto_unit_stolarsky_zero :
    Tendsto (fun u ↦ (u / Real.log (1 + u) - 1 - u / 2) / u ^ 2)
      (𝓝[>] 0) (𝓝 (((0 : ℝ) - 2) / 24)) := by
  let φ : ℝ → ℝ := fun v ↦ Real.log (1 + v)
  let w : ℝ → ℝ := fun u ↦ φ u / (1 * u) - 1
  let ψ : ℝ → ℝ := fun z ↦ (1 + z)⁻¹
  have hφ : ContDiffAt ℝ 3 φ 0 :=
    (contDiffAt_const.add contDiffAt_id).log (by norm_num : (1 + id (0 : ℝ)) ≠ 0)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ_deriv : ∀ v, -1 < v → deriv φ v = (1 + v)⁻¹ := by
    intro v hv
    have hv1 : 1 + v ≠ 0 := by linarith
    have hd : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + v)) v :=
      ((hasDerivAt_id v).const_add 1).log hv1
    simpa [φ, one_div] using hd.deriv
  have hφ1 : deriv φ 0 = 1 := by simpa using hφ_deriv 0 (by norm_num)
  have hφ_d2 : ∀ v, -1 < v → iteratedDeriv 2 φ v = -((1 + v) ^ 2)⁻¹ := by
    intro v hv
    have hev : deriv φ =ᶠ[𝓝 v] fun x ↦ (1 + x)⁻¹ := by
      filter_upwards [isOpen_Ioi.mem_nhds hv] with x hx using hφ_deriv x hx
    have hv1 : 1 + v ≠ 0 := by linarith
    have hd : HasDerivAt (fun x : ℝ ↦ (1 + x)⁻¹) (-(1) / (1 + v) ^ 2) v :=
      ((hasDerivAt_id v).const_add 1).inv hv1
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
      hd.deriv]
    ring
  have hφ2 : iteratedDeriv 2 φ 0 = 2 * (-1 / 2) := by
    rw [hφ_d2 0 (by norm_num)]
    norm_num
  have hφ3 : iteratedDeriv 3 φ 0 = 6 * (1 / 3) := by
    have hev : iteratedDeriv 2 φ =ᶠ[𝓝 0] fun x ↦ -((1 + x) ^ 2)⁻¹ := by
      filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (-1 : ℝ) < 0)] with x hx using
        hφ_d2 x hx
    have hpow_d : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ 2) (2 * (1 + (0 : ℝ)) ^ 1 * 1) 0 :=
      ((hasDerivAt_id 0).const_add 1).pow 2
    have hd := (hpow_d.inv (by norm_num)).fun_neg
    have hd' : deriv (fun x : ℝ ↦ -((1 + x) ^ 2)⁻¹) 0 =
        -(-(2 * (1 + (0 : ℝ)) ^ 1 * 1) / ((1 + (0 : ℝ)) ^ 2) ^ 2) := by
      simpa using hd.deriv
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hev.deriv_eq, hd']
    norm_num
  have hw_o : (fun u ↦ w u - ((-1 / 2 : ℝ) * u + (1 / 3 : ℝ) * u ^ 2)) =o[𝓝[>] 0]
      fun u ↦ u ^ 2 := by
    have ho := taylor_sub_div_isLittleO hφ hφ0 hφ1 hφ2 hφ3 one_ne_zero
    refine ho.congr_left fun u ↦ ?_
    dsimp only [w]
    ring_nf
  have hψ : ContDiffAt ℝ 2 ψ 0 :=
    (contDiffAt_const.add contDiffAt_id).inv (by norm_num : (1 + id (0 : ℝ)) ≠ 0)
  have hψ0 : ψ 0 = 1 := by simp [ψ]
  have hψ_deriv : ∀ z, -1 < z → deriv ψ z = -((1 + z) ^ 2)⁻¹ := by
    intro z hz
    have hz1 : 1 + z ≠ 0 := by linarith
    have hd : HasDerivAt (fun x : ℝ ↦ (1 + x)⁻¹) (-(1) / (1 + z) ^ 2) z :=
      ((hasDerivAt_id z).const_add 1).inv hz1
    simpa [ψ, neg_div] using hd.deriv
  have hψ1 : deriv ψ 0 = -1 := by simpa using hψ_deriv 0 (by norm_num)
  have hψ2 : iteratedDeriv 2 ψ 0 = 2 * 1 := by
    have hev : deriv ψ =ᶠ[𝓝 0] fun x ↦ -((1 + x) ^ 2)⁻¹ := by
      filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (-1 : ℝ) < 0)] with x hx using
        hψ_deriv x hx
    have hpow_d : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ 2) (2 * (1 + (0 : ℝ)) ^ 1 * 1) 0 :=
      ((hasDerivAt_id 0).const_add 1).pow 2
    have hd := (hpow_d.inv (by norm_num)).fun_neg
    have hd' : deriv (fun x : ℝ ↦ -((1 + x) ^ 2)⁻¹) 0 =
        -(-(2 * (1 + (0 : ℝ)) ^ 1 * 1) / ((1 + (0 : ℝ)) ^ 2) ^ 2) := by
      simpa using hd.deriv
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hd']
    norm_num
  have hlim := tendsto_taylor_comp hψ hψ0 hψ1 hψ2 hw_o
  have h1 : ((-1 : ℝ) * (-1 / 2)) = 1 / 2 := by norm_num
  have h2 : (-1 : ℝ) * (1 / 3) + 1 * (-1 / 2 : ℝ) ^ 2 = (0 - 2) / 24 := by norm_num
  rw [h1, h2] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hlog : 0 < Real.log (1 + u) := Real.log_pos (by linarith [hu.out])
  have hlog0 : Real.log (1 + u) ≠ 0 := hlog.ne'
  have hu0 : u ≠ 0 := ne_of_gt hu
  dsimp only [ψ, w, φ]
  rw [one_mul, add_sub_cancel]
  field_simp

/-- Second-order right-limit expansion of the logarithmic mean `S_0(t, t + r)` for `α = 0`:
`(S_0(t, t + r) - t - r / 2) / r ^ 2 → (0 - 2) / (24 * t) = -1 / (12 * t)` as `r → 0⁺`. -/
theorem tendsto_stolarskyMean_zero {t : ℝ} (ht : 0 < t) :
    Tendsto (fun r ↦ (r / (Real.log (t + r) - Real.log t) - t - r / 2) / r ^ 2)
      (𝓝[>] 0) (𝓝 (((0 : ℝ) - 2) / (24 * t))) := by
  have h := tendsto_homog_scale ht tendsto_unit_stolarsky_zero
  rw [show ((0 : ℝ) - 2) / 24 / t = ((0 : ℝ) - 2) / (24 * t) from by ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have ht0 : t ≠ 0 := ht.ne'
  have h1u : 0 < 1 + r / t := add_pos zero_lt_one (div_pos hr ht)
  have htr : t + r = t * (1 + r / t) := by field_simp
  rw [htr, Real.log_mul ht0 h1u.ne', add_sub_cancel_left]
  field_simp

private theorem tendsto_unit_stolarsky_one :
    Tendsto (fun u ↦ (Real.exp (((1 + u) * Real.log (1 + u)) / u - 1) - 1 - u / 2) / u ^ 2)
      (𝓝[>] 0) (𝓝 (((1 : ℝ) - 2) / 24)) := by
  let φ : ℝ → ℝ := fun v ↦ (1 + v) * Real.log (1 + v)
  let w : ℝ → ℝ := fun u ↦ φ u / (1 * u) - 1
  let ψ : ℝ → ℝ := Real.exp
  have hφ : ContDiffAt ℝ 3 φ 0 :=
    (contDiffAt_const.add contDiffAt_id).mul
      ((contDiffAt_const.add contDiffAt_id).log (by norm_num : (1 + id (0 : ℝ)) ≠ 0))
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ_deriv : ∀ v, -1 < v → deriv φ v = Real.log (1 + v) + 1 := by
    intro v hv
    have hv1 : 1 + v ≠ 0 := by linarith
    have hd : HasDerivAt (fun x : ℝ ↦ (1 + x) * Real.log (1 + x))
        (1 * Real.log (1 + v) + (1 + v) * (1 / (1 + v))) v :=
      ((hasDerivAt_id v).const_add 1).mul (((hasDerivAt_id v).const_add 1).log hv1)
    rw [hd.deriv]
    field_simp
  have hφ1 : deriv φ 0 = 1 := by simpa using hφ_deriv 0 (by norm_num)
  have hφ_d2 : ∀ v, -1 < v → iteratedDeriv 2 φ v = (1 + v)⁻¹ := by
    intro v hv
    have hev : deriv φ =ᶠ[𝓝 v] fun x ↦ Real.log (1 + x) + 1 := by
      filter_upwards [isOpen_Ioi.mem_nhds hv] with x hx using hφ_deriv x hx
    have hv1 : 1 + v ≠ 0 := by linarith
    have hd : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x) + 1) (1 / (1 + v)) v :=
      (((hasDerivAt_id v).const_add 1).log hv1).add_const 1
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
      hd.deriv, one_div]
  have hφ2 : iteratedDeriv 2 φ 0 = 2 * (1 / 2) := by
    rw [hφ_d2 0 (by norm_num)]
    norm_num
  have hφ3 : iteratedDeriv 3 φ 0 = 6 * (-1 / 6) := by
    have hev : iteratedDeriv 2 φ =ᶠ[𝓝 0] fun x ↦ (1 + x)⁻¹ := by
      filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (-1 : ℝ) < 0)] with x hx using
        hφ_d2 x hx
    have hd : HasDerivAt (fun x : ℝ ↦ (1 + x)⁻¹) (-(1) / (1 + (0 : ℝ)) ^ 2) 0 :=
      ((hasDerivAt_id 0).const_add 1).inv (by norm_num : (1 + (0 : ℝ)) ≠ 0)
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hev.deriv_eq, hd.deriv]
    norm_num
  have hw_o : (fun u ↦ w u - ((1 / 2 : ℝ) * u + (-1 / 6 : ℝ) * u ^ 2)) =o[𝓝[>] 0]
      fun u ↦ u ^ 2 := by
    have ho := taylor_sub_div_isLittleO hφ hφ0 hφ1 hφ2 hφ3 one_ne_zero
    refine ho.congr_left fun u ↦ ?_
    dsimp only [w]
    ring_nf
  have hψ : ContDiffAt ℝ 2 ψ 0 := Real.contDiff_exp.contDiffAt
  have hψ0 : ψ 0 = 1 := Real.exp_zero
  have hψ1 : deriv ψ 0 = 1 := by simp [ψ]
  have hψ2 : iteratedDeriv 2 ψ 0 = 2 * (1 / 2) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    simp [ψ]
  have hlim := tendsto_taylor_comp hψ hψ0 hψ1 hψ2 hw_o
  have h1 : (1 : ℝ) * (1 / 2) = 1 / 2 := by norm_num
  have h2 : (1 : ℝ) * (-1 / 6) + (1 / 2) * (1 / 2 : ℝ) ^ 2 = (1 - 2) / 24 := by norm_num
  rw [h1, h2] at hlim
  refine hlim.congr fun u ↦ ?_
  dsimp only [ψ, w, φ]
  ring_nf

/-- Second-order right-limit expansion of the identric mean `S_1(t, t + r)` for `α = 1`:
`(S_1(t, t + r) - t - r / 2) / r ^ 2 → (1 - 2) / (24 * t) = -1 / (24 * t)` as `r → 0⁺`. -/
theorem tendsto_stolarskyMean_one {t : ℝ} (ht : 0 < t) :
    Tendsto (fun r ↦ ((Real.exp 1)⁻¹ *
      Real.exp (((t + r) * Real.log (t + r) - t * Real.log t) / r) - t - r / 2) / r ^ 2)
      (𝓝[>] 0) (𝓝 (((1 : ℝ) - 2) / (24 * t))) := by
  have h := tendsto_homog_scale ht tendsto_unit_stolarsky_one
  rw [show ((1 : ℝ) - 2) / 24 / t = ((1 : ℝ) - 2) / (24 * t) from by ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have ht0 : t ≠ 0 := ht.ne'
  have hr0 : r ≠ 0 := ne_of_gt hr
  have h1u : 0 < 1 + r / t := add_pos zero_lt_one (div_pos hr ht)
  have htr : t + r = t * (1 + r / t) := by field_simp
  have hexp_eq : ((t + r) * Real.log (t + r) - t * Real.log t) / r - 1 =
      Real.log t + (((1 + r / t) * Real.log (1 + r / t)) / (r / t) - 1) := by
    rw [htr, Real.log_mul ht0 h1u.ne']
    field_simp
    ring
  have hexp_sub : (Real.exp 1)⁻¹ * Real.exp (((t + r) * Real.log (t + r) - t * Real.log t) / r) =
      Real.exp (((t + r) * Real.log (t + r) - t * Real.log t) / r - 1) := by
    rw [← Real.exp_neg, ← Real.exp_add, neg_add_eq_sub]
  rw [hexp_sub, hexp_eq, Real.exp_add, Real.exp_log ht]

/-! ### Part 4: Counterexamples to the Printed Section 2 Intermediate Formula -/

/-- At `α = 3`, `f x = x ^ (3 : ℝ)` is a genuine differentiable solution of the Stolarsky
mean-value functional-differential equation on `(0, ∞)`. Evaluating the printed intermediate
identity from the ODE reduction at `t = 1`, `r = 1`, and
`x₀ = (((t + r) ^ α - t ^ α) / (α * r)) ^ (1 / (α - 1)) = √(7 / 3)` yields a nonzero denominator
`S = 22 ≠ 0`, left-hand side `3`, and right-hand side `41 / 33`. -/
theorem paper_eqn_func_1_counterexample :
    let α : ℝ := 3
    let f : ℝ → ℝ := fun x ↦ x ^ (3 : ℝ)
    let t : ℝ := 1
    let r : ℝ := 1
    let x₀ : ℝ := (((t + r) ^ α - t ^ α) / (α * r)) ^ (1 / (α - 1))
    let φ : ℝ := ((r + t) ^ α - t ^ α) / (α * r) - t ^ (α - 1)
    let ψ : ℝ := ((r + t) ^ α - t ^ α) / (α * r) - (r + t) ^ (α - 1)
    let R : ℝ := (iteratedDeriv 2 f (r + t) / r ^ 3) * φ ^ 2 -
      (iteratedDeriv 2 f t / r ^ 3) * ψ ^ 2
    let S : ℝ := (α / r ^ 3) * ((r + t) ^ (α - 1) - t ^ (α - 1)) * φ -
      (α * (α - 1) / r ^ 2) * t ^ (α - 2) * ψ
    let T : ℝ := ((α - 1) / r ^ 3) * ((r + t) ^ (α - 2) * φ - t ^ (α - 2) * ψ) -
      (1 / r ^ 4) * ((r + t) ^ (α - 1) - t ^ (α - 1))
    (α ≠ 0 ∧ α ≠ 1 ∧ 0 < t ∧ 0 < r) ∧
      DifferentiableOn ℝ f (Set.Ioi 0) ∧
      (∀ a > 0, ∀ b > 0, a ≠ b →
        f b - f a =
          (b - a) * deriv f (((b ^ α - a ^ α) / (α * (b - a))) ^ (1 / (α - 1)))) ∧
      (t + r) ^ α - t ^ α = α * r * x₀ ^ (α - 1) ∧
      S ≠ 0 ∧
      (1 / (α * r)) * (deriv f (r + t) - deriv f t) = 3 ∧
      R / S + (deriv f x₀ - deriv f t) * (T / S) = 41 / 33 ∧
      (1 / (α * r)) * (deriv f (r + t) - deriv f t) ≠
        R / S + (deriv f x₀ - deriv f t) * (T / S) := by
  intro α f t r x₀ φ ψ R S T
  have hdiff : DifferentiableOn ℝ f (Set.Ioi 0) := fun x hx ↦
    (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).differentiableAt.differentiableWithinAt
  have hd1 : ∀ x > 0, deriv f x = 3 * x ^ (2 : ℝ) := fun x hx ↦ by
    have h := (Real.hasDerivAt_rpow_const (p := (3 : ℝ)) (Or.inl hx.ne')).deriv
    change deriv f x = 3 * x ^ ((3 : ℝ) - 1) at h
    rw [h, show (3 : ℝ) - 1 = 2 from by norm_num]
  have hd2 : ∀ x > 0, iteratedDeriv 2 f x = 6 * x := fun x hx ↦ by
    have hev : deriv f =ᶠ[𝓝 x] fun y : ℝ ↦ 3 * y ^ (2 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy using hd1 y hy
    have h := (Real.hasDerivAt_rpow_const (p := (2 : ℝ)) (Or.inl hx.ne')).const_mul 3
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
      h.deriv, show (2 : ℝ) - 1 = 1 from by norm_num, Real.rpow_one]
    ring
  have hfde : ∀ a > 0, ∀ b > 0, a ≠ b →
      f b - f a = (b - a) * deriv f (((b ^ α - a ^ α) / (α * (b - a))) ^ (1 / (α - 1))) := by
    intro a ha b hb hab
    have hba0 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    have hr3 : ∀ x : ℝ, x ^ (3 : ℝ) = x ^ 3 := fun x ↦ by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast]
    have hq_eq : (b ^ α - a ^ α) / (α * (b - a)) = (b ^ 2 + a * b + a ^ 2) / 3 := by
      dsimp only [α]; rw [hr3 b, hr3 a]; field_simp; ring
    have hq_pos : 0 < (b ^ α - a ^ α) / (α * (b - a)) := by rw [hq_eq]; positivity
    have hc_pos : 0 < ((b ^ α - a ^ α) / (α * (b - a))) ^ (1 / (α - 1)) :=
      Real.rpow_pos_of_pos hq_pos _
    rw [hd1 _ hc_pos, ← Real.rpow_mul hq_pos.le,
      show (1 / (α - 1)) * (2 : ℝ) = 1 from by dsimp only [α]; norm_num, Real.rpow_one]
    dsimp only [f, α]; rw [hr3 b, hr3 a]; field_simp
  have hx0_base : ((((t + r) ^ α - t ^ α) / (α * r)) : ℝ) = 7 / 3 := by
    dsimp only [α, t, r]; norm_num
  have hx0_pos : 0 < x₀ := by dsimp only [x₀]; rw [hx0_base]; positivity
  have hx0_sq : x₀ ^ (2 : ℝ) = 7 / 3 := by
    dsimp only [x₀]
    rw [hx0_base, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 7 / 3),
      show (1 / (α - 1)) * (2 : ℝ) = 1 from by dsimp only [α]; norm_num, Real.rpow_one]
  have hx0_psi : (t + r) ^ α - t ^ α = α * r * x₀ ^ (α - 1) := by
    rw [show α - 1 = 2 from by dsimp only [α]; norm_num, hx0_sq]; dsimp only [α, t, r]; norm_num
  have hdx0 : deriv f x₀ = 7 := by rw [hd1 x₀ hx0_pos, hx0_sq]; norm_num
  have hS : S = 22 := by dsimp only [S, φ, ψ, α, r, t]; norm_num
  have hLHS : (1 / (α * r)) * (deriv f (r + t) - deriv f t) = 3 := by
    dsimp only [α, r, t]
    rw [hd1 (1 + 1) (by norm_num), hd1 1 (by norm_num)]
    norm_num
  have hRHS : R / S + (deriv f x₀ - deriv f t) * (T / S) = 41 / 33 := by
    dsimp only [R, T, φ, ψ, α, r, t]
    rw [hd2 (1 + 1) (by norm_num), hd2 1 (by norm_num), hdx0, hd1 1 (by norm_num), hS]
    norm_num
  refine ⟨by dsimp only [α, t, r]; norm_num, hdiff, hfde, hx0_psi, by rw [hS]; norm_num,
    hLHS, hRHS, ?_⟩
  rw [hLHS, hRHS]; norm_num

/-- Even after reversing the sign of the second term in `S(r, t)` to match the `r → 0⁺`
asymptotic coefficient `(α * (α - 1) ^ 2 * (α - 2) / 12) * t ^ (2 * α - 5)`, the repaired
denominator vanishes identically for all `r > 0` and `t > 0` when `α = 2` (which satisfies
`α ∉ {0, 1}`). -/
theorem paper_repaired_S_eq_zero_at_two :
    ∀ r > 0, ∀ t > 0,
      let φ : ℝ := ((r + t) ^ (2 : ℝ) - t ^ (2 : ℝ)) / (2 * r) - t ^ ((2 : ℝ) - 1)
      let ψ : ℝ := ((r + t) ^ (2 : ℝ) - t ^ (2 : ℝ)) / (2 * r) - (r + t) ^ ((2 : ℝ) - 1)
      (2 / r ^ 3) * ((r + t) ^ ((2 : ℝ) - 1) - t ^ ((2 : ℝ) - 1)) * φ +
        (2 * (2 - 1) / r ^ 2) * t ^ ((2 : ℝ) - 2) * ψ = 0 := by
  intro r hr t _ φ ψ
  have hr0 : r ≠ 0 := hr.ne'
  dsimp only [φ, ψ]
  rw [show ((2 : ℝ) - 1) = 1 from by norm_num, show ((2 : ℝ) - 2) = 0 from by norm_num,
    Real.rpow_two, Real.rpow_two, Real.rpow_one, Real.rpow_one, Real.rpow_zero]
  field_simp; ring

end Papers.arxiv_2109_04199
