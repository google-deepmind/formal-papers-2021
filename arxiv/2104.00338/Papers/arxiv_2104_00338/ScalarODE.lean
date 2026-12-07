

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Hennig, Nikos I. Karachalios,
   "Dynamics of nonlocal and local discrete Ginzburg-Landau equations: global attractors and
   their congruence", arXiv:2104.00338v3, https://arxiv.org/abs/2104.00338v3, DOI:
   https://doi.org/10.1016/j.na.2021.112647. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Norm Grönwall Comparison and Riccati ODI Analysis

Scalar ODE and Grönwall comparison foundations for Dirk Hennig and Nikos I. Karachalios,
*Dynamics of nonlocal and local discrete Ginzburg–Landau equations: global attractors and their
congruence* (`GLEv27_NonlinearAnalysis.tex`), built over
`TauCeti.le_mul_exp_integral_of_deriv_le_mul`,
`TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg`, and
`ODE.le_of_hasDerivWithinAt_nonpos_of_gt`.

## Main declarations

* **Scalar and $\varepsilon$-regularized norm Grönwall comparison**:
  `DiscreteGL.scalar_gronwall_le_of_deriv_add_mul_le`, `DiscreteGL.scalar_gronwall_le_of_deriv_le`,
  `DiscreteGL.scalar_norm_gronwall_le`, `DiscreteGL.scalar_norm_gronwall_le_zero`.
* **Riccati ODI comparison and Bernoulli absorption**:
  `DiscreteGL.riccatiDisc`, `DiscreteGL.riccatiDisc_def`, `DiscreteGL.riccatiDisc_zero_right`,
  `DiscreteGL.riccatiR1`, `DiscreteGL.riccatiR1_def`, `DiscreteGL.riccatiR2`,
  `DiscreteGL.riccatiR2_def`, `DiscreteGL.riccatiR2_le_riccatiR1`,
  `DiscreteGL.riccatiR2_lt_riccatiR1`, `DiscreteGL.riccatiR2_nonneg`, `DiscreteGL.riccatiR2_pos`,
  `DiscreteGL.riccatiR1_sub_riccatiR2`, `DiscreteGL.riccati_sub_two_mul_R2`,
  `DiscreteGL.riccati_poly_factor`, `DiscreteGL.riccati_poly_eq_zero_R1`,
  `DiscreteGL.riccati_poly_eq_zero_R2`, `DiscreteGL.riccati_poly_pos_of_Ioo`,
  `DiscreteGL.riccati_poly_nonneg_of_Icc`, `DiscreteGL.riccati_poly_neg_of_disc_neg`,
  `DiscreteGL.riccati_poly_pos_of_neg_B_of_disc_neg`,
  `DiscreteGL.riccati_antitoneOn_of_neg_B_of_disc_neg`, `DiscreteGL.riccati_le_R1_of_le_R1`,
  `DiscreteGL.riccati_le_R1_of_le_R1_Ici`, `DiscreteGL.riccati_le_max_R2_of_le_R1`,
  `DiscreteGL.riccati_le_max_R2_of_lt_R1`, `DiscreteGL.riccati_le_max_R2_of_lt_R1_Ici`,
  `DiscreteGL.riccati_le_R2_of_le_R2`, `DiscreteGL.riccati_le_R2_of_le_R2_Ici`,
  `DiscreteGL.riccatiAbsorbTime`, `DiscreteGL.riccatiAbsorbTime_def`,
  `DiscreteGL.riccatiAbsorbTime_nonneg`, `DiscreteGL.riccatiAbsorbTime_of_le`,
  `DiscreteGL.riccati_bernoulli_absorbing`, `DiscreteGL.riccati_eventually_le_of_lt_R1`,
  `DiscreteGL.riccati_limsup_le_R2`, `DiscreteGL.riccati_limsup_le_R2_of_nonneg`,
  `DiscreteGL.riccati_ge_R2_of_ge_R2_of_eq`, `DiscreteGL.riccati_tendsto_R2_of_eq`.
* **Erratum and sharpness witnesses**:
  `DiscreteGL.not_riccati_nonincreasing_of_disc_neg`,
  `DiscreteGL.not_riccati_tendsto_R2_of_ineq`, `DiscreteGL.not_riccati_tendsto_R2_of_eq_R1`.

## Source correspondence

`GLEv27_NonlinearAnalysis.tex`:
- Section 2 (`\label{nLDGL1}`, `\eqref{dALS4}`–`\eqref{dANLS14}`): `DiscreteGL.riccatiDisc`,
  `DiscreteGL.riccatiR1`, `DiscreteGL.riccatiR2`, `DiscreteGL.riccati_le_R1_of_le_R1`,
  `DiscreteGL.riccati_le_max_R2_of_lt_R1`, `DiscreteGL.riccati_bernoulli_absorbing`,
  `DiscreteGL.riccati_limsup_le_R2`, `DiscreteGL.riccati_tendsto_R2_of_eq`.
- Section 3 (`\label{Lemma:absorbingmu}`, `\eqref{dALSis5}`): `DiscreteGL.riccatiAbsorbTime`,
  `DiscreteGL.riccati_bernoulli_absorbing`.
- Section 4 (`\label{Theorem:closeness}`, `\eqref{dif1}`–`\eqref{dif4}`):
  `DiscreteGL.scalar_gronwall_le_of_deriv_add_mul_le`,
  `DiscreteGL.scalar_gronwall_le_of_deriv_le`,
  `DiscreteGL.scalar_norm_gronwall_le`, `DiscreteGL.scalar_norm_gronwall_le_zero`.

## Formalization Notes

1. **Discriminant-sign inversion in Case 1 (`\label{nLDGL1}`, `\eqref{dALS0a}`)**
   (`GLEv27_NonlinearAnalysis.tex`, lines 421–430 and 476):
   The paper claims that when $B > 0$ and $D = A^2 - 4 B C < 0$, the quadratic
   $A \chi - B \chi^2 - C$ is strictly positive for all $\chi \in \mathbb{R}$, so
   $\dot{\chi} + A \chi - B \chi^2 - C \le 0$ forces $\dot{\chi} \le 0$ and
   $\chi(t) \le \chi(0)$. Because the leading coefficient of $-B \chi^2 + A \chi - C$ is
   $-B < 0$, the exact opposite holds: $A \chi - B \chi^2 - C < 0$ for every
   $\chi \in \mathbb{R}$ (`DiscreteGL.riccati_poly_neg_of_disc_neg`), and nonincreasingness
   fails (`DiscreteGL.not_riccati_nonincreasing_of_disc_neg`). The sign-corrected inequality
   `B < 0` yields antitone behavior (`DiscreteGL.riccati_antitoneOn_of_neg_B_of_disc_neg`).
2. **Lower-bound and convergence claims in Case 2 (`\label{nLDGL1}`, `\eqref{dANLS0d}`)**
   (`GLEv27_NonlinearAnalysis.tex`, lines 441–445 and 517–531):
   For the differential inequality $\dot{x} + A x - B x^2 - C \le 0$ alone with $D > 0$:
   (a) $x(0) \le R_1$ allows $x(0) = R_1$, where the constant solution $x \equiv R_1$ fails
   to approach $R_2$ (`DiscreteGL.not_riccati_tendsto_R2_of_eq_R1`);
   (b) solutions starting in $(R_2, R_1)$ can cross below $R_2$ and need not converge to $R_2$
   (`DiscreteGL.not_riccati_tendsto_R2_of_ineq`). Under $x(0) < R_1$, the true consequences
   of the Riccati inequality are trapping in $(-\infty, \max(x(0), R_2)]$
   (`DiscreteGL.riccati_le_max_R2_of_lt_R1`), finite-time absorption below any
   $\tilde{\rho} > R_2$ (`DiscreteGL.riccati_bernoulli_absorbing`), and
   $\limsup_{t \to \infty} x(t) \le R_2$ (`DiscreteGL.riccati_limsup_le_R2`). Equality
   $\dot{x} + A x - B x^2 - C = 0$ with $R_2 \le x(0) < R_1$ does yield $x(t) \to R_2$
   (`DiscreteGL.riccati_tendsto_R2_of_eq`).
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2104_00338

/-! ### 1. Scalar Grönwall and $\varepsilon$-Regularized Norm Grönwall Comparison -/

section ScalarGronwall

/-- **Exponential scalar Grönwall inequality** on `[0, T]` with interior derivative hypotheses
and nonzero decay/growth rate `a ≠ 0`: if `f` is continuous on `[0, T]` and satisfies
`f' t + a * f t ≤ b` on `(0, T)`, then `f t ≤ f 0 * exp (-a * t) + (b / a) * (1 - exp (-a * t))`
for all `t ∈ [0, T]`. -/
theorem scalar_gronwall_le_of_deriv_add_mul_le {f f' : ℝ → ℝ} {T a b : ℝ}
    (hf : ContinuousOn f (Icc 0 T))
    (hf' : ∀ t ∈ Ioo 0 T, HasDerivAt f (f' t) t)
    (hineq : ∀ t ∈ Ioo 0 T, f' t + a * f t ≤ b) (ha : a ≠ 0) :
    ∀ t ∈ Icc 0 T, f t ≤ f 0 * Real.exp (-a * t) + (b / a) * (1 - Real.exp (-a * t)) := by
  intro t ht
  let g : ℝ → ℝ := fun s ↦ f s - b / a
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hIoo : Ioo 0 t ⊆ Ioo 0 T := fun _ hs ↦ ⟨hs.1, hs.2.trans_le ht.2⟩
  have hg_cont : ContinuousOn g (Icc 0 t) := (hf.mono hsub).sub continuousOn_const
  have hg_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt g (f' s) s :=
    fun s hs ↦ (hf' s (hIoo hs)).sub_const (b / a)
  have hg_ineq : ∀ s ∈ Ioo 0 t, f' s ≤ (-a) * g s := fun s hs ↦ by
    have hmul : (-a) * (f s - b / a) = -a * f s + b := by
      field_simp [ha]
      ring
    dsimp [g]
    linarith [hineq s (hIoo hs), hmul]
  have hgr := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht.1 hg_cont continuousOn_const
    intervalIntegrable_const hg_deriv hg_ineq
  have hint : ∫ _ in (0 : ℝ)..t, (-a) = -a * t := by
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  rw [hint] at hgr
  have halg : (f 0 - b / a) * Real.exp (-a * t) + b / a =
      f 0 * Real.exp (-a * t) + (b / a) * (1 - Real.exp (-a * t)) := by ring
  dsimp [g] at hgr
  linarith

/-- **Linear scalar Grönwall inequality** (`a = 0` case) on `[0, T]` with interior derivative
hypotheses: if `f` is continuous on `[0, T]` and satisfies `f' t ≤ b` on `(0, T)`, then
`f t ≤ f 0 + b * t` for all `t ∈ [0, T]`. -/
theorem scalar_gronwall_le_of_deriv_le {f f' : ℝ → ℝ} {T b : ℝ}
    (hf : ContinuousOn f (Icc 0 T))
    (hf' : ∀ t ∈ Ioo 0 T, HasDerivAt f (f' t) t)
    (hineq : ∀ t ∈ Ioo 0 T, f' t ≤ b) :
    ∀ t ∈ Icc 0 T, f t ≤ f 0 + b * t := by
  intro t ht
  let g : ℝ → ℝ := fun s ↦ f s - b * s
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hIoo : Ioo 0 t ⊆ Ioo 0 T := fun _ hs ↦ ⟨hs.1, hs.2.trans_le ht.2⟩
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    (hf.mono hsub).sub (continuousOn_const.mul continuousOn_id)
  have hg_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt g (f' s - b) s := fun s hs ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ b * r) b s := by
      simpa using (hasDerivAt_id' s).const_mul b
    exact (hf' s (hIoo hs)).sub hlin
  have hg_ineq : ∀ s ∈ Ioo 0 t, f' s - b ≤ (0 : ℝ) * g s := fun s hs ↦ by
    rw [zero_mul]
    linarith [hineq s (hIoo hs)]
  have hgr := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht.1 hg_cont continuousOn_const
    intervalIntegrable_const hg_deriv hg_ineq
  simp only [intervalIntegral.integral_zero, Real.exp_zero, mul_one, g, mul_zero, sub_zero] at hgr
  linarith

private lemma le_sqrt_sq_add_sq {y ε : ℝ} (hy : 0 ≤ y) :
    y ≤ Real.sqrt (y ^ 2 + ε ^ 2) :=
  (Real.sqrt_sq hy).symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))

private lemma sqrt_reg_continuousOn_and_hasDerivAt {f d : ℝ → ℝ} {T ε : ℝ} (hε : 0 < ε)
    (hf : ContinuousOn f (Icc 0 T)) (hd : ∀ s ∈ Ioo 0 T, HasDerivAt (fun r ↦ f r ^ 2) (d s) s) :
    ContinuousOn (fun s ↦ Real.sqrt (f s ^ 2 + ε ^ 2)) (Icc 0 T) ∧
      ∀ s ∈ Ioo 0 T,
        HasDerivAt (fun r ↦ Real.sqrt (f r ^ 2 + ε ^ 2))
          (d s / (2 * Real.sqrt (f s ^ 2 + ε ^ 2))) s := by
  refine ⟨((hf.pow 2).add continuousOn_const).sqrt, fun s hs ↦ ?_⟩
  have hne : f s ^ 2 + ε ^ 2 ≠ 0 := by positivity
  refine ((Real.hasDerivAt_sqrt hne).comp s ((hd s hs).add_const (ε ^ 2))).congr_deriv ?_
  ring

/-- **$\varepsilon$-regularized norm Grönwall comparison** (`a ≠ 0` case): if `f` is continuous
and nonnegative on `[0, T]`, `f ^ 2` has derivative `d` on `(0, T)`, and
`d t ≤ -2 * a * f t ^ 2 + 2 * b * f t` (`0 ≤ b`) on `(0, T)`, then
`f t ≤ f 0 * exp (-a * t) + (b / a) * (1 - exp (-a * t))` for all `t ∈ [0, T]`. -/
theorem scalar_norm_gronwall_le {f d : ℝ → ℝ} {T a b : ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hf_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ f s ^ 2) (d t) t)
    (hineq : ∀ t ∈ Ioo 0 T, d t ≤ -2 * a * f t ^ 2 + 2 * b * f t)
    (hb : 0 ≤ b) (ha : a ≠ 0) :
    ∀ t ∈ Icc 0 T, f t ≤ f 0 * Real.exp (-a * t) + (b / a) * (1 - Real.exp (-a * t)) := by
  intro t ht
  have hε_bound : ∀ ε > 0,
      f t ≤ Real.sqrt (f 0 ^ 2 + ε ^ 2) * Real.exp (-a * t) +
        ((b + |a| * ε) / a) * (1 - Real.exp (-a * t)) := fun ε hε ↦ by
    let g : ℝ → ℝ := fun s ↦ Real.sqrt (f s ^ 2 + ε ^ 2)
    obtain ⟨hg_cont, hg_deriv⟩ := sqrt_reg_continuousOn_and_hasDerivAt hε hf hd
    have hg_ineq : ∀ s ∈ Ioo 0 T, d s / (2 * g s) + a * g s ≤ b + |a| * ε := fun s hs ↦ by
      have hg_pos : 0 < g s := by dsimp [g]; positivity
      have hgsq : g s ^ 2 = f s ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
      have hg_ge_f : f s ≤ g s := le_sqrt_sq_add_sq (hf_nonneg s (Ioo_subset_Icc_self hs))
      have hnum : d s + 2 * a * g s ^ 2 ≤ 2 * b * f s + 2 * a * ε ^ 2 := by
        have h1 := hineq s hs; rw [hgsq]; linarith
      have hdiv_f : f s / g s ≤ 1 := (div_le_one hg_pos).mpr hg_ge_f
      have hdiv_eps : ε ^ 2 / g s ≤ ε := by rw [div_le_iff₀ hg_pos]; nlinarith [hε]
      have hsplit : d s / (2 * g s) + a * g s = (d s + 2 * a * g s ^ 2) / (2 * g s) := by
        field_simp [hg_pos.ne']
      have hmid : (d s + 2 * a * g s ^ 2) / (2 * g s) ≤ b * (f s / g s) + a * (ε ^ 2 / g s) := by
        have h2 : (2 * b * f s + 2 * a * ε ^ 2) / (2 * g s) =
            b * (f s / g s) + a * (ε ^ 2 / g s) := by field_simp [hg_pos.ne']
        exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq h2
      have hterm1 : b * (f s / g s) ≤ b := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hdiv_f hb
      have hterm2 : a * (ε ^ 2 / g s) ≤ |a| * ε :=
        (mul_le_mul_of_nonneg_right (le_abs_self a) (by positivity)).trans
          (mul_le_mul_of_nonneg_left hdiv_eps (abs_nonneg a))
      linarith
    have hgr := scalar_gronwall_le_of_deriv_add_mul_le hg_cont hg_deriv hg_ineq ha t ht
    exact (le_sqrt_sq_add_sq (hf_nonneg t ht)).trans hgr
  let rhs : ℝ → ℝ := fun ε ↦
    Real.sqrt (f 0 ^ 2 + ε ^ 2) * Real.exp (-a * t) +
      ((b + |a| * ε) / a) * (1 - Real.exp (-a * t))
  have htend : Tendsto rhs (𝓝[>] (0 : ℝ)) (𝓝 (rhs 0)) :=
    (by fun_prop : Continuous rhs).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hrhs0 : rhs 0 = f 0 * Real.exp (-a * t) + (b / a) * (1 - Real.exp (-a * t)) := by
    simp only [rhs, sq, mul_zero, add_zero]
    rw [← sq, Real.sqrt_sq (hf_nonneg 0 ⟨le_rfl, ht.1.trans ht.2⟩)]
  rw [hrhs0] at htend
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε ↦ hε_bound ε hε)

/-- **$\varepsilon$-regularized norm Grönwall comparison** (`a = 0` case): if `f` is continuous
and nonnegative on `[0, T]`, `f ^ 2` has derivative `d` on `(0, T)`, and
`d t ≤ 2 * b * f t` (`0 ≤ b`) on `(0, T)`, then `f t ≤ f 0 + b * t` for all `t ∈ [0, T]`. -/
theorem scalar_norm_gronwall_le_zero {f d : ℝ → ℝ} {T b : ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hf_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ f s ^ 2) (d t) t)
    (hineq : ∀ t ∈ Ioo 0 T, d t ≤ 2 * b * f t) (hb : 0 ≤ b) :
    ∀ t ∈ Icc 0 T, f t ≤ f 0 + b * t := by
  intro t ht
  have hε_bound : ∀ ε > 0, f t ≤ Real.sqrt (f 0 ^ 2 + ε ^ 2) + b * t := fun ε hε ↦ by
    let g : ℝ → ℝ := fun s ↦ Real.sqrt (f s ^ 2 + ε ^ 2)
    obtain ⟨hg_cont, hg_deriv⟩ := sqrt_reg_continuousOn_and_hasDerivAt hε hf hd
    have hg_ineq : ∀ s ∈ Ioo 0 T, d s / (2 * g s) ≤ b := fun s hs ↦ by
      have hg_pos : 0 < g s := by dsimp [g]; positivity
      have hg_ge_f : f s ≤ g s := le_sqrt_sq_add_sq (hf_nonneg s (Ioo_subset_Icc_self hs))
      have h1 : d s / (2 * g s) ≤ b * (f s / g s) := by
        have h2 : (2 * b * f s) / (2 * g s) = b * (f s / g s) := by field_simp [hg_pos.ne']
        exact (div_le_div_of_nonneg_right (hineq s hs) (by positivity)).trans_eq h2
      have h2 : b * (f s / g s) ≤ b := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left ((div_le_one hg_pos).mpr hg_ge_f) hb
      exact h1.trans h2
    have hgr := scalar_gronwall_le_of_deriv_le hg_cont hg_deriv hg_ineq t ht
    exact (le_sqrt_sq_add_sq (hf_nonneg t ht)).trans hgr
  let rhs : ℝ → ℝ := fun ε ↦ Real.sqrt (f 0 ^ 2 + ε ^ 2) + b * t
  have htend : Tendsto rhs (𝓝[>] (0 : ℝ)) (𝓝 (rhs 0)) :=
    (by fun_prop : Continuous rhs).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hrhs0 : rhs 0 = f 0 + b * t := by
    simp only [rhs, sq, mul_zero, add_zero]
    rw [← sq, Real.sqrt_sq (hf_nonneg 0 ⟨le_rfl, ht.1.trans ht.2⟩)]
  rw [hrhs0] at htend
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε ↦ hε_bound ε hε)

end ScalarGronwall

/-! ### 2. Riccati ODI Comparison and Bernoulli Absorption -/

section RiccatiODI

/-- Discriminant `D = A ^ 2 - 4 * B * C` of the quadratic `A * x - B * x ^ 2 - C`. -/
def riccatiDisc (A B C : ℝ) : ℝ := A ^ 2 - 4 * B * C

/-- Definitional formula for `DiscreteGL.riccatiDisc`. -/
theorem riccatiDisc_def (A B C : ℝ) : riccatiDisc A B C = A ^ 2 - 4 * B * C := rfl

/-- At `C = 0`, `DiscreteGL.riccatiDisc` reduces to `A ^ 2`. -/
@[simp, grind =]
theorem riccatiDisc_zero_right (A B : ℝ) : riccatiDisc A B 0 = A ^ 2 := by
  simp [riccatiDisc_def]

/-- Larger equilibrium root `R₁ = (A + √(A ^ 2 - 4 * B * C)) / (2 * B)` of
`A * x - B * x ^ 2 - C = 0`. -/
def riccatiR1 (A B C : ℝ) : ℝ :=
  (A + Real.sqrt (riccatiDisc A B C)) / (2 * B)

/-- Definitional formula for `DiscreteGL.riccatiR1`. -/
theorem riccatiR1_def (A B C : ℝ) :
    riccatiR1 A B C = (A + Real.sqrt (riccatiDisc A B C)) / (2 * B) := rfl

/-- Smaller equilibrium root `R₂ = (A - √(A ^ 2 - 4 * B * C)) / (2 * B)` of
`A * x - B * x ^ 2 - C = 0`. -/
def riccatiR2 (A B C : ℝ) : ℝ :=
  (A - Real.sqrt (riccatiDisc A B C)) / (2 * B)

/-- Definitional formula for `DiscreteGL.riccatiR2`. -/
theorem riccatiR2_def (A B C : ℝ) :
    riccatiR2 A B C = (A - Real.sqrt (riccatiDisc A B C)) / (2 * B) := rfl

/-- For `0 < B`, `DiscreteGL.riccatiR2 A B C ≤ DiscreteGL.riccatiR1 A B C`. -/
theorem riccatiR2_le_riccatiR1 {A B C : ℝ} (hB : 0 < B) :
    riccatiR2 A B C ≤ riccatiR1 A B C := by
  rw [riccatiR2_def, riccatiR1_def]
  exact div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg (riccatiDisc A B C)])
    (by positivity)

/-- For `0 < B` and `0 < DiscreteGL.riccatiDisc A B C`,
`DiscreteGL.riccatiR2 A B C < DiscreteGL.riccatiR1 A B C`. -/
theorem riccatiR2_lt_riccatiR1 {A B C : ℝ} (hB : 0 < B) (hD : 0 < riccatiDisc A B C) :
    riccatiR2 A B C < riccatiR1 A B C := by
  rw [riccatiR2_def, riccatiR1_def]
  have hsq : 0 < Real.sqrt (riccatiDisc A B C) := Real.sqrt_pos.mpr hD
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- For `0 ≤ A`, `0 < B`, and `0 ≤ C`, `0 ≤ DiscreteGL.riccatiR2 A B C`. -/
theorem riccatiR2_nonneg {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hC : 0 ≤ C) :
    0 ≤ riccatiR2 A B C := by
  rw [riccatiR2_def, riccatiDisc_def]
  have hsq : Real.sqrt (A ^ 2 - 4 * B * C) ≤ A :=
    Real.sqrt_le_iff.mpr ⟨hA, by nlinarith [mul_nonneg hB.le hC]⟩
  exact div_nonneg (sub_nonneg.mpr hsq) (mul_nonneg zero_le_two hB.le)

/-- For `0 < A`, `0 < B`, and `0 < C`, `0 < DiscreteGL.riccatiR2 A B C`. -/
theorem riccatiR2_pos {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    0 < riccatiR2 A B C := by
  rw [riccatiR2_def, riccatiDisc_def]
  have hsq : Real.sqrt (A ^ 2 - 4 * B * C) < A :=
    (Real.sqrt_lt' hA).mpr (by nlinarith [mul_pos hB hC])
  exact div_pos (sub_pos.mpr hsq) (mul_pos two_pos hB)

/-- Root gap `R₁ - R₂ = √D / B` for `B ≠ 0`. -/
theorem riccatiR1_sub_riccatiR2 {A B C : ℝ} (hB : B ≠ 0) :
    riccatiR1 A B C - riccatiR2 A B C = Real.sqrt (riccatiDisc A B C) / B := by
  rw [riccatiR1_def, riccatiR2_def]
  field_simp [hB]
  ring

/-- Linearization slope `A - 2 * B * R₂ = √D` for `B ≠ 0`. -/
theorem riccati_sub_two_mul_R2 {A B C : ℝ} (hB : B ≠ 0) :
    A - 2 * B * riccatiR2 A B C = Real.sqrt (riccatiDisc A B C) := by
  rw [riccatiR2_def]
  field_simp [hB]
  ring

/-- Factorization `A * x - B * x ^ 2 - C = B * (R₁ - x) * (x - R₂)` for `B ≠ 0` and
`0 ≤ DiscreteGL.riccatiDisc A B C`. -/
theorem riccati_poly_factor {A B C : ℝ} (hB : B ≠ 0) (hD : 0 ≤ riccatiDisc A B C) (x : ℝ) :
    A * x - B * x ^ 2 - C = B * (riccatiR1 A B C - x) * (x - riccatiR2 A B C) := by
  rw [riccatiR1_def, riccatiR2_def]
  have hs : Real.sqrt (riccatiDisc A B C) ^ 2 = A ^ 2 - 4 * B * C := by
    rw [Real.sq_sqrt hD, riccatiDisc_def]
  field_simp [hB]
  nlinarith [hs]

/-- `DiscreteGL.riccatiR1` solves `A * x - B * x ^ 2 - C = 0` when `B ≠ 0` and `0 ≤ D`. -/
theorem riccati_poly_eq_zero_R1 {A B C : ℝ} (hB : B ≠ 0) (hD : 0 ≤ riccatiDisc A B C) :
    A * riccatiR1 A B C - B * riccatiR1 A B C ^ 2 - C = 0 := by
  rw [riccati_poly_factor hB hD, sub_self, mul_zero, zero_mul]

/-- `DiscreteGL.riccatiR2` solves `A * x - B * x ^ 2 - C = 0` when `B ≠ 0` and `0 ≤ D`. -/
theorem riccati_poly_eq_zero_R2 {A B C : ℝ} (hB : B ≠ 0) (hD : 0 ≤ riccatiDisc A B C) :
    A * riccatiR2 A B C - B * riccatiR2 A B C ^ 2 - C = 0 := by
  rw [riccati_poly_factor hB hD, sub_self, mul_zero]

/-- For `0 < B`, `0 ≤ DiscreteGL.riccatiDisc A B C`, and `R₂ < x < R₁`,
`0 < A * x - B * x ^ 2 - C`. -/
theorem riccati_poly_pos_of_Ioo {A B C x : ℝ} (hB : 0 < B) (hD : 0 ≤ riccatiDisc A B C)
    (hx_lo : riccatiR2 A B C < x) (hx_hi : x < riccatiR1 A B C) :
    0 < A * x - B * x ^ 2 - C := by
  rw [riccati_poly_factor hB.ne' hD]
  exact mul_pos (mul_pos hB (sub_pos.mpr hx_hi)) (sub_pos.mpr hx_lo)

/-- For `0 < B`, `0 ≤ DiscreteGL.riccatiDisc A B C`, and `R₂ ≤ x ≤ R₁`,
`0 ≤ A * x - B * x ^ 2 - C`. -/
theorem riccati_poly_nonneg_of_Icc {A B C x : ℝ} (hB : 0 < B) (hD : 0 ≤ riccatiDisc A B C)
    (hx_lo : riccatiR2 A B C ≤ x) (hx_hi : x ≤ riccatiR1 A B C) :
    0 ≤ A * x - B * x ^ 2 - C := by
  rw [riccati_poly_factor hB.ne' hD]
  exact mul_nonneg (mul_nonneg hB.le (sub_nonneg.mpr hx_hi)) (sub_nonneg.mpr hx_lo)

/-- **True sign of `A * x - B * x ^ 2 - C` under negative discriminant (`0 < B`)**:
when `0 < B` and `DiscreteGL.riccatiDisc A B C < 0`, `A * x - B * x ^ 2 - C < 0` for every
`x : ℝ`. -/
theorem riccati_poly_neg_of_disc_neg {A B C : ℝ} (hB : 0 < B) (hD : riccatiDisc A B C < 0)
    (x : ℝ) : A * x - B * x ^ 2 - C < 0 := by
  rw [riccatiDisc_def] at hD
  have h4 : 4 * B * (A * x - B * x ^ 2 - C) < 0 := by
    nlinarith [sq_nonneg (2 * B * x - A)]
  nlinarith [hB]

/-- Sign-reversed quadratic positivity (`B < 0`, `DiscreteGL.riccatiDisc A B C < 0`):
when `B < 0` and `A ^ 2 - 4 * B * C < 0`, `0 < A * x - B * x ^ 2 - C` for all `x : ℝ`. -/
theorem riccati_poly_pos_of_neg_B_of_disc_neg {A B C : ℝ} (hB : B < 0)
    (hD : riccatiDisc A B C < 0) (x : ℝ) : 0 < A * x - B * x ^ 2 - C := by
  rw [riccatiDisc_def] at hD
  have h4 : 4 * B * (A * x - B * x ^ 2 - C) < 0 := by
    nlinarith [sq_nonneg (2 * B * x - A)]
  nlinarith [hB]

private lemma le_of_Ioo_hasDerivAt_nonpos_of_gt {y y' : ℝ → ℝ} {T B : ℝ}
    (hy : ContinuousOn y (Icc 0 T))
    (hyd : ∀ s ∈ Ioo 0 T, HasDerivAt y (y' s) s)
    (hy0 : y 0 ≤ B) (hdec : ∀ s ∈ Ioo 0 T, B < y s → y' s ≤ 0) :
    ∀ t ∈ Icc 0 T, y t ≤ B := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · exact hy0
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hT_pos : 0 < T := ht_pos.trans_le ht.2
  have hcont0 : ContinuousWithinAt y (Icc 0 T) 0 := hy 0 ⟨le_rfl, hT_pos.le⟩
  have hmem : {s | y s ≤ B + η} ∈ 𝓝[≥] (0 : ℝ) := by
    rw [← nhdsWithin_Icc_eq_nhdsGE hT_pos]
    exact hcont0.tendsto (Iic_mem_nhds (by linarith))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    mem_nhdsGE_iff_exists_Ico_subset.mp (inter_mem hmem (Ico_mem_nhdsGE ht_pos))
  let ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have hε_mem : ε ∈ Ico 0 δ := ⟨hε_pos.le, half_lt_self hδ_pos⟩
  have hyε : y ε ≤ B + η := (hδ_sub hε_mem).1
  have hε_lt_t : ε < t := (hδ_sub hε_mem).2.2
  let z : ℝ → ℝ := fun s ↦ y (ε + s)
  let z' : ℝ → ℝ := fun s ↦ y' (ε + s)
  have hz_cont : ContinuousOn z (Ico 0 (T - ε)) := by
    refine hy.comp (continuousOn_const.add continuousOn_id) fun s hs ↦ ?_
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hz_deriv : ∀ s ∈ Ico 0 (T - ε), HasDerivWithinAt z (z' s) (Ici s) s := fun s hs ↦ by
    have hsT : ε + s ∈ Ioo 0 T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hd : HasDerivAt z (y' (ε + s) * 1) s :=
      (hyd (ε + s) hsT).comp s ((hasDerivAt_id' s).const_add ε)
    exact (hd.congr_deriv (mul_one _)).hasDerivWithinAt
  have hz_dec : ∀ s ∈ Ico 0 (T - ε), B + η < z s → z' s ≤ 0 := fun s hs hgt ↦
    hdec (ε + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (by linarith)
  have hz0 : z 0 ≤ B + η := by simpa [z] using hyε
  have hz_le := ODE.le_of_hasDerivWithinAt_nonpos_of_gt hz_cont hz_deriv hz0 hz_dec
  rcases lt_or_eq_of_le ht.2 with ht_lt | rfl
  · have hsub := hz_le (t - ε) ⟨sub_nonneg.mpr hε_lt_t.le, by linarith⟩
    simpa [z] using hsub
  · have hcontT : Tendsto y (𝓝[Icc 0 t] t) (𝓝 (y t)) := (hy t ⟨hT_pos.le, le_rfl⟩).tendsto
    rw [nhdsWithin_Icc_eq_nhdsLE hT_pos] at hcontT
    have htend : Tendsto y (𝓝[<] t) (𝓝 (y t)) :=
      hcontT.mono_left (nhdsWithin_mono t Iio_subset_Iic_self)
    have hev : ∀ᶠ u in 𝓝[<] t, y u ≤ B + η := by
      refine mem_of_superset (Ico_mem_nhdsLT hε_lt_t) fun u hu ↦ ?_
      have hsub := hz_le (u - ε) ⟨sub_nonneg.mpr hu.1, by linarith [hu.2]⟩
      simpa [z] using hsub
    exact le_of_tendsto htend hev

/-- **Sign-corrected negative-discriminant monotonicity (`B < 0`)**:
if `B < 0`, `DiscreteGL.riccatiDisc A B C < 0`, `x` is continuous on `[0, T]`, and
`x' t + A * x t - B * x t ^ 2 - C ≤ 0` on `(0, T)`, then `x` is antitone on `[0, T]` and
satisfies `x t ≤ x 0` for all `t ∈ [0, T]`. -/
theorem riccati_antitoneOn_of_neg_B_of_disc_neg {A B C T : ℝ} {x x' : ℝ → ℝ}
    (hB : B < 0) (hD : riccatiDisc A B C < 0)
    (hx : ContinuousOn x (Icc 0 T))
    (hxd : ∀ t ∈ Ioo 0 T, HasDerivAt x (x' t) t)
    (hineq : ∀ t ∈ Ioo 0 T, x' t + A * x t - B * x t ^ 2 - C ≤ 0) :
    AntitoneOn x (Icc 0 T) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := x') (convex_Icc 0 T) hx ?_ ?_
  · intro t ht
    rw [interior_Icc] at ht
    exact (hxd t ht).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    linarith [hineq t ht, riccati_poly_pos_of_neg_B_of_disc_neg hB hD (x t)]

/-- **Upper trapping at `R₁`**:
if `0 < B`, `0 ≤ DiscreteGL.riccatiDisc A B C`, `x` is continuous on `[0, T]`,
`x' t + A * x t - B * x t ^ 2 - C ≤ 0` on `(0, T)`, and `x 0 ≤ DiscreteGL.riccatiR1 A B C`,
then `x t ≤ DiscreteGL.riccatiR1 A B C` for all `t ∈ [0, T]`. -/
theorem riccati_le_R1_of_le_R1 {A B C T : ℝ} {x x' : ℝ → ℝ}
    (hB : 0 < B) (hD : 0 ≤ riccatiDisc A B C)
    (hx : ContinuousOn x (Icc 0 T))
    (hxd : ∀ t ∈ Ioo 0 T, HasDerivAt x (x' t) t)
    (hineq : ∀ t ∈ Ioo 0 T, x' t + A * x t - B * x t ^ 2 - C ≤ 0)
    (hx0 : x 0 ≤ riccatiR1 A B C) :
    ∀ t ∈ Icc 0 T, x t ≤ riccatiR1 A B C := by
  intro t ht
  by_contra hgt
  push Not at hgt
  set R₁ := riccatiR1 A B C
  set R₂ := riccatiR2 A B C
  let S : Set ℝ := {s ∈ Icc 0 t | x s ≤ R₁}
  have hS_closed : IsClosed S :=
    (hx.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht.1⟩, hx0⟩
  have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  let t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₀_lt : t₀ < t := lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ by linarith [heq ▸ ht₀_mem.2]
  have hx_gt : ∀ s ∈ Ioc t₀ t, R₁ < x s := fun s hs ↦ by
    by_contra hle
    exact not_le_of_gt hs.1 (le_csSup hS_bdd ⟨⟨ht₀_mem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hle⟩)
  let z : ℝ → ℝ := fun s ↦ x s - R₁
  have hsub_t₀t : Icc t₀ t ⊆ Icc 0 T := Icc_subset_Icc ht₀_mem.1.1 ht.2
  have hz_cont : ContinuousOn z (Icc t₀ t) := (hx.mono hsub_t₀t).sub continuousOn_const
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hz_cont).bddAbove
  let L : ℝ := B * (max M 0 + (R₁ - R₂))
  have hz_deriv : ∀ s ∈ Ioo t₀ t, HasDerivAt z (x' s) s := fun s hs ↦
    (hxd s ⟨ht₀_mem.1.1.trans_lt hs.1, hs.2.trans_le ht.2⟩).sub_const R₁
  have hz_ineq : ∀ s ∈ Ioo t₀ t, x' s ≤ L * z s := fun s hs ↦ by
    have hs_in : s ∈ Ioo 0 T := ⟨ht₀_mem.1.1.trans_lt hs.1, hs.2.trans_le ht.2⟩
    have hfac : -(A * x s - B * x s ^ 2 - C) = B * (x s - R₁) * (x s - R₂) := by
      rw [riccati_poly_factor hB.ne' hD (x s)]
      ring
    have hz_pos : 0 < z s := sub_pos.mpr (hx_gt s ⟨hs.1, hs.2.le⟩)
    have hxR2_le : x s - R₂ ≤ max M 0 + (R₁ - R₂) := by
      have hzs : z s ≤ M := hM ⟨s, Ioo_subset_Icc_self hs, rfl⟩
      have : z s ≤ max M 0 := hzs.trans (le_max_left M 0)
      dsimp [z] at this
      linarith
    have hprod : B * z s * (x s - R₂) ≤ B * z s * (max M 0 + (R₁ - R₂)) :=
      mul_le_mul_of_nonneg_left hxR2_le (mul_nonneg hB.le hz_pos.le)
    have hineq_s := hineq s hs_in
    dsimp only [z, L] at hprod ⊢
    linarith
  have hgr := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht₀_lt.le hz_cont continuousOn_const
    intervalIntegrable_const hz_deriv hz_ineq
  have hz_t₀ : z t₀ ≤ 0 := sub_nonpos.mpr ht₀_mem.2
  have hzt_le : z t ≤ 0 :=
    hgr.trans (mul_nonpos_of_nonpos_of_nonneg hz_t₀ (Real.exp_pos _).le)
  dsimp [z] at hzt_le
  linarith

/-- Global half-line version of `DiscreteGL.riccati_le_R1_of_le_R1`. -/
theorem riccati_le_R1_of_le_R1_Ici {A B C : ℝ} {x x' : ℝ → ℝ}
    (hB : 0 < B) (hD : 0 ≤ riccatiDisc A B C)
    (hx : ContinuousOn x (Ici 0))
    (hxd : ∀ t ∈ Ioi 0, HasDerivAt x (x' t) t)
    (hineq : ∀ t ∈ Ioi 0, x' t + A * x t - B * x t ^ 2 - C ≤ 0)
    (hx0 : x 0 ≤ riccatiR1 A B C) :
    ∀ t ∈ Ici 0, x t ≤ riccatiR1 A B C := fun t ht ↦
  riccati_le_R1_of_le_R1 hB hD (hx.mono Icc_subset_Ici_self)
    (fun s hs ↦ hxd s hs.1) (fun s hs ↦ hineq s hs.1) hx0 t ⟨ht, le_rfl⟩

/-- **Invariant sublevel `[−∞, max (x 0) R₂]` when `x 0 ≤ R₁`**:
under `0 < B`, `0 ≤ DiscreteGL.riccatiDisc A B C`, and `x 0 ≤ DiscreteGL.riccatiR1 A B C`,
every continuous solution to `x' + A * x - B * x ^ 2 - C ≤ 0` on `[0, T]` satisfies
`x t ≤ max (x 0) (DiscreteGL.riccatiR2 A B C)` for all `t ∈ [0, T]`. -/
theorem riccati_le_max_R2_of_le_R1 {A B C T : ℝ} {x x' : ℝ → ℝ}
    (hB : 0 < B) (hD : 0 ≤ riccatiDisc A B C)
    (hx : ContinuousOn x (Icc 0 T))
    (hxd : ∀ t ∈ Ioo 0 T, HasDerivAt x (x' t) t)
    (hineq : ∀ t ∈ Ioo 0 T, x' t + A * x t - B * x t ^ 2 - C ≤ 0)
    (hx0 : x 0 ≤ riccatiR1 A B C) :
    ∀ t ∈ Icc 0 T, x t ≤ max (x 0) (riccatiR2 A B C) := by
  have hx_R1 := riccati_le_R1_of_le_R1 hB hD hx hxd hineq hx0
  refine le_of_Ioo_hasDerivAt_nonpos_of_gt hx hxd (le_max_left _ _) fun s hs hgt ↦ ?_
  have hs_lo : riccatiR2 A B C ≤ x s := (le_max_right (x 0) (riccatiR2 A B C)).trans hgt.le
  have hs_hi : x s ≤ riccatiR1 A B C := hx_R1 s (Ioo_subset_Icc_self hs)
  have hpoly := riccati_poly_nonneg_of_Icc hB hD hs_lo hs_hi
  linarith [hineq s hs]

/-- **Strict trapping below `R₁` when `x 0 < R₁`**:
for `0 < B`, `0 < DiscreteGL.riccatiDisc A B C`, and `x 0 < DiscreteGL.riccatiR1 A B C`,
every continuous solution to `x' + A * x - B * x ^ 2 - C ≤ 0` on `[0, T]` satisfies both
`x t ≤ max (x 0) (DiscreteGL.riccatiR2 A B C)` and `x t < DiscreteGL.riccatiR1 A B C`
for all `t ∈ [0, T]`. -/
theorem riccati_le_max_R2_of_lt_R1 {A B C T : ℝ} {x x' : ℝ → ℝ}
    (hB : 0 < B) (hD : 0 < riccatiDisc A B C)
    (hx : ContinuousOn x (Icc 0 T))
    (hxd : ∀ t ∈ Ioo 0 T, HasDerivAt x (x' t) t)
    (hineq : ∀ t ∈ Ioo 0 T, x' t + A * x t - B * x t ^ 2 - C ≤ 0)
    (hx0 : x 0 < riccatiR1 A B C) :
    ∀ t ∈ Icc 0 T, x t ≤ max (x 0) (riccatiR2 A B C) ∧ x t < riccatiR1 A B C := by
  have hmax : max (x 0) (riccatiR2 A B C) < riccatiR1 A B C :=
    max_lt hx0 (riccatiR2_lt_riccatiR1 hB hD)
  have hle := riccati_le_max_R2_of_le_R1 hB hD.le hx hxd hineq hx0.le
  exact fun t ht ↦ ⟨hle t ht, (hle t ht).trans_lt hmax⟩

/-- Global half-line version of `DiscreteGL.riccati_le_max_R2_of_lt_R1`. -/
theorem riccati_le_max_R2_of_lt_R1_Ici {A B C : ℝ} {x x' : ℝ → ℝ}
    (hB : 0 < B) (hD : 0 < riccatiDisc A B C)
    (hx : ContinuousOn x (Ici 0))
    (hxd : ∀ t ∈ Ioi 0, HasDerivAt x (x' t) t)
    (hineq : ∀ t ∈ Ioi 0, x' t + A * x t - B * x t ^ 2 - C ≤ 0)
    (hx0 : x 0 < riccatiR1 A B C) :
    ∀ t ∈ Ici 0, x t ≤ max (x 0) (riccatiR2 A B C) ∧ x t < riccatiR1 A B C := fun t ht ↦
  riccati_le_max_R2_of_lt_R1 hB hD (hx.mono Icc_subset_Ici_self)
    (fun s hs ↦ hxd s hs.1) (fun s hs ↦ hineq s hs.1) hx0 t ⟨ht, le_rfl⟩

/-- **Lower trapping at `R₂`**:
under `0 < B`, `0 ≤ DiscreteGL.riccatiDisc A B C`, and `x 0 ≤ DiscreteGL.riccatiR2 A B C`,
every continuous solution to `x' + A * x - B * x ^ 2 - C ≤ 0` on `[0, T]` satisfies
`x t ≤ DiscreteGL.riccatiR2 A B C` for all `t ∈ [0, T]`. -/
theorem riccati_le_R2_of_le_R2 {A B C T : ℝ} {x x' : ℝ → ℝ}
    (hB : 0 < B) (hD : 0 ≤ riccatiDisc A B C)
    (hx : ContinuousOn x (Icc 0 T))
    (hxd : ∀ t ∈ Ioo 0 T, HasDerivAt x (x' t) t)
    (hineq : ∀ t ∈ Ioo 0 T, x' t + A * x t - B * x t ^ 2 - C ≤ 0)
    (hx0 : x 0 ≤ riccatiR2 A B C) :
    ∀ t ∈ Icc 0 T, x t ≤ riccatiR2 A B C := by
  have hx0' : x 0 ≤ riccatiR1 A B C := hx0.trans (riccatiR2_le_riccatiR1 hB)
  have hle := riccati_le_max_R2_of_le_R1 hB hD hx hxd hineq hx0'
  intro t ht
  simpa [max_eq_right hx0] using hle t ht

/-- Global half-line version of `DiscreteGL.riccati_le_R2_of_le_R2`. -/
theorem riccati_le_R2_of_le_R2_Ici {A B C : ℝ} {x x' : ℝ → ℝ}
    (hB : 0 < B) (hD : 0 ≤ riccatiDisc A B C)
    (hx : ContinuousOn x (Ici 0))
    (hxd : ∀ t ∈ Ioi 0, HasDerivAt x (x' t) t)
    (hineq : ∀ t ∈ Ioi 0, x' t + A * x t - B * x t ^ 2 - C ≤ 0)
    (hx0 : x 0 ≤ riccatiR2 A B C) :
    ∀ t ∈ Ici 0, x t ≤ riccatiR2 A B C := fun t ht ↦
  riccati_le_R2_of_le_R2 hB hD (hx.mono Icc_subset_Ici_self)
    (fun s hs ↦ hxd s hs.1) (fun s hs ↦ hineq s hs.1) hx0 t ⟨ht, le_rfl⟩

/-- Explicit Bernoulli absorption entry time for the Riccati differential inequality when
`x 0 ≤ r < DiscreteGL.riccatiR1 A B C` and `DiscreteGL.riccatiR2 A B C < ρtilde`. -/
def riccatiAbsorbTime (A B C r ρtilde : ℝ) : ℝ :=
  let K := Real.sqrt (riccatiDisc A B C)
  if r ≤ ρtilde then 0
  else max 0 (K⁻¹ * Real.log (((ρtilde - riccatiR2 A B C)⁻¹ - B / K) /
    ((r - riccatiR2 A B C)⁻¹ - B / K)))

/-- Definitional formula for `DiscreteGL.riccatiAbsorbTime`. -/
theorem riccatiAbsorbTime_def (A B C r ρtilde : ℝ) :
    riccatiAbsorbTime A B C r ρtilde =
      let K := Real.sqrt (riccatiDisc A B C)
      if r ≤ ρtilde then 0
      else max 0 (K⁻¹ * Real.log (((ρtilde - riccatiR2 A B C)⁻¹ - B / K) /
        ((r - riccatiR2 A B C)⁻¹ - B / K))) := rfl

/-- `DiscreteGL.riccatiAbsorbTime` is always nonnegative. -/
theorem riccatiAbsorbTime_nonneg (A B C r ρtilde : ℝ) :
    0 ≤ riccatiAbsorbTime A B C r ρtilde := by
  rw [riccatiAbsorbTime_def]
  split_ifs
  · exact le_rfl
  · exact le_max_left _ _

/-- When `r ≤ ρtilde`, `DiscreteGL.riccatiAbsorbTime` vanishes. -/
@[simp, grind =]
theorem riccatiAbsorbTime_of_le {A B C r ρtilde : ℝ} (h : r ≤ ρtilde) :
    riccatiAbsorbTime A B C r ρtilde = 0 := by
  simp [riccatiAbsorbTime_def, h]

/-- **Bernoulli finite-time absorbing bound**:
for `0 < B`, `0 < DiscreteGL.riccatiDisc A B C`, `x 0 ≤ r < DiscreteGL.riccatiR1 A B C`, and
`DiscreteGL.riccatiR2 A B C < ρtilde`, any continuous global solution to
`x' + A * x - B * x ^ 2 - C ≤ 0` on `[0, ∞)` enters `(-∞, ρtilde]` by time
`DiscreteGL.riccatiAbsorbTime A B C r ρtilde` and stays there for all later times. -/
theorem riccati_bernoulli_absorbing {A B C r ρtilde : ℝ} {x x' : ℝ → ℝ}
    (hB : 0 < B) (hD : 0 < riccatiDisc A B C)
    (hx : ContinuousOn x (Ici 0))
    (hxd : ∀ t ∈ Ioi 0, HasDerivAt x (x' t) t)
    (hineq : ∀ t ∈ Ioi 0, x' t + A * x t - B * x t ^ 2 - C ≤ 0)
    (hx0 : x 0 ≤ r) (hr : r < riccatiR1 A B C) (hρ : riccatiR2 A B C < ρtilde) :
    ∀ t ≥ riccatiAbsorbTime A B C r ρtilde, x t ≤ ρtilde := by
  intro t ht
  have ht0 : 0 ≤ t := (riccatiAbsorbTime_nonneg A B C r ρtilde).trans ht
  by_cases hrρ : r ≤ ρtilde
  · have hx_le := (riccati_le_max_R2_of_lt_R1_Ici hB hD hx hxd hineq (hx0.trans_lt hr) t ht0).1
    exact hx_le.trans (max_le (hx0.trans hrρ) hρ.le)
  have hρr : ρtilde < r := lt_of_not_ge hrρ
  by_cases hhit : ∃ s ∈ Icc 0 t, x s ≤ riccatiR2 A B C
  · obtain ⟨s, hs, hxs⟩ := hhit
    let y : ℝ → ℝ := fun u ↦ x (s + u)
    let y' : ℝ → ℝ := fun u ↦ x' (s + u)
    have hy_cont : ContinuousOn y (Icc 0 (t - s)) := by
      refine hx.comp (continuousOn_const.add continuousOn_id) fun u hu ↦ ?_
      change 0 ≤ s + u
      linarith [hs.1, hu.1]
    have hy_deriv : ∀ u ∈ Ioo 0 (t - s), HasDerivAt y (y' u) u := fun u hu ↦ by
      have hsu : 0 < s + u := by linarith [hs.1, hu.1]
      have hd : HasDerivAt y (x' (s + u) * 1) u :=
        (hxd (s + u) hsu).comp u ((hasDerivAt_id' u).const_add s)
      exact hd.congr_deriv (mul_one _)
    have hy_ineq : ∀ u ∈ Ioo 0 (t - s), y' u + A * y u - B * y u ^ 2 - C ≤ 0 := fun u hu ↦
      hineq (s + u) (show 0 < s + u by linarith [hs.1, hu.1])
    have hy0 : y 0 ≤ riccatiR2 A B C := by simpa [y] using hxs
    have hle := riccati_le_R2_of_le_R2 hB hD.le hy_cont hy_deriv hy_ineq hy0 (t - s)
      ⟨sub_nonneg.mpr hs.2, le_rfl⟩
    have hxt : x t ≤ riccatiR2 A B C := by simpa [y] using hle
    exact hxt.trans hρ.le
  push Not at hhit
  set R₁ := riccatiR1 A B C
  set R₂ := riccatiR2 A B C
  set K : ℝ := Real.sqrt (riccatiDisc A B C)
  have hK : 0 < K := Real.sqrt_pos.mpr hD
  have hgap : R₁ - R₂ = K / B := riccatiR1_sub_riccatiR2 hB.ne'
  have hslope : A - 2 * B * R₂ = K := riccati_sub_two_mul_R2 hB.ne'
  have hpolyR2 : A * R₂ - B * R₂ ^ 2 - C = 0 := riccati_poly_eq_zero_R2 hB.ne' hD.le
  have hrR2 : 0 < r - R₂ := sub_pos.mpr (hρ.trans hρr)
  have hρR2 : 0 < ρtilde - R₂ := sub_pos.mpr hρ
  have hnum_den : (r - R₂)⁻¹ - B / K > 0 := by
    have hlt : r - R₂ < K / B := by linarith [hgap, hr]
    have hinv : B / K < (r - R₂)⁻¹ := by
      rw [← inv_div K B]
      exact (inv_lt_inv₀ (by positivity) hrR2).mpr hlt
    linarith
  have hρ_gt : (r - R₂)⁻¹ - B / K < (ρtilde - R₂)⁻¹ - B / K := by
    have hinv : (r - R₂)⁻¹ < (ρtilde - R₂)⁻¹ := (inv_lt_inv₀ hrR2 hρR2).mpr (by linarith)
    linarith
  let φ : ℝ → ℝ := fun s ↦ (x s - R₂)⁻¹ - B / K
  let φ' : ℝ → ℝ := fun s ↦ -(x' s) / (x s - R₂) ^ 2
  have hφ_cont : ContinuousOn φ (Icc 0 t) := by
    refine ((hx.mono Icc_subset_Ici_self).sub continuousOn_const).inv₀ ?_ |>.sub
      continuousOn_const
    intro s hs
    exact sub_ne_zero.mpr (hhit s hs).ne'
  have hφ_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt φ (φ' s) s := fun s hs ↦ by
    have hne : x s - R₂ ≠ 0 := sub_ne_zero.mpr (hhit s (Ioo_subset_Icc_self hs)).ne'
    exact (((hxd s hs.1).sub_const R₂).inv hne).sub_const (B / K) |>.congr_deriv (by
      dsimp [φ'])
  have hφ_ineq : ∀ s ∈ Ioo 0 t, 0 ≤ φ' s + (-K) * φ s := fun s hs ↦ by
    have hz_pos : 0 < x s - R₂ := sub_pos.mpr (hhit s (Ioo_subset_Icc_self hs))
    set z : ℝ := x s - R₂
    have halg : x' s + K * z - B * z ^ 2 = x' s + A * x s - B * x s ^ 2 - C := by
      have hx_eq : x s = z + R₂ := by dsimp [z]; ring
      rw [hx_eq]
      linear_combination hslope.symm * z - hpolyR2
    have hcomb : φ' s + (-K) * φ s = -(x' s + K * z - B * z ^ 2) / z ^ 2 := by
      change -(x' s) / z ^ 2 + (-K) * (z⁻¹ - B / K) = -(x' s + K * z - B * z ^ 2) / z ^ 2
      field_simp [hz_pos.ne', hK.ne']
      ring
    rw [hcomb, halg]
    exact div_nonneg (neg_nonneg.mpr (hineq s hs.1)) (sq_nonneg _)
  have hgr := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht0 hφ_cont
    continuousOn_const intervalIntegrable_const hφ_deriv hφ_ineq
  have hint : -(∫ _ in (0 : ℝ)..t, (-K)) = K * t := by
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  rw [hint] at hgr
  have hφ0_ge : (r - R₂)⁻¹ - B / K ≤ φ 0 := by
    have hx0R2 : 0 < x 0 - R₂ := sub_pos.mpr (hhit 0 ⟨le_rfl, ht0⟩)
    dsimp [φ]; linarith [(inv_le_inv₀ hrR2 hx0R2).mpr (by linarith)]
  have hlog_le : Real.log (((ρtilde - R₂)⁻¹ - B / K) / ((r - R₂)⁻¹ - B / K)) ≤ K * t := by
    rw [riccatiAbsorbTime_def, ite_eq_right_iff.mpr fun h ↦ absurd h hrρ] at ht
    have hkt : K⁻¹ * Real.log (((ρtilde - R₂)⁻¹ - B / K) / ((r - R₂)⁻¹ - B / K)) ≤ t :=
      (le_max_right _ _).trans ht
    simpa [mul_assoc, mul_inv_cancel₀ hK.ne', hK.ne'] using mul_le_mul_of_nonneg_left hkt hK.le
  have hexp_ge : ((ρtilde - R₂)⁻¹ - B / K) / ((r - R₂)⁻¹ - B / K) ≤ Real.exp (K * t) := by
    have hratio_pos : 0 < ((ρtilde - R₂)⁻¹ - B / K) / ((r - R₂)⁻¹ - B / K) :=
      div_pos (hnum_den.trans hρ_gt) hnum_den
    simpa [Real.exp_log hratio_pos] using Real.exp_le_exp.mpr hlog_le
  have hmul_exp : (ρtilde - R₂)⁻¹ - B / K ≤ ((r - R₂)⁻¹ - B / K) * Real.exp (K * t) := by
    simpa [mul_div_cancel₀ _ hnum_den.ne'] using mul_le_mul_of_nonneg_left hexp_ge hnum_den.le
  have hφt_ge : (ρtilde - R₂)⁻¹ ≤ (x t - R₂)⁻¹ := by
    have h2 : ((r - R₂)⁻¹ - B / K) * Real.exp (K * t) ≤ φ 0 * Real.exp (K * t) :=
      mul_le_mul_of_nonneg_right hφ0_ge (Real.exp_pos _).le
    have h3 : (ρtilde - R₂)⁻¹ - B / K ≤ φ t := (hmul_exp.trans h2).trans hgr
    dsimp [φ] at h3; linarith
  have hxtR2 : 0 < x t - R₂ := sub_pos.mpr (hhit t ⟨ht0, le_rfl⟩)
  linarith [(inv_le_inv₀ hρR2 hxtR2).mp hφt_ge]

/-- Eventual upper bound `∀ᶠ t in atTop, x t ≤ ρtilde` for every `ρtilde > riccatiR2 A B C`
when `x 0 < riccatiR1 A B C`. -/
theorem riccati_eventually_le_of_lt_R1 {A B C ρtilde : ℝ} {x x' : ℝ → ℝ}
    (hB : 0 < B) (hD : 0 < riccatiDisc A B C)
    (hx : ContinuousOn x (Ici 0))
    (hxd : ∀ t ∈ Ioi 0, HasDerivAt x (x' t) t)
    (hineq : ∀ t ∈ Ioi 0, x' t + A * x t - B * x t ^ 2 - C ≤ 0)
    (hx0 : x 0 < riccatiR1 A B C) (hρ : riccatiR2 A B C < ρtilde) :
    ∀ᶠ t in atTop, x t ≤ ρtilde :=
  eventually_ge_atTop (riccatiAbsorbTime A B C (x 0) ρtilde) |>.mono fun t ht ↦
    riccati_bernoulli_absorbing hB hD hx hxd hineq le_rfl hx0 hρ t ht

/-- **Asymptotic `limsup` bound `limsup x atTop ≤ riccatiR2 A B C`** for cobounded-below
global solutions of `x' + A * x - B * x ^ 2 - C ≤ 0` with `x 0 < riccatiR1 A B C`. -/
theorem riccati_limsup_le_R2 {A B C : ℝ} {x x' : ℝ → ℝ}
    (hB : 0 < B) (hD : 0 < riccatiDisc A B C)
    (hx : ContinuousOn x (Ici 0))
    (hxd : ∀ t ∈ Ioi 0, HasDerivAt x (x' t) t)
    (hineq : ∀ t ∈ Ioi 0, x' t + A * x t - B * x t ^ 2 - C ≤ 0)
    (hx0 : x 0 < riccatiR1 A B C)
    (hx_bdd : IsCoboundedUnder (· ≤ ·) atTop x) :
    limsup x atTop ≤ riccatiR2 A B C := by
  refine le_of_forall_gt_imp_ge_of_dense fun ρtilde hρ ↦ ?_
  exact limsup_le_of_le hx_bdd (riccati_eventually_le_of_lt_R1 hB hD hx hxd hineq hx0 hρ)

/-- Specialization of `DiscreteGL.riccati_limsup_le_R2` for nonnegative trajectories on
`[0, ∞)`. -/
theorem riccati_limsup_le_R2_of_nonneg {A B C : ℝ} {x x' : ℝ → ℝ}
    (hB : 0 < B) (hD : 0 < riccatiDisc A B C)
    (hx : ContinuousOn x (Ici 0))
    (hxd : ∀ t ∈ Ioi 0, HasDerivAt x (x' t) t)
    (hineq : ∀ t ∈ Ioi 0, x' t + A * x t - B * x t ^ 2 - C ≤ 0)
    (hx0 : x 0 < riccatiR1 A B C)
    (hx_nn : ∀ t ∈ Ici 0, 0 ≤ x t) :
    limsup x atTop ≤ riccatiR2 A B C :=
  riccati_limsup_le_R2 hB hD hx hxd hineq hx0
    (isCoboundedUnder_le_of_eventually_le (l := atTop) (x := (0 : ℝ))
      (eventually_ge_atTop 0 |>.mono hx_nn))

/-- **Lower invariance at `R₂` for the Riccati ODE equality**:
when `0 < B`, `0 ≤ DiscreteGL.riccatiDisc A B C`, `x 0 ≤ riccatiR1 A B C`,
`riccatiR2 A B C ≤ x 0`, and `x' t + A * x t - B * x t ^ 2 - C = 0` on `(0, ∞)`,
we have `riccatiR2 A B C ≤ x t` for all `t ≥ 0`. -/
theorem riccati_ge_R2_of_ge_R2_of_eq {A B C : ℝ} {x x' : ℝ → ℝ}
    (hB : 0 < B) (hD : 0 ≤ riccatiDisc A B C)
    (hx : ContinuousOn x (Ici 0))
    (hxd : ∀ t ∈ Ioi 0, HasDerivAt x (x' t) t)
    (heq : ∀ t ∈ Ioi 0, x' t + A * x t - B * x t ^ 2 - C = 0)
    (hx0_lo : riccatiR2 A B C ≤ x 0) (hx0_hi : x 0 ≤ riccatiR1 A B C) :
    ∀ t ∈ Ici 0, riccatiR2 A B C ≤ x t := by
  have hx_le_R1 : ∀ t ∈ Ici 0, x t ≤ riccatiR1 A B C :=
    riccati_le_R1_of_le_R1_Ici hB hD hx hxd (fun t ht ↦ (heq t ht).le) hx0_hi
  intro t ht
  by_contra hlt
  push Not at hlt
  set R₁ := riccatiR1 A B C
  set R₂ := riccatiR2 A B C
  let S : Set ℝ := {s ∈ Icc 0 t | R₂ ≤ x s}
  have hS_closed : IsClosed S :=
    (hx.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have ht₀_mem : sSup S ∈ S :=
    hS_closed.csSup_mem ⟨0, ⟨le_rfl, ht⟩, hx0_lo⟩ ⟨t, fun _ hs ↦ hs.1.2⟩
  set t₀ : ℝ := sSup S
  have ht₀_lt : t₀ < t := lt_of_le_of_ne ht₀_mem.1.2 fun h ↦ by linarith [h ▸ ht₀_mem.2]
  have hx_lt : ∀ s ∈ Ioc t₀ t, x s < R₂ := fun s hs ↦ by
    by_contra hge
    exact not_le_of_gt hs.1
      (le_csSup ⟨t, fun _ hu ↦ hu.1.2⟩ ⟨⟨ht₀_mem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hge⟩)
  let w : ℝ → ℝ := fun s ↦ R₂ - x s
  have hw_cont : ContinuousOn w (Icc t₀ t) :=
    continuousOn_const.sub (hx.mono fun _ hu ↦ ht₀_mem.1.1.trans hu.1)
  have hw_deriv : ∀ s ∈ Ioo t₀ t, HasDerivAt w (-x' s) s := fun s hs ↦
    ((hxd s (ht₀_mem.1.1.trans_lt hs.1)).const_sub R₂)
  have hw_ineq : ∀ s ∈ Ioo t₀ t, -x' s ≤ (0 : ℝ) * w s := fun s hs ↦ by
    have hs0 : 0 < s := ht₀_mem.1.1.trans_lt hs.1
    have hfac := riccati_poly_factor hB.ne' hD (x s)
    have hx_le := hx_le_R1 s hs0.le
    have hx_lt_s := hx_lt s ⟨hs.1, hs.2.le⟩
    have hneg : A * x s - B * x s ^ 2 - C ≤ 0 := by
      rw [hfac]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hB.le (sub_nonneg.mpr hx_le)) (sub_nonpos.mpr hx_lt_s.le)
    rw [zero_mul]
    linarith [heq s hs0]
  have hgr := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht₀_lt.le hw_cont continuousOn_const
    intervalIntegrable_const hw_deriv hw_ineq
  simp only [intervalIntegral.integral_zero, Real.exp_zero, mul_one, w] at hgr
  linarith [ht₀_mem.2]

/-- **Exact convergence `x t → riccatiR2 A B C` for the Riccati ODE equality**:
for `0 < B`, `0 < DiscreteGL.riccatiDisc A B C`, `riccatiR2 A B C ≤ x 0 < riccatiR1 A B C`,
and `x' t + A * x t - B * x t ^ 2 - C = 0` on `(0, ∞)`, `x t → DiscreteGL.riccatiR2 A B C`
as `t → ∞`. -/
theorem riccati_tendsto_R2_of_eq {A B C : ℝ} {x x' : ℝ → ℝ}
    (hB : 0 < B) (hD : 0 < riccatiDisc A B C)
    (hx : ContinuousOn x (Ici 0))
    (hxd : ∀ t ∈ Ioi 0, HasDerivAt x (x' t) t)
    (heq : ∀ t ∈ Ioi 0, x' t + A * x t - B * x t ^ 2 - C = 0)
    (hx0_lo : riccatiR2 A B C ≤ x 0) (hx0_hi : x 0 < riccatiR1 A B C) :
    Tendsto x atTop (𝓝 (riccatiR2 A B C)) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have hge := riccati_ge_R2_of_ge_R2_of_eq hB hD.le hx hxd heq hx0_lo hx0_hi.le
  have hev := riccati_eventually_le_of_lt_R1 hB hD hx hxd (fun t ht ↦ (heq t ht).le)
    hx0_hi (by linarith : riccatiR2 A B C < riccatiR2 A B C + ε / 2)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop (0 : ℝ)))
  refine ⟨T, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hge t (hT t ht).2, (hT t ht).1]

end RiccatiODI

/-! ### 3. Erratum and Sharpness Witnesses -/

section Witnesses

/-- **Counterexample refuting nonincreasingness for `0 < B` and `riccatiDisc < 0`**:
taking `A = 1`, `B = 1`, `C = 1` (`riccatiDisc = -3 < 0`), `T = 1`, and `x t = t / 2` gives a
nonnegative smooth solution to `x' + A * x - B * x ^ 2 - C ≤ 0` on `[0, 1]` with
`x 0 < x 1`. -/
theorem not_riccati_nonincreasing_of_disc_neg :
    ∃ (A B C T : ℝ) (x x' : ℝ → ℝ),
      0 < A ∧ 0 < B ∧ 0 < C ∧ riccatiDisc A B C < 0 ∧ 0 < T ∧
      (∀ t ∈ Icc 0 T, 0 ≤ x t) ∧ ContinuousOn x (Icc 0 T) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt x (x' t) t) ∧
      (∀ t ∈ Ioo 0 T, x' t + A * x t - B * x t ^ 2 - C ≤ 0) ∧
      x 0 < x T := by
  refine ⟨1, 1, 1, 1, fun t ↦ t / 2, fun _ ↦ 1 / 2,
    one_pos, one_pos, one_pos, ?_, one_pos, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [riccatiDisc_def]
  · intro t ht; linarith [ht.1]
  · exact (continuous_id.div_const 2).continuousOn
  · intro t _
    simpa [div_eq_mul_inv] using (hasDerivAt_id' t).mul_const (2⁻¹ : ℝ)
  · intro t _
    nlinarith [sq_nonneg (t - 1)]
  · norm_num

/-- **Counterexample refuting `x t → R₂` and `R₂ < x t` for the Riccati inequality alone**:
for `A = 2`, `B = 1`, `C = 3 / 4`, we have `riccatiDisc = 1 > 0`, `riccatiR2 = 1 / 2`,
`riccatiR1 = 3 / 2`, and `x t = exp (-t)` starts strictly inside `(R₂, R₁)` (`x 0 = 1`) and
satisfies `x' + A * x - B * x ^ 2 - C ≤ 0` everywhere on `(0, ∞)`, yet crosses below `R₂`
(`x 1 < R₂`) and converges to `0 ≠ R₂`. -/
theorem not_riccati_tendsto_R2_of_ineq :
    ∃ (A B C : ℝ) (x x' : ℝ → ℝ),
      0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < riccatiDisc A B C ∧
      riccatiR2 A B C < x 0 ∧ x 0 < riccatiR1 A B C ∧
      ContinuousOn x (Ici 0) ∧ (∀ t ∈ Ioi 0, HasDerivAt x (x' t) t) ∧
      (∀ t ∈ Ioi 0, x' t + A * x t - B * x t ^ 2 - C ≤ 0) ∧
      x 1 < riccatiR2 A B C ∧ ¬ Tendsto x atTop (𝓝 (riccatiR2 A B C)) := by
  refine ⟨2, 1, 3 / 4, fun t ↦ Real.exp (-t), fun t ↦ -Real.exp (-t),
    two_pos, one_pos, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [riccatiDisc_def]
  · norm_num [riccatiR2_def, riccatiDisc_def]
  · norm_num [riccatiR1_def, riccatiDisc_def]
  · exact (Real.continuous_exp.comp continuous_neg).continuousOn
  · intro t _
    simpa using (hasDerivAt_neg t).exp
  · intro t _
    nlinarith [sq_nonneg (Real.exp (-t) - 1 / 2)]
  · rw [show riccatiR2 2 1 (3 / 4) = 1 / 2 by norm_num [riccatiR2_def, riccatiDisc_def]]
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    dsimp only
    rw [Real.exp_neg]
    exact (inv_lt_inv₀ (Real.exp_pos 1) two_pos).mpr h1 |>.trans_eq (by norm_num)
  · rw [show riccatiR2 2 1 (3 / 4) = 1 / 2 by norm_num [riccatiR2_def, riccatiDisc_def]]
    intro htend
    have hne : (0 : ℝ) = 1 / 2 :=
      tendsto_nhds_unique Real.tendsto_exp_neg_atTop_nhds_zero htend
    norm_num at hne

/-- **Sharpness counterexample for `x 0 < R₁` in `DiscreteGL.riccati_tendsto_R2_of_eq`**:
at the threshold `x 0 = riccatiR1 A B C` (`A = 2`, `B = 1`, `C = 3 / 4`), the constant
trajectory `x t = 3 / 2` solves `x' + A * x - B * x ^ 2 - C = 0` globally on `[0, ∞)` and
does not converge to `riccatiR2 = 1 / 2`. -/
theorem not_riccati_tendsto_R2_of_eq_R1 :
    ∃ (A B C : ℝ) (x x' : ℝ → ℝ),
      0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < riccatiDisc A B C ∧
      x 0 = riccatiR1 A B C ∧
      ContinuousOn x (Ici 0) ∧ (∀ t ∈ Ioi 0, HasDerivAt x (x' t) t) ∧
      (∀ t ∈ Ioi 0, x' t + A * x t - B * x t ^ 2 - C = 0) ∧
      ¬ Tendsto x atTop (𝓝 (riccatiR2 A B C)) := by
  refine ⟨2, 1, 3 / 4, fun _ ↦ 3 / 2, fun _ ↦ 0,
    two_pos, one_pos, by norm_num, ?_, ?_, continuousOn_const, ?_, ?_, ?_⟩
  · norm_num [riccatiDisc_def]
  · norm_num [riccatiR1_def, riccatiDisc_def]
  · intro t _; exact hasDerivAt_const t (3 / 2 : ℝ)
  · intro _ _; norm_num
  · rw [show riccatiR2 2 1 (3 / 4) = 1 / 2 by norm_num [riccatiR2_def, riccatiDisc_def]]
    intro htend
    have hne : (3 / 2 : ℝ) = 1 / 2 := tendsto_nhds_unique tendsto_const_nhds htend
    norm_num at hne

end Witnesses

end Papers.arxiv_2104_00338

end
