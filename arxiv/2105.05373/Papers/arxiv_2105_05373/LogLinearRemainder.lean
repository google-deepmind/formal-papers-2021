module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yue You, Mark van der Laan, Philip Collender, Qu Cheng, Alan Hubbard, Nicholas P Jewell,
Zhiyue Tom Hu, Robin Mejia, Justin Remais, "Estimation of population size based on capture
recapture designs and evaluation of the estimation reliability", arXiv:2105.05373 (v1),
https://arxiv.org/abs/2105.05373. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2105_05373.LogLinearModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Log-Linear Von Mises Remainder Bounds and $K = 3$ Model Witness

This module formalizes the second-order von Mises remainder analysis for the log-linear target
parameter $\Psi_I$ (Appendix A.6 eq. `` of `main.tex`)
and the concrete $K = 3$ intended-domain witness from Section 5.3.1:

- The exact second-order remainder `logLinearRemainder P P₀ := Ψ_I(P₀) - Ψ_I(P) - P₀ D*_{Φ_I}(P)`
  and decomposition `psiLogLinear_sub_eq_neg_expectation_sub_remainder`.
- The uniform quadratic bound `abs_logLinearRemainder_le`:
  whenever $P(b), P_0(b) \ge \delta > 0$ on every observable cell and $|P_0(b) - P(b)| \le M$,
  $|R_2(P, P_0)| \le \frac{N_{\mathrm{obs}}(N_{\mathrm{obs}} + 1)}{8 \delta^2} M^2$, where
  $N_{\mathrm{obs}} = |\mathrm{ObservedHistory}\,K| = 2^K - 1$.
- Concrete $K = 3$ intended-domain witness `logLinearSimFullDist` matching Section 5.3.1 of the
  paper (`exists_logLinearModel_witness_three`).

## Main declarations

- `Papers.arxiv_2105_05373.logLinearRemainder`,
  `Papers.arxiv_2105_05373.psiLogLinear_sub_eq_neg_expectation_sub_remainder`:
  second-order von Mises remainder for $\Psi_I$.
- `Papers.arxiv_2105_05373.abs_logLinearRemainder_le`: quantitative quadratic bound on
  $R_2(P, P_0)$ (Appendix A.6 eq. ``).
- `Papers.arxiv_2105_05373.logLinearSimFullDist`,
  `Papers.arxiv_2105_05373.exists_logLinearModel_witness_three`: Section 5.3.1 $K = 3$ witness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2105.05373v1`):
- Section 5.3.1 (lines 597–622): `logLinearSimFullDist`, `exists_logLinearModel_witness_three`.
- Appendix A.6 (lines 1515–1535, eq. ``): `logLinearRemainder`,
  `psiLogLinear_sub_eq_neg_expectation_sub_remainder`, `abs_logLinearRemainder_le`.

## Formalization Notes

In Appendix A.6 (line 1514), the paper writes $P_0 D^*_{\Phi_I}(P)$ with $f_{I,0}(b) =
f_I(b) + f_I(0)$ multiplying $(P_0 - P)(b)/P(b)$; in fact the $f_I(0)$ term cancels against
$P_0 - P$ so $P_0 D^*_{\Phi_I}(P) = d\Psi_I(P)(P_0 - P)$
(`observedExpectation_eifLogLinear_eq_lineDeriv` in `LogLinearModel.lean`). See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2105_05373

open scoped BigOperators
open Finset Real

section SecondOrderRemainder

/-- The exact second-order von Mises remainder for $\Psi_I$ (Appendix A.6 eq. ``):
$R_2(P, P_0) = \Psi_I(P_0) - \Psi_I(P) - P_0 D^*_{\Phi_I}(P)$. -/
noncomputable def logLinearRemainder {K : ℕ} (P P₀ : ObservedHistory K → ℝ) : ℝ :=
  psiLogLinear P₀ - psiLogLinear P - observedExpectation P₀ (eifLogLinear P)

/-- Definitional unfolding of `logLinearRemainder`. -/
lemma logLinearRemainder_def {K : ℕ} (P P₀ : ObservedHistory K → ℝ) :
    logLinearRemainder P P₀ =
      psiLogLinear P₀ - psiLogLinear P - observedExpectation P₀ (eifLogLinear P) := by rfl

/-- Exact algebraic decomposition relating $\Psi_I(P) - \Psi_I(P_0)$, the EIF expectation
$P_0 D^*_{\Phi_I}(P)$, and the remainder $R_2(P, P_0)$ (Appendix A.6 line 1534). -/
theorem psiLogLinear_sub_eq_neg_expectation_sub_remainder {K : ℕ}
    (P P₀ : ObservedHistory K → ℝ) :
    psiLogLinear P - psiLogLinear P₀ =
      -observedExpectation P₀ (eifLogLinear P) - logLinearRemainder P P₀ := by
  rw [logLinearRemainder_def]
  ring

private lemma abs_logistic_sub_linear_le (x y : ℝ) :
    |1 / (1 + Real.exp y) - 1 / (1 + Real.exp x) +
      (1 / (1 + Real.exp x)) * (1 - 1 / (1 + Real.exp x)) * (y - x)| ≤
      (1 / 8) * (y - x) ^ 2 := by
  let σ : ℝ → ℝ := fun u ↦ 1 / (1 + Real.exp u)
  let σ' : ℝ → ℝ := fun u ↦ -σ u * (1 - σ u)
  have hσ_pos : ∀ u, 0 < σ u := fun u ↦ div_pos one_pos (by linarith [Real.exp_pos u])
  have hσ_lt1 : ∀ u, σ u < 1 := fun u ↦ (div_lt_one (by linarith [Real.exp_pos u])).mpr
    (by linarith [Real.exp_pos u])
  have hdσ : ∀ u, HasDerivAt σ (σ' u) u := fun u ↦ by
    have hden : HasDerivAt (fun t ↦ 1 + Real.exp t) (Real.exp u) u :=
      (Real.hasDerivAt_exp u).const_add 1
    have hne : 1 + Real.exp u ≠ 0 := by linarith [Real.exp_pos u]
    have hdiv := (hasDerivAt_const u (1 : ℝ)).div hden hne
    convert hdiv using 1
    simp only [σ, σ']
    field_simp [hne]
    ring
  have hdσ' : ∀ u, HasDerivAt σ' (σ u * (1 - σ u) * (1 - 2 * σ u)) u := fun u ↦ by
    have h1 : HasDerivAt (fun t ↦ -σ t) (-σ' u) u := (hdσ u).neg
    have h2 : HasDerivAt (fun t ↦ 1 - σ t) (-σ' u) u := (hdσ u).const_sub (1 : ℝ)
    have hmul := h1.mul h2
    convert hmul using 1
    simp only [σ']
    ring
  have hσ''_bound : ∀ u, |σ u * (1 - σ u) * (1 - 2 * σ u)| ≤ 1 / 4 := fun u ↦ by
    have h0 : 0 < σ u := hσ_pos u
    have h1 : σ u < 1 := hσ_lt1 u
    have hp : 0 ≤ σ u * (1 - σ u) := by nlinarith
    have hq : σ u * (1 - σ u) ≤ 1 / 4 := by nlinarith [sq_nonneg (σ u - 1 / 2)]
    have hr : |1 - 2 * σ u| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    rw [abs_mul, abs_of_nonneg hp]
    nlinarith [abs_nonneg (1 - 2 * σ u)]
  let g : ℝ → ℝ := fun t ↦ σ (x + t * (y - x)) - σ x - σ' x * (t * (y - x))
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = 1 / (1 + Real.exp y) - 1 / (1 + Real.exp x) +
      (1 / (1 + Real.exp x)) * (1 - 1 / (1 + Real.exp x)) * (y - x) := by
    simp only [g, σ, σ', one_mul, add_sub_cancel]
    ring
  have hdg : ∀ t, HasDerivAt g ((σ' (x + t * (y - x)) - σ' x) * (y - x)) t := fun t ↦ by
    have hlin : HasDerivAt (fun s ↦ x + s * (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).mul_const (y - x)).const_add x
    have hc : HasDerivAt (fun s ↦ σ (x + s * (y - x))) (σ' (x + t * (y - x)) * (y - x)) t :=
      HasDerivAt.comp (h₂ := σ) (h := fun s ↦ x + s * (y - x)) t (hdσ (x + t * (y - x))) hlin
    have hlin2 : HasDerivAt (fun s ↦ σ' x * (s * (y - x))) (σ' x * (y - x)) t := by
      simpa using ((hasDerivAt_id t).mul_const (y - x)).const_mul (σ' x)
    have hsub := (hc.sub_const (σ x)).sub hlin2
    have hfn : ((fun s ↦ σ (x + s * (y - x)) - σ x) - fun s ↦ σ' x * (s * (y - x))) = g := rfl
    rw [hfn] at hsub
    convert hsub using 1
    ring
  have hlip : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |σ' (x + t * (y - x)) - σ' x| ≤ (1 / 4) * (t * |y - x|) := fun t ht ↦ by
    have hdiff : ∀ u, HasDerivAt σ' (σ u * (1 - σ u) * (1 - 2 * σ u)) u := hdσ'
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := σ') (f' := fun u ↦ σ u * (1 - σ u) * (1 - 2 * σ u))
      (s := Set.univ) (C := 1 / 4) (fun u _ ↦ (hdiff u).hasDerivWithinAt)
      (fun u _ ↦ by simpa [Real.norm_eq_abs] using hσ''_bound u)
      convex_univ (Set.mem_univ x) (Set.mem_univ (x + t * (y - x)))
    simpa [Real.norm_eq_abs, add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1] using hmvt
  have hdg_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(σ' (x + t * (y - x)) - σ' x) * (y - x)| ≤ (1 / 4) * (y - x) ^ 2 * t := fun t ht ↦ by
    rw [abs_mul]
    have hl := hlip t ht
    have hmul := mul_le_mul_of_nonneg_right hl (abs_nonneg (y - x))
    calc
      |σ' (x + t * (y - x)) - σ' x| * |y - x|
        ≤ (1 / 4) * (t * |y - x|) * |y - x| := hmul
      _ = (1 / 4) * (y - x) ^ 2 * t := by rw [mul_assoc, mul_assoc, ← sq, sq_abs]; ring
  let u : ℝ → ℝ := fun t ↦ (1 / 8) * (y - x) ^ 2 * t ^ 2
  have hdu : ∀ t, HasDerivAt u ((1 / 4) * (y - x) ^ 2 * t) t := fun t ↦ by
    have hsq := (hasDerivAt_pow 2 t).const_mul ((1 / 8) * (y - x) ^ 2)
    convert hsq using 1
    ring
  have hupper : g 1 ≤ u 1 := by
    have hmono : MonotoneOn (u - g) (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
      · exact fun t _ ↦ ((hdu t).sub (hdg t)).continuousAt.continuousWithinAt
      · exact fun t _ ↦ ((hdu t).sub (hdg t)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [((hdu t).sub (hdg t)).deriv]
        have hb := hdg_bound t ⟨ht.1.le, ht.2.le⟩
        linarith [(abs_le.mp hb).2]
    have hle := hmono ⟨le_refl 0, zero_le_one⟩ ⟨zero_le_one, le_refl 1⟩ zero_le_one
    change u 0 - g 0 ≤ u 1 - g 1 at hle
    have hu0 : u 0 = 0 := by simp [u]
    linarith [hu0, hg0]
  have hlower : -u 1 ≤ g 1 := by
    have hmono : MonotoneOn (u + g) (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
      · exact fun t _ ↦ ((hdu t).add (hdg t)).continuousAt.continuousWithinAt
      · exact fun t _ ↦ ((hdu t).add (hdg t)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [((hdu t).add (hdg t)).deriv]
        have hb := hdg_bound t ⟨ht.1.le, ht.2.le⟩
        linarith [(abs_le.mp hb).1]
    have hle := hmono ⟨le_refl 0, zero_le_one⟩ ⟨zero_le_one, le_refl 1⟩ zero_le_one
    change u 0 + g 0 ≤ u 1 + g 1 at hle
    have hu0 : u 0 = 0 := by simp [u]
    linarith [hu0, hg0]
  rw [← hg1, abs_le]
  simpa [u] using And.intro hlower hupper

private lemma abs_log_sub_linear_le {a b δ : ℝ} (hδ : 0 < δ) (ha : δ ≤ a) (hb : δ ≤ b) :
    |Real.log b - Real.log a - (b - a) / a| ≤ (1 / (2 * δ ^ 2)) * (b - a) ^ 2 := by
  have ha0 : 0 < a := lt_of_lt_of_le hδ ha
  let g : ℝ → ℝ := fun t ↦ Real.log (a + t * (b - a)) - Real.log a - t * ((b - a) / a)
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = Real.log b - Real.log a - (b - a) / a := by
    simp only [g, one_mul, add_sub_cancel]
  have hpos_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, δ ≤ a + t * (b - a) := fun t ht ↦ by
    have hcomb : a + t * (b - a) = (1 - t) * a + t * b := by ring
    rw [hcomb]
    nlinarith [ht.1, ht.2]
  have hdg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g ((b - a) / (a + t * (b - a)) - (b - a) / a) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun s ↦ a + s * (b - a)) (b - a) t := by
      simpa using ((hasDerivAt_id t).mul_const (b - a)).const_add a
    have hne : a + t * (b - a) ≠ 0 := (lt_of_lt_of_le hδ (hpos_seg t ht)).ne'
    have hlog := hlin.log hne
    have hlin2 : HasDerivAt (fun s ↦ s * ((b - a) / a)) ((b - a) / a) t := by
      simpa using (hasDerivAt_id t).mul_const ((b - a) / a)
    have hsub := (hlog.sub_const (Real.log a)).sub hlin2
    have hfn : ((fun s ↦ Real.log (a + s * (b - a)) - Real.log a) -
        fun s ↦ s * ((b - a) / a)) = g := rfl
    rw [hfn] at hsub
    exact hsub
  have hdg_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(b - a) / (a + t * (b - a)) - (b - a) / a| ≤ (1 / δ ^ 2) * (b - a) ^ 2 * t := fun t ht ↦ by
    have hseg : δ ≤ a + t * (b - a) := hpos_seg t ht
    have hseg0 : 0 < a + t * (b - a) := lt_of_lt_of_le hδ hseg
    have hrew : (b - a) / (a + t * (b - a)) - (b - a) / a =
        -(t * (b - a) ^ 2) / ((a + t * (b - a)) * a) := by
      have h1 : a + t * (b - a) ≠ 0 := hseg0.ne'
      have h2 : a ≠ 0 := ha0.ne'
      have h3 : (a + t * (b - a)) * a ≠ 0 := mul_ne_zero h1 h2
      rw [div_sub_div _ _ h1 h2, div_eq_div_iff h3 h3]
      ring
    rw [hrew, abs_div, abs_neg, abs_of_nonneg (mul_nonneg ht.1 (sq_nonneg _)),
      abs_of_pos (mul_pos hseg0 ha0)]
    have hden_ge : δ ^ 2 ≤ (a + t * (b - a)) * a := by
      rw [sq]; exact mul_le_mul hseg ha hδ.le hseg0.le
    have hdiv_le : t * (b - a) ^ 2 / ((a + t * (b - a)) * a) ≤ t * (b - a) ^ 2 / δ ^ 2 :=
      div_le_div_of_nonneg_left (mul_nonneg ht.1 (sq_nonneg _)) (sq_pos_of_pos hδ) hden_ge
    linarith [show t * (b - a) ^ 2 / δ ^ 2 = (1 / δ ^ 2) * (b - a) ^ 2 * t by ring]
  let u : ℝ → ℝ := fun t ↦ (1 / (2 * δ ^ 2)) * (b - a) ^ 2 * t ^ 2
  have hdu : ∀ t, HasDerivAt u ((1 / δ ^ 2) * (b - a) ^ 2 * t) t := fun t ↦ by
    have hsq := (hasDerivAt_pow 2 t).const_mul ((1 / (2 * δ ^ 2)) * (b - a) ^ 2)
    convert hsq using 1
    field_simp [hδ.ne']
    ring
  have hupper : g 1 ≤ u 1 := by
    have hmono : MonotoneOn (u - g) (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
      · exact fun t ht ↦ ((hdu t).sub (hdg t ht)).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact ((hdu t).sub (hdg t ⟨ht.1.le, ht.2.le⟩)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [((hdu t).sub (hdg t ⟨ht.1.le, ht.2.le⟩)).deriv]
        have hb' := hdg_bound t ⟨ht.1.le, ht.2.le⟩
        linarith [(abs_le.mp hb').2]
    have hle := hmono ⟨le_refl 0, zero_le_one⟩ ⟨zero_le_one, le_refl 1⟩ zero_le_one
    change u 0 - g 0 ≤ u 1 - g 1 at hle
    have hu0 : u 0 = 0 := by simp [u]
    linarith [hu0, hg0]
  have hlower : -u 1 ≤ g 1 := by
    have hmono : MonotoneOn (u + g) (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
      · exact fun t ht ↦ ((hdu t).add (hdg t ht)).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact ((hdu t).add (hdg t ⟨ht.1.le, ht.2.le⟩)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [((hdu t).add (hdg t ⟨ht.1.le, ht.2.le⟩)).deriv]
        have hb' := hdg_bound t ⟨ht.1.le, ht.2.le⟩
        linarith [(abs_le.mp hb').1]
    have hle := hmono ⟨le_refl 0, zero_le_one⟩ ⟨zero_le_one, le_refl 1⟩ zero_le_one
    change u 0 + g 0 ≤ u 1 + g 1 at hle
    have hu0 : u 0 = 0 := by simp [u]
    linarith [hu0, hg0]
  rw [← hg1, abs_le]
  simpa [u] using And.intro hlower hupper

private lemma abs_log_sub_le_div {a b δ : ℝ} (hδ : 0 < δ) (ha : δ ≤ a) (hb : δ ≤ b) :
    |Real.log b - Real.log a| ≤ |b - a| / δ := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.log) (f' := fun u ↦ u⁻¹) (s := Set.Ici δ) (C := δ⁻¹)
    (fun u hu ↦ (Real.hasDerivAt_log (lt_of_lt_of_le hδ hu).ne').hasDerivWithinAt)
    (fun u hu ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hδ hu))]
      exact inv_anti₀ hδ hu)
    (convex_Ici δ) ha hb
  simpa [Real.norm_eq_abs, div_eq_inv_mul] using hmvt

/-- **Quantitative quadratic bound on the log-linear von Mises remainder** (Appendix A.6
eq. ``): for $K \ge 1$ and observed distributions $P, P_0$ bounded below by
$\delta > 0$ on every observable cell,
$|R_2(P, P_0)| \le \frac{N_{\mathrm{obs}} (N_{\mathrm{obs}} + 1)}{8 \delta^2} \cdot
\left(\sup_{b \neq 0} |P_0(b) - P(b)|\right)^2$,
where $N_{\mathrm{obs}} = 2^K - 1 = |\mathrm{ObservedHistory}\ K|$.
In particular, $\|P_n^* - P_0\|_\infty = o_P(n^{-1/4})$ yields $R_2(P_n^*, P_0) = o_P(n^{-1/2})$. -/
theorem abs_logLinearRemainder_le {K : ℕ} (hK : 0 < K) {P P₀ : ObservedHistory K → ℝ}
    {δ M : ℝ} (hδ : 0 < δ)
    (hP₀ : IsObservedDist P₀)
    (hP_lb : ∀ b : ObservedHistory K, δ ≤ P b)
    (hP₀_lb : ∀ b : ObservedHistory K, δ ≤ P₀ b)
    (hdiff : ∀ b : ObservedHistory K, |P₀ b - P b| ≤ M) :
    |logLinearRemainder P P₀| ≤
      (((Fintype.card (ObservedHistory K) : ℝ) ^ 2 + (Fintype.card (ObservedHistory K) : ℝ)) /
        (8 * δ ^ 2)) * M ^ 2 := by
  have hPpos : ∀ b : ObservedHistory K, 0 < P b := fun b ↦ lt_of_lt_of_le hδ (hP_lb b)
  rw [logLinearRemainder_def, observedExpectation_eifLogLinear_eq_lineDeriv hK hP₀ hPpos,
    lineDeriv_psiLogLinear hPpos]
  set x := logLinearExponent P
  set y := logLinearExponent P₀
  set L := (-1 : ℝ) ^ (K + 1) *
    ∑ b : ObservedHistory K, interactionSign K b.1 * ((P₀ b - P b) / P b)
  have hpow : (-1 : ℝ) ^ K = -((-1 : ℝ) ^ (K + 1)) := by rw [pow_succ]; ring
  have hlin_rew :
      (-1 : ℝ) ^ K * psiLogLinear P * (1 - psiLogLinear P) *
          ∑ b : ObservedHistory K, interactionSign K b.1 / P b * (P₀ b - P b) =
        -(psiLogLinear P * (1 - psiLogLinear P)) * L := by
    have hs :
        (∑ b : ObservedHistory K, interactionSign K b.1 / P b * (P₀ b - P b)) =
          ∑ b : ObservedHistory K, interactionSign K b.1 * ((P₀ b - P b) / P b) :=
      Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hs, hpow]
    simp only [L]
    ring
  rw [hlin_rew]
  have hsplit :
      psiLogLinear P₀ - psiLogLinear P - (-(psiLogLinear P * (1 - psiLogLinear P)) * L) =
        (psiLogLinear P₀ - psiLogLinear P + psiLogLinear P * (1 - psiLogLinear P) * (y - x)) +
        (-(psiLogLinear P * (1 - psiLogLinear P))) * ((y - x) - L) := by ring
  rw [hsplit]
  have htri := abs_add_le
    (psiLogLinear P₀ - psiLogLinear P + psiLogLinear P * (1 - psiLogLinear P) * (y - x))
    ((-(psiLogLinear P * (1 - psiLogLinear P))) * ((y - x) - L))
  have hlogis :
      |psiLogLinear P₀ - psiLogLinear P + psiLogLinear P * (1 - psiLogLinear P) * (y - x)| ≤
        (1 / 8) * (y - x) ^ 2 := by
    simpa only [psiLogLinear_def, x, y] using abs_logistic_sub_linear_le x y
  have hyx_bound : |y - x| ≤ (Fintype.card (ObservedHistory K) : ℝ) * (M / δ) := by
    have hsub : y - x = (-1 : ℝ) ^ (K + 1) *
        ∑ b : ObservedHistory K, interactionSign K b.1 * (Real.log (P₀ b) - Real.log (P b)) := by
      simp only [x, y, logLinearExponent_def, ← mul_sub, ← Finset.sum_sub_distrib]
    rw [hsub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    calc
      |∑ b : ObservedHistory K, interactionSign K b.1 * (Real.log (P₀ b) - Real.log (P b))|
        ≤ ∑ b : ObservedHistory K, |interactionSign K b.1 * (Real.log (P₀ b) - Real.log (P b))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : ObservedHistory K, M / δ := by
          refine Finset.sum_le_sum fun b _ ↦ ?_
          rw [abs_mul, interactionSign_def, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact (abs_log_sub_le_div hδ (hP_lb b) (hP₀_lb b)).trans
            (div_le_div_of_nonneg_right (hdiff b) hδ.le)
      _ = (Fintype.card (ObservedHistory K) : ℝ) * (M / δ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hyx_sq : (y - x) ^ 2 ≤ ((Fintype.card (ObservedHistory K) : ℝ) * (M / δ)) ^ 2 := by
    rw [← sq_abs (y - x)]
    exact pow_le_pow_left₀ (abs_nonneg _) hyx_bound 2
  have hlog_rem : |(y - x) - L| ≤
      (Fintype.card (ObservedHistory K) : ℝ) * ((1 / (2 * δ ^ 2)) * M ^ 2) := by
    have hsub : (y - x) - L = (-1 : ℝ) ^ (K + 1) *
        ∑ b : ObservedHistory K, interactionSign K b.1 *
          (Real.log (P₀ b) - Real.log (P b) - (P₀ b - P b) / P b) := by
      simp only [x, y, L, logLinearExponent_def, ← mul_sub, ← Finset.sum_sub_distrib]
    rw [hsub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    calc
      |∑ b : ObservedHistory K, interactionSign K b.1 *
          (Real.log (P₀ b) - Real.log (P b) - (P₀ b - P b) / P b)|
        ≤ ∑ b : ObservedHistory K, |interactionSign K b.1 *
            (Real.log (P₀ b) - Real.log (P b) - (P₀ b - P b) / P b)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : ObservedHistory K, (1 / (2 * δ ^ 2)) * M ^ 2 := by
          refine Finset.sum_le_sum fun b _ ↦ ?_
          rw [abs_mul, interactionSign_def, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          refine (abs_log_sub_linear_le hδ (hP_lb b) (hP₀_lb b)).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← sq_abs (P₀ b - P b)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hdiff b) 2
      _ = (Fintype.card (ObservedHistory K) : ℝ) * ((1 / (2 * δ ^ 2)) * M ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hprod_le : psiLogLinear P * (1 - psiLogLinear P) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (psiLogLinear P - 1 / 2)]
  have hprod_nonneg : 0 ≤ psiLogLinear P * (1 - psiLogLinear P) := by
    nlinarith [psiLogLinear_pos P, psiLogLinear_lt_one P]
  have hterm2 : |(-(psiLogLinear P * (1 - psiLogLinear P))) * ((y - x) - L)| ≤
      (1 / 4) * ((Fintype.card (ObservedHistory K) : ℝ) * ((1 / (2 * δ ^ 2)) * M ^ 2)) := by
    rw [abs_mul, abs_neg, abs_of_nonneg hprod_nonneg]
    exact mul_le_mul hprod_le hlog_rem (abs_nonneg _) (by norm_num)
  have hterm1 : (1 / 8) * (y - x) ^ 2 ≤
      (1 / 8) * ((Fintype.card (ObservedHistory K) : ℝ) * (M / δ)) ^ 2 :=
    mul_le_mul_of_nonneg_left hyx_sq (by norm_num)
  have hcomb :
      (1 / 8) * ((Fintype.card (ObservedHistory K) : ℝ) * (M / δ)) ^ 2 +
        (1 / 4) * ((Fintype.card (ObservedHistory K) : ℝ) * ((1 / (2 * δ ^ 2)) * M ^ 2)) =
      (((Fintype.card (ObservedHistory K) : ℝ) ^ 2 + (Fintype.card (ObservedHistory K) : ℝ)) /
        (8 * δ ^ 2)) * M ^ 2 := by
    field_simp [hδ.ne']
    ring
  linarith

end SecondOrderRemainder

section Witness

/-- Concrete $K = 3$ intended-domain witness matching Section 5.3.1 of the paper (independent
main-effects log-linear model with $\alpha_1 = \alpha_2 = \alpha_3 = -1$, $\alpha_4 = \alpha_5 =
\alpha_6 = \alpha_7 = 0$): `Pstar(b) = exp(-captureCount b) / (1 + exp(-1))^3`. -/
noncomputable def logLinearSimFullDist : CaptureHistory 3 → ℝ :=
  fun b ↦ Real.exp (-(captureCount b : ℝ)) / (1 + Real.exp (-1)) ^ 3

/-- Non-degenerate intended-domain witness for `InLogLinearModel` ($K = 3$, Section 5.3.1):
`logLinearSimFullDist` lies in `InLogLinearModel`, satisfies exact identifiability
`psiLogLinear (observedDist logLinearSimFullDist) = fullTarget logLinearSimFullDist`, and has
zero-mean EIF. -/
theorem exists_logLinearModel_witness_three :
    InLogLinearModel logLinearSimFullDist ∧
    psiLogLinear (observedDist logLinearSimFullDist) = fullTarget logLinearSimFullDist ∧
    observedExpectation (observedDist logLinearSimFullDist)
      (eifLogLinear (observedDist logLinearSimFullDist)) = 0 := by
  have hden_pos : 0 < (1 + Real.exp (-1)) ^ 3 := by positivity
  have hpos : ∀ b : CaptureHistory 3, 0 < logLinearSimFullDist b := fun b ↦
    div_pos (Real.exp_pos _) hden_pos
  have hsum : ∑ b : CaptureHistory 3, logLinearSimFullDist b = 1 := by
    rw [sum_captureHistory_three]
    have hc0 : captureCount (![false, false, false] : CaptureHistory 3) = 0 := by decide
    have hc1 : captureCount (![false, false, true] : CaptureHistory 3) = 1 := by decide
    have hc2 : captureCount (![false, true, false] : CaptureHistory 3) = 1 := by decide
    have hc3 : captureCount (![false, true, true] : CaptureHistory 3) = 2 := by decide
    have hc4 : captureCount (![true, false, false] : CaptureHistory 3) = 1 := by decide
    have hc5 : captureCount (![true, false, true] : CaptureHistory 3) = 2 := by decide
    have hc6 : captureCount (![true, true, false] : CaptureHistory 3) = 2 := by decide
    have hc7 : captureCount (![true, true, true] : CaptureHistory 3) = 3 := by decide
    simp only [logLinearSimFullDist, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, neg_zero, Real.exp_zero]
    have he2 : Real.exp (-2 : ℝ) = Real.exp (-1) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    have he3 : Real.exp (-3 : ℝ) = Real.exp (-1) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [he2, he3]
    field_simp [hden_pos.ne']
    ring
  have h0_lt : logLinearSimFullDist (zeroHistory 3) < 1 := by
    rw [logLinearSimFullDist, captureCount_zeroHistory]
    simp only [Nat.cast_zero, neg_zero, Real.exp_zero]
    rw [div_lt_one hden_pos]
    have h1 : (1 : ℝ) < 1 + Real.exp (-1) := by linarith [Real.exp_pos (-1 : ℝ)]
    nlinarith [sq_nonneg (1 + Real.exp (-1))]
  have hfull : IsFullDist logLinearSimFullDist :=
    ⟨⟨fun b ↦ (hpos b).le, hsum⟩, hpos (zeroHistory 3), h0_lt⟩
  have hcon : logLinearConstraint logLinearSimFullDist = 0 := by
    let a : CaptureHistory 3 → ℝ := fun b ↦
      if b = zeroHistory 3 then -Real.log ((1 + Real.exp (-1)) ^ 3)
      else if captureCount b = 1 then -1
      else 0
    have hlog : ∀ b : CaptureHistory 3,
        Real.log (logLinearSimFullDist b) = saturatedExpansion a b := by
      intro b
      rw [logLinearSimFullDist, Real.log_div (Real.exp_pos _).ne' hden_pos.ne', Real.log_exp,
        saturatedExpansion_def, sum_captureHistory_three]
      have hcnt : captureCount b =
          (if b 0 = true then 1 else 0) + (if b 1 = true then 1 else 0) +
          (if b 2 = true then 1 else 0) := by
        have hcases : ∀ x : Bool, x = false ∨ x = true := fun x ↦ by cases x <;> simp
        rcases hcases (b 0) with h0 | h0 <;>
        rcases hcases (b 1) with h1 | h1 <;>
        rcases hcases (b 2) with h2 | h2
        all_goals
          have hb_eq : b = ![b 0, b 1, b 2] := by ext i; fin_cases i <;> rfl
          rw [hb_eq, h0, h1, h2]
          decide
      have ha_vals :
          a ![false, false, false] = -Real.log ((1 + Real.exp (-1)) ^ 3) ∧
          a ![false, false, true] = -1 ∧ a ![false, true, false] = -1 ∧
          a ![true, false, false] = -1 ∧ a ![false, true, true] = 0 ∧
          a ![true, false, true] = 0 ∧ a ![true, true, false] = 0 ∧
          a ![true, true, true] = 0 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have hz : (![false, false, false] : CaptureHistory 3) = zeroHistory 3 := by
            ext i; fin_cases i <;> rfl
          simp [a, hz]
        · have hne : (![false, false, true] : CaptureHistory 3) ≠ zeroHistory 3 := by
            intro h; have := congrFun h 2; simp at this
          have hc1 : captureCount (![false, false, true] : CaptureHistory 3) = 1 := by decide
          simp [a, hne, hc1]
        · have hne : (![false, true, false] : CaptureHistory 3) ≠ zeroHistory 3 := by
            intro h; have := congrFun h 1; simp at this
          have hc1 : captureCount (![false, true, false] : CaptureHistory 3) = 1 := by decide
          simp [a, hne, hc1]
        · have hne : (![true, false, false] : CaptureHistory 3) ≠ zeroHistory 3 := by
            intro h; have := congrFun h 0; simp at this
          have hc1 : captureCount (![true, false, false] : CaptureHistory 3) = 1 := by decide
          simp [a, hne, hc1]
        · have hne : (![false, true, true] : CaptureHistory 3) ≠ zeroHistory 3 := by
            intro h; have := congrFun h 1; simp at this
          have hc2 : captureCount (![false, true, true] : CaptureHistory 3) = 2 := by decide
          simp [a, hne, hc2]
        · have hne : (![true, false, true] : CaptureHistory 3) ≠ zeroHistory 3 := by
            intro h; have := congrFun h 0; simp at this
          have hc2 : captureCount (![true, false, true] : CaptureHistory 3) = 2 := by decide
          simp [a, hne, hc2]
        · have hne : (![true, true, false] : CaptureHistory 3) ≠ zeroHistory 3 := by
            intro h; have := congrFun h 0; simp at this
          have hc2 : captureCount (![true, true, false] : CaptureHistory 3) = 2 := by decide
          simp [a, hne, hc2]
        · have hne : (![true, true, true] : CaptureHistory 3) ≠ zeroHistory 3 := by
            intro h; have := congrFun h 0; simp at this
          have hc3 : captureCount (![true, true, true] : CaptureHistory 3) = 3 := by decide
          simp [a, hne, hc3]
      rcases ha_vals with ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩
      rw [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, hcnt]
      simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      cases b 0 <;> cases b 1 <;> cases b 2 <;> simp <;> ring
    rw [logLinearConstraint_of_saturatedExpansion a hlog]
    have hne : allOnesHistory 3 ≠ zeroHistory 3 := by
      intro h; have := congrFun h 0; simp at this
    have hc3 : captureCount (allOnesHistory 3) = 3 := by decide
    simp [a, hne, hc3]
  have hM : InLogLinearModel logLinearSimFullDist := ⟨hfull, hpos, hcon⟩
  have hobs_pos : ∀ b : ObservedHistory 3, 0 < observedDist logLinearSimFullDist b := fun b ↦
    div_pos (hpos b.1) (fullTarget_pos hfull)
  exact ⟨hM, psiLogLinear_observedDist_eq_fullTarget (by omega) hM,
    observedExpectation_eifLogLinear (by omega) (isObservedDist_observedDist hfull) hobs_pos⟩

end Witness

end Papers.arxiv_2105_05373
