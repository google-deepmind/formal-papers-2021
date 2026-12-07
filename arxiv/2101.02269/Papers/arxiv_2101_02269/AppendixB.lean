module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uyen Le, Dmitry E. Pelinovsky, "Green's
   function for the fractional KdV equation on the periodic domain via Mittag-Leffler's
   function", arXiv:2101.02269 (v2), https://arxiv.org/abs/2101.02269, DOI:
   https://doi.org/10.1515/fca-2021-0063. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_02269.AppendixBBase
public import Papers.arxiv_2101_02269.AppendixBRoots

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Appendix B: Periodic Green's Function at $\alpha = 4$

Umbrella and large-scale asymptotics module for Appendix B (`GreenFunction.tex` L775–921) of
Uyen Le and Dmitry E. Pelinovsky, *Green's function for the fractional KdV equation on the periodic
domain via Mittag-Leffler's function* (`arXiv:2101.02269v2`), under standard Lean axioms:

- Re-exports `Papers.«arxiv-2101.02269».AppendixBBase` (closed form Eq. B.5, derivative Eq. B.4,
  fourth-order ODE and boundary conditions Eqs. B.1–B.2, endpoint values Eqs. B.6–B.7, and the
  printed $n^2$-series discrepancy `not_eq_B6_B7_as_printed`) and
  `Papers.«arxiv-2101.02269».AppendixBRoots` (transcendental root sequence Eq. B.8, derivative sign
  equivalence Eq. B.9, Proposition B.1 `prop_appendix_b`, and the $G_{\mathbb{T}}' > 0$ witness
  `deriv_greenPeriodic_four_pos_counterexample`);
- Defines `greenWholeLineFour` and proves `greenPeriodic_four_large_scale_asymptotic` (Eq. B.11
  `\label{G-simplified}`) and `rem_appendix_b_wholeLine_alpha_four` (Remark B.1 / Conjecture 2 at
  $\alpha = 4$).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_02269

open Filter MeasureTheory Set
open scoped BigOperators Real Topology

/-! ### Large-Scale Asymptotics (Eq. B.11) and Whole-Line Remark B.1 -/

/-- Whole-line Green's function $G_{\mathbb{R}}(c, 4, x)$ at $\alpha = 4$ with $a = (c / 4)^{1/4}$:
$$G_{\mathbb{R}}(c, 4, x) = \frac{1}{8 a^3} \mathrm{e}^{-a|x|}
  \bigl(\cos(a|x|) + \sin(a|x|)\bigr)$$
(`GreenFunction.tex` Eq. B.11 and Remark B.1). -/
def greenWholeLineFour (c x : ℝ) : ℝ :=
  let a := alphaFourScale c
  Real.exp (-a * |x|) * (Real.cos (a * |x|) + Real.sin (a * |x|)) / (8 * a ^ 3)

/-- Unfolding formula for `greenWholeLineFour`. -/
theorem greenWholeLineFour_def (c x : ℝ) :
    greenWholeLineFour c x =
      Real.exp (-alphaFourScale c * |x|) *
        (Real.cos (alphaFourScale c * |x|) + Real.sin (alphaFourScale c * |x|)) /
        (8 * (alphaFourScale c) ^ 3) :=
  (rfl)

/-- **Large-$a$ exponential asymptotic of $G_{\mathbb{T}}(4a^4, 4, x)$ (`GreenFunction.tex` Eq. B.11
`\label{G-simplified}`)**: for every fixed $x \in [0, \pi]$, as $a \to +\infty$,
$$8 a^3 G_{\mathbb{T}}(4a^4, 4, x) - \mathrm{e}^{-ax}(\cos(ax) + \sin(ax))
  = O\bigl(\mathrm{e}^{-a(2\pi - x)}\bigr).$$ -/
theorem greenPeriodic_four_large_scale_asymptotic {x : ℝ} (hx : x ∈ Set.Icc 0 Real.pi) :
    (fun a : ℝ ↦ 8 * a ^ 3 * greenPeriodic (4 * a ^ 4) 4 x -
      Real.exp (-a * x) * (Real.cos (a * x) + Real.sin (a * x)))
      =O[Filter.atTop] (fun a : ℝ ↦ Real.exp (-a * (2 * Real.pi - x))) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨48, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with a ha1
  have ha_pos : 0 < a := zero_lt_one.trans_le ha1
  have hc : 0 < 4 * a ^ 4 := by positivity
  have hscale : alphaFourScale (4 * a ^ 4) = a := by
    rw [alphaFourScale_def, mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0),
      ← Real.rpow_natCast a 4, ← Real.rpow_mul ha_pos.le]
    norm_num
  rw [(greenPeriodic_four_eq_closedForm hc).2 x hx, hscale]
  have hcc_pos : 0 < Real.cosh (2 * Real.pi * a) - Real.cos (2 * Real.pi * a) :=
    cosh_sub_cos_pos (mul_pos Real.two_pi_pos ha_pos).ne'
  have hmul_div : 8 * a ^ 3 *
      (greenAlphaFourProfile a x /
        (8 * a ^ 3 * (Real.cosh (2 * Real.pi * a) - Real.cos (2 * Real.pi * a)))) =
      (2 * greenAlphaFourProfile a x) /
        (2 * (Real.cosh (2 * Real.pi * a) - Real.cos (2 * Real.pi * a))) := by
    field_simp [ha_pos.ne', hcc_pos.ne']
  rw [hmul_div]
  set u := a * x
  set v := a * (2 * Real.pi - x)
  have h2g : 2 * greenAlphaFourProfile a x =
      Real.exp v * (Real.cos u + Real.sin u) +
        Real.exp (-v) * (Real.sin u - Real.cos u) +
        Real.exp u * (Real.cos v + Real.sin v) -
        Real.exp (-u) * (Real.cos v - Real.sin v) := by
    rw [greenAlphaFourProfile_def]
    change 2 * (Real.sinh u * Real.cos v + Real.cosh u * Real.sin v +
      Real.sin u * Real.cosh v + Real.cos u * Real.sinh v) = _
    rw [Real.sinh_eq, Real.cosh_eq, Real.sinh_eq, Real.cosh_eq]
    ring
  have h2den : 2 * (Real.cosh (2 * Real.pi * a) - Real.cos (2 * Real.pi * a)) =
      Real.exp (2 * Real.pi * a) *
        (1 + Real.exp (-4 * Real.pi * a) -
          2 * Real.exp (-2 * Real.pi * a) * Real.cos (2 * Real.pi * a)) := by
    rw [Real.cosh_eq]
    have h1 : Real.exp (2 * Real.pi * a) * Real.exp (-4 * Real.pi * a) =
        Real.exp (-(2 * Real.pi * a)) := by rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (2 * Real.pi * a) * Real.exp (-2 * Real.pi * a) = 1 := by
      rw [← Real.exp_add, show 2 * Real.pi * a + -2 * Real.pi * a = 0 by ring, Real.exp_zero]
    linear_combination -h1 + 2 * Real.cos (2 * Real.pi * a) * h2
  set δ := Real.exp (-4 * Real.pi * a) -
    2 * Real.exp (-2 * Real.pi * a) * Real.cos (2 * Real.pi * a)
  have he2pi : Real.exp (-2 * Real.pi * a) ≤ 1 / 4 := by
    have he6 : (4 : ℝ) ≤ Real.exp (2 * Real.pi * a) := by
      nlinarith [Real.pi_gt_three, Real.add_one_le_exp (2 * Real.pi * a)]
    rw [show -2 * Real.pi * a = -(2 * Real.pi * a) by ring, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he6
  have hδ_abs : |δ| ≤ 3 / 4 := by
    dsimp only [δ]
    have he4 : Real.exp (-4 * Real.pi * a) ≤ 1 / 4 :=
      (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, ha1])).trans he2pi
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (Real.exp_pos _), abs_mul, abs_mul, abs_of_pos two_pos,
      abs_of_pos (Real.exp_pos _)]
    nlinarith [Real.abs_cos_le_one (2 * Real.pi * a), Real.exp_pos (-2 * Real.pi * a)]
  have h1δ_ge : 1 / 4 ≤ 1 + δ := by linarith [(abs_le.mp hδ_abs).1]
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hexp_shift : ∀ p q : ℝ, p - q = 2 * Real.pi * a →
      Real.exp p = Real.exp (2 * Real.pi * a) * Real.exp q := fun p q h ↦ by
    rw [← Real.exp_add]; congr 1; linarith
  have he_v : Real.exp v = Real.exp (2 * Real.pi * a) * Real.exp (-u) :=
    hexp_shift _ _ (by dsimp only [u, v]; ring)
  have he_nv : Real.exp (-v) = Real.exp (2 * Real.pi * a) * Real.exp (-a * (4 * Real.pi - x)) :=
    hexp_shift _ _ (by dsimp only [v]; ring)
  have he_u : Real.exp u = Real.exp (2 * Real.pi * a) * Real.exp (-v) :=
    hexp_shift _ _ (by dsimp only [u, v]; ring)
  have he_nu : Real.exp (-u) = Real.exp (2 * Real.pi * a) * Real.exp (-a * (2 * Real.pi + x)) :=
    hexp_shift _ _ (by dsimp only [u]; ring)
  have hquot_split : (2 * greenAlphaFourProfile a x) /
      (2 * (Real.cosh (2 * Real.pi * a) - Real.cos (2 * Real.pi * a))) -
      Real.exp (-u) * (Real.cos u + Real.sin u) =
      (-δ * (Real.exp (-u) * (Real.cos u + Real.sin u)) +
        Real.exp (-a * (4 * Real.pi - x)) * (Real.sin u - Real.cos u) +
        Real.exp (-v) * (Real.cos v + Real.sin v) -
        Real.exp (-a * (2 * Real.pi + x)) * (Real.cos v - Real.sin v)) / (1 + δ) := by
    have h2g_fac : 2 * greenAlphaFourProfile a x =
        Real.exp (2 * Real.pi * a) *
          (Real.exp (-u) * (Real.cos u + Real.sin u) +
            Real.exp (-a * (4 * Real.pi - x)) * (Real.sin u - Real.cos u) +
            Real.exp (-v) * (Real.cos v + Real.sin v) -
            Real.exp (-a * (2 * Real.pi + x)) * (Real.cos v - Real.sin v)) := by
      linear_combination h2g + (Real.cos u + Real.sin u) * he_v +
        (Real.sin u - Real.cos u) * he_nv + (Real.cos v + Real.sin v) * he_u -
        (Real.cos v - Real.sin v) * he_nu
    have h2den_δ : 2 * (Real.cosh (2 * Real.pi * a) - Real.cos (2 * Real.pi * a)) =
        Real.exp (2 * Real.pi * a) * (1 + δ) := by
      rw [h2den]; dsimp only [δ]; ring
    rw [h2g_fac, h2den_δ, mul_div_mul_left _ _ (Real.exp_pos _).ne']
    field_simp [h1δ_pos.ne']
    ring
  rw [show -a * x = -u by dsimp only [u]; ring,
    show -a * (2 * Real.pi - x) = -v by dsimp only [v]; ring]
  change ‖(2 * greenAlphaFourProfile a x) /
    (2 * (Real.cosh (2 * Real.pi * a) - Real.cos (2 * Real.pi * a))) -
    Real.exp (-u) * (Real.cos u + Real.sin u)‖ ≤ 48 * ‖Real.exp (-v)‖
  rw [hquot_split, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    abs_div, abs_of_pos h1δ_pos, div_le_iff₀ h1δ_pos]
  have htrig2 : ∀ w : ℝ, |Real.cos w + Real.sin w| ≤ 2 ∧ |Real.cos w - Real.sin w| ≤ 2 ∧
      |Real.sin w - Real.cos w| ≤ 2 := fun w ↦
    ⟨(abs_add_le _ _).trans (by linarith [Real.abs_cos_le_one w, Real.abs_sin_le_one w]),
     (abs_sub _ _).trans (by linarith [Real.abs_cos_le_one w, Real.abs_sin_le_one w]),
     (abs_sub _ _).trans (by linarith [Real.abs_cos_le_one w, Real.abs_sin_le_one w])⟩
  have hδ_exp : |δ| ≤ 3 * Real.exp (-2 * Real.pi * a) := by
    dsimp only [δ]
    have he4 : Real.exp (-4 * Real.pi * a) ≤ Real.exp (-2 * Real.pi * a) :=
      Real.exp_le_exp.mpr (by linarith [mul_pos Real.pi_pos ha_pos])
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (Real.exp_pos _), abs_mul, abs_mul, abs_of_pos two_pos,
      abs_of_pos (Real.exp_pos _)]
    nlinarith [Real.abs_cos_le_one (2 * Real.pi * a), Real.exp_pos (-2 * Real.pi * a)]
  have he_prod : Real.exp (-2 * Real.pi * a) * Real.exp (-u) ≤ Real.exp (-v) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by dsimp only [u, v]; linarith [mul_nonneg ha_pos.le hx.1])
  have he_2pix : Real.exp (-a * (2 * Real.pi + x)) ≤ Real.exp (-v) :=
    Real.exp_le_exp.mpr (by dsimp only [v]; linarith [mul_nonneg ha_pos.le hx.1])
  have htA : |-δ * (Real.exp (-u) * (Real.cos u + Real.sin u))| ≤ 6 * Real.exp (-v) := by
    rw [abs_mul, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |δ| * (Real.exp (-u) * |Real.cos u + Real.sin u|)
        ≤ (3 * Real.exp (-2 * Real.pi * a)) * (Real.exp (-u) * 2) :=
          mul_le_mul hδ_exp
            (mul_le_mul_of_nonneg_left (htrig2 u).1 (Real.exp_pos _).le)
            (by positivity) (by positivity)
      _ = 6 * (Real.exp (-2 * Real.pi * a) * Real.exp (-u)) := by ring
      _ ≤ 6 * Real.exp (-v) := mul_le_mul_of_nonneg_left he_prod (by positivity)
  have htB : |Real.exp (-a * (4 * Real.pi - x)) * (Real.sin u - Real.cos u)| ≤
      2 * Real.exp (-v) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have he4 := Real.exp_le_exp.mpr (show -a * (4 * Real.pi - x) ≤ -v by
      dsimp only [v]; linarith [mul_pos ha_pos Real.pi_pos])
    exact (mul_le_mul he4 (htrig2 u).2.2 (abs_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
  have htC : |Real.exp (-v) * (Real.cos v + Real.sin v)| ≤ 2 * Real.exp (-v) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (htrig2 v).1 (Real.exp_pos _).le).trans_eq (by ring)
  have htD : |Real.exp (-a * (2 * Real.pi + x)) * (Real.cos v - Real.sin v)| ≤
      2 * Real.exp (-v) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul he_2pix (htrig2 v).2.1 (abs_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
  have hsum_tri :
      |-δ * (Real.exp (-u) * (Real.cos u + Real.sin u)) +
        Real.exp (-a * (4 * Real.pi - x)) * (Real.sin u - Real.cos u) +
        Real.exp (-v) * (Real.cos v + Real.sin v) -
        Real.exp (-a * (2 * Real.pi + x)) * (Real.cos v - Real.sin v)| ≤
      12 * Real.exp (-v) := by
    have h12 := (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add htA htB)) htC)
    linarith [(abs_sub _ _).trans (add_le_add h12 htD)]
  nlinarith [mul_le_mul_of_nonneg_left h1δ_ge (show (0 : ℝ) ≤ 48 * Real.exp (-v) by positivity)]

/-- **Remark B.1 / Conjecture 2 at $\alpha = 4$ (`GreenFunction.tex` L204–206, 904–906)**:
for every $c > 0$, the whole-line Green's function `greenWholeLineFour c` is even, satisfies
$(c + \partial_x^4) G_{\mathbb{R}} = 0$ on $(0, \infty)$, is NOT strictly positive on $\mathbb{R}$,
is NOT monotonically decreasing on $(0, \infty)$, and has infinitely many zeros on $\mathbb{R}$. -/
theorem rem_appendix_b_wholeLine_alpha_four {c : ℝ} (hc : 0 < c) :
    (∀ x : ℝ, greenWholeLineFour c (-x) = greenWholeLineFour c x) ∧
    (∀ x > 0, iteratedDeriv 4 (greenWholeLineFour c) x + c * greenWholeLineFour c x = 0) ∧
    (∃ x > 0, greenWholeLineFour c x < 0) ∧
    ¬ AntitoneOn (greenWholeLineFour c) (Set.Ioi 0) ∧
    ({x : ℝ | greenWholeLineFour c x = 0}).Infinite := by
  obtain ⟨ha_pos, ha_pow⟩ := alphaFourScale_pos_and_pow hc
  set a := alphaFourScale c
  let g₀ : ℝ → ℝ :=
    fun u ↦ Real.exp (-a * u) * (Real.cos (a * u) + Real.sin (a * u)) / (8 * a ^ 3)
  let g₁ : ℝ → ℝ := fun u ↦ -2 * a * Real.exp (-a * u) * Real.sin (a * u) / (8 * a ^ 3)
  let g₂ : ℝ → ℝ :=
    fun u ↦ 2 * a ^ 2 * Real.exp (-a * u) * (Real.sin (a * u) - Real.cos (a * u)) / (8 * a ^ 3)
  let g₃ : ℝ → ℝ := fun u ↦ 4 * a ^ 3 * Real.exp (-a * u) * Real.cos (a * u) / (8 * a ^ 3)
  have h1 : ∀ u, HasDerivAt (fun t ↦ -a * t) (-a) u :=
    fun u ↦ by simpa using (hasDerivAt_id u).const_mul (-a)
  have h2 : ∀ u, HasDerivAt (fun t ↦ a * t) a u :=
    fun u ↦ by simpa using (hasDerivAt_id u).const_mul a
  have hd01 : ∀ u, HasDerivAt g₀ (g₁ u) u := fun u ↦
    (((h1 u).exp.mul ((h2 u).cos.add (h2 u).sin)).div_const _).congr_deriv (by dsimp [g₁]; ring)
  have hd12 : ∀ u, HasDerivAt g₁ (g₂ u) u := fun u ↦
    ((((h1 u).exp.const_mul (-2 * a)).mul (h2 u).sin).div_const _).congr_deriv
      (by dsimp [g₂]; ring)
  have hd23 : ∀ u, HasDerivAt g₂ (g₃ u) u := fun u ↦
    ((((h1 u).exp.const_mul (2 * a ^ 2)).mul ((h2 u).sin.sub (h2 u).cos)).div_const _).congr_deriv
      (by dsimp [g₃]; ring)
  have hd34 : ∀ u, HasDerivAt g₃ (-c * g₀ u) u := fun u ↦
    ((((h1 u).exp.const_mul (4 * a ^ 3)).mul (h2 u).cos).div_const _).congr_deriv
      (by dsimp [g₀]; linear_combination -g₀ u * ha_pow)
  have hode : ∀ x > 0, iteratedDeriv 4 (greenWholeLineFour c) x + c * greenWholeLineFour c x =
      0 := by
    intro x hx
    have hloc : greenWholeLineFour c =ᶠ[𝓝 x] g₀ := by
      filter_upwards [Ioi_mem_nhds hx] with y hy; rw [greenWholeLineFour_def, abs_of_pos hy]
    have h4eq : iteratedDeriv 4 g₀ = fun u ↦ -c * g₀ u := by
      ext u; rw [show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ,
        iteratedDeriv_succ, iteratedDeriv_one, funext fun t ↦ (hd01 t).deriv,
        funext fun t ↦ (hd12 t).deriv, funext fun t ↦ (hd23 t).deriv]; exact (hd34 u).deriv
    rw [hloc.iteratedDeriv_eq 4, congrFun h4eq x, hloc.eq_of_nhds]; ring
  have hx1_pos : 0 < Real.pi / a := div_pos Real.pi_pos ha_pos
  have hx1_neg : greenWholeLineFour c (Real.pi / a) < 0 := by
    rw [greenWholeLineFour_def, abs_of_pos hx1_pos, mul_div_cancel₀ _ ha_pos.ne',
      Real.cos_pi, Real.sin_pi, add_zero]
    exact div_neg_of_neg_of_pos (by linarith [Real.exp_pos (-a * (Real.pi / a))]) (by positivity)
  have hx2_pos : 0 < 2 * Real.pi / a := div_pos Real.two_pi_pos ha_pos
  have hx2_pos_val : 0 < greenWholeLineFour c (2 * Real.pi / a) := by
    rw [greenWholeLineFour_def, abs_of_pos hx2_pos,
      show a * (2 * Real.pi / a) = 2 * Real.pi by field_simp [ha_pos.ne'],
      show -a * (2 * Real.pi / a) = -(2 * Real.pi) by field_simp [ha_pos.ne'],
      Real.cos_two_pi, Real.sin_two_pi, add_zero, mul_one]
    exact div_pos (Real.exp_pos _) (by positivity)
  have hnot_anti : ¬ AntitoneOn (greenWholeLineFour c) (Set.Ioi 0) := fun hanti ↦ by
    have := hanti hx1_pos hx2_pos (div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) ha_pos.le)
    linarith
  have hinf : ({x : ℝ | greenWholeLineFour c x = 0}).Infinite := by
    let z : ℕ → ℝ := fun k ↦ ((k : ℝ) + 3 / 4) * Real.pi / a
    refine Set.infinite_of_injective_forall_mem (f := z) (fun i j hij ↦
      Nat.cast_injective (add_right_cancel
        (mul_right_cancel₀ Real.pi_ne_zero ((div_left_inj₀ ha_pos.ne').mp hij)))) fun k ↦ ?_
    change greenWholeLineFour c (z k) = 0
    rw [greenWholeLineFour_def, abs_of_pos (div_pos (mul_pos (by positivity) Real.pi_pos) ha_pos)]
    have harg : a * z k = -(Real.pi / 4) + ((k + 1 : ℕ) : ℝ) * Real.pi := by
      dsimp only [z]; field_simp [ha_pos.ne']; push_cast; ring
    rw [harg, Real.cos_add_nat_mul_pi, Real.sin_add_nat_mul_pi, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    ring_nf
  exact ⟨fun x ↦ by simp only [greenWholeLineFour, abs_neg], hode,
    ⟨Real.pi / a, hx1_pos, hx1_neg⟩, hnot_anti, hinf⟩

end Papers.arxiv_2101_02269
