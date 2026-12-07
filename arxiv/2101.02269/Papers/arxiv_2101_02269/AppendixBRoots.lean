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

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Appendix B (Roots & Monotonicity): Transcendental Root Sequence and Proposition B.1

Formalizes the root-sequence and monotonicity analysis of Appendix B (`GreenFunction.tex`
L852–902) of Uyen Le and Dmitry E. Pelinovsky, *Green's function for the fractional KdV equation on
the periodic domain via Mittag-Leffler's function* (`arXiv:2101.02269v2`), under standard Lean
axioms:

- `greenPeriodic_four_pi_eq_zero_iff` and `existsUnique_alphaFourTranscendentalRoot` (Eq. B.8
  `\label{transcendental-eq}`: unique root $a_n \in (n - 1/4, n)$ of
  $\tanh(\pi a) + \tan(\pi a) = 0$ for every integer $n \ge 1$);
- `greenPeriodic_four_deriv_neg_iff` (Eq. B.9 `\label{graph-eq}`: derivative sign
  equivalence $G_{\mathbb{T}}'(c, 4, x) < 0 \iff \frac{\sin(ax)}{\sinh(ax)} >
  \frac{\sin(a(2\pi - x))}{\sinh(a(2\pi - x))}$ on $(0, \pi)$);
- **Proposition B.1 (`prop_appendix_b`, `\label{prop-appendix-b}`)**: sharp threshold
  $c_0 = 4 a_1^4 > 0$ separating positivity and strict monotonicity on $(0, c_0)$ from
  oscillatory zeros on $[c_0, \infty)$ with unbounded zero count as $c \to +\infty$;
- `deriv_greenPeriodic_four_pos_counterexample`: explicit witness $(c = 81/4, x = 5\pi/6)$ where
  $G_{\mathbb{T}}'(81/4, 4, 5\pi/6) > 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_02269

open Filter MeasureTheory Set
open scoped BigOperators Real Topology

private lemma alphaFourScale_four_mul_pow_four {a : ℝ} (ha : 0 < a) :
    alphaFourScale (4 * a ^ 4) = a := by
  rw [alphaFourScale_def, mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0),
    ← Real.rpow_natCast a 4, ← Real.rpow_mul ha.le]
  norm_num

/-! ### Transcendental Root Sequence (`GreenFunction.tex` Eq. B.8) -/

/-- Equivalence between $G_{\mathbb{T}}(4a^4, 4, \pi) = 0$ and the transcendental equation
$\tanh(\pi a) + \tan(\pi a) = 0$ (`GreenFunction.tex` Eq. B.8 `\label{transcendental-eq}`). -/
theorem greenPeriodic_four_pi_eq_zero_iff {a : ℝ} (ha : 0 < a) :
    greenPeriodic (4 * a ^ 4) 4 Real.pi = 0 ↔
      Real.cos (Real.pi * a) ≠ 0 ∧ Real.tanh (Real.pi * a) + Real.tan (Real.pi * a) = 0 := by
  have hc : 0 < 4 * a ^ 4 := by positivity
  rw [(greenPeriodic_four_zero_and_pi hc).2, alphaFourScale_four_mul_pow_four ha]
  have hden : 4 * a ^ 3 * (Real.cosh (2 * Real.pi * a) - Real.cos (2 * Real.pi * a)) ≠ 0 :=
    mul_ne_zero (by positivity) (cosh_sub_cos_pos (mul_pos Real.two_pi_pos ha).ne').ne'
  rw [div_eq_zero_iff, or_iff_left hden, Real.tanh_eq_sinh_div_cosh, Real.tan_eq_sin_div_cos]
  have hch : Real.cosh (Real.pi * a) ≠ 0 := (Real.cosh_pos _).ne'
  constructor
  · intro h0
    have hcos_ne : Real.cos (Real.pi * a) ≠ 0 := by
      intro hcos0
      rw [hcos0, mul_zero, zero_add] at h0
      have hsin_ne : Real.sin (Real.pi * a) ≠ 0 := by
        have hsq := Real.sin_sq_add_cos_sq (Real.pi * a)
        rw [hcos0] at hsq
        intro hs0; rw [hs0] at hsq; norm_num at hsq
      exact mul_ne_zero hsin_ne hch h0
    refine ⟨hcos_ne, ?_⟩
    field_simp [hch, hcos_ne]
    linarith
  · rintro ⟨hcos_ne, htan⟩
    field_simp [hch, hcos_ne] at htan
    linarith

/-- **Countable root sequence of $\tanh(\pi a) + \tan(\pi a) = 0$** (`GreenFunction.tex` L857–859):
for every integer $n \ge 1$, there exists a unique $a_n \in (n - 1/4, n)$ such that
$G_{\mathbb{T}}(4 a_n^4, 4, \pi) = 0$ (equivalently $\cos(\pi a_n) \neq 0$ and
$\tanh(\pi a_n) + \tan(\pi a_n) = 0$). -/
theorem existsUnique_alphaFourTranscendentalRoot {n : ℕ} (hn : 1 ≤ n) :
    ∃! a : ℝ, a ∈ Set.Ioo ((n : ℝ) - 1 / 4) (n : ℝ) ∧
      greenPeriodic (4 * a ^ 4) 4 Real.pi = 0 := by
  let H : ℝ → ℝ := fun u ↦ (-1 : ℝ) ^ n * (Real.sinh u * Real.cos u + Real.sin u * Real.cosh u)
  have hlo_lt_hi : ((n : ℝ) - 1 / 4) * Real.pi < (n : ℝ) * Real.pi :=
    mul_lt_mul_of_pos_right (by linarith) Real.pi_pos
  have hH_strict : StrictMonoOn H (Set.Icc (((n : ℝ) - 1 / 4) * Real.pi) ((n : ℝ) * Real.pi)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) fun u hu ↦ ?_
    rw [interior_Icc] at hu
    have hd : HasDerivAt H ((-1 : ℝ) ^ n * (2 * Real.cosh u * Real.cos u)) u := by
      dsimp only [H]
      refine ((((Real.hasDerivAt_sinh u).mul (Real.hasDerivAt_cos u)).add
        ((Real.hasDerivAt_sin u).mul (Real.hasDerivAt_cosh u))).const_mul
        ((-1 : ℝ) ^ n)).congr_deriv (by ring)
    rw [hd.deriv]
    have hθ_pos : 0 < (n : ℝ) * Real.pi - u := by linarith [hu.2]
    have hθ_lt : (n : ℝ) * Real.pi - u < Real.pi / 2 := by nlinarith [hu.1, Real.pi_pos]
    have hcos_sign : (-1 : ℝ) ^ n * Real.cos u = Real.cos ((n : ℝ) * Real.pi - u) := by
      have hu_eq : u = -((n : ℝ) * Real.pi - u) + (n : ℝ) * Real.pi := by ring
      conv_lhs => rw [hu_eq, Real.cos_add_nat_mul_pi, Real.cos_neg]
      rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    have hrew : (-1 : ℝ) ^ n * (2 * Real.cosh u * Real.cos u) =
        2 * Real.cosh u * ((-1 : ℝ) ^ n * Real.cos u) := by ring
    rw [hrew, hcos_sign]
    exact mul_pos (mul_pos two_pos (Real.cosh_pos u))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩)
  set u₀ := ((n : ℝ) - 1 / 4) * Real.pi
  set u₁ := (n : ℝ) * Real.pi
  have hu₀_pos : 0 < u₀ := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    exact mul_pos (by linarith) Real.pi_pos
  have hH_u₀ : H u₀ < 0 := by
    dsimp only [H]
    have hu₀_eq : u₀ = -(Real.pi / 4) + (n : ℝ) * Real.pi := by dsimp only [u₀]; ring
    have hcos0 : Real.cos u₀ = (-1 : ℝ) ^ n * (Real.sqrt 2 / 2) := by
      rw [hu₀_eq, Real.cos_add_nat_mul_pi, Real.cos_neg, Real.cos_pi_div_four, mul_comm]
    have hsin0 : Real.sin u₀ = -((-1 : ℝ) ^ n * (Real.sqrt 2 / 2)) := by
      rw [hu₀_eq, Real.sin_add_nat_mul_pi, Real.sin_neg, Real.sin_pi_div_four]
      ring
    rw [hcos0, hsin0]
    have hsign_sq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have hdiff_sh_ch : Real.sinh u₀ - Real.cosh u₀ = -Real.exp (-u₀) := by
      rw [Real.sinh_eq, Real.cosh_eq]; ring
    have halg : (-1 : ℝ) ^ n *
        (Real.sinh u₀ * ((-1 : ℝ) ^ n * (Real.sqrt 2 / 2)) +
          -((-1 : ℝ) ^ n * (Real.sqrt 2 / 2)) * Real.cosh u₀) =
        ((-1 : ℝ) ^ n) ^ 2 * (Real.sqrt 2 / 2) * (Real.sinh u₀ - Real.cosh u₀) := by ring
    rw [halg, hsign_sq, one_mul, hdiff_sh_ch]
    have : 0 < (Real.sqrt 2 / 2) * Real.exp (-u₀) := by positivity
    linarith
  have hH_u₁ : 0 < H u₁ := by
    dsimp only [H, u₁]
    have hcos1 : Real.cos ((n : ℝ) * Real.pi) = (-1 : ℝ) ^ n := by
      simpa using Real.cos_nat_mul_pi n
    have hsin1 : Real.sin ((n : ℝ) * Real.pi) = 0 := by
      simp
    rw [hcos1, hsin1, zero_mul, add_zero, mul_comm (Real.sinh _), ← mul_assoc, ← sq,
      ← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow, one_mul]
    exact Real.sinh_pos_iff.mpr (mul_pos (by exact_mod_cast hn) Real.pi_pos)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (H u₀) (H u₁) := ⟨hH_u₀.le, hH_u₁.le⟩
  obtain ⟨u, hu_mem, hHu⟩ := intermediate_value_Icc hlo_lt_hi.le (by fun_prop) h0_mem
  have hu_gt : u₀ < u := lt_of_le_of_ne hu_mem.1 fun h ↦ by subst h; linarith
  have hu_lt : u < u₁ := lt_of_le_of_ne hu_mem.2 fun h ↦ by subst h; linarith
  refine ⟨u / Real.pi, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [lt_div_iff₀ Real.pi_pos]; exact hu_gt
  · rw [div_lt_iff₀ Real.pi_pos]; exact hu_lt
  · have ha_pos : 0 < u / Real.pi := div_pos (hu₀_pos.trans hu_gt) Real.pi_pos
    have hc : 0 < 4 * (u / Real.pi) ^ 4 := by positivity
    rw [(greenPeriodic_four_zero_and_pi hc).2, alphaFourScale_four_mul_pow_four ha_pos,
      mul_div_cancel₀ _ Real.pi_ne_zero]
    have hsum0 : Real.sinh u * Real.cos u + Real.sin u * Real.cosh u = 0 :=
      (mul_eq_zero.mp hHu).resolve_left (pow_ne_zero n (by norm_num))
    rw [hsum0, zero_div]
  · rintro b ⟨hb_mem, hb_zero⟩
    have hb_pos : 0 < b := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      linarith [hb_mem.1]
    have hcb : 0 < 4 * b ^ 4 := by positivity
    rw [(greenPeriodic_four_zero_and_pi hcb).2, alphaFourScale_four_mul_pow_four hb_pos]
      at hb_zero
    have hden_b : 4 * b ^ 3 * (Real.cosh (2 * Real.pi * b) - Real.cos (2 * Real.pi * b)) ≠ 0 :=
      mul_ne_zero (by positivity) (cosh_sub_cos_pos (mul_pos Real.two_pi_pos hb_pos).ne').ne'
    have hnum_b : Real.sinh (Real.pi * b) * Real.cos (Real.pi * b) +
        Real.sin (Real.pi * b) * Real.cosh (Real.pi * b) = 0 :=
      (div_eq_zero_iff.mp hb_zero).resolve_right hden_b
    have hHb : H (Real.pi * b) = 0 := by
      dsimp only [H]; rw [hnum_b, mul_zero]
    have hpi_b_mem : Real.pi * b ∈ Set.Icc u₀ u₁ :=
      ⟨by dsimp only [u₀]; nlinarith [hb_mem.1, Real.pi_pos],
       by dsimp only [u₁]; nlinarith [hb_mem.2, Real.pi_pos]⟩
    have heq_u : Real.pi * b = u := hH_strict.injOn hpi_b_mem hu_mem (hHb.trans hHu.symm)
    rw [← heq_u, mul_div_cancel_left₀ _ Real.pi_ne_zero]

/-! ### Proposition B.1 (`\label{prop-appendix-b}`): Sharp Threshold and Unbounded Oscillations -/

private lemma sin_div_sinh_strictAnti_Ioc :
    StrictAntiOn (fun t : ℝ ↦ Real.sin t / Real.sinh t) (Set.Ioc 0 Real.pi) := by
  let η : ℝ → ℝ := fun t ↦ Real.cos t * Real.sinh t - Real.sin t * Real.cosh t
  have hη_anti : StrictAntiOn η (Set.Icc 0 Real.pi) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 Real.pi) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hd : HasDerivAt η (-2 * Real.sin t * Real.sinh t) t := by
      dsimp only [η]
      refine (((Real.hasDerivAt_cos t).mul (Real.hasDerivAt_sinh t)).sub
        ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cosh t))).congr_deriv (by ring)
    rw [hd.deriv]
    have hpos : 0 < Real.sin t * Real.sinh t :=
      mul_pos (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2) (Real.sinh_pos_iff.mpr ht.1)
    linarith
  have hη_neg : ∀ t ∈ Set.Ioc 0 Real.pi, η t < 0 := by
    intro t ht
    have h0 : η 0 = 0 := by simp [η]
    rw [← h0]
    exact hη_anti ⟨le_rfl, Real.pi_pos.le⟩ ⟨ht.1.le, ht.2⟩ ht.1
  intro u hu v hv huv
  have hdiff : DifferentiableOn ℝ (fun t : ℝ ↦ Real.sin t / Real.sinh t) (Set.Icc u v) := by
    refine DifferentiableOn.div (Real.differentiable_sin.differentiableOn)
      (Real.differentiable_sinh.differentiableOn) fun t ht ↦ ?_
    exact (Real.sinh_pos_iff.mpr (lt_of_lt_of_le hu.1 ht.1)).ne'
  have hanti : StrictAntiOn (fun t : ℝ ↦ Real.sin t / Real.sinh t) (Set.Icc u v) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc u v) hdiff.continuousOn fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have ht_pos : 0 < t := hu.1.trans ht.1
    have hsh_ne : Real.sinh t ≠ 0 := (Real.sinh_pos_iff.mpr ht_pos).ne'
    have hd := ((Real.hasDerivAt_sin t).div (Real.hasDerivAt_sinh t) hsh_ne)
    change deriv (Real.sin / Real.sinh) t < 0
    rw [hd.deriv]
    exact div_neg_of_neg_of_pos (hη_neg t ⟨ht_pos, (ht.2.trans_le hv.2).le⟩)
      (sq_pos_of_ne_zero hsh_ne)
  exact hanti ⟨le_rfl, huv.le⟩ ⟨huv.le, le_rfl⟩ huv

/-- **Derivative sign equivalence on $(0, \pi)$** (`GreenFunction.tex` Eq. B.9 `\label{graph-eq}`):
for every $c > 0$ with $a = (c / 4)^{1/4}$ and every $x \in (0, \pi)$, $G_{\mathbb{T}}'(c, 4, x) <
0$
if and only if
$$\frac{\sin(a x)}{\sinh(a x)} > \frac{\sin(a(2\pi - x))}{\sinh(a(2\pi - x))}.$$ -/
theorem greenPeriodic_four_deriv_neg_iff {c : ℝ} (hc : 0 < c) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 Real.pi) :
    deriv (greenPeriodic c 4) x < 0 ↔
      Real.sin (alphaFourScale c * x) / Real.sinh (alphaFourScale c * x) >
        Real.sin (alphaFourScale c * (2 * Real.pi - x)) /
          Real.sinh (alphaFourScale c * (2 * Real.pi - x)) := by
  rw [(hasDerivAt_greenPeriodic_four_Ioo hc hx).deriv]
  set a := alphaFourScale c
  obtain ⟨ha_pos, _⟩ := alphaFourScale_pos_and_pow hc
  have hden_pos :
      0 < 4 * a ^ 2 * (Real.cosh (2 * Real.pi * a) - Real.cos (2 * Real.pi * a)) :=
    mul_pos (by positivity) (cosh_sub_cos_pos (mul_pos Real.two_pi_pos ha_pos).ne')
  have hshu_pos : 0 < Real.sinh (a * x) :=
    Real.sinh_pos_iff.mpr (mul_pos ha_pos hx.1)
  have hshv_pos : 0 < Real.sinh (a * (2 * Real.pi - x)) :=
    Real.sinh_pos_iff.mpr (mul_pos ha_pos (by linarith [hx.2, Real.pi_pos]))
  rw [div_lt_iff₀ hden_pos, zero_mul, gt_iff_lt, div_lt_div_iff₀ hshv_pos hshu_pos]
  constructor <;> intro h <;> linarith

private lemma deriv_greenPeriodic_four_neg_of_scale_le_one {c : ℝ} (hc : 0 < c)
    (ha1 : alphaFourScale c ≤ 1) {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    deriv (greenPeriodic c 4) x < 0 := by
  rw [greenPeriodic_four_deriv_neg_iff hc hx]
  obtain ⟨ha_pos, _⟩ := alphaFourScale_pos_and_pow hc
  set a := alphaFourScale c
  set u := a * x
  set v := a * (2 * Real.pi - x)
  have hu_pos : 0 < u := mul_pos ha_pos hx.1
  have hu_lt_pi : u < Real.pi := by nlinarith [hx.2, ha_pos]
  have huv : u < v := by dsimp only [u, v]; nlinarith [hx.2, ha_pos]
  have hv_lt_2pi : v < 2 * Real.pi := by dsimp only [v]; nlinarith [hx.1, ha_pos, Real.pi_pos]
  rcases le_or_gt v Real.pi with hv_le | hv_gt
  · exact sin_div_sinh_strictAnti_Ioc ⟨hu_pos, hu_lt_pi.le⟩ ⟨hu_pos.trans huv, hv_le⟩ huv
  · have hsinv_neg : Real.sin v < 0 := by
      have hpos : 0 < Real.sin (v - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [show v = (v - Real.pi) + Real.pi by ring, Real.sin_add_pi]
      linarith
    have h1 : Real.sin v / Real.sinh v < 0 :=
      div_neg_of_neg_of_pos hsinv_neg (Real.sinh_pos_iff.mpr (hu_pos.trans huv))
    have h2 : 0 < Real.sin u / Real.sinh u :=
      div_pos (Real.sin_pos_of_pos_of_lt_pi hu_pos hu_lt_pi) (Real.sinh_pos_iff.mpr hu_pos)
    linarith

private lemma alternating_sign_profile_at_quarter_nodes {a : ℝ} (k : ℕ)
    (ha : (k : ℝ) + 1 / 2 ≤ a) :
    let xk := ((k : ℝ) + 1 / 4) * Real.pi / a
    xk ∈ Set.Ioo 0 Real.pi ∧
    0 < (-1 : ℝ) ^ k * greenAlphaFourProfile a xk := by
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have ha_pos : 0 < a := by linarith
  set xk := ((k : ℝ) + 1 / 4) * Real.pi / a
  have hxk_pos : 0 < xk := div_pos (mul_pos (by linarith) Real.pi_pos) ha_pos
  have hxk_lt : xk < Real.pi := by
    dsimp only [xk]
    rw [div_lt_iff₀ ha_pos]
    nlinarith [Real.pi_pos]
  refine ⟨⟨hxk_pos, hxk_lt⟩, ?_⟩
  set u := a * xk
  set v := a * (2 * Real.pi - xk)
  have hu_eq : u = ((k : ℝ) + 1 / 4) * Real.pi := by
    dsimp only [u, xk]; field_simp [ha_pos.ne']
  have hv_eq : v = 2 * Real.pi * a - u := by dsimp only [v, u]; ring
  have hexp_ident : 2 * greenAlphaFourProfile a xk =
      Real.exp v * (Real.cos u + Real.sin u) +
        Real.exp (-v) * (Real.sin u - Real.cos u) +
        Real.exp u * (Real.cos v + Real.sin v) -
        Real.exp (-u) * (Real.cos v - Real.sin v) := by
    rw [greenAlphaFourProfile_def]
    change 2 * (Real.sinh u * Real.cos v + Real.cosh u * Real.sin v +
      Real.sin u * Real.cosh v + Real.cos u * Real.sinh v) = _
    rw [Real.sinh_eq, Real.cosh_eq, Real.sinh_eq, Real.cosh_eq]
    ring
  have hu_shift : u = Real.pi / 4 + (k : ℝ) * Real.pi := by rw [hu_eq]; ring
  have hcos_u : Real.cos u = (-1 : ℝ) ^ k * (Real.sqrt 2 / 2) := by
    rw [hu_shift, Real.cos_add_nat_mul_pi, Real.cos_pi_div_four, mul_comm]
  have hsin_u : Real.sin u = (-1 : ℝ) ^ k * (Real.sqrt 2 / 2) := by
    rw [hu_shift, Real.sin_add_nat_mul_pi, Real.sin_pi_div_four, mul_comm]
  have hsub_u : Real.sin u - Real.cos u = 0 := by rw [hsin_u, hcos_u, sub_self]
  have hadd_u : (-1 : ℝ) ^ k * (Real.cos u + Real.sin u) = Real.sqrt 2 := by
    rw [hcos_u, hsin_u]
    have hsq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    linear_combination Real.sqrt 2 * hsq
  have habs_add_v : |Real.cos v + Real.sin v| ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_
    nlinarith [Real.sin_sq_add_cos_sq v, sq_nonneg (Real.cos v - Real.sin v)]
  have habs_sub_v : |Real.cos v - Real.sin v| ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_
    nlinarith [Real.sin_sq_add_cos_sq v, sq_nonneg (Real.cos v + Real.sin v)]
  have hpow_abs : ∀ y : ℝ, |(-1 : ℝ) ^ k * y| = |y| := fun y ↦ by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have ht1 : -Real.sqrt 2 ≤ (-1 : ℝ) ^ k * (Real.cos v + Real.sin v) :=
    (abs_le.mp (by rw [hpow_abs]; exact habs_add_v)).1
  have ht2 : (-1 : ℝ) ^ k * (Real.cos v - Real.sin v) ≤ Real.sqrt 2 :=
    (abs_le.mp (by rw [hpow_abs]; exact habs_sub_v)).2
  have hv_sub_u : 1 < v - u := by
    rw [hv_eq, hu_eq]; nlinarith [Real.pi_gt_three]
  have hexp_v : 2 * Real.exp u < Real.exp v := by
    rw [show v = (v - u) + u by ring, Real.exp_add]
    have he1 : (2 : ℝ) < Real.exp (v - u) :=
      lt_of_le_of_lt (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_lt_exp.mpr hv_sub_u)
    exact mul_lt_mul_of_pos_right he1 (Real.exp_pos u)
  have hu_pos : 0 < u := mul_pos ha_pos hxk_pos
  have hexp_neg_u : Real.exp (-u) < Real.exp u := Real.exp_lt_exp.mpr (by linarith)
  have h2g : 2 * ((-1 : ℝ) ^ k * greenAlphaFourProfile a xk) =
      Real.exp v * ((-1 : ℝ) ^ k * (Real.cos u + Real.sin u)) +
        Real.exp (-v) * ((-1 : ℝ) ^ k * (Real.sin u - Real.cos u)) +
        Real.exp u * ((-1 : ℝ) ^ k * (Real.cos v + Real.sin v)) -
        Real.exp (-u) * ((-1 : ℝ) ^ k * (Real.cos v - Real.sin v)) := by
    linear_combination (-1 : ℝ) ^ k * hexp_ident
  rw [hadd_u, hsub_u, mul_zero, mul_zero, add_zero] at h2g
  nlinarith [Real.exp_pos u, Real.exp_pos (-u), Real.sqrt_pos.mpr two_pos]

private lemma finite_zeros_greenPeriodic_four {c : ℝ} (hc : 0 < c) :
    ({x ∈ Set.Icc (-Real.pi) Real.pi | greenPeriodic c 4 x = 0}).Finite := by
  obtain ⟨ha_pos, _⟩ := alphaFourScale_pos_and_pow hc
  set a := alphaFourScale c
  have hden_ne : 8 * a ^ 3 * (Real.cosh (2 * Real.pi * a) - Real.cos (2 * Real.pi * a)) ≠ 0 :=
    mul_ne_zero (by positivity) (cosh_sub_cos_pos (mul_pos Real.two_pi_pos ha_pos).ne').ne'
  let F : ℂ → ℂ := fun z ↦
    Complex.sinh ((a : ℂ) * z) * Complex.cos ((a : ℂ) * (2 * (Real.pi : ℂ) - z)) +
      Complex.cosh ((a : ℂ) * z) * Complex.sin ((a : ℂ) * (2 * (Real.pi : ℂ) - z)) +
      Complex.sin ((a : ℂ) * z) * Complex.cosh ((a : ℂ) * (2 * (Real.pi : ℂ) - z)) +
      Complex.cos ((a : ℂ) * z) * Complex.sinh ((a : ℂ) * (2 * (Real.pi : ℂ) - z))
  have hF_real : ∀ x : ℝ, F (x : ℂ) = (greenAlphaFourProfile a x : ℂ) := by
    intro x
    dsimp only [F]
    rw [greenAlphaFourProfile_def]
    push_cast
    rfl
  have hF_diff : Differentiable ℂ F := by fun_prop
  have hF_an : AnalyticOnNhd ℂ F Set.univ := fun z _ ↦ hF_diff.analyticAt z
  have hF0_ne : F 0 ≠ 0 := by
    rw [← Complex.ofReal_zero, hF_real 0]
    have hg0_pos : 0 < greenPeriodic c 4 0 :=
      greenPeriodic_zero_pos_of_one_lt hc (by norm_num : (1 : ℝ) < 4)
    rw [(greenPeriodic_four_eq_closedForm hc).2 0 ⟨le_rfl, Real.pi_pos.le⟩] at hg0_pos
    have hden_pos : 0 < 8 * a ^ 3 * (Real.cosh (2 * Real.pi * a) - Real.cos (2 * Real.pi * a)) :=
      mul_pos (by positivity) (cosh_sub_cos_pos (mul_pos Real.two_pi_pos ha_pos).ne')
    exact Complex.ofReal_ne_zero.mpr ((div_pos_iff_of_pos_right hden_pos).mp hg0_pos).ne'
  have hiso : ∀ x : ℝ, ∃ r > 0, ∀ y : ℝ, dist y x < r → y ≠ x → greenAlphaFourProfile a y ≠ 0 := by
    intro x
    rcases (hF_an (x : ℂ) (mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
    · exfalso
      have hfreq : ∃ᶠ z in 𝓝[≠] (x : ℂ), F z = (0 : ℂ → ℂ) z :=
        (hzero.filter_mono nhdsWithin_le_nhds).frequently
      have hall := AnalyticOnNhd.eq_of_frequently_eq hF_an (fun _ _ ↦ analyticAt_const) hfreq
      exact hF0_ne (congrFun hall 0)
    · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne
      obtain ⟨r, hr_pos, hr⟩ := hne
      refine ⟨r, hr_pos,
        fun y hy hne_yx hprof0 ↦ hr ?_ (fun h ↦ hne_yx (Complex.ofReal_injective h))
        (by rw [hF_real y, hprof0, Complex.ofReal_zero])⟩
      rwa [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        ← Real.dist_eq]
  choose r hr_pos hr_iso using hiso
  obtain ⟨t, ht_cover⟩ := isCompact_Icc (a := (0 : ℝ)) (b := Real.pi) |>.elim_finite_subcover
    (fun x : ℝ ↦ Metric.ball x (r x)) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr_pos x)⟩)
  have hS_pos_fin : ({x ∈ Set.Icc (0 : ℝ) Real.pi | greenAlphaFourProfile a x = 0}).Finite := by
    refine t.finite_toSet.subset fun y ⟨hy_mem, hy_zero⟩ ↦ ?_
    obtain ⟨x, hx_in, hy_ball⟩ := mem_iUnion₂.mp (ht_cover hy_mem)
    by_contra hy_not
    have hy_ne_x : y ≠ x := fun h ↦ hy_not (h ▸ hx_in)
    exact hr_iso x y (Metric.mem_ball.mp hy_ball) hy_ne_x hy_zero
  refine (hS_pos_fin.union (hS_pos_fin.image Neg.neg)).subset fun x ⟨hx_mem, hx_zero⟩ ↦ ?_
  rcases le_or_gt 0 x with hx0 | hx0
  · left
    refine ⟨⟨hx0, hx_mem.2⟩, ?_⟩
    rw [(greenPeriodic_four_eq_closedForm hc).2 x ⟨hx0, hx_mem.2⟩] at hx_zero
    exact (div_eq_zero_iff.mp hx_zero).resolve_right hden_ne
  · right
    refine ⟨-x, ⟨⟨by linarith, by linarith [hx_mem.1]⟩, ?_⟩, neg_neg x⟩
    rw [← greenPeriodic_neg] at hx_zero
    rw [(greenPeriodic_four_eq_closedForm hc).2 (-x) ⟨by linarith, by linarith [hx_mem.1]⟩]
      at hx_zero
    exact (div_eq_zero_iff.mp hx_zero).resolve_right hden_ne

/-- **Proposition B.1 (`\label{prop-appendix-b}`, `GreenFunction.tex` L780–784)**:
there exists a sharp critical threshold $c_0 > 0$ ($c_0 = 4 a_1^4$ where $a_1 \in (3/4, 1)$ is the
first root of $\tanh(\pi a) + \tan(\pi a) = 0$) such that:
1. For every $c \in (0, c_0)$, $G_{\mathbb{T}}(c, 4, \cdot)$ is even, strictly positive on all of
   $\mathbb{R}$ (in particular on $[-\pi, \pi]$), and strictly monotonically decreasing on
   $(0, \pi)$ with $G_{\mathbb{T}}'(c, 4, x) < 0$ for all $x \in (0, \pi)$.
2. For every $c \in [c_0, \infty)$, $G_{\mathbb{T}}(c, 4, \cdot)$ has at least one zero and only
   finitely many zeros on $[-\pi, \pi]$, and the number of zeros on $(-\pi, \pi)$ grows without
   bound as $c \to +\infty$. -/
theorem prop_appendix_b :
    ∃ c₀ > 0,
      (∀ c ∈ Set.Ioo 0 c₀,
        (∀ x : ℝ, greenPeriodic c 4 (-x) = greenPeriodic c 4 x) ∧
        (∀ x : ℝ, 0 < greenPeriodic c 4 x) ∧
        StrictAntiOn (greenPeriodic c 4) (Set.Icc 0 Real.pi) ∧
        (∀ x ∈ Set.Ioo 0 Real.pi, deriv (greenPeriodic c 4) x < 0)) ∧
      (∀ c ≥ c₀,
        ({x ∈ Set.Icc (-Real.pi) Real.pi | greenPeriodic c 4 x = 0}).Nonempty ∧
        ({x ∈ Set.Icc (-Real.pi) Real.pi | greenPeriodic c 4 x = 0}).Finite) ∧
      (∀ M : ℕ, ∃ C ≥ c₀, ∀ c ≥ C, ∃ S : Finset ℝ,
        M ≤ S.card ∧ ∀ x ∈ S, x ∈ Set.Ioo (-Real.pi) Real.pi ∧ greenPeriodic c 4 x = 0) := by
  obtain ⟨a₁, ⟨ha₁_mem, ha₁_zero⟩, _⟩ := existsUnique_alphaFourTranscendentalRoot (n := 1) le_rfl
  have ha₁_gt : (3 : ℝ) / 4 < a₁ := by linarith [ha₁_mem.1]
  have ha₁_lt1 : a₁ < 1 := by simpa using ha₁_mem.2
  have ha₁_pos : 0 < a₁ := by linarith
  set c₀ := 4 * a₁ ^ 4
  have hc₀_pos : 0 < c₀ := by positivity
  let H₁ : ℝ → ℝ := fun u ↦ -(Real.sinh u * Real.cos u + Real.sin u * Real.cosh u)
  have hH₁_strict : StrictMonoOn H₁ (Set.Icc (Real.pi / 2) (3 * Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) fun u hu ↦ ?_
    rw [interior_Icc] at hu
    rcases hu with ⟨hu1, hu2⟩
    have hd : HasDerivAt H₁ (-2 * Real.cosh u * Real.cos u) u := by
      dsimp only [H₁]
      refine ((((Real.hasDerivAt_sinh u).mul (Real.hasDerivAt_cos u)).add
        ((Real.hasDerivAt_sin u).mul (Real.hasDerivAt_cosh u))).neg).congr_deriv (by ring)
    rw [hd.deriv]
    have hcos_neg : Real.cos u < 0 := by
      rw [show u = (u - Real.pi) + Real.pi by ring, Real.cos_add_pi]
      have hpos : 0 < Real.cos (u - Real.pi) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      linarith
    have hprod : 0 < 2 * Real.cosh u * (-Real.cos u) :=
      mul_pos (mul_pos two_pos (Real.cosh_pos u)) (neg_pos.mpr hcos_neg)
    linarith
  have hH₁_a₁ : H₁ (Real.pi * a₁) = 0 := by
    have hpi0 := ha₁_zero
    rw [(greenPeriodic_four_zero_and_pi hc₀_pos).2, alphaFourScale_four_mul_pow_four ha₁_pos]
      at hpi0
    have hden : 4 * a₁ ^ 3 * (Real.cosh (2 * Real.pi * a₁) - Real.cos (2 * Real.pi * a₁)) ≠ 0 :=
      mul_ne_zero (by positivity) (cosh_sub_cos_pos (mul_pos Real.two_pi_pos ha₁_pos).ne').ne'
    have hnum := (div_eq_zero_iff.mp hpi0).resolve_right hden
    dsimp only [H₁]; linarith
  refine ⟨c₀, hc₀_pos, ?_, ?_, ?_⟩
  · -- Part 1: c ∈ (0, c₀)
    rintro c ⟨hc0, hc_lt⟩
    obtain ⟨ha_pos, ha_pow⟩ := alphaFourScale_pos_and_pow hc0
    set a := alphaFourScale c
    have ha_lt_a₁ : a < a₁ := by
      by_contra hge
      push Not at hge
      have hp4 : a₁ ^ 4 ≤ a ^ 4 := pow_le_pow_left₀ ha₁_pos.le hge 4
      linarith [ha_pow]
    have ha_le1 : a ≤ 1 := (ha_lt_a₁.trans ha₁_lt1).le
    have hderiv_neg : ∀ x ∈ Set.Ioo 0 Real.pi, deriv (greenPeriodic c 4) x < 0 :=
      fun x hx ↦ deriv_greenPeriodic_four_neg_of_scale_le_one hc0 ha_le1 hx
    have hcont : Continuous (greenPeriodic c 4) :=
      continuous_greenPeriodic_of_one_lt hc0 (by norm_num : (1 : ℝ) < 4)
    have hanti : StrictAntiOn (greenPeriodic c 4) (Set.Icc 0 Real.pi) :=
      strictAntiOn_of_deriv_neg (convex_Icc 0 Real.pi) hcont.continuousOn fun x hx ↦ by
        rw [interior_Icc] at hx; exact hderiv_neg x hx
    have hg_pi_pos : 0 < greenPeriodic c 4 Real.pi := by
      rw [(greenPeriodic_four_zero_and_pi hc0).2]
      have hden_pos : 0 < 4 * a ^ 3 *
          (Real.cosh (2 * Real.pi * a) - Real.cos (2 * Real.pi * a)) :=
        mul_pos (by positivity) (cosh_sub_cos_pos (mul_pos Real.two_pi_pos ha_pos).ne')
      refine div_pos ?_ hden_pos
      rcases le_or_gt a (1 / 2) with ha_half | ha_half
      · have hu_pos : 0 < Real.pi * a := mul_pos Real.pi_pos ha_pos
        have hcos_nn : 0 ≤ Real.cos (Real.pi * a) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        have hsin_pos : 0 < Real.sin (Real.pi * a) :=
          Real.sin_pos_of_pos_of_lt_pi hu_pos (by nlinarith [Real.pi_pos])
        nlinarith [(Real.sinh_pos_iff.mpr hu_pos).le, Real.cosh_pos (Real.pi * a)]
      · have hlt := hH₁_strict
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos, ha_lt_a₁, ha₁_lt1]⟩
          ⟨by nlinarith [Real.pi_pos, ha₁_gt], by nlinarith [Real.pi_pos, ha₁_lt1]⟩
          (mul_lt_mul_of_pos_left ha_lt_a₁ Real.pi_pos)
        rw [hH₁_a₁] at hlt
        dsimp only [H₁] at hlt
        linarith
    have hall_pos : ∀ x : ℝ, 0 < greenPeriodic c 4 x := by
      intro x
      let k : ℤ := ⌊(x + Real.pi) / (2 * Real.pi)⌋
      let r : ℝ := x - (k : ℝ) * (2 * Real.pi)
      have hr_mem : r ∈ Set.Icc (-Real.pi) Real.pi := by
        have hlo := Int.floor_le ((x + Real.pi) / (2 * Real.pi))
        have hhi := Int.lt_floor_add_one ((x + Real.pi) / (2 * Real.pi))
        rw [le_div_iff₀ Real.two_pi_pos] at hlo
        rw [div_lt_iff₀ Real.two_pi_pos] at hhi
        dsimp only [r, k] at *
        exact ⟨by linarith, by linarith⟩
      have hper : greenPeriodic c 4 x = greenPeriodic c 4 |r| := by
        have hx_eq : x = r + (k : ℝ) * (2 * Real.pi) := by dsimp only [r]; ring
        rw [hx_eq, (greenPeriodic_periodic c 4).int_mul k r]
        rcases le_or_gt 0 r with hr0 | hr0
        · rw [abs_of_nonneg hr0]
        · rw [abs_of_neg hr0, greenPeriodic_neg]
      rw [hper]
      have habs_mem : |r| ∈ Set.Icc 0 Real.pi := ⟨abs_nonneg r, abs_le.mpr hr_mem⟩
      exact lt_of_lt_of_le hg_pi_pos
        (hanti.antitoneOn habs_mem ⟨Real.pi_pos.le, le_rfl⟩ habs_mem.2)
    exact ⟨greenPeriodic_neg c 4, hall_pos, hanti, hderiv_neg⟩
  · -- Part 2: c ≥ c₀ implies nonempty and finite zero set on [-π, π]
    intro c hc_ge
    have hc0 : 0 < c := hc₀_pos.trans_le hc_ge
    refine ⟨?_, finite_zeros_greenPeriodic_four hc0⟩
    obtain ⟨ha_pos, ha_pow⟩ := alphaFourScale_pos_and_pow hc0
    set a := alphaFourScale c
    have ha_ge : a₁ ≤ a := by
      by_contra hlt
      push Not at hlt
      have hp4 : a ^ 4 < a₁ ^ 4 := pow_lt_pow_left₀ hlt ha_pos.le (by decide)
      linarith [ha_pow]
    have hcont : Continuous (greenPeriodic c 4) :=
      continuous_greenPeriodic_of_one_lt hc0 (by norm_num : (1 : ℝ) < 4)
    have hg0_pos : 0 < greenPeriodic c 4 0 :=
      greenPeriodic_zero_pos_of_one_lt hc0 (by norm_num : (1 : ℝ) < 4)
    rcases le_or_gt a (3 / 2) with ha_le32 | ha_gt32
    · have hg_pi_nonpos : greenPeriodic c 4 Real.pi ≤ 0 := by
        rw [(greenPeriodic_four_zero_and_pi hc0).2]
        have hden_pos : 0 < 4 * a ^ 3 *
            (Real.cosh (2 * Real.pi * a) - Real.cos (2 * Real.pi * a)) :=
          mul_pos (by positivity) (cosh_sub_cos_pos (mul_pos Real.two_pi_pos ha_pos).ne')
        refine div_nonpos_of_nonpos_of_nonneg ?_ hden_pos.le
        have hle := hH₁_strict.monotoneOn
          ⟨by nlinarith [Real.pi_pos, ha₁_gt], by nlinarith [Real.pi_pos, ha₁_lt1]⟩
          ⟨by nlinarith [Real.pi_pos, ha₁_gt, ha_ge], by nlinarith [Real.pi_pos, ha_le32]⟩
          (mul_le_mul_of_nonneg_left ha_ge Real.pi_pos.le)
        rw [hH₁_a₁] at hle
        dsimp only [H₁] at hle
        linarith
      obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc' Real.pi_pos.le hcont.continuousOn
        ⟨hg_pi_nonpos, hg0_pos.le⟩
      exact ⟨z, ⟨by linarith [hz_mem.1, Real.pi_pos], hz_mem.2⟩, hz0⟩
    · obtain ⟨hx1_mem, hx1_sign⟩ := alternating_sign_profile_at_quarter_nodes (a := a) 1
        (by norm_num; exact ha_gt32.le)
      push_cast at hx1_mem hx1_sign
      set x₁ := ((1 : ℝ) + 1 / 4) * Real.pi / a
      change x₁ ∈ Set.Ioo 0 Real.pi at hx1_mem
      change 0 < (-1 : ℝ) ^ 1 * greenAlphaFourProfile a x₁ at hx1_sign
      have hg_x₁_neg : greenPeriodic c 4 x₁ < 0 := by
        rw [(greenPeriodic_four_eq_closedForm hc0).2 x₁ ⟨hx1_mem.1.le, hx1_mem.2.le⟩]
        have hden_pos : 0 < 8 * a ^ 3 *
            (Real.cosh (2 * Real.pi * a) - Real.cos (2 * Real.pi * a)) :=
          mul_pos (by positivity) (cosh_sub_cos_pos (mul_pos Real.two_pi_pos ha_pos).ne')
        refine div_neg_of_neg_of_pos ?_ hden_pos
        linarith
      obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc' hx1_mem.1.le hcont.continuousOn
        ⟨hg_x₁_neg.le, hg0_pos.le⟩
      exact ⟨z, ⟨by linarith [hz_mem.1, Real.pi_pos], hz_mem.2.trans hx1_mem.2.le⟩, hz0⟩
  · -- Part 3: Unbounded number of zeros in (-π, π) as c → ∞
    intro M
    set C := max c₀ (4 * ((M : ℝ) + 1) ^ 4)
    refine ⟨C, le_max_left _ _, fun c hcC ↦ ?_⟩
    have hc0 : 0 < c := hc₀_pos.trans_le ((le_max_left _ _).trans hcC)
    obtain ⟨ha_pos, ha_pow⟩ := alphaFourScale_pos_and_pow hc0
    set a := alphaFourScale c
    have ha_ge : (M : ℝ) + 1 ≤ a := by
      have hc_ge4 : 4 * ((M : ℝ) + 1) ^ 4 ≤ c := (le_max_right _ _).trans hcC
      by_contra hlt
      push Not at hlt
      have hp4 : a ^ 4 < ((M : ℝ) + 1) ^ 4 :=
        pow_lt_pow_left₀ hlt ha_pos.le (by decide)
      linarith [ha_pow]
    let xNode : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1 / 4) * Real.pi / a
    have hcont : Continuous (greenPeriodic c 4) :=
      continuous_greenPeriodic_of_one_lt hc0 (by norm_num : (1 : ℝ) < 4)
    have hden_pos : 0 < 8 * a ^ 3 *
        (Real.cosh (2 * Real.pi * a) - Real.cos (2 * Real.pi * a)) :=
      mul_pos (by positivity) (cosh_sub_cos_pos (mul_pos Real.two_pi_pos ha_pos).ne')
    have hroot_k : ∀ k : ℕ, k < M →
        ∃ z ∈ Set.Ioo (xNode k) (xNode (k + 1)), greenPeriodic c 4 z = 0 := by
      intro k hk
      have hk_le : (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
      obtain ⟨hxk_mem, hxk_sign⟩ := alternating_sign_profile_at_quarter_nodes (a := a) k
        (by linarith)
      obtain ⟨hxk1_mem, hxk1_sign⟩ := alternating_sign_profile_at_quarter_nodes (a := a) (k + 1)
        (by push_cast; linarith)
      have hlt_nodes : xNode k < xNode (k + 1) := by
        dsimp only [xNode]
        exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by push_cast; linarith) Real.pi_pos)
          ha_pos
      have hg_k : 0 < (-1 : ℝ) ^ k * greenPeriodic c 4 (xNode k) := by
        rw [(greenPeriodic_four_eq_closedForm hc0).2 (xNode k) ⟨hxk_mem.1.le, hxk_mem.2.le⟩,
          ← mul_div_assoc]
        exact div_pos hxk_sign hden_pos
      have hg_k1 : (-1 : ℝ) ^ k * greenPeriodic c 4 (xNode (k + 1)) < 0 := by
        rw [(greenPeriodic_four_eq_closedForm hc0).2 (xNode (k + 1))
          ⟨hxk1_mem.1.le, hxk1_mem.2.le⟩, ← mul_div_assoc]
        refine div_neg_of_neg_of_pos ?_ hden_pos
        rw [pow_succ] at hxk1_sign
        linarith
      rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · rw [pow_mul, neg_one_sq, one_pow, one_mul] at hg_k hg_k1
        obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc' hlt_nodes.le hcont.continuousOn
          ⟨hg_k1.le, hg_k.le⟩
        exact ⟨z, ⟨lt_of_le_of_ne hz_mem.1 (fun h ↦ by subst h; linarith),
          lt_of_le_of_ne hz_mem.2 (fun h ↦ by subst h; linarith)⟩, hz0⟩
      · rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_one_mul] at hg_k hg_k1
        obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc hlt_nodes.le hcont.continuousOn
          (⟨by linarith, by linarith⟩ :
            (0 : ℝ) ∈ Set.Icc (greenPeriodic c 4 (xNode (2 * m + 1)))
              (greenPeriodic c 4 (xNode (2 * m + 1 + 1))))
        exact ⟨z, ⟨lt_of_le_of_ne hz_mem.1 (fun h ↦ by subst h; linarith),
          lt_of_le_of_ne hz_mem.2 (fun h ↦ by subst h; linarith)⟩, hz0⟩
    let zFun : ℕ → ℝ := fun k ↦
      if hk : k < M then Classical.choose (hroot_k k hk) else 0
    have hzFun_spec : ∀ k : ℕ, (hk : k < M) →
        zFun k ∈ Set.Ioo (xNode k) (xNode (k + 1)) ∧ greenPeriodic c 4 (zFun k) = 0 := by
      intro k hk
      dsimp only [zFun]
      simp only [hk, ↓reduceDIte]
      exact Classical.choose_spec (hroot_k k hk)
    let S : Finset ℝ := (Finset.range M).image zFun
    refine ⟨S, ?_, ?_⟩
    · have hinj : Set.InjOn zFun ↑(Finset.range M) := by
        intro i hi j hj hij
        rw [Finset.mem_coe, Finset.mem_range] at hi hj
        wlog hle : i ≤ j generalizing i j
        · exact (this hj hi hij.symm (by omega)).symm
        rcases eq_or_lt_of_le hle with rfl | hlt
        · rfl
        · have hi_lt : zFun i < xNode (i + 1) := (hzFun_spec i hi).1.2
          have hj_gt : xNode j < zFun j := (hzFun_spec j hj).1.1
          have hij : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hlt
          have hnode_mono : xNode (i + 1) ≤ xNode j :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
              (by push_cast at hij ⊢; linarith) Real.pi_pos.le) ha_pos.le
          linarith
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    · intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_range] at hk
      obtain ⟨hz_ioo, hz_zero⟩ := hzFun_spec k hk
      have hk_le : (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
      obtain ⟨hxk_mem, _⟩ := alternating_sign_profile_at_quarter_nodes (a := a) k (by linarith)
      obtain ⟨hxk1_mem, _⟩ := alternating_sign_profile_at_quarter_nodes (a := a) (k + 1)
        (by push_cast; linarith)
      exact ⟨⟨by linarith [hxk_mem.1, hz_ioo.1, Real.pi_pos], hz_ioo.2.trans hxk1_mem.2⟩, hz_zero⟩

/-- **Explicit non-monotone counterexample at $\alpha = 4$ (`GreenFunction.tex` L885–887)**:
at $c = 81 / 4$ ($a = 3 / 2$) and $x = 5\pi / 6 \in (0, \pi)$,
$G_{\mathbb{T}}'(81/4, 4, 5\pi/6) > 0$, witnessing breakdown of the single-lobe decreasing property
for large $c$ when $\alpha = 4$. -/
theorem deriv_greenPeriodic_four_pos_counterexample :
    0 < deriv (greenPeriodic (81 / 4) 4) (5 * Real.pi / 6) := by
  have hc : (0 : ℝ) < 81 / 4 := by norm_num
  have hx : 5 * Real.pi / 6 ∈ Set.Ioo 0 Real.pi :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [(hasDerivAt_greenPeriodic_four_Ioo hc hx).deriv]
  have hscale : alphaFourScale (81 / 4) = 3 / 2 := by
    rw [show (81 : ℝ) / 4 = 4 * ((3 : ℝ) / 2) ^ 4 by norm_num]
    exact alphaFourScale_four_mul_pow_four (by norm_num)
  rw [hscale]
  have hden : 0 < 4 * ((3 : ℝ) / 2) ^ 2 *
      (Real.cosh (2 * Real.pi * (3 / 2)) - Real.cos (2 * Real.pi * (3 / 2))) :=
    mul_pos (by positivity) (cosh_sub_cos_pos (by positivity))
  refine div_pos ?_ hden
  have hsin_u : Real.sin ((3 : ℝ) / 2 * (5 * Real.pi / 6)) = -(Real.sqrt 2 / 2) := by
    rw [show (3 : ℝ) / 2 * (5 * Real.pi / 6) = Real.pi / 4 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_four]
  have hsin_v : Real.sin ((3 : ℝ) / 2 * (2 * Real.pi - 5 * Real.pi / 6)) =
      -(Real.sqrt 2 / 2) := by
    rw [show (3 : ℝ) / 2 * (2 * Real.pi - 5 * Real.pi / 6) = -(Real.pi / 4) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_neg, Real.sin_pi_div_four]
  rw [hsin_u, hsin_v]
  have hsh_lt := Real.sinh_lt_sinh.mpr (by linarith [Real.pi_pos] :
    (3 : ℝ) / 2 * (5 * Real.pi / 6) < (3 : ℝ) / 2 * (2 * Real.pi - 5 * Real.pi / 6))
  nlinarith [Real.sqrt_pos.mpr two_pos]

end Papers.arxiv_2101_02269
