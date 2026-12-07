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

public import Papers.arxiv_2101_02269.AppendixC
public import Papers.arxiv_2101_02269.Section4Subcritical

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Appendix C Asymptotics for $G_{\mathbb{T}}(\pi)$ and $(c, \alpha) \to (\infty, 2)$

Formalizes the remaining Appendix C results (`GreenFunction.tex` L926–995) of Uyen Le and
Dmitry E. Pelinovsky, *Green's function for the fractional KdV equation on the periodic domain via
Mittag-Leffler's function* (`arXiv:2101.02269v2`), under standard Lean axioms:

- `appendix_c_eq_C1_greenPeriodic_pi`: rigorous remainder decomposition and $O(t^{-\alpha})$
  integrand asymptotic for $G_{\mathbb{T}}(c, \alpha, \pi)$ when $2 < \alpha < 6$ and
  $0 < c < c_\alpha$ (`GreenFunction.tex` Eq. C.1 `\label{G-3}`);
- `appendix_c_zero_rel_asymptotic`: relative asymptotic
  $a(b) / (4\pi b^3 \mathrm{e}^{-\pi b}) - 1 = O(1 / b^2)$ (`GreenFunction.tex` Eq. C.7
  `\label{ab-asympt}`);
- `appendix_c_exists_subcritical_root_near_two`: existence of a subcritical root
  $c \in (0, c_\alpha)$ with $a \in (0, 1/2)$ and $I(a, b) = 0$ for $\alpha > 2$ sufficiently
  close to $2$;
- `appendix_c_eq_C8_C9_asymptotic`: rigorous transcendental equation Eq. (C.8) and logarithmic
  asymptotics for $c^{1/\alpha}$ and $c$ (`GreenFunction.tex` Eq. C.9 `\label{c-vs-alpha}`) as
  $\alpha \to 2^+$;
- `witness_appendix_c_eq_C8_C9_asymptotic`: unconditional non-vacuity witness instantiating
  `appendix_c_eq_C8_C9_asymptotic`.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_02269

open Filter MeasureTheory Set
open scoped BigOperators Real Topology

/-! ### Equation (C.1): Leading-Order Integral Representation of $G_{\mathbb{T}}(\pi)$ for
$2 < \alpha < 6$ -/

private lemma floor_add_two_div_four_eq_one {α : ℝ} (hα2 : 2 < α) (hα6 : α < 6) :
    Nat.floor ((α + 2) / 4) = 1 := by
  rw [Nat.floor_eq_iff (by positivity)]; norm_num; constructor <;> linarith

private lemma cplx_exp_pi_div_alpha_re_im {α : ℝ} (hα0 : 0 < α) :
    Complex.exp (Complex.I * Real.pi * (2 * ((1 : ℤ) : ℂ) - 1) / (α : ℂ)) =
      ((Real.cos (Real.pi / α) : ℝ) : ℂ) + ((Real.sin (Real.pi / α) : ℝ) : ℂ) * Complex.I ∧
    Complex.exp (Complex.I * Real.pi * (2 * ((0 : ℤ) : ℂ) - 1) / (α : ℂ)) =
      ((Real.cos (Real.pi / α) : ℝ) : ℂ) - ((Real.sin (Real.pi / α) : ℝ) : ℂ) * Complex.I := by
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
  have h1 : Complex.I * Real.pi * (2 * ((1 : ℤ) : ℂ) - 1) / (α : ℂ) =
      ((Real.pi / α : ℝ) : ℂ) * Complex.I := by push_cast; field_simp [hα_ne]; ring
  have h0 : Complex.I * Real.pi * (2 * ((0 : ℤ) : ℂ) - 1) / (α : ℂ) =
      -((Real.pi / α : ℝ) : ℂ) * Complex.I := by push_cast; field_simp [hα_ne]; ring
  rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    h0, neg_mul, Complex.exp_neg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  refine ⟨rfl, inv_eq_of_mul_eq_one_right ?_⟩
  have hsc : (Real.cos (Real.pi / α) : ℂ) ^ 2 + (Real.sin (Real.pi / α) : ℂ) ^ 2 = 1 := by
    norm_cast; exact Real.cos_sq_add_sin_sq _
  linear_combination hsc - (Real.sin (Real.pi / α) : ℂ) ^ 2 * Complex.I_sq

private lemma sum_residues_two_lt_lt_six {α : ℝ} (hα2 : 2 < α) (hα6 : α < 6) (x : ℝ) :
    ((1 / (α : ℂ)) *
      ∑ n ∈ Finset.Icc (1 - (Nat.floor ((α + 2) / 4) : ℤ)) (Nat.floor ((α + 2) / 4) : ℤ),
        Complex.exp
          (Complex.exp (Complex.I * Real.pi * (2 * (n : ℂ) - 1) / (α : ℂ)) * (x : ℂ))) =
    (((2 / α) * Real.exp (x * Real.cos (Real.pi / α)) * Real.cos (x * Real.sin (Real.pi / α)) :
      ℝ) : ℂ) := by
  rw [floor_add_two_div_four_eq_one hα2 hα6,
    show Finset.Icc (1 - ((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {0, 1} by decide,
    Finset.sum_pair (by decide)]
  obtain ⟨hpos1, hpos0⟩ := cplx_exp_pi_div_alpha_re_im (by linarith : 0 < α)
  rw [hpos1, hpos0]
  set cθ := Real.cos (Real.pi / α); set sθ := Real.sin (Real.pi / α)
  have he1 : Complex.exp ((((cθ : ℝ) : ℂ) + ((sθ : ℝ) : ℂ) * Complex.I) * (x : ℂ)) =
      ((Real.exp (x * cθ) * Real.cos (x * sθ) : ℝ) : ℂ) +
        ((Real.exp (x * cθ) * Real.sin (x * sθ) : ℝ) : ℂ) * Complex.I := by
    rw [show (((cθ : ℝ) : ℂ) + ((sθ : ℝ) : ℂ) * Complex.I) * (x : ℂ) =
      ((x * cθ : ℝ) : ℂ) + ((x * sθ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]; push_cast; ring
  have he0 : Complex.exp ((((cθ : ℝ) : ℂ) - ((sθ : ℝ) : ℂ) * Complex.I) * (x : ℂ)) =
      ((Real.exp (x * cθ) * Real.cos (x * sθ) : ℝ) : ℂ) -
        ((Real.exp (x * cθ) * Real.sin (x * sθ) : ℝ) : ℂ) * Complex.I := by
    rw [show (((cθ : ℝ) : ℂ) - ((sθ : ℝ) : ℂ) * Complex.I) * (x : ℂ) =
      ((x * cθ : ℝ) : ℂ) + ((-(x * sθ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]; push_cast; ring
  rw [he0, he1]; push_cast; ring

/-- **Equation (C.1) (`\label{G-3}`, `GreenFunction.tex` L927–931)**: for every $\alpha \in (2, 6)$
and subcritical wave speed $c \in (0, c_\alpha)$, subtracting the leading-order oscillatory term
$(2 / \alpha)\mathrm{e}^{at}\cos(bt)$ from $E_\alpha(-c t^\alpha)$ leaves an $O(t^{-\alpha})$
remainder as $t \to +\infty$, yielding an absolutely convergent remainder integral for
$G_{\mathbb{T}}(c, \alpha, \pi)$ around $\frac{1}{2\pi\alpha c} I(a, b)$. -/
theorem appendix_c_eq_C1_greenPeriodic_pi {α c : ℝ} (hα2 : 2 < α) (hα6 : α < 6)
    (hc : c ∈ Set.Ioo 0 (criticalSpeed α)) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp t / (1 + Real.exp t) ^ 2 *
        (Real.mittagLefflerOne α (-c * t ^ α) -
          (2 / α) * Real.exp (appendixCParamA c α * t) * Real.cos (appendixCParamB c α * t)))
      (Set.Ioi 0) ∧
    greenPeriodic c α Real.pi =
      (1 / (2 * Real.pi * α * c)) *
        (appendixCIntegral (appendixCParamA c α) (appendixCParamB c α) +
          2 * α * ∫ t in Set.Ioi (0 : ℝ),
            Real.exp t / (1 + Real.exp t) ^ 2 *
              (Real.mittagLefflerOne α (-c * t ^ α) -
                (2 / α) * Real.exp (appendixCParamA c α * t) *
                  Real.cos (appendixCParamB c α * t))) ∧
    (fun t : ℝ ↦ Real.mittagLefflerOne α (-c * t ^ α) -
      (2 / α) * Real.exp (appendixCParamA c α * t) * Real.cos (appendixCParamB c α * t))
      =O[Filter.atTop] (fun t : ℝ ↦ |t| ^ (-α)) := by
  have hα0 : 0 < α := by linarith
  have hc0 : 0 < c := hc.1
  set a := appendixCParamA c α; set b := appendixCParamB c α
  have hab := (appendixCParams_subcritical_bounds hα2).1 c hc
  obtain ⟨hint_ml, hgp_ml⟩ := greenPeriodic_pi_eq_mittagLefflerOne_integral.2 α hα2 c hc
  have hint_I := ((appendix_c_integral_split_and_asymptotic
    (by rw [abs_of_pos hab.1]; exact hab.2.1 : |a| < 1)).1 b).1
  have hint_lead : IntegrableOn
      (fun t : ℝ ↦ Real.exp t / (1 + Real.exp t) ^ 2 *
        ((2 / α) * Real.exp (a * t) * Real.cos (b * t))) (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun (hint_I.const_mul (1 / (2 * α))) (fun t _ ↦ ?_)
      measurableSet_Ioi
    simp only [sech_half_sq_eq_four_mul_exp_div]
    have hd : (1 + Real.exp t) ^ 2 ≠ 0 := by positivity
    field_simp [hα0.ne', hd]; ring
  have hint_rem : IntegrableOn
      (fun t : ℝ ↦ Real.exp t / (1 + Real.exp t) ^ 2 *
        (Real.mittagLefflerOne α (-c * t ^ α) -
          (2 / α) * Real.exp (a * t) * Real.cos (b * t))) (Set.Ioi 0) :=
    (hint_ml.sub hint_lead).congr_fun (fun t _ ↦ by simp only [Pi.sub_apply]; ring)
      measurableSet_Ioi
  refine ⟨hint_rem, ?_, ?_⟩
  · have hsplit_int :
        (∫ t in Set.Ioi (0 : ℝ), Real.exp t / (1 + Real.exp t) ^ 2 *
          Real.mittagLefflerOne α (-c * t ^ α)) =
        (∫ t in Set.Ioi (0 : ℝ), Real.exp t / (1 + Real.exp t) ^ 2 *
          ((2 / α) * Real.exp (a * t) * Real.cos (b * t))) +
        (∫ t in Set.Ioi (0 : ℝ), Real.exp t / (1 + Real.exp t) ^ 2 *
          (Real.mittagLefflerOne α (-c * t ^ α) -
            (2 / α) * Real.exp (a * t) * Real.cos (b * t))) := by
      rw [← integral_add hint_lead hint_rem]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    have hbridge := appendix_c_leading_integral_bridge hα2 hc
    dsimp only at hbridge
    rw [hgp_ml, hsplit_int, mul_add]
    change (1 / (Real.pi * c)) * _ + (1 / (Real.pi * c)) * _ = _
    rw [hbridge, show (1 / (Real.pi * c)) = (1 / (2 * Real.pi * α * c)) * (2 * α) by
      field_simp [Real.pi_ne_zero, hα0.ne', hc0.ne'], mul_assoc]
    ring
  · set γ : ℝ := c ^ (1 / α); have hγ_pos : 0 < γ := Real.rpow_pos_of_pos hc0 _
    obtain ⟨C, hC_ev⟩ := (lem_2_3_asymptotics_ge_two hα2.le).bound
    obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hC_ev
    refine Asymptotics.IsBigO.of_bound (C * γ ^ (-α)) ?_
    filter_upwards [Filter.eventually_ge_atTop (max 1 (X / γ))] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le (le_trans (le_max_left _ _) ht)
    have hbd := hX (γ * t) ((div_le_iff₀' hγ_pos).mp (le_trans (le_max_right _ _) ht))
    rw [sum_residues_two_lt_lt_six hα2 hα6 (γ * t), ← Complex.ofReal_sub,
      Complex.norm_real] at hbd
    have hpow_eq : -((γ * t) ^ α) = -c * t ^ α := by
      rw [Real.mul_rpow hγ_pos.le ht_pos.le]; dsimp only [γ]
      rw [← Real.rpow_mul hc0.le, show (1 / α) * α = 1 by field_simp [hα0.ne'], Real.rpow_one]
      ring
    have ha_eq : γ * t * Real.cos (Real.pi / α) = a * t := by
      dsimp only [a, γ]; rw [appendixCParamA_def]; ring
    have hb_eq : γ * t * Real.sin (Real.pi / α) = b * t := by
      dsimp only [b, γ]; rw [appendixCParamB_def]; ring
    rw [hpow_eq, ha_eq, hb_eq] at hbd
    have hrhs_eq : ‖|γ * t| ^ (-α)‖ = γ ^ (-α) * ‖|t| ^ (-α)‖ := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), abs_of_pos hγ_pos]
    rw [hrhs_eq] at hbd; linarith

/-! ### Equation (C.7) Relative Asymptotic -/

/-- **Equation (C.7) relative asymptotic (`\label{ab-asympt}`, `GreenFunction.tex` L972)**:
any family $a(b) \in [0, 1/2]$ of zeros of $I(a, b)$ satisfies
$$\frac{a(b)}{4\pi b^3 \mathrm{e}^{-\pi b}} - 1 =
  O\left(\frac{1}{b^2}\right) \quad \text{as } b \to +\infty.$$ -/
theorem appendix_c_zero_rel_asymptotic (a : ℝ → ℝ)
    (ha_ev : ∀ᶠ b in Filter.atTop,
      a b ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ appendixCIntegral (a b) b = 0) :
    (fun b : ℝ ↦ a b / (4 * Real.pi * b ^ 3 * Real.exp (-Real.pi * b)) - 1)
      =O[Filter.atTop] (fun b : ℝ ↦ 1 / b ^ 2) := by
  obtain ⟨C, hC_ev⟩ := (appendix_c_zero_asymptotic.2 a ha_ev).bound
  refine Asymptotics.IsBigO.of_bound (C / (4 * Real.pi)) ?_
  filter_upwards [hC_ev, Filter.eventually_gt_atTop (0 : ℝ)] with b hb hb_pos
  set L : ℝ := 4 * Real.pi * b ^ 3 * Real.exp (-Real.pi * b)
  have hL_pos : 0 < L := by positivity
  rw [show a b / L - 1 = (a b - L) / L by field_simp [hL_pos.ne'],
    Real.norm_eq_abs, abs_div, abs_of_pos hL_pos, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr (by positivity : 0 < b ^ 2))]
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (mul_pos hb_pos (Real.exp_pos (-Real.pi * b)))] at hb
  have hexp_ne : Real.exp (-Real.pi * b) ≠ 0 := (Real.exp_pos _).ne'
  exact (div_le_div_of_nonneg_right hb hL_pos.le).trans_eq
    (by dsimp only [L]; field_simp [Real.pi_ne_zero, hb_pos.ne', hexp_ne])

/-! ### Existence of a Subcritical Root Near $\alpha = 2$ and Asymptotics Eqs. (C.8)–(C.9) -/

private lemma continuousOn_appendixCIntegral_prod :
    ContinuousOn (fun p : ℝ × ℝ ↦ appendixCIntegral p.1 p.2)
      (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.univ) := by
  simp_rw [appendixCIntegral_def]
  let bound : ℝ → ℝ := fun t ↦ 4 * Real.exp (-(1 / 2 : ℝ) * t)
  have hbound_int : IntegrableOn bound (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul 4
  refine continuousOn_of_dominated
    (bound := bound) (μ := volume.restrict (Set.Ioi (0 : ℝ))) ?_ ?_ hbound_int ?_
  · intro p hp
    have ha_lt : |p.1| < 1 := by rw [abs_of_nonneg hp.1.1]; linarith [hp.1.2]
    exact ((appendix_c_integral_split_and_asymptotic ha_lt).1 p.2).1.aestronglyMeasurable
  · intro p hp
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (p.1 * t) ≤ Real.exp ((1 / 2 : ℝ) * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hp.1.2 (mem_Ioi.mp ht).le)
    have hsech := sech_half_sq_le_four_exp_neg t
    have hcos := Real.abs_cos_le_one (p.2 * t)
    have hmul : Real.sech (t / 2) ^ 2 * Real.exp (p.1 * t) * |Real.cos (p.2 * t)| ≤
        4 * Real.exp (-t) * Real.exp ((1 / 2 : ℝ) * t) * 1 := by gcongr
    refine hmul.trans_eq ?_; dsimp only [bound]
    rw [mul_one, mul_assoc, ← Real.exp_add, show -t + (1 / 2 : ℝ) * t = -(1 / 2 : ℝ) * t by ring]
  · refine Eventually.of_forall fun t ↦ ?_
    exact ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_fst.mul continuous_const))).mul
      (Real.continuous_cos.comp (continuous_snd.mul continuous_const))).continuousOn

private lemma cos_pi_div_alpha_bounds {α : ℝ} (hα2 : 2 < α) (hα3 : α ≤ 3) :
    0 < Real.cos (Real.pi / α) ∧
    (Real.pi / 12) * (α - 2) ≤ Real.cos (Real.pi / α) ∧
    Real.cos (Real.pi / α) ≤ (Real.pi / 4) * (α - 2) := by
  have hα0 : 0 < α := by linarith
  set δ : ℝ := Real.pi / 2 - Real.pi / α
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; rw [sub_pos, div_lt_div_iff₀ hα0 two_pos]
    exact mul_lt_mul_of_pos_left hα2 Real.pi_pos
  have hδ_eq : δ = Real.pi * (α - 2) / (2 * α) := by dsimp only [δ]; field_simp [hα0.ne']
  have hcos_eq : Real.cos (Real.pi / α) = Real.sin δ := (Real.sin_pi_div_two_sub _).symm
  have hupper : Real.cos (Real.pi / α) ≤ (Real.pi / 4) * (α - 2) := by
    rw [hcos_eq]; refine (Real.sin_lt hδ_pos).le.trans ?_; rw [hδ_eq]
    exact (div_le_div_of_nonneg_left (mul_nonneg Real.pi_pos.le (by linarith))
      (by norm_num) (by linarith : (4 : ℝ) ≤ 2 * α)).trans_eq (by ring)
  have hlower : (Real.pi / 12) * (α - 2) ≤ Real.cos (Real.pi / α) := by
    rw [hcos_eq]
    have hδ_lt1 : δ ≤ 1 := by
      have h1 : Real.pi / 3 ≤ Real.pi / α :=
        (div_le_div_iff₀ three_pos hα0).mpr (mul_le_mul_of_nonneg_left hα3 Real.pi_pos.le)
      dsimp only [δ]; linarith [Real.pi_lt_four]
    have hδ_sq : δ ^ 2 / 6 ≤ 1 - 2 / Real.pi := by
      have hsq1 : δ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hδ_pos.le hδ_lt1 2
      have hpi_gt3 : (2 / Real.pi : ℝ) < 2 / 3 :=
        (div_lt_div_iff₀ Real.pi_pos three_pos).mpr (by linarith [Real.pi_gt_three])
      linarith
    have hpoly : (2 / Real.pi) * δ ≤ δ - δ ^ 3 / 6 := by
      have hmul := mul_le_mul_of_nonneg_right hδ_sq hδ_pos.le
      linarith [show (δ ^ 2 / 6) * δ = δ ^ 3 / 6 by ring]
    have hsin_mul : (2 / Real.pi) * δ ≤ Real.sin δ := by linarith [Real.sin_gt_sub_cube hδ_pos]
    refine le_trans ?_ hsin_mul; rw [hδ_eq]
    have h1 : (Real.pi / 12) * (α - 2) ≤ (2 / Real.pi) * (Real.pi * (α - 2) / 6) := by
      rw [show (2 / Real.pi) * (Real.pi * (α - 2) / 6) = (1 / 3) * (α - 2) by
        field_simp [Real.pi_ne_zero]; ring]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (by linarith)
    exact h1.trans (by gcongr; linarith)
  exact ⟨lt_of_lt_of_le (by positivity) hlower, hlower, hupper⟩

private lemma sin_pi_div_alpha_bounds {α : ℝ} (hα2 : 2 < α) (hα3 : α ≤ 3) :
    Real.sqrt 3 / 2 ≤ Real.sin (Real.pi / α) ∧ Real.sin (Real.pi / α) ≤ 1 := by
  have hα0 : 0 < α := by linarith
  have hlo : Real.pi / 3 ≤ Real.pi / α :=
    (div_le_div_iff₀ three_pos hα0).mpr (mul_le_mul_of_nonneg_left hα3 Real.pi_pos.le)
  have hhi : Real.pi / α ≤ Real.pi / 2 :=
    (div_le_div_iff₀ hα0 two_pos).mpr (mul_le_mul_of_nonneg_left hα2.le Real.pi_pos.le)
  have hsin_mono := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 3) hhi hlo
  rw [Real.sin_pi_div_three] at hsin_mono; exact ⟨hsin_mono, Real.sin_le_one _⟩

private lemma exp_poly4_le {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at h
  norm_num at h ⊢; linarith

private lemma sin_pi_div_alpha_ge_half {α : ℝ} (hα2 : 2 < α) (hα3 : α ≤ 3) :
    1 / 2 ≤ Real.sin (Real.pi / α) := by
  have hsq3 : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  linarith [(sin_pi_div_alpha_bounds hα2 hα3).1]

private lemma exp_neg_half_lt_inv_384 {L : ℝ} (hL : 24 < L) :
    Real.exp (-(L / 2)) ≤ 384 / L ^ 4 := by
  have h := exp_poly4_le (by positivity : 0 ≤ L / 2)
  have hpow4 : (L / 2) ^ 4 / 24 ≤ Real.exp (L / 2) := by
    linarith [show 0 ≤ L / 2 by positivity, show 0 ≤ (L / 2) ^ 2 / 2 by positivity,
      show 0 ≤ (L / 2) ^ 3 / 6 by positivity]
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]; linarith

private lemma root_near_two_u2_cos_lt {α L : ℝ} (hα2 : 2 < α) (hα3 : α ≤ 3) (hL : 24 < L)
    (hL_eq : L = -Real.log ((α - 2) / 16)) :
    ((2 / Real.pi) * L) * Real.cos (Real.pi / α) < 1 / 4 := by
  have hL_pos : 0 < L := by linarith
  have hexp_L : Real.exp (-L) = (α - 2) / 16 := by rw [hL_eq, neg_neg, Real.exp_log (by linarith)]
  have hcos_exp : Real.cos (Real.pi / α) ≤ 4 * Real.pi * Real.exp (-L) :=
    hexp_L ▸ (cos_pi_div_alpha_bounds hα2 hα3).2.2.trans_eq (by ring)
  have hL_half : (L / 2) * Real.exp (-(L / 2)) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (L / 2)]
  have hexp_L2_lt : Real.exp (-(L / 2)) < 1 / 64 := by
    have h64 : (64 : ℝ) < Real.exp (L / 2) := by
      have h := exp_poly4_le (by positivity : 0 ≤ L / 2)
      have h1 : (L / 2) ^ 2 / 2 ≤ Real.exp (L / 2) := by
        linarith [show 0 ≤ L / 2 by positivity, show 0 ≤ (L / 2) ^ 3 / 6 by positivity,
          show 0 ≤ (L / 2) ^ 4 / 24 by positivity]
      have h12 : (12 : ℝ) ^ 2 ≤ (L / 2) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
      linarith
    rw [Real.exp_neg, ← one_div]; exact one_div_lt_one_div_of_lt (by norm_num) h64
  have hL_exp_lt : L * Real.exp (-L) < 1 / 32 := by
    rw [show -L = -(L / 2) + -(L / 2) by ring, Real.exp_add]
    have hmul2 : 2 * ((L / 2) * Real.exp (-(L / 2))) < (2 : ℝ) := by linarith
    have hprod := mul_lt_mul' hmul2.le hexp_L2_lt (Real.exp_pos _).le (by norm_num : (0 : ℝ) < 2)
    linarith [show 2 * ((L / 2) * Real.exp (-(L / 2))) * Real.exp (-(L / 2)) =
      L * (Real.exp (-(L / 2)) * Real.exp (-(L / 2))) by ring]
  have hprod_le : ((2 / Real.pi) * L) * Real.cos (Real.pi / α) ≤ 8 * (L * Real.exp (-L)) :=
    (mul_le_mul_of_nonneg_left hcos_exp (by positivity)).trans_eq
      (by field_simp [Real.pi_ne_zero]; ring)
  linarith

private lemma two_pi_mul_ge_six_mul {M : ℝ} (hM : 0 ≤ M) : 6 * M ≤ 2 * Real.pi * M :=
  mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) hM

private lemma root_near_two_I_u1_pos {C₁ C₂ M α L : ℝ}
    (hI₁ : ∀ a : ℝ, |a| ≤ 1 / 2 → ∀ b : ℝ, 0 < b →
      |appendixCIntegralOne a b -
        4 * Real.pi * (b * Real.cos (Real.pi * a) + a * Real.sin (Real.pi * a)) *
          Real.exp (-Real.pi * b)| ≤ C₁ * Real.exp (-2 * Real.pi * b))
    (hI₂ : ∀ a : ℝ, |a| ≤ 1 / 2 → ∀ b : ℝ, 1 ≤ b →
      |appendixCIntegralTwo a b - (-a / b ^ 2)| ≤ C₂ * |a| / b ^ 4)
    (hM6 : 6 ≤ M) (hMC1 : 2 * C₁ + 1 ≤ M) (hMC2 : 2 * C₂ + 1 ≤ M)
    (hα2 : 2 < α) (hα3 : α ≤ 3) (hL_ge : 2 * Real.pi * M < L)
    (hL_eq : L = -Real.log ((α - 2) / 16)) :
    0 < appendixCIntegral (((1 / (2 * Real.pi)) * L) * Real.cos (Real.pi / α))
      (((1 / (2 * Real.pi)) * L) * Real.sin (Real.pi / α)) := by
  have hM_pos : 0 < M := by linarith
  have hL_pos : 0 < L := by linarith [mul_pos Real.two_pi_pos hM_pos]
  have hL24 : 24 < L := by linarith [two_pi_mul_ge_six_mul hM_pos.le]
  obtain ⟨hcos_pos, _, hcos_hi⟩ := cos_pi_div_alpha_bounds hα2 hα3
  obtain ⟨_, hsin_hi⟩ := sin_pi_div_alpha_bounds hα2 hα3
  have hsin_half := sin_pi_div_alpha_ge_half hα2 hα3
  set u₁ : ℝ := (1 / (2 * Real.pi)) * L
  set a₁ : ℝ := u₁ * Real.cos (Real.pi / α); set b₁ : ℝ := u₁ * Real.sin (Real.pi / α)
  have hu₁_pos : 0 < u₁ := by positivity
  have ha₁_pos : 0 < a₁ := mul_pos hu₁_pos hcos_pos
  have ha₁_lt : a₁ < 1 / 4 := by
    have h1 : (1 / (2 * Real.pi) : ℝ) ≤ 2 / Real.pi :=
      (div_le_div_iff₀ (by positivity) Real.pi_pos).mpr (by linarith [Real.pi_pos])
    have ha1_le : a₁ ≤ ((2 / Real.pi) * L) * Real.cos (Real.pi / α) := by
      dsimp only [a₁, u₁]; gcongr
    linarith [root_near_two_u2_cos_lt hα2 hα3 hL24 hL_eq]
  have ha₁_abs : |a₁| ≤ 1 / 2 := by rw [abs_of_pos ha₁_pos]; linarith
  have hb₁_ge_half : M / 2 ≤ b₁ := by
    have hL_div : M ≤ L / (2 * Real.pi) := (le_div_iff₀ Real.two_pi_pos).mpr (by linarith)
    exact ((mul_le_mul hL_div hsin_half (by norm_num) (by positivity)).trans_eq' (by ring)).trans_eq
      (by dsimp only [b₁, u₁]; ring)
  have hb₁_ge3 : 3 ≤ b₁ := by linarith
  have hb₁_pos : 0 < b₁ := by linarith
  have hsplit := ((appendix_c_integral_split_and_asymptotic (by linarith : |a₁| < 1)).1 b₁).2.2.2
  have h1 := hI₁ a₁ ha₁_abs b₁ hb₁_pos
  have h2 := hI₂ a₁ ha₁_abs b₁ (by linarith : 1 ≤ b₁); rw [abs_of_pos ha₁_pos] at h2
  have ha₁_pi_le : Real.pi * a₁ ≤ Real.pi / 4 := by
    linarith [mul_le_mul_of_nonneg_left ha₁_lt.le Real.pi_pos.le]
  have hcos_ge : Real.sqrt 2 / 2 ≤ Real.cos (Real.pi * a₁) := by
    simpa [Real.cos_pi_div_four] using Real.cos_le_cos_of_nonneg_of_le_pi
      (by positivity : 0 ≤ Real.pi * a₁) (by linarith [Real.pi_pos] : Real.pi / 4 ≤ Real.pi)
      ha₁_pi_le
  have hsin_nn : 0 ≤ Real.sin (Real.pi * a₁) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (ha₁_pi_le.trans (div_le_self Real.pi_pos.le (by norm_num)))
  have hI1_lo : 4 * Real.pi * (b₁ * (Real.sqrt 2 / 2)) * Real.exp (-Real.pi * b₁) -
      C₁ * Real.exp (-2 * Real.pi * b₁) ≤ appendixCIntegralOne a₁ b₁ := by
    have htrig : b₁ * (Real.sqrt 2 / 2) ≤
        b₁ * Real.cos (Real.pi * a₁) + a₁ * Real.sin (Real.pi * a₁) := by
      linarith [mul_le_mul_of_nonneg_left hcos_ge hb₁_pos.le, mul_nonneg ha₁_pos.le hsin_nn]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left htrig (by positivity : 0 ≤ 4 * Real.pi))
      (Real.exp_pos (-Real.pi * b₁)).le
    linarith [(abs_sub_le_iff.mp h1).2]
  have hI2_lo : -a₁ / b₁ ^ 2 - C₂ * a₁ / b₁ ^ 4 ≤ appendixCIntegralTwo a₁ b₁ := by
    linarith [(abs_sub_le_iff.mp h2).2]
  have hexp_L : Real.exp (-L) = (α - 2) / 16 := by rw [hL_eq, neg_neg, Real.exp_log (by linarith)]
  have ha₁_exp : a₁ ≤ 2 * L * Real.exp (-L) := by
    have hcos_exp : Real.cos (Real.pi / α) ≤ 4 * Real.pi * Real.exp (-L) :=
      hexp_L ▸ hcos_hi.trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hcos_exp hu₁_pos.le).trans_eq
      (by dsimp only [u₁]; field_simp [Real.pi_ne_zero]; ring)
  have hpi_b1_le : Real.pi * b₁ ≤ L / 2 := by
    rw [show Real.pi * b₁ = (L / 2) * Real.sin (Real.pi / α) by
      dsimp only [b₁, u₁]; field_simp [Real.pi_ne_zero]]
    linarith [mul_le_mul_of_nonneg_left hsin_hi (by positivity : 0 ≤ L / 2)]
  have hexp2_eq : Real.exp (-2 * Real.pi * b₁) =
      Real.exp (-Real.pi * b₁) * Real.exp (-Real.pi * b₁) := by rw [← Real.exp_add]; congr 1; ring
  have ha₁_b1 : a₁ ≤ 32 * b₁ * Real.exp (-2 * Real.pi * b₁) := by
    have hdiv : L / 8 ≤ L / (2 * Real.pi) :=
      div_le_div_of_nonneg_left hL_pos.le (by positivity) (by linarith [Real.pi_lt_four])
    have hL_le_16b1 : L ≤ 16 * b₁ := by
      have h1' : (L / 8) * (1 / 2) ≤ (L / (2 * Real.pi)) * Real.sin (Real.pi / α) := by gcongr
      rw [show (L / 8) * (1 / 2) = L / 16 by ring,
        show (L / (2 * Real.pi)) * Real.sin (Real.pi / α) = b₁ by dsimp only [b₁, u₁]; ring] at h1'
      linarith
    exact ha₁_exp.trans ((mul_le_mul (by linarith : 2 * L ≤ 32 * b₁)
      (Real.exp_le_exp.mpr (by linarith : -L ≤ -2 * Real.pi * b₁))
      (Real.exp_pos _).le (by positivity)).trans_eq (by ring))
  have hC1_le : C₁ * Real.exp (-2 * Real.pi * b₁) ≤ Real.pi * b₁ * Real.exp (-Real.pi * b₁) := by
    have hexp_le1 : Real.exp (-Real.pi * b₁) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) hb₁_pos.le)
    have hpi_b1 : b₁ ≤ Real.pi * b₁ :=
      le_mul_of_one_le_left hb₁_pos.le (by linarith [Real.pi_gt_three])
    rw [hexp2_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul (by linarith) hexp_le1
      (Real.exp_pos _).le hb₁_pos.le).trans_eq (mul_one b₁) |>.trans hpi_b1)
      (Real.exp_pos _).le
  have hI2_neg_bd : -a₁ / b₁ ^ 2 - C₂ * a₁ / b₁ ^ 4 ≥ -2 * a₁ := by
    have hterm1 : a₁ / b₁ ^ 2 ≤ a₁ := div_le_self ha₁_pos.le (one_le_pow₀ (by linarith))
    have hterm2 : C₂ * a₁ / b₁ ^ 4 ≤ a₁ := by
      have hC2_le : C₂ ≤ b₁ ^ 2 :=
        (by linarith : C₂ ≤ b₁).trans (le_self_pow₀ (by linarith) (by norm_num))
      rw [show C₂ * a₁ / b₁ ^ 4 = (C₂ / b₁ ^ 2) * (a₁ / b₁ ^ 2) by ring]
      exact (mul_le_mul ((div_le_one (by positivity)).mpr hC2_le) hterm1
        (by positivity) zero_le_one).trans_eq (one_mul _)
    linarith [show -a₁ / b₁ ^ 2 = -(a₁ / b₁ ^ 2) by ring]
  have h2a1_le : 2 * a₁ ≤ Real.pi * b₁ * Real.exp (-Real.pi * b₁) := by
    have hexp_le : 64 * Real.exp (-Real.pi * b₁) ≤ Real.pi := by
      have hpi_b1 : 9 ≤ Real.pi * b₁ :=
        (by norm_num : (9 : ℝ) ≤ 3 * 3).trans
          (mul_le_mul Real.pi_gt_three.le hb₁_ge3 (by norm_num) (by positivity))
      have hpow4 : (Real.pi * b₁) ^ 4 / 24 ≤ Real.exp (Real.pi * b₁) := by
        have h := exp_poly4_le (by positivity : 0 ≤ Real.pi * b₁)
        linarith [show 0 ≤ Real.pi * b₁ by positivity,
          show 0 ≤ (Real.pi * b₁) ^ 2 / 2 by positivity,
          show 0 ≤ (Real.pi * b₁) ^ 3 / 6 by positivity]
      have h9_4 : (9 : ℝ) ^ 4 ≤ (Real.pi * b₁) ^ 4 := pow_le_pow_left₀ (by norm_num) hpi_b1 4
      norm_num at h9_4
      rw [show -Real.pi * b₁ = -(Real.pi * b₁) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_iff₀ (Real.exp_pos _)]
      exact (by linarith : (64 : ℝ) ≤ Real.exp (Real.pi * b₁)).trans
        (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [Real.pi_gt_three]))
    rw [hexp2_eq] at ha₁_b1
    exact (by linarith : 2 * a₁ ≤ (64 * Real.exp (-Real.pi * b₁)) *
      (b₁ * Real.exp (-Real.pi * b₁))).trans
      ((mul_le_mul_of_nonneg_right hexp_le (by positivity)).trans_eq (by ring))
  have hlead_pos : 0 < 2 * Real.pi * (Real.sqrt 2 - 1) * b₁ * Real.exp (-Real.pi * b₁) := by
    have hsq2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact mul_pos (mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) (sub_pos.mpr hsq2)) hb₁_pos)
      (Real.exp_pos _)
  have hmain_eq : 4 * Real.pi * (b₁ * (Real.sqrt 2 / 2)) * Real.exp (-Real.pi * b₁) -
      Real.pi * b₁ * Real.exp (-Real.pi * b₁) - Real.pi * b₁ * Real.exp (-Real.pi * b₁) =
      2 * Real.pi * (Real.sqrt 2 - 1) * b₁ * Real.exp (-Real.pi * b₁) := by ring
  rw [hsplit]; linarith

private lemma root_near_two_I_u2_neg {C₁ C₂ M α L : ℝ} (hC₁_pos : 0 < C₁)
    (hI₁ : ∀ a : ℝ, |a| ≤ 1 / 2 → ∀ b : ℝ, 0 < b →
      |appendixCIntegralOne a b -
        4 * Real.pi * (b * Real.cos (Real.pi * a) + a * Real.sin (Real.pi * a)) *
          Real.exp (-Real.pi * b)| ≤ C₁ * Real.exp (-2 * Real.pi * b))
    (hI₂ : ∀ a : ℝ, |a| ≤ 1 / 2 → ∀ b : ℝ, 1 ≤ b →
      |appendixCIntegralTwo a b - (-a / b ^ 2)| ≤ C₂ * |a| / b ^ 4)
    (hM40 : 40 ≤ M) (hMC1 : 2 * C₁ + 1 ≤ M) (hMC2 : 2 * C₂ + 1 ≤ M)
    (hα2 : 2 < α) (hα3 : α ≤ 3) (hL_ge : 2 * Real.pi * M < L)
    (hL_eq : L = -Real.log ((α - 2) / 16)) :
    appendixCIntegral (((2 / Real.pi) * L) * Real.cos (Real.pi / α))
      (((2 / Real.pi) * L) * Real.sin (Real.pi / α)) < 0 := by
  have hM_pos : 0 < M := by linarith
  have hL_pos : 0 < L := by linarith [mul_pos Real.two_pi_pos hM_pos]
  have hL205 : 205 ≤ L := by linarith [two_pi_mul_ge_six_mul hM_pos.le]
  have hL24 : 24 < L := by linarith
  obtain ⟨hcos_pos, hcos_lo, _⟩ := cos_pi_div_alpha_bounds hα2 hα3
  obtain ⟨hsin_lo, hsin_hi⟩ := sin_pi_div_alpha_bounds hα2 hα3
  have hsin_half := sin_pi_div_alpha_ge_half hα2 hα3
  set u₂ : ℝ := (2 / Real.pi) * L
  set a₂ : ℝ := u₂ * Real.cos (Real.pi / α); set b₂ : ℝ := u₂ * Real.sin (Real.pi / α)
  have hu₂_pos : 0 < u₂ := by positivity
  have ha₂_pos : 0 < a₂ := mul_pos hu₂_pos hcos_pos
  have ha₂_lt : a₂ < 1 / 4 := root_near_two_u2_cos_lt hα2 hα3 hL24 hL_eq
  have ha₂_abs : |a₂| ≤ 1 / 2 := by rw [abs_of_pos ha₂_pos]; linarith
  have hb₂_ge_half : M / 2 ≤ b₂ := by
    have hL_div : M ≤ 2 * L / Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith)
    exact ((mul_le_mul hL_div hsin_half (by norm_num) (by positivity)).trans_eq' (by ring)).trans_eq
      (by dsimp only [b₂, u₂]; ring)
  have hb₂_ge2 : 2 ≤ b₂ := by linarith
  have hb₂_pos : 0 < b₂ := by linarith
  have hsplit := ((appendix_c_integral_split_and_asymptotic (by linarith : |a₂| < 1)).1 b₂).2.2.2
  have h1 := hI₁ a₂ ha₂_abs b₂ hb₂_pos
  have h2 := hI₂ a₂ ha₂_abs b₂ (by linarith : 1 ≤ b₂); rw [abs_of_pos ha₂_pos] at h2
  have hexp_L : Real.exp (-L) = (α - 2) / 16 := by rw [hL_eq, neg_neg, Real.exp_log (by linarith)]
  have ha₂_lo : (8 / 3 : ℝ) * L * Real.exp (-L) ≤ a₂ := by
    have hcos_exp : (4 * Real.pi / 3) * Real.exp (-L) ≤ Real.cos (Real.pi / α) :=
      hexp_L ▸ hcos_lo.trans_eq' (by ring)
    exact (mul_le_mul_of_nonneg_left hcos_exp hu₂_pos.le).trans_eq'
      (by dsimp only [u₂]; field_simp [Real.pi_ne_zero]; ring)
  have hpi_b2_ge : (3 / 2 : ℝ) * L ≤ Real.pi * b₂ := by
    have hsq3 : (3 / 2 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    rw [show Real.pi * b₂ = 2 * L * Real.sin (Real.pi / α) by
      dsimp only [b₂, u₂]; field_simp [Real.pi_ne_zero]]
    exact (mul_le_mul_of_nonneg_left (by linarith : (3 / 4 : ℝ) ≤ Real.sin (Real.pi / α))
      (by positivity : 0 ≤ 2 * L)).trans_eq' (by ring)
  have hexp_b2_le : Real.exp (-Real.pi * b₂) ≤ Real.exp (-L) * Real.exp (-(L / 2)) := by
    rw [← Real.exp_add, show -L + -(L / 2) = -((3 / 2 : ℝ) * L) by ring]
    exact Real.exp_le_exp.mpr (by linarith)
  have hb2_le_L : b₂ ≤ L :=
    (mul_le_mul (mul_le_mul_of_nonneg_right ((div_le_one Real.pi_pos).mpr
      (by linarith [Real.pi_gt_three])) hL_pos.le) hsin_hi (by linarith)
      (by positivity)).trans_eq (by ring)
  have hI1_hi : appendixCIntegralOne a₂ b₂ ≤
      (8 * Real.pi * b₂ + C₁) * Real.exp (-Real.pi * b₂) := by
    have hpi_a2_le : Real.pi * a₂ ≤ Real.pi := mul_le_of_le_one_right Real.pi_pos.le (by linarith)
    have htrig_le : b₂ * Real.cos (Real.pi * a₂) + a₂ * Real.sin (Real.pi * a₂) ≤ 2 * b₂ := by
      have h1' := mul_le_mul_of_nonneg_left (Real.cos_le_one (Real.pi * a₂)) hb₂_pos.le
      have h2' := mul_le_mul (by linarith : a₂ ≤ 1 / 2) (Real.sin_le_one (Real.pi * a₂))
        (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hpi_a2_le) (by positivity)
      linarith
    have hexp2_le : Real.exp (-2 * Real.pi * b₂) ≤ Real.exp (-Real.pi * b₂) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos]) hb₂_pos.le)
    have hmul1 : 4 * Real.pi * (b₂ * Real.cos (Real.pi * a₂) + a₂ * Real.sin (Real.pi * a₂)) *
        Real.exp (-Real.pi * b₂) ≤ 8 * Real.pi * b₂ * Real.exp (-Real.pi * b₂) :=
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left htrig_le (by positivity : 0 ≤ 4 * Real.pi))
        (Real.exp_pos (-Real.pi * b₂)).le).trans_eq (by ring)
    linarith [(abs_sub_le_iff.mp h1).1, mul_le_mul_of_nonneg_left hexp2_le hC₁_pos.le]
  have hI1_expL : appendixCIntegralOne a₂ b₂ ≤
      (9 * Real.pi * Real.exp (-(L / 2))) * (L * Real.exp (-L)) := by
    have hC1_le : C₁ ≤ Real.pi * b₂ := (by linarith : C₁ ≤ b₂).trans
      (le_mul_of_one_le_left hb₂_pos.le (by linarith [Real.pi_gt_three]))
    have hcoef : 8 * Real.pi * b₂ + C₁ ≤ 9 * Real.pi * L := by
      linarith [mul_le_mul_of_nonneg_left hb2_le_L (by positivity : 0 ≤ 9 * Real.pi)]
    exact hI1_hi.trans ((mul_le_mul hcoef hexp_b2_le (Real.exp_pos _).le
      (by positivity)).trans_eq (by ring))
  have hI2_hi : appendixCIntegralTwo a₂ b₂ ≤ -a₂ / (2 * L ^ 2) := by
    have hC2_bd : C₂ * a₂ / b₂ ^ 4 ≤ a₂ / (2 * b₂ ^ 2) := by
      have hC2_le : 2 * C₂ ≤ b₂ ^ 2 :=
        (by linarith : 2 * C₂ ≤ 2 * b₂).trans ((mul_le_mul_of_nonneg_right hb₂_ge2
          hb₂_pos.le).trans_eq (sq b₂).symm)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact (mul_le_mul_of_nonneg_right hC2_le (by positivity : 0 ≤ a₂ * b₂ ^ 2)).trans_eq'
        (by ring) |>.trans_eq (by ring)
    have hneg_b2 : appendixCIntegralTwo a₂ b₂ ≤ -a₂ / (2 * b₂ ^ 2) := by
      linarith [(abs_sub_le_iff.mp h2).1,
        show -a₂ / b₂ ^ 2 + a₂ / (2 * b₂ ^ 2) = -a₂ / (2 * b₂ ^ 2) by ring]
    refine hneg_b2.trans ?_; rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left ha₂_pos.le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb₂_pos.le hb2_le_L 2) two_pos.le)
  have hI2_expL : appendixCIntegralTwo a₂ b₂ ≤ -(4 / (3 * L ^ 2)) * (L * Real.exp (-L)) := by
    have h1' : -a₂ / (2 * L ^ 2) ≤ -((8 / 3 : ℝ) * L * Real.exp (-L)) / (2 * L ^ 2) := by
      rw [neg_div, neg_div, neg_le_neg_iff]; exact div_le_div_of_nonneg_right ha₂_lo (by positivity)
    linarith [show -((8 / 3 : ℝ) * L * Real.exp (-L)) / (2 * L ^ 2) =
      -(4 / (3 * L ^ 2)) * (L * Real.exp (-L)) by ring]
  have hcoeff_neg : 9 * Real.pi * Real.exp (-(L / 2)) < 4 / (3 * L ^ 2) := by
    have hL_sq : (205 : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) hL205 2
    norm_num at hL_sq
    have hL2 : 27 * Real.pi * 384 < L ^ 2 := by linarith [Real.pi_lt_four]
    rw [lt_div_iff₀ (by positivity)]
    have h1' : 9 * Real.pi * Real.exp (-(L / 2)) * (3 * L ^ 2) ≤
        (27 * Real.pi * 384) / L ^ 2 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_neg_half_lt_inv_384 hL24)
        (by positivity)) (by positivity)).trans_eq (by field_simp [hL_pos.ne']; ring)
    have h3' : (27 * Real.pi * 384) / L ^ 2 < 1 := (div_lt_one (by positivity : 0 < L ^ 2)).mpr hL2
    linarith
  have hsum_neg : (9 * Real.pi * Real.exp (-(L / 2))) * (L * Real.exp (-L)) +
      (-(4 / (3 * L ^ 2))) * (L * Real.exp (-L)) < 0 := by
    rw [← add_mul]; exact mul_neg_of_neg_of_pos (by linarith) (mul_pos hL_pos (Real.exp_pos _))
  linarith

/-- **Existence of a subcritical zero of $I(a, b)$ near $\alpha = 2$
(`GreenFunction.tex` L974–992)**: for all $\alpha > 2$ sufficiently close to $2$, there exists a
subcritical wave speed $c \in (0, c_\alpha)$ such that
$a = c^{1/\alpha}\cos(\pi/\alpha) \in (0, 1/2)$ and $I(a, b) = 0$. -/
theorem appendix_c_exists_subcritical_root_near_two :
    ∃ α₀ ∈ Set.Ioo (2 : ℝ) 3, ∀ α ∈ Set.Ioo 2 α₀,
      ∃ c ∈ Set.Ioo 0 (criticalSpeed α),
        appendixCParamA c α ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
        appendixCIntegral (appendixCParamA c α) (appendixCParamB c α) = 0 := by
  obtain ⟨C₁, hC₁_pos, hI₁⟩ := appendix_c_I1_uniform_bound
  obtain ⟨C₂, hC₂_pos, hI₂⟩ := appendix_c_I2_uniform_bound
  set M : ℝ := max 40 (max (2 * C₁ + 1) (max (2 * C₂ + 1) 16))
  have hM40 : 40 ≤ M := le_max_left _ _
  have hMC1 : 2 * C₁ + 1 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMC2 : 2 * C₂ + 1 ≤ M :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hM_pos : 0 < M := by linarith
  set α₀ : ℝ := 2 + 16 * Real.exp (-2 * Real.pi * M)
  have hα₀_gt2 : 2 < α₀ := by dsimp only [α₀]; linarith [Real.exp_pos (-2 * Real.pi * M)]
  have hα₀_lt3 : α₀ < 3 := by
    have hexp_le : Real.exp (-2 * Real.pi * M) ≤ Real.exp (-24) :=
      Real.exp_le_exp.mpr (by linarith [two_pi_mul_ge_six_mul hM_pos.le])
    have hexp_lt : Real.exp (-24) < 1 / 16 := by
      have h24 : (16 : ℝ) < Real.exp 24 := by linarith [Real.add_one_le_exp (24 : ℝ)]
      rw [Real.exp_neg, ← one_div]; exact one_div_lt_one_div_of_lt (by norm_num) h24
    dsimp only [α₀]; linarith
  refine ⟨α₀, ⟨hα₀_gt2, hα₀_lt3⟩, fun α hα ↦ ?_⟩
  obtain ⟨hα2, hα_lt_α₀⟩ := hα
  have hα3 : α ≤ 3 := by linarith
  have hα0 : 0 < α := by linarith
  set L : ℝ := -Real.log ((α - 2) / 16)
  have hL_ge : 2 * Real.pi * M < L := by
    have hdiv_lt : (α - 2) / 16 < Real.exp (-2 * Real.pi * M) := by
      dsimp only [α₀] at hα_lt_α₀; linarith
    have hlog := (Real.log_lt_iff_lt_exp (by linarith : 0 < (α - 2) / 16)).mpr hdiv_lt
    dsimp only [L]; linarith
  have hL_pos : 0 < L := by linarith [mul_pos Real.two_pi_pos hM_pos]
  have hL24 : 24 < L := by linarith [two_pi_mul_ge_six_mul hM_pos.le]
  set u₁ : ℝ := (1 / (2 * Real.pi)) * L; set u₂ : ℝ := (2 / Real.pi) * L
  have hu₁_pos : 0 < u₁ := by positivity
  have hu₁_lt_u₂ : u₁ < u₂ :=
    mul_lt_mul_of_pos_right
      ((div_lt_div_iff₀ (by positivity) Real.pi_pos).mpr (by linarith [Real.pi_pos])) hL_pos
  obtain ⟨hcos_pos, _, _⟩ := cos_pi_div_alpha_bounds hα2 hα3
  have hu₂_cos : u₂ * Real.cos (Real.pi / α) < 1 / 4 := root_near_two_u2_cos_lt hα2 hα3 hL24 rfl
  have hI_u₁_pos := root_near_two_I_u1_pos hI₁ hI₂ (by linarith) hMC1 hMC2 hα2 hα3 hL_ge rfl
  have hI_u₂_neg := root_near_two_I_u2_neg hC₁_pos hI₁ hI₂ hM40 hMC1 hMC2 hα2 hα3 hL_ge rfl
  let g : ℝ → ℝ :=
    fun u ↦ appendixCIntegral (u * Real.cos (Real.pi / α)) (u * Real.sin (Real.pi / α))
  have hg_cont : ContinuousOn g (Set.Icc u₁ u₂) := by
    have hpair : Continuous (fun u : ℝ ↦ (u * Real.cos (Real.pi / α),
      u * Real.sin (Real.pi / α))) :=
      (continuous_id.mul continuous_const).prodMk (continuous_id.mul continuous_const)
    refine continuousOn_appendixCIntegral_prod.comp hpair.continuousOn fun u hu ↦ ⟨⟨?_, ?_⟩,
      trivial⟩
    · exact mul_nonneg (hu₁_pos.le.trans hu.1) hcos_pos.le
    · exact (mul_le_mul_of_nonneg_right hu.2 hcos_pos.le).trans (by linarith)
  obtain ⟨u, hu_mem, hu_eq⟩ :=
    intermediate_value_Icc' hu₁_lt_u₂.le hg_cont ⟨hI_u₂_neg.le, hI_u₁_pos.le⟩
  have hu_pos : 0 < u := lt_of_lt_of_le hu₁_pos hu_mem.1
  set c : ℝ := u ^ α; have hc_pos : 0 < c := Real.rpow_pos_of_pos hu_pos α
  have hc_rpow : c ^ (1 / α) = u := by
    dsimp only [c]; rw [← Real.rpow_mul hu_pos.le, mul_one_div_cancel hα0.ne', Real.rpow_one]
  have ha_eq : appendixCParamA c α = u * Real.cos (Real.pi / α) := by
    rw [appendixCParamA_def, hc_rpow]
  have hb_eq : appendixCParamB c α = u * Real.sin (Real.pi / α) := by
    rw [appendixCParamB_def, hc_rpow]
  have ha_pos : 0 < appendixCParamA c α := by rw [ha_eq]; exact mul_pos hu_pos hcos_pos
  have ha_lt_half : appendixCParamA c α < 1 / 2 := by
    rw [ha_eq]; exact (mul_le_mul_of_nonneg_right hu_mem.2 hcos_pos.le).trans_lt (by linarith)
  have hc_lt_crit : c < criticalSpeed α := by
    have hu_lt_inv : u < (Real.cos (Real.pi / α))⁻¹ := by
      rw [inv_eq_one_div, lt_div_iff₀ hcos_pos]; linarith [ha_eq ▸ ha_lt_half]
    refine (Real.rpow_lt_rpow hu_pos.le hu_lt_inv hα0).trans_eq ?_
    rw [criticalSpeed_def, Real.rpow_neg hcos_pos.le, Real.inv_rpow hcos_pos.le]
  refine ⟨c, ⟨hc_pos, hc_lt_crit⟩, ⟨ha_pos, ha_lt_half⟩, ?_⟩
  rw [ha_eq, hb_eq]; exact hu_eq

private lemma appendixCIntegral_zero_eq_csch {b : ℝ} (hb : 0 < b) :
    appendixCIntegral 0 b = 2 * Real.pi * b * Real.csch (Real.pi * b) := by
  have hpt : ∀ t : ℝ, Real.sech (t / 2) ^ 2 * Real.exp (0 * t) * Real.cos (b * t) =
      4 * (Real.exp t * Real.cos (b * t) / (1 + Real.exp t) ^ 2) := by
    intro t; rw [zero_mul, Real.exp_zero, mul_one, sech_half_sq_eq_four_mul_exp_div]; ring
  rw [appendixCIntegral_def, setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hpt t,
    integral_const_mul, (integral_exp_mul_cos_div_one_add_exp_sq hb).2]; ring

private lemma appendixCIntegral_zero_lower_bound {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B) :
    2 / Real.cosh (Real.pi * B) ≤ appendixCIntegral 0 b := by
  rw [appendixCIntegral_zero_eq_csch hb, Real.csch_def]
  have hpb_pos : 0 < Real.pi * b := mul_pos Real.pi_pos hb
  have hsinh_pos : 0 < Real.sinh (Real.pi * b) := Real.sinh_pos_iff.mpr hpb_pos
  have hsinh_le : Real.sinh (Real.pi * b) ≤ Real.pi * b * Real.cosh (Real.pi * B) := by
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hpb_pos
      Real.continuous_sinh.continuousOn fun s _ ↦ Real.hasDerivAt_sinh s
    rw [Real.sinh_zero, sub_zero, sub_zero] at hslope
    have hcosh_le : Real.cosh ξ ≤ Real.cosh (Real.pi * B) := by
      rw [Real.cosh_le_cosh, abs_of_pos hξ.1, abs_of_pos (mul_pos Real.pi_pos (hb.trans_le hbB))]
      exact hξ.2.le.trans (mul_le_mul_of_nonneg_left hbB Real.pi_pos.le)
    exact ((div_le_iff₀ hpb_pos).mp (hslope.symm.trans_le hcosh_le)).trans_eq (mul_comm _ _)
  have hcosh_pos : 0 < Real.cosh (Real.pi * B) := Real.cosh_pos _
  rw [div_le_iff₀ hcosh_pos]
  exact ((div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * (Real.pi * b))
    (div_pos hsinh_pos hcosh_pos) ((div_le_iff₀ hcosh_pos).mpr hsinh_le)).trans_eq'
    (by field_simp [hpb_pos.ne'])).trans_eq (by rw [div_div_eq_mul_div]; ring)

private lemma appendixCIntegral_sub_zero_abs_le {a b : ℝ} (ha0 : 0 ≤ a) (ha12 : a ≤ 1 / 2) :
    |appendixCIntegral a b - appendixCIntegral 0 b| ≤ 64 * a := by
  have ha_abs1 : |a| < 1 := by rw [abs_of_nonneg ha0]; linarith
  have hint_a := ((appendix_c_integral_split_and_asymptotic ha_abs1).1 b).1
  have hint_0 := ((appendix_c_integral_split_and_asymptotic (by norm_num : |(0 : ℝ)| < 1)).1 b).1
  have hdom_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * t)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by norm_num : -(1 / 4 : ℝ) < 0) 0
  have hdom_val : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 / 4 : ℝ) * t)) = 4 := by
    have h1 := integral_exp_mul_Ioi (a := -(1 / 4 : ℝ)) (by norm_num) 0
    simp only [mul_zero, Real.exp_zero] at h1
    refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_) (h1.trans (by norm_num))
    rw [neg_mul]
  have hdiff_int : appendixCIntegral a b - appendixCIntegral 0 b =
      ∫ t in Set.Ioi (0 : ℝ),
        Real.sech (t / 2) ^ 2 * (Real.exp (a * t) - 1) * Real.cos (b * t) := by
    rw [appendixCIntegral_def, appendixCIntegral_def, ← integral_sub hint_a hint_0]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [zero_mul, Real.exp_zero, mul_one]; ring
  rw [hdiff_int, ← Real.norm_eq_abs]; refine (norm_integral_le_integral_norm _).trans ?_
  have hmono : (∫ t in Set.Ioi (0 : ℝ),
      ‖Real.sech (t / 2) ^ 2 * (Real.exp (a * t) - 1) * Real.cos (b * t)‖) ≤
      ∫ t in Set.Ioi (0 : ℝ), (16 * a) * Real.exp (-(1 / 4 : ℝ) * t) := by
    refine setIntegral_mono_on (hint_a.sub hint_0 |>.congr_fun (fun t _ ↦ by
      simp only [Pi.sub_apply, zero_mul, Real.exp_zero, mul_one]; ring) measurableSet_Ioi).norm
      (hdom_int.const_mul (16 * a)) measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := mem_Ioi.mp ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hexp_diff : |Real.exp (a * t) - 1| ≤ a * t * Real.exp ((1 / 2 : ℝ) * t) := by
      rcases eq_or_lt_of_le ha0 with rfl | ha_pos
      · simp
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp
          (mul_pos ha_pos ht0) Real.continuous_exp.continuousOn fun s _ ↦ Real.hasDerivAt_exp s
        rw [Real.exp_zero, sub_zero] at hslope
        rw [abs_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha_pos ht0)))]
        have hexp_ξ : Real.exp ξ ≤ Real.exp ((1 / 2 : ℝ) * t) :=
          Real.exp_le_exp.mpr (hξ.2.le.trans (mul_le_mul_of_nonneg_right ha12 ht0.le))
        exact ((div_le_iff₀ (mul_pos ha_pos ht0)).mp
          (hslope.symm.trans_le hexp_ξ)).trans_eq (by ring)
    have ht_exp : t ≤ 4 * Real.exp ((1 / 4 : ℝ) * t) := by
      linarith [Real.add_one_le_exp ((1 / 4 : ℝ) * t)]
    have hsech := sech_half_sq_le_four_exp_neg t
    have hcos := Real.abs_cos_le_one (b * t)
    have hexp_bd : |Real.exp (a * t) - 1| ≤ a * (4 * Real.exp ((1 / 4 : ℝ) * t)) *
        Real.exp ((1 / 2 : ℝ) * t) := hexp_diff.trans (by gcongr)
    have h1' : Real.sech (t / 2) ^ 2 * |Real.exp (a * t) - 1| * |Real.cos (b * t)| ≤
        (16 * a) * Real.exp (-(1 / 4 : ℝ) * t) := by
      have hmul : Real.sech (t / 2) ^ 2 * |Real.exp (a * t) - 1| * |Real.cos (b * t)| ≤
          (4 * Real.exp (-t)) * (a * (4 * Real.exp ((1 / 4 : ℝ) * t)) *
            Real.exp ((1 / 2 : ℝ) * t)) * 1 := by gcongr
      refine hmul.trans_eq ?_
      rw [show (4 * Real.exp (-t)) * (a * (4 * Real.exp ((1 / 4 : ℝ) * t)) *
        Real.exp ((1 / 2 : ℝ) * t)) * 1 =
        (16 * a) * (Real.exp (-t) * Real.exp ((1 / 4 : ℝ) * t) * Real.exp ((1 / 2 : ℝ) * t)) by
          ring, ← Real.exp_add, ← Real.exp_add]
      congr 2; ring
    exact h1'
  rw [integral_const_mul, hdom_val] at hmono; linarith

private lemma appendixCIntegral_single_root_asymptotic :
    ∃ B₀ C : ℝ, 1 ≤ B₀ ∧ 0 ≤ C ∧ ∀ a b : ℝ,
      a ∈ Set.Icc (0 : ℝ) (1 / 2) → B₀ ≤ b → appendixCIntegral a b = 0 →
      |a - 4 * Real.pi * b ^ 3 * Real.exp (-Real.pi * b)| ≤ C * b * Real.exp (-Real.pi * b) := by
  obtain ⟨C₁, hC₁_pos, hI₁⟩ := appendix_c_I1_uniform_bound
  obtain ⟨C₂, hC₂_pos, hI₂⟩ := appendix_c_I2_uniform_bound
  set B₀ : ℝ := max 1 (2 * C₂ + 1); set K : ℝ := 2 * (8 * Real.pi + C₁)
  have hK_pos : 0 < K := by positivity
  set C' : ℝ := C₁ + C₂ * K + 2 * Real.pi ^ 3 * (16 * K) ^ 2 + 4 * Real.pi ^ 2 * (16 * K) ^ 2
  refine ⟨B₀, max 0 C', le_max_left _ _, le_max_left _ _, fun a b ha hb hroot ↦ ?_⟩
  have hb1 : 1 ≤ b := le_trans (le_max_left _ _) hb
  have hbC2 : 2 * C₂ + 1 ≤ b := le_trans (le_max_right _ _) hb
  have hb_pos : 0 < b := by linarith
  have ha_abs : |a| ≤ 1 / 2 := by rw [abs_of_nonneg ha.1]; exact ha.2
  have hsplit := ((appendix_c_integral_split_and_asymptotic (by linarith : |a| < 1)).1 b).2.2.2
  have h1 := hI₁ a ha_abs b hb_pos
  have h2 := hI₂ a ha_abs b hb1; rw [abs_of_nonneg ha.1] at h2
  set L : ℝ := 4 * Real.pi * (b * Real.cos (Real.pi * a) +
    a * Real.sin (Real.pi * a)) * Real.exp (-Real.pi * b)
  have hdiff_bd : |a / b ^ 2 - L| ≤ C₁ * Real.exp (-2 * Real.pi * b) + C₂ * a / b ^ 4 := by
    have heq : a / b ^ 2 - L =
        (appendixCIntegralOne a b - L) + (appendixCIntegralTwo a b - (-a / b ^ 2)) := by
      rw [show -a / b ^ 2 = -(a / b ^ 2) by ring]; linarith
    rw [heq]; exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hL_bd : |L| ≤ 8 * Real.pi * b * Real.exp (-Real.pi * b) := by
    have htrig : |b * Real.cos (Real.pi * a) + a * Real.sin (Real.pi * a)| ≤ 2 * b := by
      have h1' : |b * Real.cos (Real.pi * a) + a * Real.sin (Real.pi * a)| ≤
          b * |Real.cos (Real.pi * a)| + a * |Real.sin (Real.pi * a)| := by
        simpa [abs_mul, abs_of_pos hb_pos, abs_of_nonneg ha.1] using
          abs_add_le (b * Real.cos (Real.pi * a)) (a * Real.sin (Real.pi * a))
      have h2' := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (Real.pi * a)) hb_pos.le
      have h3' := mul_le_mul ha.2 (Real.abs_sin_le_one (Real.pi * a)) (abs_nonneg _) (by positivity)
      linarith
    dsimp only [L]
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi),
      abs_of_pos (Real.exp_pos (-Real.pi * b))]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left htrig (by positivity : 0 ≤ 4 * Real.pi))
      (Real.exp_pos _).le).trans_eq (by ring)
  have hexp_le1 : Real.exp (-Real.pi * b) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) hb_pos.le)
  have hexp2_eq : Real.exp (-2 * Real.pi * b) =
      Real.exp (-Real.pi * b) * Real.exp (-Real.pi * b) := by rw [← Real.exp_add]; congr 1; ring
  have hC1_exp2 : C₁ * Real.exp (-2 * Real.pi * b) ≤ C₁ * b * Real.exp (-Real.pi * b) := by
    rw [hexp2_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) hC₁_pos.le
  have hb2_pos : 0 < b ^ 2 := by positivity
  have hb2_ge : 2 * C₂ ≤ b ^ 2 := (by linarith : 2 * C₂ ≤ b).trans (le_self_pow₀ hb1 (by norm_num))
  have hC2_bd : C₂ * a / b ^ 4 ≤ (1 / 2) * (a / b ^ 2) := by
    rw [show C₂ * a / b ^ 4 = (C₂ / b ^ 2) * (a / b ^ 2) by ring]
    exact mul_le_mul_of_nonneg_right ((div_le_div_iff₀ hb2_pos two_pos).mpr (by linarith))
      (div_nonneg ha.1 hb2_pos.le)
  have ha_div_b2 : (1 / 2) * (a / b ^ 2) ≤ (8 * Real.pi + C₁) * b * Real.exp (-Real.pi * b) := by
    have hsub := (abs_le.mp hdiff_bd).2; have hL_le := (le_abs_self L).trans hL_bd
    linarith [show a / b ^ 2 - (1 / 2) * (a / b ^ 2) = (1 / 2) * (a / b ^ 2) by ring]
  have ha_bd : a ≤ K * b ^ 3 * Real.exp (-Real.pi * b) := by
    have hmul := mul_le_mul_of_nonneg_left ha_div_b2 (by positivity : 0 ≤ 2 * b ^ 2)
    have hlhs : 2 * b ^ 2 * ((1 / 2) * (a / b ^ 2)) = a := by field_simp [hb_pos.ne']
    have hrhs : 2 * b ^ 2 * ((8 * Real.pi + C₁) * b * Real.exp (-Real.pi * b)) =
        K * b ^ 3 * Real.exp (-Real.pi * b) := by dsimp only [K]; ring
    linarith
  have hpow4 : b ^ 4 * Real.exp (-Real.pi * b) ≤ 16 := by
    have h1 : b / 2 ≤ Real.exp (Real.pi * b / 4) := by
      linarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le hb_pos.le,
        Real.add_one_le_exp (Real.pi * b / 4)]
    have hpow := pow_le_pow_left₀ (by positivity) h1 4
    rw [← Real.exp_nat_mul, show (4 : ℕ) * (Real.pi * b / 4) = Real.pi * b by ring,
      div_pow, show (2 : ℝ) ^ 4 = 16 by norm_num, div_le_iff₀ (by positivity)] at hpow
    rw [show -Real.pi * b = -(Real.pi * b) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hba_sq : (b * a) ^ 2 ≤ (16 * K) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hb_pos.le ha.1)
      ((mul_le_mul_of_nonneg_left ha_bd hb_pos.le).trans_eq (by ring) |>.trans
        ((mul_le_mul_of_nonneg_left hpow4 hK_pos.le).trans_eq (by ring))) 2
  have hdiff_mul : |a - b ^ 2 * L| ≤ C₁ * b ^ 2 * Real.exp (-2 * Real.pi * b) + C₂ * a / b ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hdiff_bd hb2_pos.le
    rw [← abs_of_pos hb2_pos, ← abs_mul, abs_of_pos hb2_pos] at hmul
    rwa [show b ^ 2 * (a / b ^ 2 - L) = a - b ^ 2 * L by field_simp [hb_pos.ne'],
      show b ^ 2 * (C₁ * Real.exp (-2 * Real.pi * b) + C₂ * a / b ^ 4) =
        C₁ * b ^ 2 * Real.exp (-2 * Real.pi * b) + C₂ * a / b ^ 2 by
          field_simp [hb_pos.ne']] at hmul
  have hterm1 : C₁ * b ^ 2 * Real.exp (-2 * Real.pi * b) ≤ C₁ * b * Real.exp (-Real.pi * b) := by
    have hpb : Real.pi * b * Real.exp (-Real.pi * b) ≤ 1 := by
      rw [show -Real.pi * b = -(Real.pi * b) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_one (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (Real.pi * b)]
    have hpow2 : b ^ 2 * Real.exp (-Real.pi * b) ≤ b :=
      (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hb_pos.le
        (by linarith [Real.pi_gt_three])) (Real.exp_pos _).le).trans hpb)
        hb_pos.le).trans_eq' (by ring) |>.trans_eq (mul_one b)
    rw [hexp2_eq]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow2 hC₁_pos.le)
      (Real.exp_pos _).le).trans_eq' (by ring)
  have hterm2 : C₂ * a / b ^ 2 ≤ C₂ * K * b * Real.exp (-Real.pi * b) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha_bd hC₂_pos.le)
      hb2_pos.le).trans_eq (by field_simp [hb_pos.ne'])
  have hcos_sq : |1 - Real.cos (Real.pi * a)| ≤ (Real.pi * a) ^ 2 / 2 := by
    have hid : 1 - Real.cos (Real.pi * a) = 2 * Real.sin (Real.pi * a / 2) ^ 2 := by
      have h := Real.cos_two_mul (Real.pi * a / 2)
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * a / 2)
      rw [show 2 * (Real.pi * a / 2) = Real.pi * a by ring] at h; linarith
    rw [hid, abs_of_nonneg (by positivity)]
    linarith [Real.sin_sq_le_sq (x := Real.pi * a / 2),
      show 2 * (Real.pi * a / 2) ^ 2 = (Real.pi * a) ^ 2 / 2 by ring]
  have hterm3 : |4 * Real.pi * b ^ 3 * (1 - Real.cos (Real.pi * a)) * Real.exp (-Real.pi * b)| ≤
      2 * Real.pi ^ 3 * (16 * K) ^ 2 * b * Real.exp (-Real.pi * b) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi),
      abs_of_pos (by positivity : 0 < b ^ 3), abs_of_pos (Real.exp_pos (-Real.pi * b))]
    have h1' : 4 * Real.pi * b ^ 3 * |1 - Real.cos (Real.pi * a)| * Real.exp (-Real.pi * b) ≤
        2 * Real.pi ^ 3 * (b * a) ^ 2 * b * Real.exp (-Real.pi * b) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcos_sq (by positivity))
        (Real.exp_pos _).le).trans_eq (by ring)
    exact h1'.trans (by gcongr)
  have hterm4 : |4 * Real.pi * b ^ 2 * a * Real.sin (Real.pi * a) * Real.exp (-Real.pi * b)| ≤
      4 * Real.pi ^ 2 * (16 * K) ^ 2 * b * Real.exp (-Real.pi * b) := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi),
      abs_of_pos hb2_pos, abs_of_nonneg ha.1, abs_of_pos (Real.exp_pos (-Real.pi * b))]
    have hsin : |Real.sin (Real.pi * a)| ≤ Real.pi * a := by
      simpa [abs_of_nonneg (mul_nonneg Real.pi_pos.le ha.1)] using
        Real.abs_sin_le_abs (x := Real.pi * a)
    have h4pi : 0 ≤ 4 * Real.pi * b ^ 2 * a := mul_nonneg (by positivity) ha.1
    have h1' : 4 * Real.pi * b ^ 2 * a * |Real.sin (Real.pi * a)| * Real.exp (-Real.pi * b) ≤
        4 * Real.pi ^ 2 * (b * a) ^ 2 * Real.exp (-Real.pi * b) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsin h4pi)
        (Real.exp_pos _).le).trans_eq (by ring)
    have hba1 : (b * a) ^ 2 ≤ (16 * K) ^ 2 * b :=
      hba_sq.trans (le_mul_of_one_le_right (sq_nonneg _) hb1)
    exact h1'.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hba1 (by positivity))
      (Real.exp_pos _).le).trans_eq (by ring))
  set T3 : ℝ := 4 * Real.pi * b ^ 3 * (1 - Real.cos (Real.pi * a)) * Real.exp (-Real.pi * b)
  set T4 : ℝ := 4 * Real.pi * b ^ 2 * a * Real.sin (Real.pi * a) * Real.exp (-Real.pi * b)
  rw [show a - 4 * Real.pi * b ^ 3 * Real.exp (-Real.pi * b) = (a - b ^ 2 * L) - T3 + T4 by
    dsimp only [L, T3, T4]; ring]
  have htri : |(a - b ^ 2 * L) - T3 + T4| ≤ |a - b ^ 2 * L| + |T3| + |T4| := by
    linarith [abs_add_le ((a - b ^ 2 * L) - T3) T4, abs_sub (a - b ^ 2 * L) T3]
  have hC'_le : C' * b * Real.exp (-Real.pi * b) ≤ max 0 C' * b * Real.exp (-Real.pi * b) := by
    gcongr; exact le_max_right 0 C'
  dsimp only [C'] at hC'_le; linarith

private lemma abs_log_one_add_le_two_mul {r : ℝ} (hr : |r| ≤ 1 / 2) :
    |Real.log (1 + r)| ≤ 2 * |r| := by
  obtain ⟨hr_lo, hr_hi⟩ := abs_le.mp hr
  have h1r_pos : 0 < 1 + r := by linarith
  have hup : Real.log (1 + r) ≤ r := by linarith [Real.log_le_sub_one_of_pos h1r_pos]
  rcases le_or_gt 0 r with hr0 | hr0
  · rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg hr0]; linarith
  · have hlo : 2 * r ≤ Real.log (1 + r) := by
      have hdiff : 2 * r ≤ 1 - (1 + r)⁻¹ := by
        rw [le_sub_iff_add_le, inv_eq_one_div]
        have h1 : (2 * r + 1 / (1 + r)) * (1 + r) ≤ 1 * (1 + r) := by
          have heq : (2 * r + 1 / (1 + r)) * (1 + r) = 2 * r * (1 + r) + 1 := by
            field_simp [h1r_pos.ne']
          linarith [mul_nonneg (by linarith : 0 ≤ -r) (by linarith : 0 ≤ 1 + 2 * r)]
        exact le_of_mul_le_mul_right h1 h1r_pos
      exact hdiff.trans (Real.one_sub_inv_le_log_of_pos h1r_pos)
    rw [abs_le, abs_of_neg hr0]; exact ⟨by linarith, by linarith⟩

private lemma sin_pi_div_alpha_ge_four_fifths {α : ℝ} (hα2 : 2 < α) (hα3 : α ≤ 3) :
    (4 / 5 : ℝ) ≤ Real.sin (Real.pi / α) := by
  have hsq3 : (8 / 5 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8 / 5)]; exact Real.sqrt_le_sqrt (by norm_num)
  linarith [(sin_pi_div_alpha_bounds hα2 hα3).1]

private lemma log_div_sixteen_bounds {α : ℝ} (hα2 : 2 < α) (hα3 : α ≤ 3) :
    |Real.log (Real.cos (Real.pi / α) / (4 * Real.pi * Real.sin (Real.pi / α) ^ 3)) -
      Real.log ((α - 2) / 16)| ≤ 1 := by
  have hα2_pos : 0 < α - 2 := sub_pos.mpr hα2
  have hsin_ge45 : (4 / 5 : ℝ) ≤ Real.sin (Real.pi / α) := sin_pi_div_alpha_ge_four_fifths hα2 hα3
  have hsin_pos : 0 < Real.sin (Real.pi / α) := by linarith
  have hcos_pos : 0 < Real.cos (Real.pi / α) := (cos_pi_div_alpha_bounds hα2 hα3).1
  set δ : ℝ := Real.pi / 2 - Real.pi / α
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; rw [sub_pos, div_lt_div_iff₀ (by linarith) two_pos]
    exact mul_lt_mul_of_pos_left hα2 Real.pi_pos
  have hδ_lt1 : δ ≤ 1 := by
    have h1 : Real.pi / 3 ≤ Real.pi / α :=
      (div_le_div_iff₀ three_pos (by linarith)).mpr (mul_le_mul_of_nonneg_left hα3 Real.pi_pos.le)
    dsimp only [δ]; linarith [Real.pi_lt_four]
  have hδ_eq : δ = Real.pi * (α - 2) / (2 * α) := by
    dsimp only [δ]; field_simp [(by linarith : α ≠ 0)]
  have hcos_ratio_lo : (Real.pi / 8) * (α - 2) ≤ Real.cos (Real.pi / α) := by
    have hsin_gt : δ - δ ^ 3 / 6 < Real.sin δ := Real.sin_gt_sub_cube hδ_pos
    have hcos_s : Real.cos (Real.pi / α) = Real.sin δ := (Real.sin_pi_div_two_sub _).symm
    have hcube : δ ^ 3 ≤ δ :=
      (mul_le_mul_of_nonneg_right (by nlinarith : δ ^ 2 ≤ 1) hδ_pos.le).trans_eq' (by ring)
        |>.trans_eq (one_mul δ)
    have hδ_ge : Real.pi * (α - 2) / 6 ≤ δ :=
      hδ_eq ▸ div_le_div_of_nonneg_left (mul_nonneg Real.pi_pos.le hα2_pos.le) (by positivity)
        (by linarith)
    have h56 : (Real.pi / 8) * (α - 2) ≤ (5 / 6 : ℝ) * δ :=
      (by ring : (Real.pi / 8) * (α - 2) = (3 / 4 : ℝ) * (Real.pi * (α - 2) / 6)).symm ▸
        mul_le_mul (by norm_num) hδ_ge (by positivity) (by norm_num)
    linarith
  set Q : ℝ := Real.cos (Real.pi / α) / (4 * Real.pi * Real.sin (Real.pi / α) ^ 3)
  have hQ_pos : 0 < Q := by positivity
  have hdiv_pos : 0 < (α - 2) / 16 := by positivity
  have hQ_lo : (1 / 2 : ℝ) * ((α - 2) / 16) ≤ Q :=
    (div_le_div₀ (by positivity) hcos_ratio_lo (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_one₀ hsin_pos.le (Real.sin_le_one _)) (by positivity))).trans_eq'
      (by field_simp [Real.pi_ne_zero]; ring)
  have hQ_hi : Q ≤ 2 * ((α - 2) / 16) := by
    have h1 := (cos_pi_div_alpha_bounds hα2 hα3).2.2
    have hsin3_ge : (1 / 2 : ℝ) ≤ Real.sin (Real.pi / α) ^ 3 :=
      (by norm_num : (1 / 2 : ℝ) ≤
        (4 / 5 : ℝ) ^ 3).trans (pow_le_pow_left₀ (by norm_num) hsin_ge45 3)
    exact (div_le_div₀ (by positivity) h1 (by positivity)
      (mul_le_mul_of_nonneg_left hsin3_ge (by positivity))).trans_eq
      (by field_simp [Real.pi_ne_zero]; ring)
  rw [← Real.log_div hQ_pos.ne' hdiv_pos.ne']
  have hratio_lo : (1 / 2 : ℝ) ≤ Q / ((α - 2) / 16) := (le_div_iff₀ hdiv_pos).mpr hQ_lo
  have hratio_hi : Q / ((α - 2) / 16) ≤ 2 := (div_le_iff₀ hdiv_pos).mpr hQ_hi
  have hup : Real.log (Q / ((α - 2) / 16)) ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hlo : -1 ≤ Real.log (Q / ((α - 2) / 16)) := by
    have hinv := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < Q / ((α - 2) / 16))
    have hinv_le : (Q / ((α - 2) / 16))⁻¹ ≤ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ (by positivity)]; linarith
    linarith
  exact abs_le.mpr ⟨hlo, hup⟩

private lemma u_pointwise_ratio_bound {α u C₀ b : ℝ} (hα2 : 2 < α) (hα3 : α ≤ 3)
    (hu_pos : 0 < u) (hu64 : 64 ≤ u) (_hb_pos : 0 < b) (_hC₀ : 0 ≤ C₀)
    (hsq_ge : C₀ / (2 * Real.pi) ≤ b ^ 2)
    (hlog_bd : |2 * Real.log u - Real.pi * Real.sin (Real.pi / α) * u -
      Real.log (Real.cos (Real.pi / α) / (4 * Real.pi * Real.sin (Real.pi / α) ^ 3))| ≤
      (C₀ / (2 * Real.pi)) / b ^ 2)
    (hlog_neg : Real.log (α - 2) < -200) (hlog_log : 1 ≤ Real.log |Real.log (α - 2)|) :
    |u / (-(1 / Real.pi) * Real.log ((α - 2) / 16)) - 1| ≤
      9 * (Real.log |Real.log (α - 2)| / |Real.log (α - 2)|) := by
  have hα2_pos : 0 < α - 2 := sub_pos.mpr hα2
  set Q : ℝ := Real.cos (Real.pi / α) / (4 * Real.pi * Real.sin (Real.pi / α) ^ 3)
  have hlog_r_le1 : |2 * Real.log u - Real.pi * Real.sin (Real.pi / α) * u - Real.log Q| ≤ 1 :=
    hlog_bd.trans ((div_le_one (by positivity : 0 < b ^ 2)).mpr hsq_ge)
  have hlog_Q_diff : |Real.log Q - Real.log ((α - 2) / 16)| ≤ 1 := log_div_sixteen_bounds hα2 hα3
  set M_log : ℝ := -Real.log ((α - 2) / 16)
  have hM_log_eq : M_log = |Real.log (α - 2)| + Real.log 16 := by
    rw [show M_log = -Real.log ((α - 2) / 16) by rfl, Real.log_div hα2_pos.ne' (by norm_num),
      abs_of_neg (by linarith)]; ring
  have hlog16_le3 : Real.log 16 ≤ 3 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    (by linarith [exp_poly4_le (by norm_num : (0 : ℝ) ≤ 3)]) |>.le
  have habs_gt200 : 200 < |Real.log (α - 2)| := by rw [abs_of_neg (by linarith)]; linarith
  have hM_log_pos : 0 < M_log := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 16)]
  have hM_log_le : M_log ≤ 2 * |Real.log (α - 2)| := by linarith
  have hlog_u_le_half : 2 * Real.log u ≤ (1 / 2 : ℝ) * u := by
    set s : ℝ := Real.sqrt u
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hu_pos
    have hs8 : 8 ≤ s := Real.le_sqrt_of_sq_le (by norm_num; linarith)
    have hs_sq : s ^ 2 = u := Real.sq_sqrt hu_pos.le
    have hlog_u : Real.log u = 2 * Real.log s := by rw [← hs_sq, Real.log_pow, Nat.cast_ofNat]
    have h4s : 4 * s ≤ (1 / 2 : ℝ) * u :=
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs8 hs_pos.le)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq' (by ring)).trans_eq (by rw [← hs_sq]; ring)
    linarith [Real.log_le_sub_one_of_pos hs_pos]
  set δ : ℝ := Real.pi / 2 - Real.pi / α
  have hsin_lo : 1 - (α - 2) ^ 2 / 2 ≤ Real.sin (Real.pi / α) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := δ); rw [Real.cos_pi_div_two_sub] at h1
    have hδ_nn : 0 ≤ δ := by
      dsimp only [δ]; rw [sub_nonneg, div_le_div_iff₀ (by linarith) two_pos]
      exact mul_le_mul_of_nonneg_left hα2.le Real.pi_pos.le
    have hδ_le : δ ≤ α - 2 := by
      rw [show δ = (Real.pi / (2 * α)) * (α - 2) by
        dsimp only [δ]; field_simp [(by linarith : α ≠ 0)]]
      exact mul_le_of_le_one_left hα2_pos.le
        ((div_le_one (by linarith)).mpr (by linarith [Real.pi_lt_four]))
    linarith [pow_le_pow_left₀ hδ_nn hδ_le 2]
  have hu_le_M : u ≤ 2 * M_log := by
    have hsin_ge56 : (5 / 6 : ℝ) ≤ Real.sin (Real.pi / α) := by
      have hsq3 : (5 / 3 : ℝ) ≤ Real.sqrt 3 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 3)]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith [(sin_pi_div_alpha_bounds hα2 hα3).1]
    have h52 : (5 / 2 : ℝ) ≤ Real.pi * Real.sin (Real.pi / α) :=
      (by norm_num : (5 / 2 : ℝ) = 3 * (5 / 6)).symm ▸
        mul_le_mul Real.pi_gt_three.le hsin_ge56 (by norm_num) Real.pi_pos.le
    have hlo_sin : (5 / 2 : ℝ) * u ≤ Real.pi * Real.sin (Real.pi / α) * u :=
      mul_le_mul_of_nonneg_right h52 hu_pos.le
    have hsub := (abs_le.mp hlog_r_le1).1; dsimp only [M_log, Q] at hsub ⊢
    linarith [(abs_le.mp hlog_Q_diff).1]
  have hlog_u_le : Real.log u ≤ 3 * Real.log |Real.log (α - 2)| := by
    have h1 := Real.log_le_log hu_pos hu_le_M
    rw [Real.log_mul (by norm_num) hM_log_pos.ne'] at h1
    have hlog_M := Real.log_le_log hM_log_pos hM_log_le
    rw [Real.log_mul (by norm_num) (by positivity)] at hlog_M
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hrem1 : |Real.pi * Real.sin (Real.pi / α) * u - M_log| ≤
      8 * Real.log |Real.log (α - 2)| := by
    set R : ℝ := 2 * Real.log u - Real.pi * Real.sin (Real.pi / α) * u - Real.log Q
    rw [show Real.pi * Real.sin (Real.pi / α) * u - M_log =
      2 * Real.log u - (Real.log Q - Real.log ((α - 2) / 16)) - R by dsimp only [M_log, R]; ring]
    have htri : |2 * Real.log u - (Real.log Q - Real.log ((α - 2) / 16)) - R| ≤
        |2 * Real.log u| + |Real.log Q - Real.log ((α - 2) / 16)| + |R| := by
      linarith [abs_sub (2 * Real.log u - (Real.log Q - Real.log ((α - 2) / 16))) R,
        abs_sub (2 * Real.log u) (Real.log Q - Real.log ((α - 2) / 16))]
    rw [abs_mul, abs_two, abs_of_nonneg (Real.log_nonneg (by linarith))] at htri; linarith
  have hrem2 : |Real.pi * (1 - Real.sin (Real.pi / α)) * u| ≤ 1 := by
    have h1 : 0 ≤ 1 - Real.sin (Real.pi / α) := sub_nonneg.mpr (Real.sin_le_one _)
    have hα2_exp : α - 2 ≤ Real.exp (-200) := (Real.log_lt_iff_lt_exp hα2_pos).mp hlog_neg |>.le
    have hexp200 : Real.exp (-200) ≤ 1 / 1000 := by
      have h200 : (1000 : ℝ) ≤ Real.exp 200 := by
        linarith [exp_poly4_le (by norm_num : (0 : ℝ) ≤ 200)]
      rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) h200
    have hmul_log : ((α - 2) / 16) * M_log ≤ 1 := by
      dsimp only [M_log]
      have h := Real.abs_log_mul_self_lt ((α - 2) / 16) (by positivity) (by linarith)
      rw [abs_mul, abs_of_pos (by positivity : 0 < (α - 2) / 16),
        abs_of_neg (by linarith [hM_log_pos] : Real.log ((α - 2) / 16) < 0)] at h; linarith
    have hu_le32 : (α - 2) * u ≤ 32 :=
      (mul_le_mul_of_nonneg_left hu_le_M hα2_pos.le).trans (by linarith)
    have hsq_u : (α - 2) ^ 2 * u ≤ 32 / 1000 := by
      rw [show (α - 2) ^ 2 * u = (α - 2) * ((α - 2) * u) by ring]
      exact (mul_le_mul (hα2_exp.trans hexp200) hu_le32 (by positivity) (by norm_num)).trans_eq
        (by norm_num)
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le h1) hu_pos.le)]
    have hsin_diff : 1 - Real.sin (Real.pi / α) ≤ (α - 2) ^ 2 / 2 := by linarith
    have hbd1 : Real.pi * (1 - Real.sin (Real.pi / α)) * u ≤
        (Real.pi / 2) * ((α - 2) ^ 2 * u) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsin_diff Real.pi_pos.le)
        hu_pos.le).trans_eq (by ring)
    have hbd2 : (Real.pi / 2) * ((α - 2) ^ 2 * u) ≤ 2 * (32 / 1000) := by
      gcongr; linarith [Real.pi_lt_four]
    linarith
  have hmain_diff : |Real.pi * u - M_log| ≤ 9 * Real.log |Real.log (α - 2)| := by
    rw [show Real.pi * u - M_log = (Real.pi * Real.sin (Real.pi / α) * u - M_log) +
      Real.pi * (1 - Real.sin (Real.pi / α)) * u by ring]
    linarith [abs_add_le (Real.pi * Real.sin (Real.pi / α) * u - M_log)
      (Real.pi * (1 - Real.sin (Real.pi / α)) * u)]
  have hdiv_eq : u / (-(1 / Real.pi) * Real.log ((α - 2) / 16)) - 1 =
      (Real.pi * u - M_log) / M_log := by
    rw [show -(1 / Real.pi) * Real.log ((α - 2) / 16) = M_log / Real.pi by
      dsimp only [M_log]; ring]
    field_simp [Real.pi_ne_zero, hM_log_pos.ne']
  have hM_ge_abs : |Real.log (α - 2)| ≤ M_log := by
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 16)]
  have hdiv1 := div_le_div_of_nonneg_right hmain_diff hM_log_pos.le
  have hdiv2 : (9 * Real.log |Real.log (α - 2)|) / M_log ≤
      (9 * Real.log |Real.log (α - 2)|) / |Real.log (α - 2)| :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hM_ge_abs
  rw [hdiv_eq, abs_div, abs_of_pos hM_log_pos]
  linarith [show (9 * Real.log |Real.log (α - 2)|) / |Real.log (α - 2)| =
    9 * (Real.log |Real.log (α - 2)| / |Real.log (α - 2)|) by ring]

private lemma c_pointwise_C9_bound {α c : ℝ} (hα2 : 2 < α) (hα3 : α ≤ 3) (hc_pos : 0 < c)
    (hu1 : 1 ≤ c ^ (1 / α))
    (hratio : |c ^ (1 / α) / (-(1 / Real.pi) * Real.log ((α - 2) / 16)) - 1| ≤
      9 * (Real.log |Real.log (α - 2)| / |Real.log (α - 2)|))
    (hlog_log : 1 ≤ Real.log |Real.log (α - 2)|) (habs_gt200 : 200 < |Real.log (α - 2)|) :
    |c / ((1 / Real.pi ^ 2) * Real.log ((α - 2) / 16) ^ 2) - 1| ≤
      36 * (Real.log |Real.log (α - 2)| / |Real.log (α - 2)|) := by
  set u : ℝ := c ^ (1 / α)
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hα2_pos : 0 < α - 2 := sub_pos.mpr hα2
  have ha2_lt1 : α - 2 < 1 := by
    by_contra! h1
    have heq1 : α - 2 = 1 := le_antisymm (by linarith [hα3]) h1
    rw [heq1, Real.log_one, abs_zero] at habs_gt200; linarith
  have hlog_a2_neg : Real.log (α - 2) < 0 := Real.log_neg hα2_pos ha2_lt1
  set L_target : ℝ := -(1 / Real.pi) * Real.log ((α - 2) / 16)
  have hlog_neg : Real.log ((α - 2) / 16) < 0 := by
    rw [Real.log_div hα2_pos.ne' (by norm_num)]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 16)]
  have hL_pos : 0 < L_target :=
    mul_pos_of_neg_of_neg (neg_neg_of_pos (one_div_pos.mpr Real.pi_pos)) hlog_neg
  set ε : ℝ := u / L_target - 1
  have hu_eq : u = L_target * (1 + ε) := by dsimp only [ε]; field_simp [hL_pos.ne']; ring
  have hlog_le_div18 : Real.log |Real.log (α - 2)| ≤ |Real.log (α - 2)| / 18 := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < |Real.log (α - 2)| / 30)
    rw [Real.log_div (by positivity) (by norm_num)] at h1
    have hlog30 : Real.log 30 ≤ 4 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr
      (by linarith [exp_poly4_le (by norm_num : (0 : ℝ) ≤ 4)]) |>.le
    linarith
  have hε_half : |ε| ≤ 1 / 2 := by
    have hdiv_bd : Real.log |Real.log (α - 2)| / |Real.log (α - 2)| ≤ 1 / 18 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have h1ε_le : |1 + ε| ≤ 3 / 2 := by have h1 := abs_add_le (1 : ℝ) ε; rw [abs_one] at h1; linarith
  set η : ℝ := (α - 2) * Real.log u
  have hη_nn : 0 ≤ η := mul_nonneg hα2_pos.le (Real.log_nonneg hu1)
  have hL_le_abs : L_target ≤ |Real.log (α - 2)| := by
    dsimp only [L_target]; rw [Real.log_div hα2_pos.ne' (by norm_num), abs_of_neg hlog_a2_neg]
    have hlog16 : Real.log 16 ≤ 3 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr
      (by linarith [exp_poly4_le (by norm_num : (0 : ℝ) ≤ 3)]) |>.le
    have habs_200 : 200 < -Real.log (α - 2) := by rwa [abs_of_neg hlog_a2_neg] at habs_gt200
    exact ((div_le_div₀ (by positivity) (by linarith : -Real.log (α - 2) + Real.log 16 ≤
      3 * -Real.log (α - 2)) (by norm_num) Real.pi_gt_three.le).trans_eq' (by ring)).trans_eq
      (by ring)
  have hlog_u_le : Real.log u ≤ 2 * |Real.log (α - 2)| := by
    have hu_le_2abs : u ≤ 2 * |Real.log (α - 2)| :=
      (mul_le_mul hL_le_abs (by linarith [(abs_le.mp hε_half).2] : 1 + ε ≤ 2)
        (by linarith [(abs_le.mp hε_half).1]) (abs_nonneg _)).trans_eq' hu_eq.symm |>.trans_eq
        (by ring)
    linarith [Real.log_le_sub_one_of_pos hu_pos]
  have hquartic : (α - 2) * |Real.log (α - 2)| ^ 4 < 256 := by
    set y : ℝ := (α - 2) ^ (1 / 4 : ℝ)
    have hy_pos : 0 < y := Real.rpow_pos_of_pos hα2_pos _
    have hy_le1 : y ≤ 1 := Real.rpow_le_one hα2_pos.le ha2_lt1.le (by norm_num)
    have hlog_y : Real.log y = (1 / 4 : ℝ) * Real.log (α - 2) := by
      dsimp only [y]; rw [Real.log_rpow hα2_pos, mul_comm]
    have hy_abs := Real.abs_log_mul_self_lt y hy_pos hy_le1
    rw [abs_mul, hlog_y, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
      abs_of_pos hy_pos] at hy_abs
    have hpow4 : (|Real.log (α - 2)| * y) ^ 4 < 4 ^ 4 :=
      pow_lt_pow_left₀ (by linarith) (mul_nonneg (abs_nonneg _) hy_pos.le) (by norm_num)
    have hy4 : y ^ 4 = α - 2 := by
      dsimp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hα2_pos.le]; norm_num
    rw [mul_pow, hy4] at hpow4; linarith
  have hquad : (α - 2) * |Real.log (α - 2)| ^ 2 ≤ 1 / 100 := by
    have hsq200 : (200 : ℝ) ^ 2 ≤ |Real.log (α - 2)| ^ 2 :=
      pow_le_pow_left₀ (by norm_num) habs_gt200.le 2
    have hmul : (α - 2) * |Real.log (α - 2)| ^ 2 * (200 : ℝ) ^ 2 ≤
        (α - 2) * |Real.log (α - 2)| ^ 4 :=
      (mul_le_mul_of_nonneg_left hsq200 (by positivity)).trans_eq (by ring)
    linarith
  have hη_le : η ≤ 1 / |Real.log (α - 2)| := by
    have h1 : η ≤ 2 * ((α - 2) * |Real.log (α - 2)|) :=
      (mul_le_mul_of_nonneg_left hlog_u_le hα2_pos.le).trans_eq (by ring)
    have habs_ne : |Real.log (α - 2)| ≠ 0 := by positivity
    rw [show 2 * ((α - 2) * |Real.log (α - 2)|) =
      2 * ((α - 2) * |Real.log (α - 2)| ^ 2) / |Real.log (α - 2)| by field_simp [habs_ne]] at h1
    exact h1.trans (div_le_div_of_nonneg_right (by linarith) (abs_nonneg _))
  have hη_le_half : η ≤ 1 / 2 :=
    hη_le.trans ((one_div_le_one_div_of_le (by norm_num) habs_gt200.le).trans (by norm_num))
  have hexp_η_bd : |Real.exp η - 1| ≤ 2 * (Real.log |Real.log (α - 2)| / |Real.log (α - 2)|) := by
    have h2 : Real.exp η - 1 ≤ 2 * η := by
      have hinv := Real.add_one_le_exp (-η); have hpos : 0 < 1 - η := by linarith
      have hexp_le : Real.exp η ≤ 1 / (1 - η) := by
        rw [Real.exp_neg] at hinv; rw [le_div_iff₀ hpos]
        exact (mul_le_mul_of_nonneg_left (by linarith)
          (Real.exp_pos η).le).trans_eq (mul_inv_cancel₀ (Real.exp_pos η).ne')
      have hdiv : 1 / (1 - η) - 1 ≤ 2 * η := by
        rw [sub_le_iff_le_add, div_le_iff₀ hpos]
        linarith [mul_nonneg hη_nn (by linarith : 0 ≤ 1 - 2 * η)]
      linarith
    have hinv_le := div_le_div_of_nonneg_right hlog_log (abs_nonneg (Real.log (α - 2)))
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hη_nn))]; linarith
  have hc_decomp : c / ((1 / Real.pi ^ 2) * Real.log ((α - 2) / 16) ^ 2) - 1 =
      (2 * ε + ε ^ 2) + (1 + ε) ^ 2 * (Real.exp η - 1) := by
    have hc_eq : c = u ^ α := by
      dsimp only [u]; rw [← Real.rpow_mul hc_pos.le,
        one_div_mul_cancel (by linarith [hα2] : α ≠ 0), Real.rpow_one]
    have hu_α : u ^ α = u ^ 2 * Real.exp η := by
      rw [show u ^ α = u ^ ((2 : ℝ) + (α - 2)) by congr 1; ring,
        Real.rpow_add hu_pos 2 (α - 2), Real.rpow_two, Real.rpow_def_of_pos hu_pos,
        mul_comm (Real.log u) (α - 2)]
    have hL2_ne : L_target ^ 2 ≠ 0 := (pow_pos hL_pos 2).ne'
    have hL_sq : L_target ^ 2 = (1 / Real.pi ^ 2) * Real.log ((α - 2) / 16) ^ 2 := by
      dsimp only [L_target]; ring
    rw [hc_eq, hu_α, hu_eq, ← hL_sq]
    have hnum : (L_target * (1 + ε)) ^ 2 * Real.exp η / L_target ^ 2 =
        (1 + ε) ^ 2 * Real.exp η := by field_simp [hL2_ne]
    rw [hnum]; ring
  rw [hc_decomp]
  have htri : |(2 * ε + ε ^ 2) + (1 + ε) ^ 2 * (Real.exp η - 1)| ≤
      2 * |ε| + |ε| ^ 2 + |1 + ε| ^ 2 * |Real.exp η - 1| := by
    have h1 := abs_add_le (2 * ε + ε ^ 2) ((1 + ε) ^ 2 * (Real.exp η - 1))
    have h2 := abs_add_le (2 * ε) (ε ^ 2)
    rw [abs_mul, abs_two, abs_pow] at h2; rw [abs_mul, abs_pow] at h1; linarith
  have hε_sq : |ε| ^ 2 ≤ (1 / 2 : ℝ) * |ε| :=
    (sq _).trans_le (mul_le_mul_of_nonneg_right hε_half (abs_nonneg _))
  have h1ε_sq : |1 + ε| ^ 2 ≤ (9 / 4 : ℝ) := by
    have h := pow_le_pow_left₀ (abs_nonneg _) h1ε_le 2; norm_num at h ⊢; linarith
  have hprod_bd : |1 + ε| ^ 2 * |Real.exp η - 1| ≤
      (9 / 2 : ℝ) * (Real.log |Real.log (α - 2)| / |Real.log (α - 2)|) :=
    (mul_le_mul h1ε_sq hexp_η_bd (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  set R_bd : ℝ := Real.log |Real.log (α - 2)| / |Real.log (α - 2)|
  have hR_nn : 0 ≤ R_bd := by positivity
  change |ε| ≤ 9 * R_bd at hratio; linarith

/-- **Equations (C.8) and (C.9) (`\label{c-vs-alpha}`, `GreenFunction.tex` L974–992)**: for any
subcritical root family $c(\alpha) \in (0, c_\alpha)$ with $a(\alpha) \le 1/2$ and
$I(a(\alpha), b(\alpha)) = 0$ near $\alpha = 2^+$:
1. $b(\alpha) \to +\infty$ and $c(\alpha) \to +\infty$ as $\alpha \to 2^+$;
2. $2\ln(c^{1/\alpha}) - \pi\sin(\pi/\alpha)c^{1/\alpha} -
   \ln\!\left(\frac{\cos(\pi/\alpha)}{4\pi\sin^3(\pi/\alpha)}\right) = O(c^{-2/\alpha})$
   (Eq. C.8);
3. $\frac{c^{1/\alpha}}{-\frac{1}{\pi}\ln((\alpha - 2)/16)} - 1 =
   O\!\left(\frac{\ln|\ln(\alpha - 2)|}{|\ln(\alpha - 2)|}\right)$;
4. $\frac{c}{\frac{1}{\pi^2}\ln^2((\alpha - 2)/16)} - 1 =
   O\!\left(\frac{\ln|\ln(\alpha - 2)|}{|\ln(\alpha - 2)|}\right)$ (Eq. C.9). -/
theorem appendix_c_eq_C8_C9_asymptotic (c : ℝ → ℝ)
    (hc_ev : ∀ᶠ α in 𝓝[>] (2 : ℝ),
      c α ∈ Set.Ioo 0 (criticalSpeed α) ∧
      appendixCParamA (c α) α ≤ 1 / 2 ∧
      appendixCIntegral (appendixCParamA (c α) α) (appendixCParamB (c α) α) = 0) :
    Tendsto (fun α : ℝ ↦ appendixCParamB (c α) α) (𝓝[>] 2) atTop ∧
    Tendsto c (𝓝[>] 2) atTop ∧
    (fun α : ℝ ↦
      2 * Real.log ((c α) ^ (1 / α)) - Real.pi * Real.sin (Real.pi / α) * (c α) ^ (1 / α) -
        Real.log (Real.cos (Real.pi / α) / (4 * Real.pi * Real.sin (Real.pi / α) ^ 3)))
      =O[𝓝[>] (2 : ℝ)] (fun α : ℝ ↦ (c α) ^ (-2 / α)) ∧
    (fun α : ℝ ↦ (c α) ^ (1 / α) / (-(1 / Real.pi) * Real.log ((α - 2) / 16)) - 1)
      =O[𝓝[>] (2 : ℝ)] (fun α : ℝ ↦ Real.log |Real.log (α - 2)| / |Real.log (α - 2)|) ∧
    (fun α : ℝ ↦ c α / ((1 / Real.pi ^ 2) * Real.log ((α - 2) / 16) ^ 2) - 1)
      =O[𝓝[>] (2 : ℝ)] (fun α : ℝ ↦ Real.log |Real.log (α - 2)| / |Real.log (α - 2)|) := by
  set u : ℝ → ℝ := fun α ↦ (c α) ^ (1 / α)
  set a : ℝ → ℝ := fun α ↦ appendixCParamA (c α) α
  set b : ℝ → ℝ := fun α ↦ appendixCParamB (c α) α
  have hIoo23 : ∀ᶠ α : ℝ in 𝓝[>] 2, α ∈ Set.Ioo (2 : ℝ) 3 := by
    filter_upwards [self_mem_nhdsWithin,
      tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.continuousAt.tendsto)
        (Iio_mem_nhds (by norm_num : (2 : ℝ) < 3))] with α h2 h3; exact ⟨h2, h3⟩
  have hparams_ev : ∀ᶠ α : ℝ in 𝓝[>] 2,
      0 < c α ∧ 0 < u α ∧ 0 < a α ∧ a α ≤ 1 / 2 ∧ 0 < b α ∧ appendixCIntegral (a α) (b α) = 0 := by
    filter_upwards [hc_ev, hIoo23] with α ⟨hc, ha12, hroot⟩ hα
    have hab := (appendixCParams_subcritical_bounds hα.1).1 (c α) hc
    exact ⟨hc.1, Real.rpow_pos_of_pos hc.1 _, hab.1, ha12, hab.2.2, hroot⟩
  have hb_atTop : Tendsto b (𝓝[>] 2) atTop := by
    rw [tendsto_atTop]; intro B
    set B₁ : ℝ := max 1 B; have hB₁_pos : 0 < B₁ := by positivity
    have hcosh_pos : 0 < Real.cosh (Real.pi * B₁) := Real.cosh_pos _
    set δ : ℝ := 1 / (64 * B₁ * Real.cosh (Real.pi * B₁))
    have hcos_tend : Tendsto (fun α : ℝ ↦ Real.cos (Real.pi / α)) (𝓝[>] 2) (𝓝 0) := by
      have hdiv : Tendsto (fun α : ℝ ↦ Real.pi / α) (𝓝[>] 2) (𝓝 (Real.pi / 2)) :=
        tendsto_nhdsWithin_of_tendsto_nhds
          ((continuousAt_const.div continuousAt_id two_ne_zero).tendsto)
      have hcomp := (Real.continuous_cos.continuousAt.tendsto).comp hdiv
      rw [Real.cos_pi_div_two] at hcomp; exact hcomp
    filter_upwards [hparams_ev, hIoo23, hcos_tend (Iio_mem_nhds (by positivity : 0 < δ))] with
      α ⟨_, _, ha_pos, ha12, hb_pos, hroot⟩ hα hcos_lt
    by_contra! hb_lt
    have hlo := appendixCIntegral_zero_lower_bound hb_pos (hb_lt.le.trans (le_max_right 1 B))
    have hdiff := appendixCIntegral_sub_zero_abs_le (b := b α) ha_pos.le ha12
    have h0_pos : 0 < appendixCIntegral 0 (b α) := lt_of_lt_of_le (by positivity) hlo
    rw [hroot, zero_sub, abs_neg, abs_of_pos h0_pos] at hdiff
    have hsin_ge := sin_pi_div_alpha_ge_half hα.1 hα.2.le
    have hsin_pos : 0 < Real.sin (Real.pi / α) := by linarith
    have hcos_pos : 0 < Real.cos (Real.pi / α) := (cos_pi_div_alpha_bounds hα.1 hα.2.le).1
    have ha_eq : a α = (b α / Real.sin (Real.pi / α)) * Real.cos (Real.pi / α) := by
      dsimp only [a, b]; rw [appendixCParamA_def, appendixCParamB_def]; field_simp [hsin_pos.ne']
    have ha_lt : a α < 2 * B₁ * δ := by
      rw [ha_eq]
      have hdiv_le : b α / Real.sin (Real.pi / α) ≤ 2 * B₁ :=
        (div_le_iff₀ hsin_pos).mpr
          ((by linarith [le_max_right (1 : ℝ) B] : b α ≤ 2 * B₁ * (1 / 2)).trans
            (mul_le_mul_of_nonneg_left hsin_ge (by positivity)))
      exact (mul_le_mul_of_nonneg_right hdiv_le hcos_pos.le).trans_lt
        (mul_lt_mul_of_pos_left hcos_lt (by positivity))
    have h64a_lt : 64 * a α < 2 / Real.cosh (Real.pi * B₁) :=
      (mul_lt_mul_of_pos_left ha_lt (by norm_num : (0 : ℝ) < 64)).trans_eq
        (by dsimp only [δ]; field_simp [hB₁_pos.ne', hcosh_pos.ne'])
    linarith
  have hu_atTop : Tendsto u (𝓝[>] 2) atTop := by
    rw [tendsto_atTop]; intro M
    filter_upwards [hb_atTop (Ici_mem_atTop (max 0 M)), hparams_ev] with
      α hbM ⟨_, hu_pos, _, _, _, _⟩
    have hb_le_u : b α ≤ u α := by
      dsimp only [b, u]; rw [appendixCParamB_def]
      exact mul_le_of_le_one_right hu_pos.le (Real.sin_le_one _)
    exact (le_max_right 0 M).trans ((mem_Ici.mp hbM).trans hb_le_u)
  have hc_atTop : Tendsto c (𝓝[>] 2) atTop := by
    rw [tendsto_atTop]; intro M
    filter_upwards [hu_atTop (Ici_mem_atTop (max 1 M)), hIoo23, hparams_ev] with
      α huM hα ⟨hc_pos, _, _, _, _, _⟩
    have hu1 : 1 ≤ u α := (le_max_left 1 M).trans (mem_Ici.mp huM)
    have hc_eq : c α = (u α) ^ α := by
      dsimp only [u]; rw [← Real.rpow_mul hc_pos.le,
        one_div_mul_cancel (by linarith [hα.1] : α ≠ 0), Real.rpow_one]
    exact (le_max_right 1 M).trans
      ((mem_Ici.mp huM).trans (hc_eq ▸ Real.self_le_rpow_of_one_le hu1 (by linarith [hα.1])))
  obtain ⟨B₀, C₀, hB₀, hC₀, hsingle⟩ := appendixCIntegral_single_root_asymptotic
  have hlog_eq_ev : ∀ᶠ α : ℝ in 𝓝[>] 2,
      α ∈ Set.Ioo (2 : ℝ) 3 ∧ 0 < c α ∧ 0 < u α ∧ 0 < b α ∧
      |2 * Real.log (u α) - Real.pi * Real.sin (Real.pi / α) * u α -
        Real.log (Real.cos (Real.pi / α) / (4 * Real.pi * Real.sin (Real.pi / α) ^ 3))| ≤
        (C₀ / (2 * Real.pi)) / (b α) ^ 2 := by
    filter_upwards [hparams_ev, hIoo23, hb_atTop (Ici_mem_atTop (max B₀ (C₀ / Real.pi + 1)))] with
      α ⟨hc_pos, hu_pos, ha_pos, ha12, hb_pos, hroot⟩ hα hbB₀
    have hb_ge : max B₀ (C₀ / Real.pi + 1) ≤ b α := mem_Ici.mp hbB₀
    have hB₀_le : B₀ ≤ b α := (le_max_left _ _).trans hb_ge
    have hC₀_le : C₀ / Real.pi + 1 ≤ b α := (le_max_right _ _).trans hb_ge
    have hpt := hsingle (a α) (b α) ⟨ha_pos.le, ha12⟩ hB₀_le hroot
    set L : ℝ := 4 * Real.pi * (b α) ^ 3 * Real.exp (-Real.pi * b α)
    have hL_pos : 0 < L := by positivity
    set r : ℝ := a α / L - 1
    have har : a α = L * (1 + r) := by dsimp only [r]; field_simp [hL_pos.ne']; ring
    have hr_abs : |r| ≤ (C₀ / (4 * Real.pi)) / (b α) ^ 2 := by
      have hr_eq : |r| = |a α - L| / L := by
        dsimp only [r]
        rw [show a α / L - 1 = (a α - L) / L by field_simp [hL_pos.ne'], abs_div, abs_of_pos hL_pos]
      have hexp_ne : Real.exp (-Real.pi * b α) ≠ 0 := (Real.exp_pos _).ne'
      exact hr_eq ▸ (div_le_div_of_nonneg_right hpt hL_pos.le).trans_eq
        (by dsimp only [L]; field_simp [Real.pi_ne_zero, hb_pos.ne', hexp_ne])
    have hr_half : |r| ≤ 1 / 2 := by
      have hb_ge1 : 1 ≤ b α := hB₀.trans hB₀_le
      have hb2_ge : C₀ / Real.pi + 1 ≤ (b α) ^ 2 := by
        linarith [le_mul_of_one_le_right hb_pos.le hb_ge1, sq (b α)]
      have hC_bd : (C₀ / (4 * Real.pi)) / (b α) ^ 2 ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]
        linarith [show C₀ / (4 * Real.pi) ≤ (1 / 4) * (C₀ / Real.pi + 1) by ring_nf; linarith]
      linarith
    have hlog_r : |Real.log (1 + r)| ≤ (C₀ / (2 * Real.pi)) / (b α) ^ 2 :=
      (abs_log_one_add_le_two_mul hr_half).trans
        ((mul_le_mul_of_nonneg_left hr_abs (by norm_num)).trans_eq (by ring))
    have hsin_pos : 0 < Real.sin (Real.pi / α) := by
      linarith [sin_pi_div_alpha_ge_half hα.1 hα.2.le]
    have hcos_pos : 0 < Real.cos (Real.pi / α) := (cos_pi_div_alpha_bounds hα.1 hα.2.le).1
    have h1r_pos : 0 < 1 + r := by linarith [(abs_le.mp hr_half).1]
    have hlog_eq :
        2 * Real.log (u α) - Real.pi * Real.sin (Real.pi / α) * u α -
          Real.log (Real.cos (Real.pi / α) / (4 * Real.pi * Real.sin (Real.pi / α) ^ 3)) =
        -Real.log (1 + r) := by
      have ha_log : Real.log (a α) = Real.log (u α) + Real.log (Real.cos (Real.pi / α)) := by
        dsimp only [a, u]; rw [appendixCParamA_def, Real.log_mul hu_pos.ne' hcos_pos.ne']
      have hL_log : Real.log L =
          Real.log (4 * Real.pi) + 3 * Real.log (u α) + 3 * Real.log (Real.sin (Real.pi / α)) -
            Real.pi * Real.sin (Real.pi / α) * u α := by
        have hb_eq : b α = u α * Real.sin (Real.pi / α) := by
          dsimp only [b, u]; rw [appendixCParamB_def]
        dsimp only [L]
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
          Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat, hb_eq,
          Real.log_mul hu_pos.ne' hsin_pos.ne']; ring
      have hquot_log :
          Real.log (Real.cos (Real.pi / α) / (4 * Real.pi * Real.sin (Real.pi / α) ^ 3)) =
            Real.log (Real.cos (Real.pi / α)) -
              (Real.log (4 * Real.pi) + 3 * Real.log (Real.sin (Real.pi / α))) := by
        rw [Real.log_div hcos_pos.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Nat.cast_ofNat]
      rw [har, Real.log_mul hL_pos.ne' h1r_pos.ne', hL_log] at ha_log; rw [hquot_log]; linarith
    refine ⟨hα, hc_pos, hu_pos, hb_pos, ?_⟩; rwa [hlog_eq, abs_neg]
  have hratio_ev : ∀ᶠ α : ℝ in 𝓝[>] 2,
      α ∈ Set.Ioo (2 : ℝ) 3 ∧ 0 < c α ∧ 0 < u α ∧
      |u α / (-(1 / Real.pi) * Real.log ((α - 2) / 16)) - 1| ≤
        9 * (Real.log |Real.log (α - 2)| / |Real.log (α - 2)|) ∧
      1 ≤ Real.log |Real.log (α - 2)| ∧ 200 < |Real.log (α - 2)| := by
    have hlog_atBot : Tendsto (fun α : ℝ ↦ Real.log (α - 2)) (𝓝[>] 2) atBot := by
      refine Real.tendsto_log_nhdsGT_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
      · have hcont : ContinuousWithinAt (fun α : ℝ ↦ α - 2) (Set.Ioi 2) 2 :=
          continuousWithinAt_id.sub continuousWithinAt_const
        simpa [ContinuousWithinAt, sub_self] using hcont
      · filter_upwards [self_mem_nhdsWithin] with α (hα : 2 < α); exact sub_pos.mpr hα
    have hlog_abs_log_pos : ∀ᶠ α : ℝ in 𝓝[>] 2, 1 ≤ Real.log |Real.log (α - 2)| := by
      filter_upwards
        [(tendsto_abs_atBot_atTop.comp hlog_atBot) (Ici_mem_atTop (Real.exp 1))] with α hα
      exact (Real.log_exp 1).symm ▸ Real.log_le_log (Real.exp_pos 1) (mem_Ici.mp hα)
    filter_upwards [hlog_eq_ev, hb_atTop (Ici_mem_atTop (max 1 (C₀ / (2 * Real.pi) + 1))),
      hu_atTop (Ici_mem_atTop 64), hlog_atBot (Iio_mem_atBot (-200)), hlog_abs_log_pos] with
      α ⟨hα, hc_pos, hu_pos, hb_pos, hlog_bd⟩ hb_ge hu64 hlog_neg hlog_log
    have hsq_ge : C₀ / (2 * Real.pi) ≤ (b α) ^ 2 := by
      have hb1 : 1 ≤ b α := (le_max_left _ _).trans (mem_Ici.mp hb_ge)
      have hC : C₀ / (2 * Real.pi) + 1 ≤ b α := (le_max_right _ _).trans (mem_Ici.mp hb_ge)
      linarith [le_mul_of_one_le_right hb_pos.le hb1, sq (b α)]
    have hlog_neg' : Real.log (α - 2) < -200 := mem_Iio.mp hlog_neg
    have habs_gt200 : 200 < |Real.log (α - 2)| := by rw [abs_of_neg (by linarith)]; linarith
    exact ⟨hα, hc_pos, hu_pos,
      u_pointwise_ratio_bound hα.1 hα.2.le hu_pos (mem_Ici.mp hu64) hb_pos hC₀ hsq_ge hlog_bd
        hlog_neg' hlog_log, hlog_log, habs_gt200⟩
  refine ⟨hb_atTop, hc_atTop, ?_, ?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound (2 * C₀ / Real.pi) ?_
    filter_upwards [hlog_eq_ev] with α ⟨hα, hc_pos, hu_pos, hb_pos, hlog_bd⟩
    have hc_neg2_eq : (c α) ^ (-2 / α) = (u α) ^ (-2 : ℝ) := by
      dsimp only [u]; rw [← Real.rpow_mul hc_pos.le]; congr 1; ring
    have hb_ge_sin : (1 / 2 : ℝ) * u α ≤ b α := by
      have hsin_ge := sin_pi_div_alpha_ge_half hα.1 hα.2.le
      dsimp only [b, u]; rw [appendixCParamB_def]
      linarith [mul_le_mul_of_nonneg_left hsin_ge hu_pos.le]
    have hu_inv2_bd : 1 / (b α) ^ 2 ≤ 4 * (u α) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hu_pos.le, Real.rpow_two, ← one_div]
      have h1 : (1 / 4 : ℝ) * (u α) ^ 2 ≤ (b α) ^ 2 :=
        (pow_le_pow_left₀ (by positivity) hb_ge_sin 2).trans_eq' (by ring)
      exact (one_div_le_one_div_of_le (by positivity) h1).trans_eq (by ring)
    rw [hc_neg2_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
    exact (hlog_bd.trans_eq (by ring : (C₀ / (2 * Real.pi)) / (b α) ^ 2 =
      (C₀ / (2 * Real.pi)) * (1 / (b α) ^ 2))).trans
      ((mul_le_mul_of_nonneg_left hu_inv2_bd (by positivity)).trans_eq (by ring))
  · refine Asymptotics.IsBigO.of_bound 9 ?_
    filter_upwards [hratio_ev] with α ⟨_, _, _, hratio, hlog_log, habs_gt200⟩
    have hpos : 0 < Real.log |Real.log (α - 2)| / |Real.log (α - 2)| := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos]; exact hratio
  · refine Asymptotics.IsBigO.of_bound 36 ?_
    filter_upwards [hratio_ev, hu_atTop (Ici_mem_atTop 1)] with
      α ⟨hα, hc_pos, _, hratio, hlog_log, habs_gt200⟩ hu1_mem
    have hpos : 0 < Real.log |Real.log (α - 2)| / |Real.log (α - 2)| := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos]
    exact c_pointwise_C9_bound hα.1 hα.2.le hc_pos (mem_Ici.mp hu1_mem) hratio hlog_log habs_gt200

/-- Unconditional non-vacuity witness instantiating `appendix_c_eq_C8_C9_asymptotic` on a
subcritical zero branch $c(\alpha) \in (0, c_\alpha)$ near $\alpha = 2^+$. -/
theorem witness_appendix_c_eq_C8_C9_asymptotic :
    ∃ c : ℝ → ℝ,
      (∀ᶠ α in 𝓝[>] (2 : ℝ),
        c α ∈ Set.Ioo 0 (criticalSpeed α) ∧
        appendixCParamA (c α) α ≤ 1 / 2 ∧
        appendixCIntegral (appendixCParamA (c α) α) (appendixCParamB (c α) α) = 0) ∧
      Tendsto (fun α : ℝ ↦ appendixCParamB (c α) α) (𝓝[>] 2) atTop ∧
      Tendsto c (𝓝[>] 2) atTop ∧
      (fun α : ℝ ↦
        2 * Real.log ((c α) ^ (1 / α)) - Real.pi * Real.sin (Real.pi / α) * (c α) ^ (1 / α) -
          Real.log (Real.cos (Real.pi / α) / (4 * Real.pi * Real.sin (Real.pi / α) ^ 3)))
        =O[𝓝[>] (2 : ℝ)] (fun α : ℝ ↦ (c α) ^ (-2 / α)) ∧
      (fun α : ℝ ↦ (c α) ^ (1 / α) / (-(1 / Real.pi) * Real.log ((α - 2) / 16)) - 1)
        =O[𝓝[>] (2 : ℝ)] (fun α : ℝ ↦ Real.log |Real.log (α - 2)| / |Real.log (α - 2)|) ∧
      (fun α : ℝ ↦ c α / ((1 / Real.pi ^ 2) * Real.log ((α - 2) / 16) ^ 2) - 1)
        =O[𝓝[>] (2 : ℝ)] (fun α : ℝ ↦ Real.log |Real.log (α - 2)| / |Real.log (α - 2)|) := by
  classical
  obtain ⟨α₀, hα₀, hroots⟩ := appendix_c_exists_subcritical_root_near_two
  let c : ℝ → ℝ := fun α ↦ if h : α ∈ Set.Ioo 2 α₀ then Classical.choose (hroots α h) else 0
  have hc_ev : ∀ᶠ α in 𝓝[>] (2 : ℝ),
      c α ∈ Set.Ioo 0 (criticalSpeed α) ∧
      appendixCParamA (c α) α ≤ 1 / 2 ∧
      appendixCIntegral (appendixCParamA (c α) α) (appendixCParamB (c α) α) = 0 := by
    filter_upwards [self_mem_nhdsWithin,
      tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.continuousAt.tendsto)
        (Iio_mem_nhds hα₀.1)] with α h2 hα₀_lt
    have hmem : α ∈ Set.Ioo 2 α₀ := ⟨h2, hα₀_lt⟩
    have hspec := Classical.choose_spec (hroots α hmem)
    rw [show c α = Classical.choose (hroots α hmem) by simp only [c, hmem, ↓reduceDIte]]
    exact ⟨hspec.1, hspec.2.1.2.le, hspec.2.2⟩
  exact ⟨c, hc_ev, appendix_c_eq_C8_C9_asymptotic c hc_ev⟩

end Papers.arxiv_2101_02269
