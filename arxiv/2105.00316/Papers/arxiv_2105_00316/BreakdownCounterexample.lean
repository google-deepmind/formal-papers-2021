module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Chakraborty, Debolina Paul,
   Swagatam Das, "t-Entropy: A New Measure of Uncertainty with Some Applications",
   arXiv:2105.00316 (v2), https://arxiv.org/abs/2105.00316. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00316.Defs
public import Papers.arxiv_2105_00316.Convexity
public import Papers.arxiv_2105_00316.DivergenceAndEstimator
public import Papers.arxiv_2105_00316.BreakdownPoint

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Counterexample to Literal Assumption `A3` in Theorem 2

Formal discrepancy witness for `main.tex:825` of Saptarshi Chakraborty, Debolina Paul, and
Swagatam Das, *"t-Entropy: A New Measure of Uncertainty with Some Applications"*
(`arXiv:2105.00316v2`), proved under standard Lean axioms.

## Main declaration

- `breakdown_literal_A3_counterexample`: exhibits an identifiable continuous parametric family
  `f : ℝ → ℝ → ℝ` on `(ℝ, volume)`, a model `g = f 0`, and a contaminating sequence
  `k : ℕ → ℝ → ℝ` satisfying literal assumptions `A1`–`A3` (`∫ min f_{θ_n} k_n → 0` in `A3`),
  for which global minimizers `θ_n` of the contaminated $t$-divergence objective exist on
  `Θ = ℝ` and satisfy `|θ_n n - 0| → ∞` for every `ε ∈ (0, 1 / 2)`.

## Formalization notes

- `main.tex:825` misprints assumption `A3` as $\int \min\{f_{\theta_n}, k_n\} \to 0$ instead of
  Park–Basu's $\int \min\{g, f_{\theta_n}\} \to 0$ (`A3'`, used in `main.tex:840,848`).
  See `BreakdownPoint.lean` (`tEstimator_breakdown_point_ge_half`) for Theorem 2 under `A3'`.
-/

public section

noncomputable section

open scoped BigOperators Topology
open Filter MeasureTheory Real Set

namespace Papers.arxiv_2105_00316

section Counterexample

private def counterAlpha (θ : ℝ) : ℝ := |θ| / (2 * (1 + θ ^ 2))

private def counterFam (θ x : ℝ) : ℝ :=
  (1 - counterAlpha θ) * tentDensity x + counterAlpha θ * tentDensity (x - θ)

private def counterContam (n : ℕ) (x : ℝ) : ℝ := tentDensity (x - (n : ℝ))

private lemma counterAlpha_nonneg (θ : ℝ) : 0 ≤ counterAlpha θ := by
  dsimp [counterAlpha]; positivity

private lemma counterAlpha_le_quarter (θ : ℝ) : counterAlpha θ ≤ 1 / 4 := by
  dsimp [counterAlpha]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_abs θ, sq_nonneg (|θ| - 1)]

private lemma counterFam_nonneg (θ x : ℝ) : 0 ≤ counterFam θ x := by
  dsimp [counterFam]
  exact add_nonneg
    (mul_nonneg (by linarith [counterAlpha_le_quarter θ]) (tentDensity_nonneg x))
    (mul_nonneg (counterAlpha_nonneg θ) (tentDensity_nonneg (x - θ)))

private lemma counterFam_continuous (θ : ℝ) : Continuous (counterFam θ) := by
  rw [show counterFam θ = fun x : ℝ ↦
      (1 - counterAlpha θ) * tentDensity x + counterAlpha θ * tentDensity (x - θ) from rfl]
  exact (continuous_const.mul tentDensity_continuous).add
    (continuous_const.mul (tentDensity_continuous.comp (continuous_id.sub continuous_const)))

private lemma counterFam_integrable (θ : ℝ) : Integrable (counterFam θ) volume :=
  (tentDensity_integrable.const_mul _).add ((tentDensity_shift_integrable θ).const_mul _)

private lemma counterFam_integral_one (θ : ℝ) : ∫ x, counterFam θ x ∂volume = 1 := by
  dsimp [counterFam]
  rw [integral_add (tentDensity_integrable.const_mul _)
      ((tentDensity_shift_integrable θ).const_mul _),
    integral_const_mul, integral_const_mul, tentDensity_integral_one,
    tentDensity_shift_integral_one]
  ring

private lemma counterFam_eq_zero_of_abs_sub {θ x : ℝ} (h1 : 1 ≤ |x|) (h2 : 1 ≤ |x - θ|) :
    counterFam θ x = 0 := by
  dsimp [counterFam]
  rw [tentDensity_eq_zero_of_one_le_abs h1, tentDensity_eq_zero_of_one_le_abs h2]
  simp

private lemma counterFam_identifiable (θ₁ θ₂ : ℝ)
    (hae : counterFam θ₁ =ᵐ[volume] counterFam θ₂) : θ₁ = θ₂ := by
  have heq : counterFam θ₁ = counterFam θ₂ :=
    ((counterFam_continuous θ₁).ae_eq_iff_eq volume (counterFam_continuous θ₂)).mp hae
  have hpos_right : ∀ {θ : ℝ}, 0 < θ →
      ∃ x : ℝ, max 1 θ < x ∧ x < θ + 1 ∧ 0 < counterFam θ x := by
    intro θ hθ
    have hmax : max 1 θ < θ + 1 := max_lt (by linarith) (by linarith)
    let x : ℝ := (max 1 θ + (θ + 1)) / 2
    have hx1 : max 1 θ < x := by dsimp [x]; linarith
    have hx2 : x < θ + 1 := by dsimp [x]; linarith
    have hx_gt : θ < x := lt_of_le_of_lt (le_max_right 1 θ) hx1
    have ht_pos : 0 < tentDensity (x - θ) :=
      tentDensity_pos_of_abs_lt_one (abs_lt.mpr ⟨by linarith, by linarith⟩)
    have hα_pos : 0 < counterAlpha θ := by
      dsimp [counterAlpha]; exact div_pos (abs_pos.mpr hθ.ne') (by positivity)
    refine ⟨x, hx1, hx2, ?_⟩
    dsimp [counterFam]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (by linarith [counterAlpha_le_quarter θ]) (tentDensity_nonneg x))
      (mul_pos hα_pos ht_pos)
  have hpos_left : ∀ {θ : ℝ}, θ < 0 →
      ∃ x : ℝ, θ - 1 < x ∧ x < min (-1) θ ∧ 0 < counterFam θ x := by
    intro θ hθ
    have hmin : θ - 1 < min (-1) θ := lt_min (by linarith) (by linarith)
    let x : ℝ := (θ - 1 + min (-1) θ) / 2
    have hx1 : θ - 1 < x := by dsimp [x]; linarith
    have hx2 : x < min (-1) θ := by dsimp [x]; linarith
    have hx_lt : x < θ := lt_of_lt_of_le hx2 (min_le_right (-1) θ)
    have ht_pos : 0 < tentDensity (x - θ) :=
      tentDensity_pos_of_abs_lt_one (abs_lt.mpr ⟨by linarith, by linarith⟩)
    have hα_pos : 0 < counterAlpha θ := by
      dsimp [counterAlpha]; exact div_pos (abs_pos.mpr hθ.ne) (by positivity)
    refine ⟨x, hx1, hx2, ?_⟩
    dsimp [counterFam]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (by linarith [counterAlpha_le_quarter θ]) (tentDensity_nonneg x))
      (mul_pos hα_pos ht_pos)
  rcases lt_trichotomy θ₁ 0 with h1n | rfl | h1p
  · rcases lt_trichotomy θ₂ 0 with h2n | rfl | h2p
    · by_contra hne
      wlog hlt : θ₁ < θ₂ generalizing θ₁ θ₂
      · exact this θ₂ θ₁ hae.symm heq.symm h2n h1n (Ne.symm hne)
          (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
      have hub : θ₁ - 1 < min (min (θ₂ - 1) (-1)) (θ₁ + 1) :=
        lt_min (lt_min (by linarith) (by linarith)) (by linarith)
      let y : ℝ := (θ₁ - 1 + min (min (θ₂ - 1) (-1)) (θ₁ + 1)) / 2
      have hy_gt : θ₁ - 1 < y := by dsimp [y]; linarith
      have hy_lt : y < min (min (θ₂ - 1) (-1)) (θ₁ + 1) := by dsimp [y]; linarith
      have hy_lt12 : y < min (θ₂ - 1) (-1) := lt_of_lt_of_le hy_lt (min_le_left _ _)
      have hy_lt_θ2 : y < θ₂ - 1 := lt_of_lt_of_le hy_lt12 (min_le_left _ _)
      have hy_lt_m1 : y < -1 := lt_of_lt_of_le hy_lt12 (min_le_right _ _)
      have hy_lt_θ1 : y < θ₁ + 1 := lt_of_lt_of_le hy_lt (min_le_right _ _)
      have hpos_y : 0 < counterFam θ₁ y := by
        have hα1 : 0 < counterAlpha θ₁ := by
          dsimp [counterAlpha]; exact div_pos (abs_pos.mpr h1n.ne) (by positivity)
        have ht1 : 0 < tentDensity (y - θ₁) :=
          tentDensity_pos_of_abs_lt_one (abs_lt.mpr ⟨by linarith, by linarith⟩)
        dsimp [counterFam]
        exact add_pos_of_nonneg_of_pos
          (mul_nonneg (by linarith [counterAlpha_le_quarter θ₁]) (tentDensity_nonneg y))
          (mul_pos hα1 ht1)
      have hzero_y : counterFam θ₂ y = 0 := counterFam_eq_zero_of_abs_sub
        (by rw [abs_of_neg (by linarith)]; linarith)
        (by rw [abs_of_neg (by linarith)]; linarith)
      have hfy := congrFun heq y
      linarith
    · obtain ⟨x, hx1, hx2, hpos⟩ := hpos_left h1n
      have hx_small : x < -1 := lt_of_lt_of_le hx2 (min_le_left (-1) θ₁)
      have h0 : counterFam 0 x = 0 := counterFam_eq_zero_of_abs_sub
        (by rw [abs_of_neg (by linarith)]; linarith)
        (by simp only [sub_zero]; rw [abs_of_neg (by linarith)]; linarith)
      have hfx := congrFun heq x
      linarith
    · obtain ⟨x, hx1, hx2, hpos⟩ := hpos_left h1n
      have hx_small : x < -1 := lt_of_lt_of_le hx2 (min_le_left (-1) θ₁)
      have h0 : counterFam θ₂ x = 0 := counterFam_eq_zero_of_abs_sub
        (by rw [abs_of_neg (by linarith)]; linarith)
        (by rw [abs_of_neg (by linarith)]; linarith)
      have hfx := congrFun heq x
      linarith
  · rcases lt_trichotomy θ₂ 0 with h2n | rfl | h2p
    · obtain ⟨x, hx1, hx2, hpos⟩ := hpos_left h2n
      have hx_small : x < -1 := lt_of_lt_of_le hx2 (min_le_left (-1) θ₂)
      have h0 : counterFam 0 x = 0 := counterFam_eq_zero_of_abs_sub
        (by rw [abs_of_neg (by linarith)]; linarith)
        (by simp only [sub_zero]; rw [abs_of_neg (by linarith)]; linarith)
      have hfx := congrFun heq x
      linarith
    · rfl
    · obtain ⟨x, hx1, hx2, hpos⟩ := hpos_right h2p
      have hx_big : 1 < x := lt_of_le_of_lt (le_max_left 1 θ₂) hx1
      have h0 : counterFam 0 x = 0 := counterFam_eq_zero_of_abs_sub
        (by rw [abs_of_pos (by linarith)]; linarith)
        (by simp only [sub_zero]; rw [abs_of_pos (by linarith)]; linarith)
      have hfx := congrFun heq x
      linarith
  · rcases lt_trichotomy θ₂ 0 with h2n | rfl | h2p
    · obtain ⟨x, hx1, hx2, hpos⟩ := hpos_right h1p
      have hx_big : 1 < x := lt_of_le_of_lt (le_max_left 1 θ₁) hx1
      have h0 : counterFam θ₂ x = 0 := counterFam_eq_zero_of_abs_sub
        (by rw [abs_of_pos (by linarith)]; linarith)
        (by rw [abs_of_pos (by linarith)]; linarith)
      have hfx := congrFun heq x
      linarith
    · obtain ⟨x, hx1, hx2, hpos⟩ := hpos_right h1p
      have hx_big : 1 < x := lt_of_le_of_lt (le_max_left 1 θ₁) hx1
      have h0 : counterFam 0 x = 0 := counterFam_eq_zero_of_abs_sub
        (by rw [abs_of_pos (by linarith)]; linarith)
        (by simp only [sub_zero]; rw [abs_of_pos (by linarith)]; linarith)
      have hfx := congrFun heq x
      linarith
    · by_contra hne
      wlog hlt : θ₁ < θ₂ generalizing θ₁ θ₂
      · exact this θ₂ θ₁ hae.symm heq.symm h2p h1p (Ne.symm hne)
          (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
      have hlb : max (max 1 (θ₁ + 1)) (θ₂ - 1) < θ₂ + 1 :=
        max_lt (max_lt (by linarith) (by linarith)) (by linarith)
      let y : ℝ := (max (max 1 (θ₁ + 1)) (θ₂ - 1) + (θ₂ + 1)) / 2
      have hy_gt : max (max 1 (θ₁ + 1)) (θ₂ - 1) < y := by dsimp [y]; linarith
      have hy_gt12 : max 1 (θ₁ + 1) < y := lt_of_le_of_lt (le_max_left _ _) hy_gt
      have hy_gt1 : 1 < y := lt_of_le_of_lt (le_max_left _ _) hy_gt12
      have hy_gtθ1 : θ₁ + 1 < y := lt_of_le_of_lt (le_max_right _ _) hy_gt12
      have hy_gtθ2m : θ₂ - 1 < y := lt_of_le_of_lt (le_max_right _ _) hy_gt
      have hy_ltθ2 : y < θ₂ + 1 := by dsimp [y]; linarith
      have hpos_y : 0 < counterFam θ₂ y := by
        have hα2 : 0 < counterAlpha θ₂ := by
          dsimp [counterAlpha]; exact div_pos (abs_pos.mpr h2p.ne') (by positivity)
        have ht2 : 0 < tentDensity (y - θ₂) :=
          tentDensity_pos_of_abs_lt_one (abs_lt.mpr ⟨by linarith, by linarith⟩)
        dsimp [counterFam]
        exact add_pos_of_nonneg_of_pos
          (mul_nonneg (by linarith [counterAlpha_le_quarter θ₂]) (tentDensity_nonneg y))
          (mul_pos hα2 ht2)
      have hzero_y : counterFam θ₁ y = 0 := counterFam_eq_zero_of_abs_sub
        (by rw [abs_of_pos (by linarith)]; linarith)
        (by rw [abs_of_pos (by linarith)]; linarith)
      have hfy := congrFun heq y
      linarith

private lemma integral_min_counterFam_zero {θ : ℝ} {n : ℕ} (hn : |θ| + 2 ≤ (n : ℝ)) :
    ∫ x, min (counterFam θ x) (counterContam n x) ∂volume = 0 := by
  refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [Pi.zero_apply]
  by_cases hkn : 1 ≤ |x - (n : ℝ)|
  · have hk0 : counterContam n x = 0 := tentDensity_eq_zero_of_one_le_abs hkn
    rw [hk0, min_eq_right (counterFam_nonneg θ x)]
  · push Not at hkn
    have hxn : (n : ℝ) - 1 < x := by linarith [(abs_lt.mp hkn).1]
    have hx1 : 1 ≤ |x| := by
      rw [abs_of_pos (by linarith [abs_nonneg θ])]
      linarith [abs_nonneg θ]
    have hxθ : 1 ≤ |x - θ| := by
      have h1 : θ ≤ |θ| := le_abs_self θ
      rw [abs_of_pos (by linarith)]
      linarith
    have hk_nn : 0 ≤ counterContam n x := tentDensity_nonneg _
    rw [counterFam_eq_zero_of_abs_sub hx1 hxθ, min_eq_left hk_nn]

private lemma integral_min_counterFam_le_alpha {θ : ℝ} {n : ℕ} (hn : 2 ≤ n) :
    ∫ x, min (counterFam θ x) (counterContam n x) ∂volume ≤ counterAlpha θ := by
  have hint_min : Integrable (fun x ↦ min (counterFam θ x) (counterContam n x)) volume :=
    (counterFam_integrable θ).inf (tentDensity_shift_integrable n)
  have hae : (fun x ↦ min (counterFam θ x) (counterContam n x)) ≤ᵐ[volume]
      fun x ↦ counterAlpha θ * tentDensity (x - θ) := by
    filter_upwards with x
    by_cases hkn : 1 ≤ |x - (n : ℝ)|
    · rw [show counterContam n x = 0 from tentDensity_eq_zero_of_one_le_abs hkn,
        min_eq_right (counterFam_nonneg θ x)]
      exact mul_nonneg (counterAlpha_nonneg θ) (tentDensity_nonneg _)
    · push Not at hkn
      have hxn : (n : ℝ) - 1 < x := by linarith [(abs_lt.mp hkn).1]
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hx1 : 1 ≤ |x| := by rw [abs_of_pos (by linarith)]; linarith
      have ht0 : tentDensity x = 0 := tentDensity_eq_zero_of_one_le_abs hx1
      have hfam : counterFam θ x = counterAlpha θ * tentDensity (x - θ) := by
        dsimp [counterFam]; rw [ht0, mul_zero, zero_add]
      exact (min_le_left _ _).trans_eq hfam
  have hmono := integral_mono_ae hint_min ((tentDensity_shift_integrable θ).const_mul _) hae
  rw [integral_const_mul, tentDensity_shift_integral_one, mul_one] at hmono
  exact hmono

private lemma counterAlpha_tendsto_zero {s : ℕ → ℝ} (hs : Tendsto (fun n ↦ |s n|) atTop atTop) :
    Tendsto (fun n ↦ counterAlpha (s n)) atTop (𝓝 0) := by
  have hle : ∀ᶠ n in atTop, counterAlpha (s n) ≤ 1 / |s n| := by
    filter_upwards [hs.eventually_ge_atTop 1] with n hn
    dsimp [counterAlpha]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_abs (s n)]
  have h0 : Tendsto (fun n ↦ 1 / |s n|) atTop (𝓝 0) := by
    simp_rw [one_div]; exact tendsto_inv_atTop_zero.comp hs
  exact squeeze_zero' (Eventually.of_forall fun n ↦ counterAlpha_nonneg (s n)) hle h0

private lemma tDivKern_ge_mul_arctan_sub {p q u₀ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hu₀ : 0 < u₀) :
    q * (u₀ * Real.arctan u₀) +
      (Real.arctan u₀ + u₀ / (1 + u₀ ^ 2)) * (p - u₀ * q) ≤ tDivKern p q := by
  set φ : ℝ → ℝ := fun t ↦ t * Real.arctan t
  set φ' : ℝ := Real.arctan u₀ + u₀ / (1 + u₀ ^ 2)
  have hmono : Monotone (fun t : ℝ ↦ Real.arctan t + t / (1 + t ^ 2)) :=
    monotone_of_deriv_nonneg (fun t ↦ (hasDerivAt_mul_arctan_deriv t).differentiableAt)
      fun t ↦ by rw [(hasDerivAt_mul_arctan_deriv t).deriv]; positivity
  have htang : ∀ {u : ℝ}, 0 ≤ u → φ u₀ + φ' * (u - u₀) ≤ φ u := fun {u} hu ↦ by
    have hcont : Continuous φ := continuous_id.mul Real.continuous_arctan
    rcases lt_trichotomy u u₀ with hlt | rfl | hgt
    · obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope φ
        (fun t ↦ Real.arctan t + t / (1 + t ^ 2)) hlt hcont.continuousOn
        fun t _ ↦ hasDerivAt_mul_arctan t
      have hd : Real.arctan ξ + ξ / (1 + ξ ^ 2) ≤ φ' := hmono hξ.2.le
      have hdiff : φ u₀ - φ u = (Real.arctan ξ + ξ / (1 + ξ ^ 2)) * (u₀ - u) := by
        rw [hs, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
      have hpos : 0 < u₀ - u := sub_pos.mpr hlt
      nlinarith
    · simp [φ]
    · obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope φ
        (fun t ↦ Real.arctan t + t / (1 + t ^ 2)) hgt hcont.continuousOn
        fun t _ ↦ hasDerivAt_mul_arctan t
      have hd : φ' ≤ Real.arctan ξ + ξ / (1 + ξ ^ 2) := hmono hξ.1.le
      have hdiff : φ u - φ u₀ = (Real.arctan ξ + ξ / (1 + ξ ^ 2)) * (u - u₀) := by
        rw [hs, div_mul_cancel₀ _ (sub_pos.mpr hgt).ne']
      have hpos : 0 < u - u₀ := sub_pos.mpr hgt
      nlinarith
  rcases hq.eq_or_lt with rfl | hq_pos
  · simp only [zero_mul, tDivKern_zero_right]
    have hbd := (mul_arctan_deriv_mem_Ico hu₀.le).2
    nlinarith [hp]
  · have hmul := mul_le_mul_of_nonneg_left (htang (div_nonneg hp hq_pos.le)) hq_pos.le
    rw [tDivKern_eq_perspective hp hq_pos]
    have heq : q * (u₀ * Real.arctan u₀ + φ' * (p / q - u₀)) =
        q * (u₀ * Real.arctan u₀) + φ' * (p - u₀ * q) := by
      field_simp [hq_pos.ne']
    linarith

private lemma counterFam_disjoint_lower_bound {ε θ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {n : ℕ}
    (hn : 4 ≤ n) (hsep : |θ| + 2 ≤ (n : ℝ)) :
    breakdownUpperBound ε ≤
      tDivObj volume (fun x ↦ (1 - ε) * counterFam 0 x + ε * counterContam n x) counterFam θ := by
  let g := counterFam 0
  let k := counterContam n
  let h : ℝ → ℝ := fun x ↦ (1 - ε) * g x + ε * k x
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hsupp_disjoint : ∀ x, k x ≠ 0 → counterFam θ x = 0 ∧ g x = 0 := fun x hkx ↦ by
    have hkn : |x - (n : ℝ)| < 1 := by
      by_contra hge
      push Not at hge
      exact hkx (tentDensity_eq_zero_of_one_le_abs hge)
    have hxn : (n : ℝ) - 1 < x := by linarith [(abs_lt.mp hkn).1]
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hx1 : 1 ≤ |x| := by
      rw [abs_of_pos (by linarith [abs_nonneg θ])]; linarith [abs_nonneg θ]
    have hxθ : 1 ≤ |x - θ| := by
      have h1 : θ ≤ |θ| := le_abs_self θ
      rw [abs_of_pos (by linarith)]; linarith
    refine ⟨counterFam_eq_zero_of_abs_sub hx1 hxθ, counterFam_eq_zero_of_abs_sub hx1 ?_⟩
    simpa using hx1
  let φ' : ℝ := Real.arctan (1 - ε) + (1 - ε) / (1 + (1 - ε) ^ 2)
  let low : ℝ → ℝ := fun x ↦
    counterFam θ x * ((1 - ε) * Real.arctan (1 - ε)) +
      φ' * ((1 - ε) * g x - (1 - ε) * counterFam θ x) +
      ε * (Real.pi / 2) * k x
  have hh_int : Integrable h volume :=
    ((counterFam_integrable 0).const_mul _).add ((tentDensity_shift_integrable n).const_mul _)
  have hkern_int : Integrable (fun x ↦ tDivKern (h x) (counterFam θ x)) volume :=
    tDivDensity_integrable hh_int (counterFam_integrable θ).aestronglyMeasurable
  have hl1 : Integrable (fun x ↦ counterFam θ x * ((1 - ε) * Real.arctan (1 - ε))) volume :=
    (counterFam_integrable θ).mul_const _
  have hl2a : Integrable (fun x ↦ (1 - ε) * g x) volume := (counterFam_integrable 0).const_mul _
  have hl2b : Integrable (fun x ↦ (1 - ε) * counterFam θ x) volume :=
    (counterFam_integrable θ).const_mul _
  have hl2 : Integrable (fun x ↦ φ' * ((1 - ε) * g x - (1 - ε) * counterFam θ x)) volume :=
    (hl2a.sub hl2b).const_mul _
  have hl12 : Integrable (fun x ↦ counterFam θ x * ((1 - ε) * Real.arctan (1 - ε)) +
      φ' * ((1 - ε) * g x - (1 - ε) * counterFam θ x)) volume := hl1.add hl2
  have hl3 : Integrable (fun x ↦ ε * (Real.pi / 2) * k x) volume :=
    (tentDensity_shift_integrable n).const_mul _
  have hlow_int : Integrable low volume := hl12.add hl3
  have hae : low ≤ᵐ[volume] fun x ↦ tDivKern (h x) (counterFam θ x) := by
    filter_upwards with x
    dsimp only [low, h, g, k]
    by_cases hkx : counterContam n x = 0
    · rw [hkx]; simp only [mul_zero, add_zero]
      exact tDivKern_ge_mul_arctan_sub (mul_nonneg h1ε.le (counterFam_nonneg 0 x))
        (counterFam_nonneg θ x) h1ε
    · obtain ⟨hf0, hg0⟩ := hsupp_disjoint x hkx
      have hg0' : counterFam 0 x = 0 := hg0
      rw [hf0, hg0', mul_zero, zero_mul, sub_zero, mul_zero, zero_add, zero_add, zero_add,
        tDivKern_zero_right]
      ring_nf
      exact le_rfl
  have hmono := integral_mono_ae hlow_int hkern_int hae
  have hlow_eval : ∫ x, low x ∂volume =
      (1 - ε) * Real.arctan (1 - ε) + ε * (Real.pi / 2) := by
    have hg_one : ∫ x, g x ∂volume = 1 := counterFam_integral_one 0
    have hk_one : ∫ x, k x ∂volume = 1 := tentDensity_shift_integral_one n
    dsimp only [low]
    rw [integral_add hl12 hl3, integral_add hl1 hl2, integral_mul_const, integral_const_mul,
      integral_sub hl2a hl2b, integral_const_mul, integral_const_mul, integral_const_mul,
      counterFam_integral_one θ, hg_one, hk_one]
    ring
  rw [hlow_eval] at hmono
  rw [tDivObj_def, tDivDensity_def, breakdownUpperBound_def]
  linarith

private lemma counterFam_at_n_eval {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {n : ℕ} (hn : 4 ≤ n) :
    tDivObj volume (fun x ↦ (1 - ε) * counterFam 0 x + ε * counterContam n x) counterFam (n : ℝ) =
      (1 - ε) * Real.arctan ((1 - ε) / (1 - counterAlpha (n : ℝ))) +
        ε * Real.arctan (ε / counterAlpha (n : ℝ)) - Real.pi / 4 := by
  let g := counterFam 0
  let k := counterContam n
  let α := counterAlpha (n : ℝ)
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hα_pos : 0 < α := by
    dsimp [α, counterAlpha]; exact div_pos (by positivity) (by positivity)
  have h1α_pos : 0 < 1 - α := by linarith [counterAlpha_le_quarter (n : ℝ)]
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hint_g : Integrable (fun x ↦ g x * ((1 - ε) * Real.arctan ((1 - ε) / (1 - α)))) volume :=
    (counterFam_integrable 0).mul_const _
  have hint_k : Integrable (fun x ↦ k x * (ε * Real.arctan (ε / α))) volume :=
    (tentDensity_shift_integrable n).mul_const _
  have hae : (fun x ↦ tDivKern ((1 - ε) * g x + ε * k x) (counterFam (n : ℝ) x)) =ᵐ[volume]
      fun x ↦ g x * ((1 - ε) * Real.arctan ((1 - ε) / (1 - α))) +
        k x * (ε * Real.arctan (ε / α)) := by
    filter_upwards with x
    have hdisj : ¬ (g x ≠ 0 ∧ k x ≠ 0) := by
      rintro ⟨hgx, hkx⟩
      have hxg : |x| < 1 := by
        by_contra hge; push Not at hge
        exact hgx (counterFam_eq_zero_of_abs_sub hge (by simpa using hge))
      have hxk : |x - (n : ℝ)| < 1 := by
        by_contra hge; push Not at hge
        exact hkx (tentDensity_eq_zero_of_one_le_abs hge)
      linarith [(abs_lt.mp hxg).2, (abs_lt.mp hxk).1]
    have hg_eq : g x = tentDensity x := by dsimp [g, counterFam, counterAlpha]; simp
    by_cases hgx : g x = 0
    · have ht0 : tentDensity x = 0 := by rwa [← hg_eq]
      have hf_eq : counterFam (n : ℝ) x = α * k x := by
        dsimp [counterFam, k, counterContam, α]; rw [ht0, mul_zero, zero_add]
      rw [hgx, mul_zero, zero_add, zero_mul, zero_add, hf_eq]
      rcases (tentDensity_nonneg (x - n)).eq_or_lt with hkx0 | hkx_pos
      · have hk0 : k x = 0 := hkx0.symm
        simp [hk0]
      · have hkx_pos' : 0 < k x := hkx_pos
        rw [tDivKern_eq_mul_arctan_div (mul_pos hε0 hkx_pos') (mul_pos hα_pos hkx_pos'),
          mul_div_mul_right _ _ hkx_pos'.ne']
        ring
    · have hkx0 : k x = 0 := by
        by_contra hne; exact hdisj ⟨hgx, hne⟩
      have ht0 : tentDensity (x - n) = 0 := hkx0
      have hf_eq : counterFam (n : ℝ) x = (1 - α) * g x := by
        dsimp [counterFam, α]; rw [ht0, mul_zero, add_zero, hg_eq]
      have hgx_pos : 0 < g x := lt_of_le_of_ne (counterFam_nonneg 0 x) (Ne.symm hgx)
      rw [hkx0, mul_zero, add_zero, zero_mul, add_zero, hf_eq,
        tDivKern_eq_mul_arctan_div (mul_pos h1ε_pos hgx_pos) (mul_pos h1α_pos hgx_pos),
        mul_div_mul_right _ _ hgx_pos.ne']
      ring
  have hg_one : ∫ x, g x ∂volume = 1 := counterFam_integral_one 0
  have hk_one : ∫ x, k x ∂volume = 1 := tentDensity_shift_integral_one n
  rw [tDivObj_def, tDivDensity_def, integral_congr_ae hae, integral_add hint_g hint_k,
    integral_mul_const, integral_mul_const, hg_one, hk_one]
  ring

private lemma breakdown_at_small_alpha_lt {ε α : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hα0 : 0 < α) (hα_lt1 : α < 1)
    (hα_small : (1 - ε) ^ 2 / (1 - α) < 1 / (1 + (α / ε) ^ 2)) :
    (1 - ε) * Real.arctan ((1 - ε) / (1 - α)) + ε * Real.arctan (ε / α) - Real.pi / 4 <
      breakdownUpperBound ε := by
  have h1ε_pos : 0 < 1 - ε := by linarith
  have h1α_pos : 0 < 1 - α := by linarith
  have hdiff1 : Real.arctan ((1 - ε) / (1 - α)) - Real.arctan (1 - ε) ≤
      α * (1 - ε) / (1 - α) := by
    have hlt : 1 - ε < (1 - ε) / (1 - α) := by
      rw [lt_div_iff₀ h1α_pos]; nlinarith
    obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope Real.arctan
      (fun t ↦ 1 / (1 + t ^ 2)) hlt Real.continuous_arctan.continuousOn
      fun t _ ↦ Real.hasDerivAt_arctan t
    have hd_le : 1 / (1 + ξ ^ 2) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [sq_nonneg ξ]) (by positivity)
    have hgap : (1 - ε) / (1 - α) - (1 - ε) = α * (1 - ε) / (1 - α) := by
      field_simp [h1α_pos.ne']; ring
    have hsub : Real.arctan ((1 - ε) / (1 - α)) - Real.arctan (1 - ε) =
        (1 / (1 + ξ ^ 2)) * ((1 - ε) / (1 - α) - (1 - ε)) := by
      rw [hs, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
    rw [hsub, hgap]
    exact mul_le_of_le_one_left (div_nonneg (mul_nonneg hα0.le h1ε_pos.le) h1α_pos.le) hd_le
  have hdiff2 : α / (1 + (α / ε) ^ 2) ≤ ε * (Real.pi / 2 - Real.arctan (ε / α)) := by
    rw [← Real.arctan_inv_of_pos (div_pos hε0 hα0), inv_div]
    have hu_pos : 0 < α / ε := div_pos hα0 hε0
    obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope Real.arctan
      (fun t ↦ 1 / (1 + t ^ 2)) hu_pos Real.continuous_arctan.continuousOn
      fun t _ ↦ Real.hasDerivAt_arctan t
    have hs_eq : Real.arctan (α / ε) = (1 / (1 + ξ ^ 2)) * (α / ε) := by
      have hs' : (Real.arctan (α / ε) - 0) / (α / ε - 0) = 1 / (1 + ξ ^ 2) := by
        simpa only [Real.arctan_zero] using hs.symm
      rw [sub_zero, sub_zero] at hs'
      calc Real.arctan (α / ε)
          = (Real.arctan (α / ε) / (α / ε)) * (α / ε) := (div_mul_cancel₀ _ hu_pos.ne').symm
        _ = (1 / (1 + ξ ^ 2)) * (α / ε) := by rw [hs']
    have hξ2 : ξ ^ 2 ≤ (α / ε) ^ 2 := by nlinarith [hξ.1, hξ.2]
    have hd_ge : 1 / (1 + (α / ε) ^ 2) ≤ 1 / (1 + ξ ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hmul := mul_le_mul_of_nonneg_right hd_ge hu_pos.le
    rw [← hs_eq] at hmul
    have hmul_eps := mul_le_mul_of_nonneg_left hmul hε0.le
    have hid : ε * (1 / (1 + (α / ε) ^ 2) * (α / ε)) = α / (1 + (α / ε) ^ 2) := by
      field_simp [hε0.ne']
    linarith
  have h1mul : (1 - ε) * (Real.arctan ((1 - ε) / (1 - α)) - Real.arctan (1 - ε)) ≤
      α * ((1 - ε) ^ 2 / (1 - α)) := by
    have h := mul_le_mul_of_nonneg_left hdiff1 h1ε_pos.le
    linarith [show (1 - ε) * (α * (1 - ε) / (1 - α)) = α * ((1 - ε) ^ 2 / (1 - α)) by ring]
  have hstrict_α : α * ((1 - ε) ^ 2 / (1 - α)) < α / (1 + (α / ε) ^ 2) := by
    have := mul_lt_mul_of_pos_left hα_small hα0
    rwa [mul_one_div] at this
  rw [breakdownUpperBound_def]
  linarith

private lemma counterFam_exists_minimizer {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {n : ℕ}
    (hn : 4 ≤ n)
    (hstrict : (1 - ε) * Real.arctan ((1 - ε) / (1 - counterAlpha (n : ℝ))) +
        ε * Real.arctan (ε / counterAlpha (n : ℝ)) - Real.pi / 4 < breakdownUpperBound ε) :
    ∃ θ : ℝ, IsTEstimatorMinimizer volume
      (fun x ↦ (1 - ε) * counterFam 0 x + ε * counterContam n x) counterFam Set.univ θ := by
  let h : ℝ → ℝ := fun x ↦ (1 - ε) * counterFam 0 x + ε * counterContam n x
  let S : Set ℝ := Set.Icc (-((n : ℝ) + 2)) ((n : ℝ) + 2)
  have hS_ne : S.Nonempty := ⟨0, by
    dsimp [S]; constructor <;> linarith [show (0 : ℝ) ≤ n by positivity]⟩
  have hcont_on : ∀ᵐ x ∂volume, ContinuousOn (fun θ ↦ counterFam θ x) S :=
    ae_of_all _ fun x ↦ by
      have hα_cont : Continuous counterAlpha := by
        rw [show counterAlpha = fun θ : ℝ ↦ |θ| / (2 * (1 + θ ^ 2)) from rfl]
        exact continuous_abs.div ((continuous_const.add (continuous_pow 2)).const_mul (2 : ℝ))
          fun θ ↦ by positivity
      have ht_cont : Continuous (fun θ : ℝ ↦ tentDensity (x - θ)) :=
        tentDensity_continuous.comp (continuous_const.sub continuous_id)
      exact (((continuous_const.sub hα_cont).mul continuous_const).add
        (hα_cont.mul ht_cont)).continuousOn
  have hh_int : Integrable h volume :=
    ((counterFam_integrable 0).const_mul _).add ((tentDensity_shift_integrable n).const_mul _)
  obtain ⟨θ₀, hθ₀⟩ := exists_isTEstimatorMinimizer hS_ne isCompact_Icc hh_int
    (fun θ _ ↦ (counterFam_integrable θ).aestronglyMeasurable) hcont_on
  have ⟨hθ₀_mem, hθ₀_min⟩ := (isTEstimatorMinimizer_def _ _ _ _ _).mp hθ₀
  refine ⟨θ₀, (isTEstimatorMinimizer_def _ _ _ _ _).mpr ⟨trivial, fun t _ ↦ ?_⟩⟩
  by_cases ht : t ∈ S
  · exact hθ₀_min t ht
  · have hn_mem : (n : ℝ) ∈ S := by
      simp only [S, Set.mem_Icc]; constructor <;> linarith [show (0 : ℝ) ≤ n by positivity]
    have hgt : (n : ℝ) + 2 < |t| := by
      dsimp only [S] at ht
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with h1 | h2
      · rw [abs_of_neg (by linarith [show (0 : ℝ) ≤ n by positivity])]; linarith
      · rw [abs_of_pos (by linarith [show (0 : ℝ) ≤ n by positivity])]; linarith
    have hdisj_t : ∀ x, counterContam n x ≠ 0 → tentDensity (x - t) = 0 := fun x hkx ↦ by
      have hkn : |x - (n : ℝ)| < 1 := by
        by_contra hge; push Not at hge; exact hkx (tentDensity_eq_zero_of_one_le_abs hge)
      apply tentDensity_eq_zero_of_one_le_abs
      have h1 : |t| - |x| ≤ |x - t| := by
        have := abs_sub_abs_le_abs_sub t x
        rwa [abs_sub_comm] at this
      have hx_le : |x| ≤ (n : ℝ) + 1 := by
        have hx1 := (abs_lt.mp hkn).1
        have hx2 := (abs_lt.mp hkn).2
        rw [abs_le]
        constructor <;> linarith [show (0 : ℝ) ≤ n by positivity]
      linarith
    have hlow_t : breakdownUpperBound ε ≤ tDivObj volume h counterFam t := by
      let φ' : ℝ := Real.arctan (1 - ε) + (1 - ε) / (1 + (1 - ε) ^ 2)
      let low : ℝ → ℝ := fun x ↦
        counterFam t x * ((1 - ε) * Real.arctan (1 - ε)) +
          φ' * ((1 - ε) * counterFam 0 x - (1 - ε) * counterFam t x) +
          ε * (Real.pi / 2) * counterContam n x
      have hkern_int : Integrable (fun x ↦ tDivKern (h x) (counterFam t x)) volume :=
        tDivDensity_integrable hh_int (counterFam_integrable t).aestronglyMeasurable
      have hl1 : Integrable (fun x ↦ counterFam t x * ((1 - ε) * Real.arctan (1 - ε))) volume :=
        (counterFam_integrable t).mul_const _
      have hl2a : Integrable (fun x ↦ (1 - ε) * counterFam 0 x) volume :=
        (counterFam_integrable 0).const_mul _
      have hl2b : Integrable (fun x ↦ (1 - ε) * counterFam t x) volume :=
        (counterFam_integrable t).const_mul _
      have hl2 : Integrable
          (fun x ↦ φ' * ((1 - ε) * counterFam 0 x - (1 - ε) * counterFam t x)) volume :=
        (hl2a.sub hl2b).const_mul _
      have hl12 : Integrable (fun x ↦ counterFam t x * ((1 - ε) * Real.arctan (1 - ε)) +
          φ' * ((1 - ε) * counterFam 0 x - (1 - ε) * counterFam t x)) volume := hl1.add hl2
      have hl3 : Integrable (fun x ↦ ε * (Real.pi / 2) * counterContam n x) volume :=
        (tentDensity_shift_integrable n).const_mul _
      have hlow_int : Integrable low volume := hl12.add hl3
      have hae : low ≤ᵐ[volume] fun x ↦ tDivKern (h x) (counterFam t x) := by
        filter_upwards with x
        dsimp only [low, h]
        by_cases hkx : counterContam n x = 0
        · rw [hkx]; simp only [mul_zero, add_zero]
          exact tDivKern_ge_mul_arctan_sub
            (mul_nonneg (sub_pos.mpr hε1).le (counterFam_nonneg 0 x))
            (counterFam_nonneg t x) (sub_pos.mpr hε1)
        · have hkn : |x - (n : ℝ)| < 1 := by
            by_contra hge; push Not at hge; exact hkx (tentDensity_eq_zero_of_one_le_abs hge)
          have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
          have hx_ge1 : 1 ≤ |x| := by
            rw [abs_of_pos (by linarith [(abs_lt.mp hkn).1])]; linarith [(abs_lt.mp hkn).1]
          have hg0 : counterFam 0 x = 0 :=
            counterFam_eq_zero_of_abs_sub hx_ge1 (by simpa using hx_ge1)
          have hf0 : counterFam t x = 0 := by
            dsimp [counterFam]
            rw [tentDensity_eq_zero_of_one_le_abs hx_ge1, hdisj_t x hkx,
              mul_zero, mul_zero, add_zero]
          rw [hf0, hg0, mul_zero, zero_mul, sub_zero, mul_zero, zero_add, zero_add, zero_add,
            tDivKern_zero_right]
          ring_nf
          exact le_rfl
      have hmono := integral_mono_ae hlow_int hkern_int hae
      have hlow_eval : ∫ x, low x ∂volume =
          (1 - ε) * Real.arctan (1 - ε) + ε * (Real.pi / 2) := by
        have hk_one : ∫ x, counterContam n x ∂volume = 1 := tentDensity_shift_integral_one n
        dsimp only [low]
        rw [integral_add hl12 hl3, integral_add hl1 hl2, integral_mul_const, integral_const_mul,
          integral_sub hl2a hl2b, integral_const_mul, integral_const_mul, integral_const_mul,
          counterFam_integral_one t, counterFam_integral_one 0, hk_one]
        ring
      rw [hlow_eval] at hmono
      rw [tDivObj_def, tDivDensity_def, breakdownUpperBound_def]
      linarith
    have hat_n : tDivObj volume h counterFam (n : ℝ) < breakdownUpperBound ε := by
      dsimp only [h]
      rw [counterFam_at_n_eval hε0 hε1 hn]
      exact hstrict
    have hθ₀_le_n : tDivObj volume h counterFam θ₀ ≤ tDivObj volume h counterFam (n : ℝ) :=
      hθ₀_min (n : ℝ) hn_mem
    linarith

/-- **Discrepancy witness for literal Assumption `A3`** (`main.tex:825`):
there exists an identifiable continuous parametric family `f : ℝ → ℝ → ℝ` on `(ℝ, volume)`,
a model `g = f 0`, and a contaminating sequence `k : ℕ → ℝ → ℝ` satisfying literal `A1`–`A3`:
- `A1`: `∫ min g (k n) → 0`,
- `A2`: `∀ c ≥ 0, ∀ᶠ n in atTop, ∀ θ ∈ Set.Icc (-c) c, ∫ min (f θ) (k n) = 0`,
- `A3`: `∀ {s_n}, Tendsto (fun n ↦ |s_n n|) atTop atTop → ∫ min (f (s_n n)) (k n) → 0`,
yet for EVERY `ε ∈ (0, 1 / 2)` (in fact every `ε ∈ (0, 1)`), global minimizers `θ_n` of the
contaminated objective exist on `Θ = ℝ` and satisfy `|θ_n n - 0| → ∞`. -/
theorem breakdown_literal_A3_counterexample :
    ∃ (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (k : ℕ → ℝ → ℝ),
      g = f 0 ∧
      (∀ θ, 0 ≤ᵐ[volume] f θ ∧ Integrable (f θ) volume ∧ ∫ x, f θ x ∂volume = 1) ∧
      (∀ θ, Continuous (f θ)) ∧
      (∀ x, Continuous (fun θ ↦ f θ x)) ∧
      (∀ θ₁ θ₂, f θ₁ =ᵐ[volume] f θ₂ → θ₁ = θ₂) ∧
      (∀ n, 0 ≤ᵐ[volume] k n ∧ Integrable (k n) volume ∧ ∫ x, k n x ∂volume = 1) ∧
      Tendsto (fun n ↦ ∫ x, min (g x) (k n x) ∂volume) atTop (𝓝 0) ∧
      (∀ c : ℝ, 0 ≤ c → ∀ᶠ n in atTop, ∀ θ ∈ Set.Icc (-c) c,
        ∫ x, min (f θ x) (k n x) ∂volume = 0) ∧
      (∀ {s : ℕ → ℝ}, Tendsto (fun n ↦ |s n|) atTop atTop →
        Tendsto (fun n ↦ ∫ x, min (f (s n) x) (k n x) ∂volume) atTop (𝓝 0)) ∧
      (∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∃ θ_n : ℕ → ℝ,
          (∀ᶠ n in atTop, IsTEstimatorMinimizer volume
            (fun x ↦ (1 - ε) * g x + ε * k n x) f Set.univ (θ_n n)) ∧
          Tendsto (fun n ↦ |θ_n n - 0|) atTop atTop) := by
  refine ⟨counterFam, counterFam 0, counterContam, rfl, ?_, counterFam_continuous, ?_,
    counterFam_identifiable, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun θ ↦ ⟨ae_of_all _ (counterFam_nonneg θ), counterFam_integrable θ,
      counterFam_integral_one θ⟩
  · intro x
    have hα_cont : Continuous counterAlpha := by
      rw [show counterAlpha = fun θ : ℝ ↦ |θ| / (2 * (1 + θ ^ 2)) from rfl]
      exact continuous_abs.div ((continuous_const.add (continuous_pow 2)).const_mul (2 : ℝ))
        fun θ ↦ by positivity
    have ht_cont : Continuous (fun θ : ℝ ↦ tentDensity (x - θ)) :=
      tentDensity_continuous.comp (continuous_const.sub continuous_id)
    exact ((continuous_const.sub hα_cont).mul continuous_const).add (hα_cont.mul ht_cont)
  · exact fun n ↦ ⟨ae_of_all _ fun x ↦ tentDensity_nonneg (x - n),
      tentDensity_shift_integrable n, tentDensity_shift_integral_one n⟩
  · have hev : ∀ᶠ n in atTop, ∫ x, min (counterFam 0 x) (counterContam n x) ∂volume = 0 := by
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      exact integral_min_counterFam_zero (by norm_num; exact_mod_cast hn)
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  · intro c _
    obtain ⟨N, hN⟩ := exists_nat_gt (c + 2)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn θ hθ
    have hθ_abs : |θ| ≤ c := abs_le.mpr hθ
    exact integral_min_counterFam_zero (by linarith [show (N : ℝ) ≤ n by exact_mod_cast hn])
  · intro s hs
    have hle : ∀ᶠ n in atTop, ∫ x, min (counterFam (s n) x) (counterContam n x) ∂volume ≤
        counterAlpha (s n) := by
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      exact integral_min_counterFam_le_alpha hn
    have hnn : ∀ n, 0 ≤ ∫ x, min (counterFam (s n) x) (counterContam n x) ∂volume := fun n ↦
      integral_nonneg fun x ↦ le_min (counterFam_nonneg _ x) (tentDensity_nonneg _)
    exact squeeze_zero' (Eventually.of_forall hnn) hle (counterAlpha_tendsto_zero hs)
  · intro ε hε0 hε1
    have hε_lt1 : ε < 1 := by linarith
    have h1ε_sq : (1 - ε) ^ 2 < 1 := by nlinarith
    let m : ℝ := ((1 - ε) ^ 2 + 1) / 2
    have hm_gt : (1 - ε) ^ 2 < m := by dsimp [m]; linarith
    have hm_lt : m < 1 := by dsimp [m]; linarith
    have hlim_lhs : Tendsto (fun n : ℕ ↦ (1 - ε) ^ 2 / (1 - counterAlpha (n : ℝ)))
        atTop (𝓝 ((1 - ε) ^ 2 / (1 - 0))) := by
      have hα_lim := counterAlpha_tendsto_zero (s := fun n : ℕ ↦ (n : ℝ))
        (by simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using
          (tendsto_natCast_atTop_atTop (R := ℝ)))
      exact tendsto_const_nhds.div (tendsto_const_nhds.sub hα_lim) (by norm_num)
    have hlim_rhs : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (1 + (counterAlpha (n : ℝ) / ε) ^ 2))
        atTop (𝓝 (1 / (1 + (0 / ε) ^ 2))) := by
      have hα_lim := counterAlpha_tendsto_zero (s := fun n : ℕ ↦ (n : ℝ))
        (by simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using
          (tendsto_natCast_atTop_atTop (R := ℝ)))
      exact tendsto_const_nhds.div
        (tendsto_const_nhds.add ((hα_lim.div_const ε).pow 2)) (by norm_num)
    rw [sub_zero, div_one] at hlim_lhs
    rw [zero_div, zero_pow (by norm_num : 2 ≠ 0), add_zero, div_one] at hlim_rhs
    have hev_lt : ∀ᶠ (n : ℕ) in atTop,
        (1 - ε) ^ 2 / (1 - counterAlpha (n : ℝ)) <
          1 / (1 + (counterAlpha (n : ℝ) / ε) ^ 2) :=
      ((hlim_lhs.eventually_lt_const hm_gt).and
        (hlim_rhs.eventually_const_lt hm_lt)).mono fun _ h ↦ h.1.trans h.2
    have hev_min : ∀ᶠ n in atTop, ∃ θ : ℝ, IsTEstimatorMinimizer volume
        (fun x ↦ (1 - ε) * counterFam 0 x + ε * counterContam n x) counterFam Set.univ θ := by
      filter_upwards [Filter.eventually_ge_atTop 4, hev_lt] with n hn hsmall
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hn)
      have hα_pos : 0 < counterAlpha (n : ℝ) := by
        dsimp [counterAlpha]; exact div_pos (abs_pos.mpr hn_pos.ne') (by positivity)
      have hα_lt1 : counterAlpha (n : ℝ) < 1 := by linarith [counterAlpha_le_quarter (n : ℝ)]
      exact counterFam_exists_minimizer hε0 hε_lt1 hn
        (breakdown_at_small_alpha_lt hε0 hε_lt1 hα_pos hα_lt1 hsmall)
    let θ_n : ℕ → ℝ := fun n ↦
      Classical.epsilon (IsTEstimatorMinimizer volume
        (fun x ↦ (1 - ε) * counterFam 0 x + ε * counterContam n x) counterFam Set.univ)
    refine ⟨θ_n, ?_, ?_⟩
    · filter_upwards [hev_min] with n hn_ex
      exact Classical.epsilon_spec hn_ex
    · rw [tendsto_atTop_atTop]
      intro B
      obtain ⟨N, hN⟩ := exists_nat_gt (B + 2)
      refine Filter.eventually_atTop.mp ?_
      filter_upwards [Filter.eventually_ge_atTop (max N 4), hev_lt, hev_min] with
        n hn hsmall hn_ex
      have hn4 : 4 ≤ n := le_trans (le_max_right N 4) hn
      have hnN : N ≤ n := le_trans (le_max_left N 4) hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hn4)
      have hα_pos : 0 < counterAlpha (n : ℝ) := by
        dsimp [counterAlpha]; exact div_pos (abs_pos.mpr hn_pos.ne') (by positivity)
      have hα_lt1 : counterAlpha (n : ℝ) < 1 := by linarith [counterAlpha_le_quarter (n : ℝ)]
      have hmin := Classical.epsilon_spec hn_ex
      have hle_n := ((isTEstimatorMinimizer_def _ _ _ _ _).mp hmin).2 (n : ℝ) trivial
      have hat_n_lt := breakdown_at_small_alpha_lt hε0 hε_lt1 hα_pos hα_lt1 hsmall
      rw [← counterFam_at_n_eval hε0 hε_lt1 hn4] at hat_n_lt
      have hlt_ub : tDivObj volume (fun x ↦ (1 - ε) * counterFam 0 x + ε * counterContam n x)
          counterFam (θ_n n) < breakdownUpperBound ε := hle_n.trans_lt hat_n_lt
      have hnot_sep : ¬ (|θ_n n| + 2 ≤ (n : ℝ)) := fun hsep ↦
        (counterFam_disjoint_lower_bound hε0 hε_lt1 hn4 hsep).not_gt hlt_ub
      rw [sub_zero]
      have hn_real : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
      linarith

end Counterexample

end Papers.arxiv_2105_00316
