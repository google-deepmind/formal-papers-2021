module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luofeng Liao, Li Shen, Jia Duan, Mladen
   Kolar, Dacheng Tao, "Local AdaGrad-Type Algorithm for Stochastic Convex-Concave
   Optimization", arXiv:2106.10022 (v2), https://arxiv.org/abs/2106.10022. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10022.SequenceBounds
public import Papers.arxiv_2106_10022.SaddleProblem
public import Papers.arxiv_2106_10022.Algorithm
public import Papers.arxiv_2106_10022.StepBounds
public import Papers.arxiv_2106_10022.StochasticAnalysis
public import Papers.arxiv_2106_10022.StochasticRepairedNoise
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Doubling-Step Split Bounds for Repaired Smooth Noise

Formalizes the small-step vs. doubling-step decomposition (`s₁`/`s₂`) of `repairedSmoothNoiseTerm`
eliminating any polynomial `γ` factor on the stochastic variance term `σ`, and derives event-
restricted and full-expectation bounds in both the gradient-bounded (Theorem 2, Remark 2) and
variance-bounded (Theorem 5) variants under standard Lean axioms.

## Main declarations
- `repairedSmoothNoiseTerm_le_det`, `repairedSmoothNoiseTerm_le_var`: pathwise `s₁/s₂` doubling
  split eliminating any polynomial `γ` factor on the stochastic variance contribution.
- `setIntegral_repairedSmoothNoiseTerm_le_det`, `integral_repairedSmoothNoiseTerm_le_det`,
  `setIntegral_repairedSmoothNoiseTerm_le_var`, `integral_repairedSmoothNoiseTerm_le_var`:
  expectation and event-restricted integral bounds for `repairedSmoothNoiseTerm`.

## Source correspondence
Anchored to `sn-article.tex` (`arXiv:2106.10022v2`): Section 3.3
(`\eqref{eq:bound2}`), Remark `\label{rm:unbdgradient}`, Appendix C.2 (`\eqref{eq:defV}`, Step d),
and Remark `\label{thm:smooth_noV}`.

## Formalization Notes
Splits small vs. doubling gradient-proxy steps to eliminate the spurious `γ` factor on the `σ`
variance rate in Theorems 2 and 5.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2106_10022

section DoublingNoiseBounds

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y]
  {P : ConvexConcaveProblem X Y} {Ξ : Type*} [MeasurableSpace Ξ]
  {O : StochasticGradientOracle P Ξ} {G₀ α : ℝ} {K R M : ℕ}

private def horizonCoords_local (M T : ℕ) : Finset (ℕ × Fin M × Bool) :=
  Finset.range T ×ˢ ((Finset.univ : Finset (Fin M)) ×ˢ (Finset.univ : Finset Bool))

private lemma ae_grad_norm_le_local {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : ℕ × Fin M × Bool → Ω → Ξ} (hG₀ : 0 < G₀) (hα : 0 < α)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) {G : ℝ} (hG : O.IsBounded G) (T : ℕ) :
    ∀ᵐ ω ∂μ, ∀ t < T, ∀ m : Fin M,
      ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ≤ G ∧
        ‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ≤ G := by
  obtain ⟨_, hG_ae⟩ := (O.isBounded_iff G).mp hG
  have hae : ∀ᵐ ω ∂μ, ∀ q ∈ horizonCoords_local M T, ∀ z ∈ P.domZ, ‖O.eval z (ξ q ω)‖ ≤ G :=
    (ae_ball_iff (horizonCoords_local M T).countable_toSet).mpr fun q _ ↦
      ae_of_ae_map (hLaw q).aemeasurable (by rw [(hLaw q).map_eq]; exact hG_ae)
  filter_upwards [hae] with ω hω t ht m
  have hmem : ∀ b : Bool, (t, m, b) ∈ horizonCoords_local M T := fun b ↦ by
    simp [horizonCoords_local, ht]
  refine ⟨?_, ?_⟩
  · simpa [midGrad_def] using hω (t, m, false) (hmem false) _
      (syncAnchor_mem_domZ P O hG₀ hα K R _ t m)
  · simpa [extGrad_def] using hω (t, m, true) (hmem true) _
      (midIter_mem_domZ P O G₀ α K R _ t m)

private lemma sq_integral_le_integral_sq_local {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
  have hf1 : Integrable f μ := hf.integrable one_le_two
  have hf2 : Integrable (fun ω ↦ f ω ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  set c : ℝ := ∫ ω, f ω ∂μ
  have hnn : 0 ≤ ∫ ω, (f ω - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub : Integrable (fun ω ↦ f ω ^ 2 - 2 * c * f ω) μ := hf2.sub (hf1.const_mul (2 * c))
  have heq : (fun ω ↦ (f ω - c) ^ 2) = fun ω ↦ f ω ^ 2 - 2 * c * f ω + c ^ 2 := by ext ω; ring
  rw [heq, integral_add hsub (integrable_const (c ^ 2)),
    integral_sub hf2 (hf1.const_mul (2 * c)), integral_const_mul, integral_const] at hnn
  simp only [MeasureTheory.measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hnn
  change 0 ≤ (∫ ω, f ω ^ 2 ∂μ) - 2 * c * c + c ^ 2 at hnn
  linarith

section DoublingSplit

private lemma two_lt_three_mul_log_two : (2 : ℝ) < 3 * Real.log 2 := by
  have hexp2 : Real.exp 2 < (2 : ℝ) ^ 3 := by
    have hexp1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc Real.exp 2 = Real.exp ((2 : ℕ) * (1 : ℝ)) := by norm_num
      _ = Real.exp 1 ^ 2 := Real.exp_nat_mul 1 2
      _ < 2.72 ^ 2 := pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
      _ < (2 : ℝ) ^ 3 := by norm_num
  have hlog := Real.lt_log_iff_exp_lt (by positivity : (0 : ℝ) < 2 ^ 3) |>.mpr hexp2
  simpa [Real.log_pow] using hlog

private lemma doubling_set_pow_lt {T : ℕ} {G₀ G : ℝ} (f : ℕ → ℝ)
    (hf_nn : ∀ t < T, 0 ≤ f t) (hf_le : ∀ t < T, f t ≤ G ^ 2)
    (s : Finset ℕ) (hs_sub : s ⊆ Finset.range T) (hs_ne : s.Nonempty)
    (hs_dbl : ∀ t ∈ s, G₀ ^ 2 + ∑ τ ∈ Finset.range t, f τ < f t)
    {u : ℝ} (hu_pos : 0 < u) (hu_le : ∀ t ∈ s, u ≤ G₀ ^ 2 + ∑ τ ∈ Finset.range t, f τ) :
    (2 : ℝ) ^ (s.card - 1) * u < G ^ 2 := by
  induction hs_card : s.card using Nat.strong_induction_on generalizing s u with
  | ind n ih =>
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt (hs_card ▸ hs_ne.card_pos)) with h1 | hgt1
    · rw [← h1, Nat.sub_self, pow_zero, one_mul]
      obtain ⟨t₀, ht₀⟩ := hs_ne
      exact (hu_le t₀ ht₀).trans_lt
        ((hs_dbl t₀ ht₀).trans_le (hf_le t₀ (Finset.mem_range.mp (hs_sub ht₀))))
    · let t₀ := s.min' hs_ne
      have ht₀_mem : t₀ ∈ s := Finset.min'_mem s hs_ne
      let s' := s.erase t₀
      have hs'_card : s'.card = n - 1 := by rw [Finset.card_erase_of_mem ht₀_mem, hs_card]
      have hs'_ne : s'.Nonempty := by
        rw [← Finset.card_pos, hs'_card]; omega
      have hs'_sub : s' ⊆ Finset.range T := (Finset.erase_subset _ _).trans hs_sub
      have hmin_lt : ∀ t ∈ s', t₀ < t := fun t ht ↦
        lt_of_le_of_ne (Finset.min'_le s t (Finset.mem_of_mem_erase ht))
          (Finset.ne_of_mem_erase ht).symm
      have hg_mono : ∀ t ∈ s', 2 * u ≤ G₀ ^ 2 + ∑ τ ∈ Finset.range t, f τ := fun t ht ↦ by
        have ht_lt : t < T := Finset.mem_range.mp (hs'_sub ht)
        have ht₀1 : t₀ + 1 ≤ t := hmin_lt t ht
        have hsub : Finset.range (t₀ + 1) ⊆ Finset.range t := Finset.range_mono ht₀1
        have hsum_ge : ∑ τ ∈ Finset.range (t₀ + 1), f τ ≤ ∑ τ ∈ Finset.range t, f τ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun τ hτ _ ↦
            hf_nn τ (lt_trans (Finset.mem_range.mp hτ) ht_lt)
        have hdbl0 := hs_dbl t₀ ht₀_mem
        have hu0 := hu_le t₀ ht₀_mem
        rw [Finset.sum_range_succ] at hsum_ge
        linarith
      have hrec := ih (n - 1) (by omega) s' hs'_sub hs'_ne
        (fun t ht ↦ hs_dbl t (Finset.mem_of_mem_erase ht)) (by positivity) hg_mono hs'_card
      have hexp : (n - 1 : ℕ) - 1 + 1 = n - 1 := by omega
      calc (2 : ℝ) ^ (n - 1) * u
          = 2 ^ ((n - 1 - 1) + 1) * u := by rw [hexp]
        _ = 2 ^ (n - 1 - 1) * (2 * u) := by rw [pow_succ]; ring
        _ < G ^ 2 := hrec

private lemma card_filter_gt_partialSum_le {T : ℕ} {G₀ G : ℝ} (hG₀ : 0 < G₀) (hG : 0 < G)
    (f : ℕ → ℝ) (hf_nn : ∀ t < T, 0 ≤ f t) (hf_le : ∀ t < T, f t ≤ G ^ 2) :
    (((Finset.range T).filter (fun t ↦ G₀ ^ 2 + ∑ τ ∈ Finset.range t, f τ < f t)).card : ℝ) ≤
      1 + 3 * Real.log (guessRatio G G₀) := by
  let s₂ := (Finset.range T).filter (fun t ↦ G₀ ^ 2 + ∑ τ ∈ Finset.range t, f τ < f t)
  have h1γ : 1 ≤ guessRatio G G₀ := one_le_guessRatio hG hG₀
  have hlog_nn : 0 ≤ Real.log (guessRatio G G₀) := Real.log_nonneg h1γ
  rcases s₂.eq_empty_or_nonempty with hempty | hs₂_ne
  · simp [s₂, hempty]; linarith
  · have hpow := doubling_set_pow_lt f hf_nn hf_le s₂ (Finset.filter_subset _ _) hs₂_ne
      (fun t ht ↦ (Finset.mem_filter.mp ht).2) (sq_pos_of_pos hG₀) (fun t ht ↦ by
        have htT : t < T := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
        have hsum_nn : 0 ≤ ∑ τ ∈ Finset.range t, f τ :=
          Finset.sum_nonneg fun τ hτ ↦ hf_nn τ (lt_trans (Finset.mem_range.mp hτ) htT)
        linarith)
    have hpow_le_γ : (2 : ℝ) ^ (s₂.card - 1) < guessRatio G G₀ ^ 2 := by
      have hdiv : (2 : ℝ) ^ (s₂.card - 1) < (G / G₀) ^ 2 := by
        rw [div_pow, lt_div_iff₀ (sq_pos_of_pos hG₀)]; exact hpow
      have hsq : (G / G₀) ^ 2 ≤ guessRatio G G₀ ^ 2 :=
        pow_le_pow_left₀ (div_nonneg hG.le hG₀.le) (div_le_guessRatio G G₀) 2
      exact hdiv.trans_le hsq
    have hlog_lt := Real.log_lt_log (by positivity) hpow_le_γ
    rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hlog_lt
    have hk_ge1 : 1 ≤ s₂.card := hs₂_ne.card_pos
    have hcard_cast : (s₂.card : ℝ) = ((s₂.card - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel hk_ge1).symm
    change (s₂.card : ℝ) ≤ 1 + 3 * Real.log (guessRatio G G₀)
    rcases eq_or_lt_of_le (Nat.zero_le (s₂.card - 1)) with h0 | hpos
    · have hs1 : s₂.card = 1 := by omega
      rw [hs1, Nat.cast_one]; linarith
    · have hmul : (2 : ℝ) * ((s₂.card - 1 : ℕ) : ℝ) <
          3 * Real.log 2 * ((s₂.card - 1 : ℕ) : ℝ) :=
        mul_lt_mul_of_pos_right two_lt_three_mul_log_two (Nat.cast_pos.mpr hpos)
      rw [hcard_cast]; linarith

private lemma sum_filter_le_partialSum_div_le {T : ℕ} {G₀ G : ℝ} (hG₀ : 0 < G₀) (hG : 0 < G)
    (f : ℕ → ℝ) (hf_nn : ∀ t < T, 0 ≤ f t) (hf_le : ∀ t < T, f t ≤ G ^ 2) :
    ∑ t ∈ (Finset.range T).filter (fun t ↦ f t ≤ G₀ ^ 2 + ∑ τ ∈ Finset.range t, f τ),
      f t / (G₀ ^ 2 + ∑ τ ∈ Finset.range t, f τ) ≤ 2 * Real.log (1 + guessRatio G G₀ ^ 2 * T) := by
  let g : ℕ → ℝ := fun k ↦ G₀ ^ 2 + ∑ τ ∈ Finset.range k, f τ
  let s₁ := (Finset.range T).filter (fun t ↦ f t ≤ g t)
  have hg_pos : ∀ k ≤ T, 0 < g k := fun k hk ↦ by
    have hsum : 0 ≤ ∑ τ ∈ Finset.range k, f τ :=
      Finset.sum_nonneg fun τ hτ ↦ hf_nn τ (lt_of_lt_of_le (Finset.mem_range.mp hτ) hk)
    dsimp [g]; positivity
  have hg_mono : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ T → g i ≤ g j := fun i j hij hj ↦ by
    dsimp [g]
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) fun k hk _ ↦
      hf_nn k (lt_of_lt_of_le (Finset.mem_range.mp hk) hj)
    linarith
  have hterm : ∀ t ∈ s₁, f t / g t ≤ 2 * (Real.log (g (t + 1)) - Real.log (g t)) := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_range] at ht
    have hft_nn := hf_nn t ht.1
    have hgt_pos := hg_pos t ht.1.le
    have hgt1_pos := hg_pos (t + 1) ht.1
    let x : ℝ := f t / g t
    have hx_nn : 0 ≤ x := div_nonneg hft_nn hgt_pos.le
    have hx_le1 : x ≤ 1 := (div_le_one hgt_pos).mpr ht.2
    have h1x_pos : 0 < 1 + x := by linarith
    have hlog1 := Real.one_sub_inv_le_log_of_pos h1x_pos
    have hlog2 : x ≤ 2 * Real.log (1 + x) := by
      have hdiv := div_le_div_of_nonneg_left hx_nn h1x_pos (by linarith : 1 + x ≤ 2)
      have hid : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
      linarith
    have h1x_eq : 1 + x = g (t + 1) / g t := by
      have hsucc : g (t + 1) = g t + f t := by dsimp [g]; rw [Finset.sum_range_succ]; ring
      dsimp [x]; field_simp; linarith
    rw [h1x_eq, Real.log_div hgt1_pos.ne' hgt_pos.ne'] at hlog2
    exact hlog2
  have hdiff_nn : ∀ t ∈ Finset.range T, 0 ≤ 2 * (Real.log (g (t + 1)) - Real.log (g t)) := by
    intro t ht
    rw [Finset.mem_range] at ht
    linarith [Real.log_le_log (hg_pos t ht.le) (hg_mono (Nat.le_succ t) ht)]
  have hsum_le : ∑ t ∈ Finset.range T, f t ≤ (G ^ 2) * T :=
    (Finset.sum_le_sum fun t ht ↦ hf_le t (Finset.mem_range.mp ht)).trans_eq (by
      simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm])
  have hsum_nn : 0 ≤ ∑ t ∈ Finset.range T, f t :=
    Finset.sum_nonneg fun t ht ↦ hf_nn t (Finset.mem_range.mp ht)
  have hratio : G ^ 2 / G₀ ^ 2 ≤ guessRatio G G₀ ^ 2 := by
    rw [← div_pow]; exact pow_le_pow_left₀ (div_nonneg hG.le hG₀.le) (div_le_guessRatio G G₀) 2
  have harg : 1 + (∑ t ∈ Finset.range T, f t) / G₀ ^ 2 ≤ 1 + guessRatio G G₀ ^ 2 * T := by
    have h1 : (∑ t ∈ Finset.range T, f t) / G₀ ^ 2 ≤ (G ^ 2 / G₀ ^ 2) * T := by
      rw [show (G ^ 2 / G₀ ^ 2) * T = (G ^ 2 * T) / G₀ ^ 2 by ring]
      exact div_le_div_of_nonneg_right hsum_le (by positivity)
    have h2 : (G ^ 2 / G₀ ^ 2) * T ≤ guessRatio G G₀ ^ 2 * T :=
      mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg T)
    linarith
  calc ∑ t ∈ s₁, f t / g t
      ≤ ∑ t ∈ s₁, 2 * (Real.log (g (t + 1)) - Real.log (g t)) := Finset.sum_le_sum hterm
    _ ≤ ∑ t ∈ Finset.range T, 2 * (Real.log (g (t + 1)) - Real.log (g t)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun t ht _ ↦ hdiff_nn t ht
    _ = 2 * (Real.log (g T) - Real.log (g 0)) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun k ↦ Real.log (g k)) T]
    _ = 2 * Real.log (1 + (∑ t ∈ Finset.range T, f t) / G₀ ^ 2) := by
        have hg0 : g 0 = G₀ ^ 2 := by simp [g]
        have hgT_pos := hg_pos T le_rfl
        have hdiv : g T / G₀ ^ 2 = 1 + (∑ t ∈ Finset.range T, f t) / G₀ ^ 2 := by
          dsimp [g]; field_simp
        rw [hg0, ← Real.log_div hgT_pos.ne' (sq_pos_of_pos hG₀).ne', hdiv]
    _ ≤ 2 * Real.log (1 + guessRatio G G₀ ^ 2 * T) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) harg) (by norm_num)

private lemma repairedSmoothNoiseTerm_split_le (hG₀ : 0 < G₀) (hα : 0 < α) {G : ℝ} (hG : 0 < G)
    (T : ℕ) (ξ : ℕ × Fin M × Bool → Ξ)
    (hGrad : ∀ t < T, ∀ m : Fin M,
      ‖midGrad P O G₀ α K R ξ t m‖ ≤ G ∧ ‖extGrad P O G₀ α K R ξ t m‖ ≤ G) :
    let a : Fin M → ℕ → ℝ := fun m t ↦ gradProxySq P O G₀ α K R ξ t m
    let g : Fin M → ℕ → ℝ := fun m t ↦ G₀ ^ 2 + ∑ τ ∈ Finset.range t, a m τ
    let s₁ : Fin M → Finset ℕ := fun m ↦ (Finset.range T).filter (fun t ↦ a m t ≤ g m t)
    let s₂ : Fin M → Finset ℕ := fun m ↦ (Finset.range T).filter (fun t ↦ g m t < a m t)
    repairedSmoothNoiseTerm P O G₀ α K R T ξ =
      (∑ m : Fin M, ∑ t ∈ s₁ m, ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ *
        ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖) +
      (∑ m : Fin M, ∑ t ∈ s₂ m, ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ *
        ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖) ∧
    (∑ m : Fin M, ∑ t ∈ s₁ m, ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ *
        ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖) ≤
      Real.sqrt 10 * P.domRadius * α *
        Real.sqrt ((M : ℝ) * Real.log (1 + guessRatio G G₀ ^ 2 * T)) *
        Real.sqrt (∑ t ∈ Finset.range T, ∑ m : Fin M,
          ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ ^ 2) := by
  intro a g s₁ s₂
  have hsplit_sum : repairedSmoothNoiseTerm P O G₀ α K R T ξ =
      (∑ m : Fin M, ∑ t ∈ s₁ m, ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ *
        ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖) +
      (∑ m : Fin M, ∑ t ∈ s₂ m, ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ *
        ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖) := by
    rw [repairedSmoothNoiseTerm_def, Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hnot : (fun t ↦ ¬ a m t ≤ g m t) = fun t ↦ g m t < a m t := funext fun t ↦ by
      exact propext not_le
    simpa only [s₁, s₂, hnot] using
      (Finset.sum_filter_add_sum_filter_not (Finset.range T) (fun t ↦ a m t ≤ g m t)
        (fun t ↦ ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ *
          ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖)).symm
  refine ⟨hsplit_sum, ?_⟩
  let u : Finset (Fin M × ℕ) :=
    (Finset.univ : Finset (Fin M)).sigma s₁ |>.map
      ⟨fun x ↦ (x.1, x.2), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by cases h; rfl⟩
  have hflat : ∀ (f : Fin M → ℕ → ℝ),
      (∑ m : Fin M, ∑ t ∈ s₁ m, f m t) = ∑ p ∈ u, f p.1 p.2 := fun f ↦ by
    simp only [u, Finset.sum_map, Finset.sum_sigma']
    rfl
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq u
    (fun p ↦ ‖smoothDualNoiseDiff P O G₀ α K R ξ p.2 p.1‖)
    (fun p ↦ ‖midIter P O G₀ α K R ξ p.2 p.1 - endIter P O G₀ α K R ξ p.2 p.1‖)
  rw [← hflat (fun m t ↦ ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ *
      ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖),
    ← hflat (fun m t ↦ ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ ^ 2),
    ← hflat (fun m t ↦ ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ^ 2)] at hcs
  have hnoise_le : ∑ m : Fin M, ∑ t ∈ s₁ m, ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ ^ 2 ≤
      ∑ t ∈ Finset.range T, ∑ m : Fin M, ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  have hdisp_m : ∀ m : Fin M,
      ∑ t ∈ s₁ m, ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ^ 2 ≤
        10 * P.domRadius ^ 2 * α ^ 2 * Real.log (1 + guessRatio G G₀ ^ 2 * T) := fun m ↦ by
    have hpt : ∀ t ∈ s₁ m, ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ^ 2 ≤
        5 * P.domRadius ^ 2 * α ^ 2 * (a m t / g m t) := fun t _ ↦ by
      have hg_pos : 0 < g m t := by
        have := Finset.sum_nonneg (s := Finset.range t) fun τ _ ↦
          gradProxySq_nonneg P O G₀ α K R ξ τ m
        dsimp [g, a]; positivity
      have hη_sq : stepSize P O G₀ α K R ξ t m ^ 2 = P.domRadius ^ 2 * α ^ 2 / g m t := by
        rw [stepSize_eq_div_sqrt_sum, div_pow, mul_pow, Real.sq_sqrt hg_pos.le]
      have hgp : ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ^ 2 ≤
          5 * stepSize P O G₀ α K R ξ t m ^ 2 * a m t := by
        dsimp [a]; rw [gradProxySq_def, mul_div_cancel₀ _ (by
          have := stepSize_pos P O hG₀ hα K R ξ t m; positivity)]
        linarith [sq_nonneg ‖midIter P O G₀ α K R ξ t m - syncAnchor P O G₀ α K R ξ t m‖]
      exact hgp.trans_eq (by rw [hη_sq]; ring)
    have hlog := sum_filter_le_partialSum_div_le hG₀ hG (a m)
      (fun t _ ↦ gradProxySq_nonneg P O G₀ α K R ξ t m)
      (fun t ht ↦ gradProxySq_le_sq hG₀ hα (hGrad t ht m).1 (hGrad t ht m).2)
    calc ∑ t ∈ s₁ m, ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ^ 2
        ≤ 5 * P.domRadius ^ 2 * α ^ 2 * ∑ t ∈ s₁ m, a m t / g m t := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
      _ ≤ 5 * P.domRadius ^ 2 * α ^ 2 * (2 * Real.log (1 + guessRatio G G₀ ^ 2 * T)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 10 * P.domRadius ^ 2 * α ^ 2 * Real.log (1 + guessRatio G G₀ ^ 2 * T) := by ring
  have hdisp_all : ∑ m : Fin M, ∑ t ∈ s₁ m,
      ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ^ 2 ≤
      10 * P.domRadius ^ 2 * α ^ 2 * ((M : ℝ) * Real.log (1 + guessRatio G G₀ ^ 2 * T)) := by
    calc ∑ m : Fin M, ∑ t ∈ s₁ m,
          ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ^ 2
        ≤ ∑ _m : Fin M, 10 * P.domRadius ^ 2 * α ^ 2 * Real.log (1 + guessRatio G G₀ ^ 2 * T) :=
          Finset.sum_le_sum fun m _ ↦ hdisp_m m
      _ = 10 * P.domRadius ^ 2 * α ^ 2 * ((M : ℝ) * Real.log (1 + guessRatio G G₀ ^ 2 * T)) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  have hlog_nn : 0 ≤ (M : ℝ) * Real.log (1 + guessRatio G G₀ ^ 2 * T) :=
    mul_nonneg (Nat.cast_nonneg M)
      (Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg T))))
  have hnoise_nn : 0 ≤ ∑ t ∈ Finset.range T, ∑ m : Fin M,
      ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq_final : (∑ m : Fin M, ∑ t ∈ s₁ m, ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ *
      ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖) ^ 2 ≤
      (Real.sqrt 10 * P.domRadius * α *
        Real.sqrt ((M : ℝ) * Real.log (1 + guessRatio G G₀ ^ 2 * T)) *
        Real.sqrt (∑ t ∈ Finset.range T, ∑ m : Fin M,
          ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ ^ 2)) ^ 2 := by
    have hdisp_nn : 0 ≤ ∑ m : Fin M, ∑ t ∈ s₁ m,
        ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc (∑ m : Fin M, ∑ t ∈ s₁ m, ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ *
          ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖) ^ 2
        ≤ (∑ m : Fin M, ∑ t ∈ s₁ m, ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ ^ 2) *
            (∑ m : Fin M, ∑ t ∈ s₁ m,
              ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ^ 2) := hcs
      _ ≤ (∑ t ∈ Finset.range T, ∑ m : Fin M, ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ ^ 2) *
            (10 * P.domRadius ^ 2 * α ^ 2 *
              ((M : ℝ) * Real.log (1 + guessRatio G G₀ ^ 2 * T))) :=
          mul_le_mul hnoise_le hdisp_all hdisp_nn hnoise_nn
      _ = (Real.sqrt 10 * P.domRadius * α *
            Real.sqrt ((M : ℝ) * Real.log (1 + guessRatio G G₀ ^ 2 * T)) *
            Real.sqrt (∑ t ∈ Finset.range T, ∑ m : Fin M,
              ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ ^ 2)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
            Real.sq_sqrt hlog_nn, Real.sq_sqrt hnoise_nn]
          ring
  have hrhs_nn : 0 ≤ Real.sqrt 10 * P.domRadius * α *
      Real.sqrt ((M : ℝ) * Real.log (1 + guessRatio G G₀ ^ 2 * T)) *
      Real.sqrt (∑ t ∈ Finset.range T, ∑ m : Fin M,
        ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ ^ 2) := by
    have := P.domRadius_pos; positivity
  exact (abs_le_of_sq_le_sq' hsq_final hrhs_nn).2

/-- Deterministic pathwise `s₁/s₂` bound for `repairedSmoothNoiseTerm` using the gradient bound
`G` on the doubling indices `s₂` (used for Theorem 2 and smooth Remark 2). -/
theorem repairedSmoothNoiseTerm_le_det (hG₀ : 0 < G₀) (hα : 0 < α) {G : ℝ} (hG : 0 < G)
    (T : ℕ) (ξ : ℕ × Fin M × Bool → Ξ)
    (hGradOp : ∀ z ∈ P.domZ, ‖P.gradOp z‖ ≤ G)
    (hGrad : ∀ t < T, ∀ m : Fin M,
      ‖midGrad P O G₀ α K R ξ t m‖ ≤ G ∧ ‖extGrad P O G₀ α K R ξ t m‖ ≤ G) :
    repairedSmoothNoiseTerm P O G₀ α K R T ξ ≤
      Real.sqrt 10 * P.domRadius * α *
        Real.sqrt ((M : ℝ) * Real.log (1 + guessRatio G G₀ ^ 2 * T)) *
        Real.sqrt (∑ t ∈ Finset.range T, ∑ m : Fin M,
          ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ ^ 2) +
        8 * Real.sqrt 2 * (M : ℝ) * G * P.domRadius * (1 + 3 * Real.log (guessRatio G G₀)) := by
  obtain ⟨hsplit, hs₁⟩ := repairedSmoothNoiseTerm_split_le (P := P) (O := O) (G₀ := G₀) (α := α)
    (K := K) (R := R) hG₀ hα hG T ξ hGrad
  rw [hsplit]
  refine add_le_add hs₁ ?_
  have hs₂_m : ∀ m : Fin M, ∑ t ∈ (Finset.range T).filter
      (fun t ↦ G₀ ^ 2 + ∑ τ ∈ Finset.range t, gradProxySq P O G₀ α K R ξ τ m <
        gradProxySq P O G₀ α K R ξ t m),
      ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ *
        ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ≤
      8 * Real.sqrt 2 * G * P.domRadius * (1 + 3 * Real.log (guessRatio G G₀)) := fun m ↦ by
    have hpt : ∀ t ∈ (Finset.range T).filter
        (fun t ↦ G₀ ^ 2 + ∑ τ ∈ Finset.range t, gradProxySq P O G₀ α K R ξ τ m <
          gradProxySq P O G₀ α K R ξ t m),
        ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ *
          ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ≤
        8 * Real.sqrt 2 * G * P.domRadius := fun t ht ↦ by
      have htT := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
      obtain ⟨hmg, heg⟩ := hGrad t htT m
      have hgm := hGradOp _ (midIter_mem_domZ P O G₀ α K R ξ t m)
      have hgs := hGradOp _ (syncAnchor_mem_domZ P O hG₀ hα K R ξ t m)
      have hzeta : ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ ≤ 4 * G := by
        rw [smoothDualNoiseDiff_def]
        have h1 := norm_sub_le (extGrad P O G₀ α K R ξ t m - P.gradOp (midIter P O G₀ α K R ξ t m))
          (midGrad P O G₀ α K R ξ t m - P.gradOp (syncAnchor P O G₀ α K R ξ t m))
        have h2 := norm_sub_le (extGrad P O G₀ α K R ξ t m) (P.gradOp (midIter P O G₀ α K R ξ t m))
        have h3 := norm_sub_le (midGrad P O G₀ α K R ξ t m)
          (P.gradOp (syncAnchor P O G₀ α K R ξ t m))
        linarith
      have hdisp : ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ≤
          2 * Real.sqrt 2 * P.domRadius := by
        have h1 := P.norm_le_sqrt_two_mul_domRadius (midIter_mem_domZ P O G₀ α K R ξ t m)
        have h2 := P.norm_le_sqrt_two_mul_domRadius (endIter_mem_domZ P O G₀ α K R ξ t m)
        linarith [norm_sub_le (midIter P O G₀ α K R ξ t m) (endIter P O G₀ α K R ξ t m)]
      calc ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ *
            ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖
          ≤ (4 * G) * (2 * Real.sqrt 2 * P.domRadius) :=
            mul_le_mul hzeta hdisp (norm_nonneg _) (by positivity)
        _ = 8 * Real.sqrt 2 * G * P.domRadius := by ring
    have hcard := card_filter_gt_partialSum_le hG₀ hG (fun t ↦ gradProxySq P O G₀ α K R ξ t m)
      (fun t _ ↦ gradProxySq_nonneg P O G₀ α K R ξ t m)
      (fun t ht ↦ gradProxySq_le_sq hG₀ hα (hGrad t ht m).1 (hGrad t ht m).2)
    calc ∑ t ∈ _, ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ *
          ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖
        ≤ ∑ _t ∈ _, 8 * Real.sqrt 2 * G * P.domRadius := Finset.sum_le_sum hpt
      _ = ((Finset.range T).filter _).card * (8 * Real.sqrt 2 * G * P.domRadius) := by
          simp [nsmul_eq_mul]
      _ ≤ (1 + 3 * Real.log (guessRatio G G₀)) * (8 * Real.sqrt 2 * G * P.domRadius) :=
          mul_le_mul_of_nonneg_right hcard (by have := P.domRadius_pos; positivity)
      _ = 8 * Real.sqrt 2 * G * P.domRadius * (1 + 3 * Real.log (guessRatio G G₀)) := by ring
  calc ∑ m : Fin M, ∑ t ∈ _, _
      ≤ ∑ _m : Fin M, 8 * Real.sqrt 2 * G * P.domRadius * (1 + 3 * Real.log (guessRatio G G₀)) :=
        Finset.sum_le_sum fun m _ ↦ hs₂_m m
    _ = 8 * Real.sqrt 2 * (M : ℝ) * G * P.domRadius * (1 + 3 * Real.log (guessRatio G G₀)) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

/-- Deterministic pathwise `s₁/s₂` bound for `repairedSmoothNoiseTerm` using Cauchy-Schwarz against
the variance noise sum on the doubling indices `s₂` (used for Theorem 5). -/
theorem repairedSmoothNoiseTerm_le_var (hG₀ : 0 < G₀) (hα : 0 < α) {G : ℝ} (hG : 0 < G)
    (T : ℕ) (ξ : ℕ × Fin M × Bool → Ξ)
    (hGrad : ∀ t < T, ∀ m : Fin M,
      ‖midGrad P O G₀ α K R ξ t m‖ ≤ G ∧ ‖extGrad P O G₀ α K R ξ t m‖ ≤ G) :
    repairedSmoothNoiseTerm P O G₀ α K R T ξ ≤
      Real.sqrt 10 * P.domRadius * α *
        Real.sqrt ((M : ℝ) * Real.log (1 + guessRatio G G₀ ^ 2 * T)) *
        Real.sqrt (∑ t ∈ Finset.range T, ∑ m : Fin M,
          ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ ^ 2) +
        2 * Real.sqrt 2 * P.domRadius * Real.sqrt (1 + 3 * Real.log (guessRatio G G₀)) *
          ∑ m : Fin M, Real.sqrt (∑ t ∈ Finset.range T,
            ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ ^ 2) := by
  obtain ⟨hsplit, hs₁⟩ := repairedSmoothNoiseTerm_split_le (P := P) (O := O) (G₀ := G₀) (α := α)
    (K := K) (R := R) hG₀ hα hG T ξ hGrad
  rw [hsplit]
  refine add_le_add hs₁ ?_
  have h1γ : 0 ≤ 1 + 3 * Real.log (guessRatio G G₀) := by
    have := Real.log_nonneg (one_le_guessRatio hG hG₀); linarith
  have hs₂_m : ∀ m : Fin M, ∑ t ∈ (Finset.range T).filter
      (fun t ↦ G₀ ^ 2 + ∑ τ ∈ Finset.range t, gradProxySq P O G₀ α K R ξ τ m <
        gradProxySq P O G₀ α K R ξ t m),
      ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ *
        ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ≤
      2 * Real.sqrt 2 * P.domRadius * Real.sqrt (1 + 3 * Real.log (guessRatio G G₀)) *
        Real.sqrt (∑ t ∈ Finset.range T, ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ ^ 2) := by
    intro m
    let s₂m := (Finset.range T).filter (fun t ↦
      G₀ ^ 2 + ∑ τ ∈ Finset.range t, gradProxySq P O G₀ α K R ξ τ m <
        gradProxySq P O G₀ α K R ξ t m)
    change ∑ t ∈ s₂m, ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ *
        ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ≤ _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s₂m
      (fun t ↦ ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖)
      (fun t ↦ ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖)
    have hnoise_le : ∑ t ∈ s₂m, ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ ^ 2 ≤
        ∑ t ∈ Finset.range T, ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
    have hdisp_le : ∑ t ∈ s₂m, ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ^ 2 ≤
        (1 + 3 * Real.log (guessRatio G G₀)) * (8 * P.domRadius ^ 2) := by
      have hpt : ∀ t ∈ s₂m, ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ^ 2 ≤
          8 * P.domRadius ^ 2 := fun t _ ↦ by
        have h1 := P.norm_le_sqrt_two_mul_domRadius (midIter_mem_domZ P O G₀ α K R ξ t m)
        have h2 := P.norm_le_sqrt_two_mul_domRadius (endIter_mem_domZ P O G₀ α K R ξ t m)
        have htri : ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ≤
            2 * Real.sqrt 2 * P.domRadius := by
          linarith [norm_sub_le (midIter P O G₀ α K R ξ t m) (endIter P O G₀ α K R ξ t m)]
        calc ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ^ 2
            ≤ (2 * Real.sqrt 2 * P.domRadius) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ = 8 * P.domRadius ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
      have hcard := card_filter_gt_partialSum_le hG₀ hG (fun t ↦ gradProxySq P O G₀ α K R ξ t m)
        (fun t _ ↦ gradProxySq_nonneg P O G₀ α K R ξ t m)
        (fun t ht ↦ gradProxySq_le_sq hG₀ hα (hGrad t ht m).1 (hGrad t ht m).2)
      calc ∑ t ∈ s₂m, ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ^ 2
          ≤ ∑ _t ∈ s₂m, 8 * P.domRadius ^ 2 := Finset.sum_le_sum hpt
        _ = (s₂m.card : ℝ) * (8 * P.domRadius ^ 2) := by simp [nsmul_eq_mul]
        _ ≤ (1 + 3 * Real.log (guessRatio G G₀)) * (8 * P.domRadius ^ 2) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
    have hnoise_nn : 0 ≤ ∑ t ∈ Finset.range T, ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hdisp_nn : 0 ≤ ∑ t ∈ s₂m, ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsq : (∑ t ∈ s₂m, ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ *
        ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖) ^ 2 ≤
        (2 * Real.sqrt 2 * P.domRadius * Real.sqrt (1 + 3 * Real.log (guessRatio G G₀)) *
          Real.sqrt (∑ t ∈ Finset.range T,
            ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ ^ 2)) ^ 2 := by
      calc _ ≤ (∑ t ∈ s₂m, ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ ^ 2) *
              (∑ t ∈ s₂m, ‖midIter P O G₀ α K R ξ t m - endIter P O G₀ α K R ξ t m‖ ^ 2) := hcs
        _ ≤ (∑ t ∈ Finset.range T, ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ ^ 2) *
              ((1 + 3 * Real.log (guessRatio G G₀)) * (8 * P.domRadius ^ 2)) :=
            mul_le_mul hnoise_le hdisp_le hdisp_nn hnoise_nn
        _ = (2 * Real.sqrt 2 * P.domRadius * Real.sqrt (1 + 3 * Real.log (guessRatio G G₀)) *
              Real.sqrt (∑ t ∈ Finset.range T,
                ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ ^ 2)) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
              Real.sq_sqrt h1γ, Real.sq_sqrt hnoise_nn]
            ring
    have hrhs_nn : 0 ≤ 2 * Real.sqrt 2 * P.domRadius *
        Real.sqrt (1 + 3 * Real.log (guessRatio G G₀)) *
        Real.sqrt (∑ t ∈ Finset.range T, ‖smoothDualNoiseDiff P O G₀ α K R ξ t m‖ ^ 2) := by
      have := P.domRadius_pos; positivity
    exact (abs_le_of_sq_le_sq' hsq hrhs_nn).2
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun m _ ↦ hs₂_m m

variable [BorelSpace X] [BorelSpace Y]

private lemma integral_sqrt_sum_smoothDualNoiseDiff_all_le (hG₀ : 0 < G₀) (hα : 0 < α)
    {σ : ℝ} (hσ : O.HasBoundedVariance σ) (T : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) (hM : 0 < M) :
    let A : Ω → ℝ := fun ω ↦ Real.sqrt (∑ t ∈ Finset.range T, ∑ m : Fin M,
      ‖smoothDualNoiseDiff P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2)
    Integrable A μ ∧ ∫ ω, A ω ∂μ ≤ 2 * σ * Real.sqrt (T * M) := by
  have : IsProbabilityMeasure O.law := O.isProb
  have : IsProbabilityMeasure μ := (hLaw (0, ⟨0, hM⟩, false)).isProbabilityMeasure
  obtain ⟨hσ_nn, _⟩ := (O.hasBoundedVariance_iff σ).mp hσ
  let s : Finset (ℕ × Fin M) := Finset.range T ×ˢ (Finset.univ : Finset (Fin M))
  let A : Ω → ℝ := fun ω ↦ Real.sqrt (∑ t ∈ Finset.range T, ∑ m : Fin M,
    ‖smoothDualNoiseDiff P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2)
  have hA_sq_mem : ∀ p ∈ s,
      Integrable (fun ω ↦ ‖smoothDualNoiseDiff P O G₀ α K R (fun q ↦ ξ q ω) p.1 p.2‖ ^ 2) μ :=
    fun p _ ↦ (memLp_two_iff_integrable_sq_norm
      (memLp_smoothDualNoiseDiff hG₀ hα hσ hMeas hIndep hLaw p.1 p.2).aestronglyMeasurable).1
      (memLp_smoothDualNoiseDiff hG₀ hα hσ hMeas hIndep hLaw p.1 p.2)
  have hA_meas : Measurable A := (Finset.measurable_sum (Finset.range T) fun t _ ↦
    Finset.measurable_sum Finset.univ fun m _ ↦
      (measurable_smoothDualNoiseDiff hG₀ hα hMeas t m).norm.pow_const 2).sqrt
  have hA_mem : MemLp A 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm hA_meas.aestronglyMeasurable,
      show (fun ω ↦ ‖A ω‖ ^ 2) = fun ω ↦ ∑ p ∈ s,
          ‖smoothDualNoiseDiff P O G₀ α K R (fun q ↦ ξ q ω) p.1 p.2‖ ^ 2 from funext fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        dsimp only [s]; rw [← Finset.sum_product']]
    exact integrable_finsetSum s hA_sq_mem
  have hint_sq : ∫ ω, A ω ^ 2 ∂μ ≤ (2 * σ * Real.sqrt (T * M)) ^ 2 := by
    rw [show (fun ω ↦ A ω ^ 2) = fun ω ↦ ∑ p ∈ s,
          ‖smoothDualNoiseDiff P O G₀ α K R (fun q ↦ ξ q ω) p.1 p.2‖ ^ 2 from funext fun ω ↦ by
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        dsimp only [s]; rw [← Finset.sum_product'],
      integral_finsetSum s hA_sq_mem]
    calc ∑ p ∈ s, ∫ ω, ‖smoothDualNoiseDiff P O G₀ α K R (fun q ↦ ξ q ω) p.1 p.2‖ ^ 2 ∂μ
        ≤ ∑ _p ∈ s, 4 * σ ^ 2 := Finset.sum_le_sum fun p _ ↦
          integral_norm_sq_smoothDualNoiseDiff_le hG₀ hα hσ hMeas hIndep hLaw p.1 p.2
      _ = (T * M : ℝ) * (4 * σ ^ 2) := by
          simp [s, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin]
      _ = (2 * σ * Real.sqrt (T * M)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  exact ⟨hA_mem.integrable one_le_two,
    (abs_le_of_sq_le_sq' ((sq_integral_le_integral_sq_local hA_mem).trans hint_sq)
      (by positivity)).2⟩

private lemma integral_sqrt_sum_smoothDualNoiseDiff_worker_le (hG₀ : 0 < G₀) (hα : 0 < α)
    {σ : ℝ} (hσ : O.HasBoundedVariance σ) (T : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) (hM : 0 < M) (m : Fin M) :
    let B : Ω → ℝ := fun ω ↦ Real.sqrt (∑ t ∈ Finset.range T,
      ‖smoothDualNoiseDiff P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2)
    Integrable B μ ∧ ∫ ω, B ω ∂μ ≤ 2 * σ * Real.sqrt T := by
  have : IsProbabilityMeasure O.law := O.isProb
  have : IsProbabilityMeasure μ := (hLaw (0, ⟨0, hM⟩, false)).isProbabilityMeasure
  obtain ⟨hσ_nn, _⟩ := (O.hasBoundedVariance_iff σ).mp hσ
  let B : Ω → ℝ := fun ω ↦ Real.sqrt (∑ t ∈ Finset.range T,
    ‖smoothDualNoiseDiff P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2)
  have hB_sq_mem : ∀ t ∈ Finset.range T,
      Integrable (fun ω ↦ ‖smoothDualNoiseDiff P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2) μ :=
    fun t _ ↦ (memLp_two_iff_integrable_sq_norm
      (memLp_smoothDualNoiseDiff hG₀ hα hσ hMeas hIndep hLaw t m).aestronglyMeasurable).1
      (memLp_smoothDualNoiseDiff hG₀ hα hσ hMeas hIndep hLaw t m)
  have hB_meas : Measurable B := (Finset.measurable_sum (Finset.range T) fun t _ ↦
    (measurable_smoothDualNoiseDiff hG₀ hα hMeas t m).norm.pow_const 2).sqrt
  have hB_mem : MemLp B 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm hB_meas.aestronglyMeasurable,
      show (fun ω ↦ ‖B ω‖ ^ 2) = fun ω ↦ ∑ t ∈ Finset.range T,
          ‖smoothDualNoiseDiff P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2 from funext fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]]
    exact integrable_finsetSum (Finset.range T) hB_sq_mem
  have hint_sq : ∫ ω, B ω ^ 2 ∂μ ≤ (2 * σ * Real.sqrt T) ^ 2 := by
    rw [show (fun ω ↦ B ω ^ 2) = fun ω ↦ ∑ t ∈ Finset.range T,
          ‖smoothDualNoiseDiff P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2 from funext fun ω ↦
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      integral_finsetSum (Finset.range T) hB_sq_mem]
    calc ∑ t ∈ Finset.range T,
          ∫ ω, ‖smoothDualNoiseDiff P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2 ∂μ
        ≤ ∑ _t ∈ Finset.range T, 4 * σ ^ 2 := Finset.sum_le_sum fun t _ ↦
          integral_norm_sq_smoothDualNoiseDiff_le hG₀ hα hσ hMeas hIndep hLaw t m
      _ = (T : ℝ) * (4 * σ ^ 2) := by simp [Finset.sum_const, Finset.card_range]
      _ = (2 * σ * Real.sqrt T) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg T)]; ring
  exact ⟨hB_mem.integrable one_le_two,
    (abs_le_of_sq_le_sq' ((sq_integral_le_integral_sq_local hB_mem).trans hint_sq)
      (by positivity)).2⟩

/-- Event-restricted expectation bound for `repairedSmoothNoiseTerm` (gradient-bounded doubling
variant): if `‖midGrad‖, ‖extGrad‖ ≤ G` a.e. on `E` and `‖P.gradOp z‖ ≤ G` on `P.domZ`, then
under `O.HasBoundedVariance σ`, `∫ ω in E, repairedSmoothNoiseTerm ... ∂μ` satisfies the
`γ`-free `σ` variance rate plus `8 √2 M G D (1 + 3 log γ)`. -/
theorem setIntegral_repairedSmoothNoiseTerm_le_det (hG₀ : 0 < G₀) (hα : 0 < α)
    {G σ : ℝ} (hG : 0 < G) (hσ : O.HasBoundedVariance σ) (T : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) {E : Set Ω} (hE : MeasurableSet E)
    (hGradOp : ∀ z ∈ P.domZ, ‖P.gradOp z‖ ≤ G)
    (hAE : ∀ᵐ ω ∂μ, ω ∈ E → ∀ t < T, ∀ m : Fin M,
      ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ≤ G ∧
        ‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ≤ G) :
    ∫ ω in E, repairedSmoothNoiseTerm P O G₀ α K R T (fun q ↦ ξ q ω) ∂μ ≤
      2 * Real.sqrt 10 * σ * P.domRadius * α * (M : ℝ) *
        Real.sqrt (T * Real.log (1 + guessRatio G G₀ ^ 2 * T)) +
      8 * Real.sqrt 2 * (M : ℝ) * G * P.domRadius * (1 + 3 * Real.log (guessRatio G G₀)) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [repairedSmoothNoiseTerm_def]
  · have : IsProbabilityMeasure O.law := O.isProb
    have : IsProbabilityMeasure μ := (hLaw (0, ⟨0, hM⟩, false)).isProbabilityMeasure
    obtain ⟨hσ_nn, _⟩ := (O.hasBoundedVariance_iff σ).mp hσ
    obtain ⟨hA_int, hA_bd⟩ := integral_sqrt_sum_smoothDualNoiseDiff_all_le (P := P) (O := O)
      hG₀ hα hσ T hMeas hIndep hLaw hM
    let C₁ : ℝ := Real.sqrt 10 * P.domRadius * α *
      Real.sqrt ((M : ℝ) * Real.log (1 + guessRatio G G₀ ^ 2 * T))
    let C₂ : ℝ := 8 * Real.sqrt 2 * (M : ℝ) * G * P.domRadius *
      (1 + 3 * Real.log (guessRatio G G₀))
    let A : Ω → ℝ := fun ω ↦ Real.sqrt (∑ t ∈ Finset.range T, ∑ m : Fin M,
      ‖smoothDualNoiseDiff P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2)
    have hC₁_nn : 0 ≤ C₁ := by have := P.domRadius_pos; positivity
    have h1γ := one_le_guessRatio hG hG₀
    have hC₂_nn : 0 ≤ C₂ := by
      have := P.domRadius_pos; have := Real.log_nonneg h1γ; positivity
    have hV_int := integrable_repairedSmoothNoiseTerm (P := P) (O := O) (K := K) (R := R)
      hG₀ hα hσ T hMeas hIndep hLaw
    have hbound_int : Integrable (fun ω ↦ C₁ * A ω + C₂) μ :=
      (hA_int.const_mul C₁).add (integrable_const C₂)
    have hae_E : ∀ᵐ ω ∂(μ.restrict E),
        repairedSmoothNoiseTerm P O G₀ α K R T (fun q ↦ ξ q ω) ≤ C₁ * A ω + C₂ := by
      rw [ae_restrict_iff' hE]
      filter_upwards [hAE] with ω hω hωE
      exact repairedSmoothNoiseTerm_le_det hG₀ hα hG T _ hGradOp (hω hωE)
    have hmono_E : ∫ ω in E, repairedSmoothNoiseTerm P O G₀ α K R T (fun q ↦ ξ q ω) ∂μ ≤
        ∫ ω in E, (C₁ * A ω + C₂) ∂μ :=
      integral_mono_ae hV_int.integrableOn hbound_int.integrableOn hae_E
    have hset_le : ∫ ω in E, (C₁ * A ω + C₂) ∂μ ≤ ∫ ω, (C₁ * A ω + C₂) ∂μ :=
      setIntegral_le_integral hbound_int
        (Filter.Eventually.of_forall fun ω ↦ add_nonneg (mul_nonneg hC₁_nn (Real.sqrt_nonneg _))
          hC₂_nn)
    have hint_eq : ∫ ω, (C₁ * A ω + C₂) ∂μ = C₁ * ∫ ω, A ω ∂μ + C₂ := by
      rw [integral_add (hA_int.const_mul C₁) (integrable_const C₂), integral_const_mul,
        integral_const, probReal_univ, one_smul]
    have hA_sq : Real.sqrt (T * M : ℝ) = Real.sqrt T * Real.sqrt M :=
      Real.sqrt_mul (Nat.cast_nonneg T) _
    have hC₁_sq : Real.sqrt ((M : ℝ) * Real.log (1 + guessRatio G G₀ ^ 2 * T)) =
        Real.sqrt M * Real.sqrt (Real.log (1 + guessRatio G G₀ ^ 2 * T)) :=
      Real.sqrt_mul (Nat.cast_nonneg M) _
    have hsqM : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg M)
    have hprod : C₁ * (2 * σ * Real.sqrt (T * M)) =
        2 * Real.sqrt 10 * σ * P.domRadius * α * (M : ℝ) *
          Real.sqrt (T * Real.log (1 + guessRatio G G₀ ^ 2 * T)) := by
      dsimp only [C₁]
      rw [hC₁_sq, hA_sq]
      calc Real.sqrt 10 * P.domRadius * α *
            (Real.sqrt M * Real.sqrt (Real.log (1 + guessRatio G G₀ ^ 2 * T))) *
            (2 * σ * (Real.sqrt T * Real.sqrt M))
          = 2 * Real.sqrt 10 * σ * P.domRadius * α * (Real.sqrt M * Real.sqrt M) *
              (Real.sqrt T * Real.sqrt (Real.log (1 + guessRatio G G₀ ^ 2 * T))) := by ring
        _ = 2 * Real.sqrt 10 * σ * P.domRadius * α * (M : ℝ) *
              Real.sqrt (T * Real.log (1 + guessRatio G G₀ ^ 2 * T)) := by
            rw [hsqM, ← Real.sqrt_mul (Nat.cast_nonneg T)]
    have hmul_bd := mul_le_mul_of_nonneg_left hA_bd hC₁_nn
    linarith [hmono_E, hset_le, hint_eq, hprod, hmul_bd]

/-- Full-expectation bound for `repairedSmoothNoiseTerm` under `O.IsBounded G` and
`O.HasBoundedVariance σ` (Theorem 2 smooth variance rate without polynomial `γ`). -/
theorem integral_repairedSmoothNoiseTerm_le_det (hG₀ : 0 < G₀) (hα : 0 < α)
    {G σ : ℝ} (hG : O.IsBounded G) (hσ : O.HasBoundedVariance σ) (T : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) :
    ∫ ω, repairedSmoothNoiseTerm P O G₀ α K R T (fun q ↦ ξ q ω) ∂μ ≤
      2 * Real.sqrt 10 * σ * P.domRadius * α * (M : ℝ) *
        Real.sqrt (T * Real.log (1 + guessRatio G G₀ ^ 2 * T)) +
      8 * Real.sqrt 2 * (M : ℝ) * G * P.domRadius * (1 + 3 * Real.log (guessRatio G G₀)) := by
  have hGradOp : ∀ z ∈ P.domZ, ‖P.gradOp z‖ ≤ G :=
    fun z hz ↦ O.norm_gradOp_le_of_isBounded hG hz
  have hAE : ∀ᵐ ω ∂μ, ω ∈ (Set.univ : Set Ω) → ∀ t < T, ∀ m : Fin M,
      ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ≤ G ∧
        ‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ≤ G := by
    filter_upwards [ae_grad_norm_le_local hG₀ hα hLaw hG T] with ω hω _
    exact hω
  simpa only [setIntegral_univ] using
    setIntegral_repairedSmoothNoiseTerm_le_det (P := P) (O := O) (G₀ := G₀) (α := α)
      (K := K) (R := R) hG₀ hα ((O.isBounded_iff G).mp hG).1 hσ T hMeas hIndep hLaw
      MeasurableSet.univ hGradOp hAE

/-- Event-restricted expectation bound for `repairedSmoothNoiseTerm` (variance-bounded doubling
variant used for Theorem 5). -/
theorem setIntegral_repairedSmoothNoiseTerm_le_var (hG₀ : 0 < G₀) (hα : 0 < α)
    {G σ : ℝ} (hG : 0 < G) (hσ : O.HasBoundedVariance σ) (T : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) {E : Set Ω} (hE : MeasurableSet E)
    (hAE : ∀ᵐ ω ∂μ, ω ∈ E → ∀ t < T, ∀ m : Fin M,
      ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ≤ G ∧
        ‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ≤ G) :
    ∫ ω in E, repairedSmoothNoiseTerm P O G₀ α K R T (fun q ↦ ξ q ω) ∂μ ≤
      2 * Real.sqrt 10 * σ * P.domRadius * α * (M : ℝ) *
        Real.sqrt (T * Real.log (1 + guessRatio G G₀ ^ 2 * T)) +
      4 * Real.sqrt 2 * σ * P.domRadius * (M : ℝ) * Real.sqrt T *
        Real.sqrt (1 + 3 * Real.log (guessRatio G G₀)) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [repairedSmoothNoiseTerm_def]
  · have : IsProbabilityMeasure O.law := O.isProb
    have : IsProbabilityMeasure μ := (hLaw (0, ⟨0, hM⟩, false)).isProbabilityMeasure
    obtain ⟨hσ_nn, _⟩ := (O.hasBoundedVariance_iff σ).mp hσ
    obtain ⟨hA_int, hA_bd⟩ := integral_sqrt_sum_smoothDualNoiseDiff_all_le (P := P) (O := O)
      hG₀ hα hσ T hMeas hIndep hLaw hM
    have hB_res : ∀ m : Fin M,
        Integrable (fun ω ↦ Real.sqrt (∑ t ∈ Finset.range T,
          ‖smoothDualNoiseDiff P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2)) μ ∧
        ∫ ω, Real.sqrt (∑ t ∈ Finset.range T,
          ‖smoothDualNoiseDiff P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2) ∂μ ≤
          2 * σ * Real.sqrt T := fun m ↦
      integral_sqrt_sum_smoothDualNoiseDiff_worker_le (P := P) (O := O)
        hG₀ hα hσ T hMeas hIndep hLaw hM m
    let C₁ : ℝ := Real.sqrt 10 * P.domRadius * α *
      Real.sqrt ((M : ℝ) * Real.log (1 + guessRatio G G₀ ^ 2 * T))
    let C₃ : ℝ := 2 * Real.sqrt 2 * P.domRadius * Real.sqrt (1 + 3 * Real.log (guessRatio G G₀))
    let A : Ω → ℝ := fun ω ↦ Real.sqrt (∑ t ∈ Finset.range T, ∑ m : Fin M,
      ‖smoothDualNoiseDiff P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2)
    let B : Fin M → Ω → ℝ := fun m ω ↦ Real.sqrt (∑ t ∈ Finset.range T,
      ‖smoothDualNoiseDiff P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2)
    have hC₁_nn : 0 ≤ C₁ := by have := P.domRadius_pos; positivity
    have hC₃_nn : 0 ≤ C₃ := by have := P.domRadius_pos; positivity
    have hV_int := integrable_repairedSmoothNoiseTerm (P := P) (O := O) (K := K) (R := R)
      hG₀ hα hσ T hMeas hIndep hLaw
    have hsumB_int : Integrable (fun ω ↦ ∑ m : Fin M, B m ω) μ :=
      integrable_finsetSum Finset.univ fun m _ ↦ (hB_res m).1
    have hbound_int : Integrable (fun ω ↦ C₁ * A ω + C₃ * ∑ m : Fin M, B m ω) μ :=
      (hA_int.const_mul C₁).add (hsumB_int.const_mul C₃)
    have hae_E : ∀ᵐ ω ∂(μ.restrict E),
        repairedSmoothNoiseTerm P O G₀ α K R T (fun q ↦ ξ q ω) ≤
          C₁ * A ω + C₃ * ∑ m : Fin M, B m ω := by
      rw [ae_restrict_iff' hE]
      filter_upwards [hAE] with ω hω hωE
      exact repairedSmoothNoiseTerm_le_var hG₀ hα hG T _ (hω hωE)
    have hmono_E : ∫ ω in E, repairedSmoothNoiseTerm P O G₀ α K R T (fun q ↦ ξ q ω) ∂μ ≤
        ∫ ω in E, (C₁ * A ω + C₃ * ∑ m : Fin M, B m ω) ∂μ :=
      integral_mono_ae hV_int.integrableOn hbound_int.integrableOn hae_E
    have hset_le : ∫ ω in E, (C₁ * A ω + C₃ * ∑ m : Fin M, B m ω) ∂μ ≤
        ∫ ω, (C₁ * A ω + C₃ * ∑ m : Fin M, B m ω) ∂μ :=
      setIntegral_le_integral hbound_int (Filter.Eventually.of_forall fun ω ↦
        add_nonneg (mul_nonneg hC₁_nn (Real.sqrt_nonneg _))
          (mul_nonneg hC₃_nn (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)))
    have hint_eq : ∫ ω, (C₁ * A ω + C₃ * ∑ m : Fin M, B m ω) ∂μ =
        C₁ * ∫ ω, A ω ∂μ + C₃ * ∑ m : Fin M, ∫ ω, B m ω ∂μ := by
      rw [integral_add (hA_int.const_mul C₁) (hsumB_int.const_mul C₃), integral_const_mul,
        integral_const_mul, integral_finsetSum Finset.univ fun m _ ↦ (hB_res m).1]
    have hsumB_bd : ∑ m : Fin M, ∫ ω, B m ω ∂μ ≤ (M : ℝ) * (2 * σ * Real.sqrt T) :=
      (Finset.sum_le_sum fun m _ ↦ (hB_res m).2).trans_eq (by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin])
    have hA_sq : Real.sqrt (T * M : ℝ) = Real.sqrt T * Real.sqrt M :=
      Real.sqrt_mul (Nat.cast_nonneg T) _
    have hC₁_sq : Real.sqrt ((M : ℝ) * Real.log (1 + guessRatio G G₀ ^ 2 * T)) =
        Real.sqrt M * Real.sqrt (Real.log (1 + guessRatio G G₀ ^ 2 * T)) :=
      Real.sqrt_mul (Nat.cast_nonneg M) _
    have hsqM : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg M)
    have hprod1 : C₁ * (2 * σ * Real.sqrt (T * M)) =
        2 * Real.sqrt 10 * σ * P.domRadius * α * (M : ℝ) *
          Real.sqrt (T * Real.log (1 + guessRatio G G₀ ^ 2 * T)) := by
      dsimp only [C₁]
      rw [hC₁_sq, hA_sq]
      calc Real.sqrt 10 * P.domRadius * α *
            (Real.sqrt M * Real.sqrt (Real.log (1 + guessRatio G G₀ ^ 2 * T))) *
            (2 * σ * (Real.sqrt T * Real.sqrt M))
          = 2 * Real.sqrt 10 * σ * P.domRadius * α * (Real.sqrt M * Real.sqrt M) *
              (Real.sqrt T * Real.sqrt (Real.log (1 + guessRatio G G₀ ^ 2 * T))) := by ring
        _ = 2 * Real.sqrt 10 * σ * P.domRadius * α * (M : ℝ) *
              Real.sqrt (T * Real.log (1 + guessRatio G G₀ ^ 2 * T)) := by
            rw [hsqM, ← Real.sqrt_mul (Nat.cast_nonneg T)]
    have hprod2 : C₃ * ((M : ℝ) * (2 * σ * Real.sqrt T)) =
        4 * Real.sqrt 2 * σ * P.domRadius * (M : ℝ) * Real.sqrt T *
          Real.sqrt (1 + 3 * Real.log (guessRatio G G₀)) := by
      dsimp only [C₃]; ring
    have h1 := mul_le_mul_of_nonneg_left hA_bd hC₁_nn
    have h2 := mul_le_mul_of_nonneg_left hsumB_bd hC₃_nn
    linarith [hmono_E, hset_le, hint_eq, hprod1, hprod2, h1, h2]

/-- Full-expectation bound for `repairedSmoothNoiseTerm` under `O.IsBounded G` and
`O.HasBoundedVariance σ` using variance-bounded doubling (Theorem 5 without polynomial `γ`). -/
theorem integral_repairedSmoothNoiseTerm_le_var (hG₀ : 0 < G₀) (hα : 0 < α)
    {G σ : ℝ} (hG : O.IsBounded G) (hσ : O.HasBoundedVariance σ) (T : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) :
    ∫ ω, repairedSmoothNoiseTerm P O G₀ α K R T (fun q ↦ ξ q ω) ∂μ ≤
      2 * Real.sqrt 10 * σ * P.domRadius * α * (M : ℝ) *
        Real.sqrt (T * Real.log (1 + guessRatio G G₀ ^ 2 * T)) +
      4 * Real.sqrt 2 * σ * P.domRadius * (M : ℝ) * Real.sqrt T *
        Real.sqrt (1 + 3 * Real.log (guessRatio G G₀)) := by
  have hAE : ∀ᵐ ω ∂μ, ω ∈ (Set.univ : Set Ω) → ∀ t < T, ∀ m : Fin M,
      ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ≤ G ∧
        ‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ≤ G := by
    filter_upwards [ae_grad_norm_le_local hG₀ hα hLaw hG T] with ω hω _
    exact hω
  simpa only [setIntegral_univ] using
    setIntegral_repairedSmoothNoiseTerm_le_var (P := P) (O := O) (G₀ := G₀) (α := α)
      (K := K) (R := R) hG₀ hα ((O.isBounded_iff G).mp hG).1 hσ T hMeas hIndep hLaw
      MeasurableSet.univ hAE


end DoublingSplit

end DoublingNoiseBounds

end Papers.arxiv_2106_10022
