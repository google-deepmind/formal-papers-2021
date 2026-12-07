module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Huillet, Martin Möhle, "Asymptotic
   genealogies for a class of generalized Wright-Fisher models", arXiv:2106.10939,
   https://arxiv.org/abs/2106.10939. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.Coalescent.DomainOfAttraction
public import Papers.arxiv_2106_10939.BolthausenRegime
public import Papers.arxiv_2106_10939.DiscreteRegime
public import Papers.arxiv_2106_10939.KingmanBoundary
public import TauCeti.Probability.Distributions.YuleSimon.Basic

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.LargeOrder
import PaperLib.Probability.Distributions.ExponentiatedWeibull
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2106_10939.BetaRegime
import Papers.arxiv_2106_10939.KingmanRegime
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Distributions.YuleSimon.Moments

/-!
# Discrete-Tail Example 3: Yule–Simon Distribution

This module formalizes Example 3 from Section 3 of Thierry Huillet and
Martin Möhle, *Asymptotic genealogies for a class of generalized Wright–Fisher models*
(`arXiv:2106.10939v2`):

* **Example 3 (Yule–Simon distribution)**: canonical `yuleSimonRealMeasure α` ($\alpha > 0$),
  exact PMF and tail formulas, `HasRegularTail` with $\ell \equiv \Gamma(\alpha + 1)$, falling
  factorial moments $\mathbb{E}[(X)_k] = \alpha k! \mathrm{B}(\alpha - k, k)$ ($k < \alpha$),
  mean $\mu = \alpha / (\alpha - 1)$ ($\alpha > 1$), second moment
  $\rho = \alpha^2 / ((\alpha - 1)(\alpha - 2))$ ($\alpha > 2$), and all five coalescent regimes
  ($\alpha > 2$, $\alpha = 2$, $1 < \alpha < 2$, $\alpha = 1$, $0 < \alpha < 1$) with simplified
  $c_N$ asymptotics.

See `Papers/arxiv_2106_10939/ExamplesDiscreteSibuya.lean` for Examples 4 and 5.

## Source correspondence

* `main.tex` (`arXiv:2106.10939v2`), Section 3 (`\label{examples}`,
  Example 3 lines 628–673).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2106_10939

open scoped ENNReal Nat Topology Asymptotics
open MeasureTheory ProbabilityTheory Filter Set Asymptotics Polynomial

/-! ### 0. Shared Discrete Pushforward and Log-Integral Helpers -/

section Helpers

private lemma isProbabilityMeasure_map_natCast (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (ν.map (Nat.cast : ℕ → ℝ)) :=
  ⟨by rw [Measure.map_apply measurable_from_top MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩

private lemma isIIDPosSeq_map_natCast {ν : Measure ℕ} [IsProbabilityMeasure ν] (h0 : ν {0} = 0) :
    IsIIDPosSeq (canonicalIIDMeasure (ν.map (Nat.cast : ℕ → ℝ))) canonicalIIDSeq := by
  have := isProbabilityMeasure_map_natCast ν
  refine isIIDPosSeq_canonicalIID (MeasurableEmbedding.natCast.ae_map_iff.mpr (ae_iff.mpr ?_))
  simpa only [show {k : ℕ | ¬ (0 : ℝ) < (k : ℝ)} = {0} by ext k; simp] using h0

private lemma logIntegralStar_const (c : ℝ) {x : ℝ} (hx : 0 < x) :
    logIntegralStar (fun _ ↦ c) x = c * Real.log x := by
  rw [logIntegralStar_apply]
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one hx, div_one]

private lemma descPochhammer_int_smeval_eq_eval (x : ℝ) (n : ℕ) :
    (descPochhammer ℤ n).smeval x = (descPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_right,
      Polynomial.smeval_mul, Polynomial.eval_mul, ih]
    simp [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]

private lemma prod_range_le_of_nonneg (k : ℕ) {f g : ℕ → ℝ}
    (hf : ∀ j ∈ Finset.range k, 0 ≤ f j) (hfg : ∀ j ∈ Finset.range k, f j ≤ g j) :
    ∏ j ∈ Finset.range k, f j ≤ ∏ j ∈ Finset.range k, g j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hmem : ∀ j ∈ Finset.range k, j ∈ Finset.range (k + 1) := fun j hj ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))
    exact mul_le_mul (ih (fun j hj ↦ hf j (hmem j hj)) (fun j hj ↦ hfg j (hmem j hj)))
      (hfg k (Finset.mem_range.mpr (Nat.lt_succ_self k)))
      (hf k (Finset.mem_range.mpr (Nat.lt_succ_self k)))
      (Finset.prod_nonneg fun j hj ↦ (hf j (hmem j hj)).trans (hfg j (hmem j hj)))

end Helpers

/-! ### 1. Example 3: Yule–Simon Distribution (`main.tex:628–673`) -/

section YuleSimonExample

/-- Real-valued Yule–Simon distribution with shape parameter $\alpha > 0$, defined as the
pushforward of `TauCeti.Probability.yuleSimonMeasure α` along `Nat.cast : ℕ → ℝ`. -/
noncomputable def yuleSimonRealMeasure (α : ℝ) : Measure ℝ :=
  (TauCeti.Probability.yuleSimonMeasure α).map (Nat.cast : ℕ → ℝ)

lemma yuleSimonRealMeasure_def (α : ℝ) :
    yuleSimonRealMeasure α = (TauCeti.Probability.yuleSimonMeasure α).map (Nat.cast : ℕ → ℝ) := by
  rfl

/-- For $\alpha > 0$, `yuleSimonRealMeasure α` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_yuleSimonRealMeasure {α : ℝ} (hα : 0 < α) :
    IsProbabilityMeasure (yuleSimonRealMeasure α) := by
  have := TauCeti.Probability.isProbabilityMeasure_yuleSimonMeasure hα
  exact isProbabilityMeasure_map_natCast (TauCeti.Probability.yuleSimonMeasure α)

/-- For $\alpha > 0$, the canonical i.i.d. coordinate sequence under `yuleSimonRealMeasure α`
satisfies `IsIIDPosSeq`. -/
theorem isIIDPosSeq_yuleSimon {α : ℝ} (hα : 0 < α) :
    IsIIDPosSeq (canonicalIIDMeasure (yuleSimonRealMeasure α)) canonicalIIDSeq := by
  have := TauCeti.Probability.isProbabilityMeasure_yuleSimonMeasure hα
  exact isIIDPosSeq_map_natCast (TauCeti.Probability.yuleSimonMeasure_singleton_zero α)

/-- **Example 3 PMF (Beta form)**: $\mathbb{P}(X = k) = \alpha \mathrm{B}(\alpha + 1, k)$ for
$\alpha > 0$ and $k \in \mathbb{N}_0$. -/
theorem yuleSimonMeasure_real_singleton_eq_beta {α : ℝ} (hα : 0 < α) (k : ℕ) :
    (TauCeti.Probability.yuleSimonMeasure α).real {k} =
      α * ProbabilityTheory.beta (α + 1) k := by
  rw [TauCeti.Probability.yuleSimonMeasure_real_singleton hα k,
    TauCeti.Probability.yuleSimonWeightReal_def, ProbabilityTheory.beta_comm]

/-- **Example 3 PMF (Gamma form)**:
$\mathbb{P}(X = k) = \alpha \Gamma(\alpha + 1) \Gamma(k) / \Gamma(\alpha + 1 + k)$ for
$\alpha > 0$ and $k \ge 1$. -/
theorem yuleSimonMeasure_real_singleton_eq_gamma {α : ℝ} (hα : 0 < α) {k : ℕ} (_hk : 1 ≤ k) :
    (TauCeti.Probability.yuleSimonMeasure α).real {k} =
      α * Real.Gamma (α + 1) * Real.Gamma k / Real.Gamma (α + 1 + k) := by
  rw [yuleSimonMeasure_real_singleton_eq_beta hα k, ProbabilityTheory.beta]
  ring

/-- **Example 3 tail formula on $\mathbb{N}_0$**:
$\mathbb{P}(X > k) = \Gamma(\alpha + 1) \Gamma(k + 1) / \Gamma(k + \alpha + 1)$ for all
$k \in \mathbb{N}_0$ ($\alpha > 0$). -/
theorem yuleSimonMeasure_real_Ioi_eq_gamma {α : ℝ} (hα : 0 < α) (k : ℕ) :
    (TauCeti.Probability.yuleSimonMeasure α).real (Ioi k) =
      Real.Gamma (α + 1) * Real.Gamma ((k : ℝ) + 1) / Real.Gamma ((k : ℝ) + α + 1) := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [Nat.cast_zero, zero_add, zero_add, Real.Gamma_one, mul_one,
      div_self (Real.Gamma_pos_of_pos (by positivity)).ne',
      TauCeti.Probability.yuleSimonMeasure_real_Ioi_zero hα]
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    rw [TauCeti.Probability.yuleSimonMeasure_real_Ioi hα hk, ProbabilityTheory.beta,
      Real.Gamma_add_one hk_pos.ne']
    have hsum : (k : ℝ) + (α + 1) = (k : ℝ) + α + 1 := by ring
    rw [hsum]
    ring

/-- **Example 3 tail formula on $[0, \infty)$**:
$\mathbb{P}(X > x) = \Gamma(\alpha + 1) \Gamma(\lfloor x \rfloor + 1) /
\Gamma(\lfloor x \rfloor + α + 1)$ for all $x \ge 0$ ($\alpha > 0$). -/
theorem yuleSimonRealMeasure_real_Ioi_of_nonneg {α : ℝ} (hα : 0 < α) {x : ℝ} (hx : 0 ≤ x) :
    (yuleSimonRealMeasure α).real (Ioi x) =
      Real.Gamma (α + 1) * Real.Gamma ((⌊x⌋₊ : ℝ) + 1) / Real.Gamma ((⌊x⌋₊ : ℝ) + α + 1) := by
  rw [yuleSimonRealMeasure_def, Measure.real_def,
    Measure.map_apply measurable_from_top measurableSet_Ioi,
    show (Nat.cast : ℕ → ℝ) ⁻¹' Ioi x = Ioi ⌊x⌋₊ from by
      ext n; simp only [mem_preimage, mem_Ioi]; exact (Nat.floor_lt hx).symm,
    ← Measure.real_def, yuleSimonMeasure_real_Ioi_eq_gamma hα ⌊x⌋₊]

/-- **Example 3 tail asymptotic**: $\mathbb{P}(X > x) \sim \Gamma(\alpha + 1) x^{-\alpha}$ as
$x \to +\infty$ ($\alpha > 0$). -/
theorem isEquivalent_yuleSimon_tail {α : ℝ} (hα : 0 < α) :
    (fun x : ℝ ↦ (yuleSimonRealMeasure α).real (Ioi x)) ~[atTop]
      (fun x : ℝ ↦ Real.Gamma (α + 1) * x ^ (-α)) := by
  have hfloor_top : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
  have hG := (Real.isEquivalent_Gamma_add_div_Gamma 1 (α + 1)).comp_tendsto hfloor_top
  have hG' : (fun x : ℝ ↦ Real.Gamma ((⌊x⌋₊ : ℝ) + 1) / Real.Gamma ((⌊x⌋₊ : ℝ) + α + 1)) ~[atTop]
      (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) ^ (-α)) := by
    refine (hG.congr_left (Eventually.of_forall fun x ↦ ?_)).congr_right
      (Eventually.of_forall fun x ↦ ?_)
    · dsimp only [Function.comp_apply]; rw [add_assoc (⌊x⌋₊ : ℝ) α 1, add_comm α 1]
    · dsimp only [Function.comp_apply]; rw [show (1 : ℝ) - (α + 1) = -α by ring]
  have hrat : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) / x) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ ↦ (1 : ℝ) - 1 / x) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    rw [sub_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds
      ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_)
      ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_)
    · have hx0 : 0 < x := zero_lt_one.trans_le hx
      rw [le_div_iff₀ hx0, sub_mul, one_mul, div_mul_cancel₀ _ hx0.ne']
      linarith [Nat.lt_floor_add_one x]
    · have hx0 : 0 < x := zero_lt_one.trans_le hx
      exact (div_le_one hx0).mpr (Nat.floor_le hx0.le)
  have hrpow : (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) ^ (-α)) ~[atTop] (fun x : ℝ ↦ x ^ (-α)) := by
    refine isEquivalent_of_tendsto_one ?_
    have hp := hrat.rpow_const (p := -α) (Or.inl one_ne_zero)
    rw [Real.one_rpow] at hp
    refine hp.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_)
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    have hf0 : 0 ≤ (⌊x⌋₊ : ℝ) := Nat.cast_nonneg _
    dsimp only [Pi.div_apply]
    rw [Real.div_rpow hf0 hx0.le]
  have hmul := (IsEquivalent.refl (u := fun _ : ℝ ↦ Real.Gamma (α + 1))).mul (hG'.trans hrpow)
  refine hmul.congr_left ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
  dsimp only [Pi.mul_apply]
  rw [yuleSimonRealMeasure_real_Ioi_of_nonneg hα hx, mul_div_assoc']

/-- **Example 3 regular-tail condition**: the canonical Yule–Simon model
($\alpha > 0$) satisfies `HasRegularTail` with index $\alpha$ and constant slowly varying factor
$\ell \equiv \Gamma(\alpha + 1)$. -/
theorem hasRegularTail_yuleSimon {α : ℝ} (hα : 0 < α) :
    HasRegularTail (canonicalIIDMeasure (yuleSimonRealMeasure α)) canonicalIIDSeq α
      (fun _ ↦ Real.Gamma (α + 1)) := by
  have := isProbabilityMeasure_yuleSimonRealMeasure hα
  have hX := isIIDPosSeq_yuleSimon hα
  have hΓ : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by positivity)
  refine ⟨measurable_const, fun _ _ ↦ hΓ, isSlowlyVarying_const hΓ, ?_⟩
  have heq : (fun x : ℝ ↦
      (canonicalIIDMeasure (yuleSimonRealMeasure α)).real {ω | x < canonicalIIDSeq 0 ω}) =
      fun x : ℝ ↦ (yuleSimonRealMeasure α).real (Ioi x) := funext fun x ↦ by
    conv_rhs => rw [← lawX_canonicalIID (yuleSimonRealMeasure α)]
    rw [lawX_def, Measure.real_def, Measure.real_def,
      Measure.map_apply (hX.measurable 0) measurableSet_Ioi]
    rfl
  rw [heq]
  exact (isEquivalent_yuleSimon_tail hα).trans
    (EventuallyEq.isEquivalent (Eventually.of_forall fun x ↦ mul_comm _ _))

/-- **Example 3 falling factorial integrability**: for $\alpha > 0$ and $k \in \mathbb{N}_0$,
$(X_0)_k$ is integrable if and only if $k < \alpha$. -/
theorem integrable_descFactorial_yuleSimon_iff {α : ℝ} (hα : 0 < α) (k : ℕ) :
    Integrable (fun ω ↦ (descPochhammer ℝ k).eval (canonicalIIDSeq 0 ω))
      (canonicalIIDMeasure (yuleSimonRealMeasure α)) ↔ (k : ℝ) < α := by
  have := isProbabilityMeasure_yuleSimonRealMeasure hα
  have := TauCeti.Probability.isProbabilityMeasure_yuleSimonMeasure hα
  have hX := isIIDPosSeq_yuleSimon hα
  have hmap : (canonicalIIDMeasure (yuleSimonRealMeasure α)).map (canonicalIIDSeq 0) =
      yuleSimonRealMeasure α := by
    rw [canonicalIIDMeasure_def, canonicalIIDSeq_def, Measure.infinitePi_map_eval]
  have hint_eq : Integrable (fun ω ↦ (descPochhammer ℝ k).eval (canonicalIIDSeq 0 ω))
      (canonicalIIDMeasure (yuleSimonRealMeasure α)) ↔
      Integrable (fun n : ℕ ↦ (descPochhammer ℝ k).eval (n : ℝ))
        (TauCeti.Probability.yuleSimonMeasure α) := by
    change Integrable ((fun x : ℝ ↦ (descPochhammer ℝ k).eval x) ∘ canonicalIIDSeq 0)
      (canonicalIIDMeasure (yuleSimonRealMeasure α)) ↔ _
    rw [← integrable_map_measure (descPochhammer ℝ k).continuous.aestronglyMeasurable
      (hX.measurable 0).aemeasurable, hmap, yuleSimonRealMeasure_def,
      MeasurableEmbedding.natCast.integrable_map_iff]
    rfl
  have hpow_eq : (k : ℝ) < α ↔
      Integrable (fun n : ℕ ↦ (n : ℝ) ^ k) (TauCeti.Probability.yuleSimonMeasure α) := by
    rw [← TauCeti.Probability.integrable_pow_map_cast_yuleSimonMeasure_iff hα k,
      MeasurableEmbedding.natCast.integrable_map_iff]
    rfl
  rw [hint_eq, hpow_eq]
  have hdesc_le : ∀ n : ℕ, ‖(descPochhammer ℝ k).eval (n : ℝ)‖ ≤ (n : ℝ) ^ k := fun n ↦ by
    rw [descPochhammer_eval_eq_descFactorial, Real.norm_natCast]
    rcases lt_or_ge n k with hnk | hkn
    · rw [Nat.descFactorial_of_lt hnk, Nat.cast_zero]
      exact pow_nonneg (Nat.cast_nonneg n) k
    · rw [← descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_prod_range]
      have hprod_le : ∏ j ∈ Finset.range k, ((n : ℝ) - (j : ℝ)) ≤
          ∏ _j ∈ Finset.range k, (n : ℝ) :=
        prod_range_le_of_nonneg k
          (fun j hj ↦ sub_nonneg.mpr
            (Nat.cast_le.mpr (by have := Finset.mem_range.mp hj; omega)))
          (fun j _ ↦ sub_le_self (n : ℝ) (Nat.cast_nonneg j))
      simpa only [Finset.prod_const, Finset.card_range] using hprod_le
  have hpow_le : ∀ n : ℕ, ‖(n : ℝ) ^ k‖ ≤
      (2 : ℝ) ^ k * ‖(descPochhammer ℝ k).eval (n : ℝ)‖ + (2 * (k : ℝ)) ^ k := fun n ↦ by
    rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) k),
      descPochhammer_eval_eq_descFactorial, Real.norm_natCast]
    rcases le_or_gt n (2 * k) with hnk | hkn
    · have h1 : (n : ℝ) ^ k ≤ (2 * (k : ℝ)) ^ k :=
        pow_le_pow_left₀ (Nat.cast_nonneg n) (by exact_mod_cast hnk) k
      have h2 : 0 ≤ (2 : ℝ) ^ k * ((n.descFactorial k : ℕ) : ℝ) := by positivity
      linarith
    · rw [← descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_prod_range]
      have hprod_ge : ∏ _j ∈ Finset.range k, ((n : ℝ) / 2) ≤
          ∏ j ∈ Finset.range k, ((n : ℝ) - (j : ℝ)) :=
        prod_range_le_of_nonneg k
          (fun (_ : ℕ) _ ↦ show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity) fun j hj ↦ by
            have hj_lt : j < k := Finset.mem_range.mp hj
            have h1 : (2 * (j : ℝ)) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * j ≤ n)
            linarith
      simp only [Finset.prod_const, Finset.card_range, div_pow] at hprod_ge
      have h2k : (n : ℝ) ^ k ≤ (2 : ℝ) ^ k * ∏ j ∈ Finset.range k, ((n : ℝ) - (j : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hprod_ge (pow_nonneg zero_le_two k)
        rwa [mul_div_cancel₀ _ (pow_ne_zero k two_ne_zero)] at this
      linarith [pow_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg (α := ℝ) k)) k]
  constructor
  · intro hint
    refine ((hint.const_mul ((2 : ℝ) ^ k)).add (integrable_const ((2 * (k : ℝ)) ^ k))).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun n ↦ ?_)
    have hnonneg : 0 ≤ (descPochhammer ℝ k).eval (n : ℝ) := by
      rw [descPochhammer_eval_eq_descFactorial]
      exact Nat.cast_nonneg _
    have hle := hpow_le n
    rw [Real.norm_of_nonneg hnonneg] at hle
    exact hle
  · intro hint
    refine hint.mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun n ↦ hdesc_le n)

private lemma yuleSimon_descFactorial_term_ofReal {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k)
    (m : ℕ) :
    ENNReal.ofReal (TauCeti.Probability.yuleSimonWeightReal α (m + k) *
      ((m + k).descFactorial k : ℝ)) =
    ENNReal.ofReal (α * (k.factorial : ℝ)) *
      ∫⁻ p in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((Nat.choose (m + k) k : ℝ) * p ^ (m + k - 1) * (1 - p) ^ α) := by
  have hmk1 : ((m + k : ℕ) : ℝ) - 1 = ((m + k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ m + k), Nat.cast_one]
  have hbeta : ProbabilityTheory.beta ((m + k : ℕ) : ℝ) (α + 1) =
      ∫ p in Ioo (0 : ℝ) 1, p ^ (m + k - 1) * (1 - p) ^ α := by
    have hb := TauCeti.integral_rpow_mul_one_sub_rpow
      (by positivity : (0 : ℝ) < ((m + k : ℕ) : ℝ)) (by positivity : (0 : ℝ) < α + 1)
    rw [← hb, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun p _ ↦ ?_
    rw [hmk1, Real.rpow_natCast, add_sub_cancel_right]
  have hint_p : IntegrableOn (fun p : ℝ ↦ (Nat.choose (m + k) k : ℝ) * p ^ (m +
    k - 1) * (1 - p) ^ α)
      (Ioo (0 : ℝ) 1) volume := by
    have hi := (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow
      (by positivity : (0 : ℝ) < ((m + k : ℕ) : ℝ)) (by positivity : (0 : ℝ) < α + 1)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)).1
    rw [integrableOn_Ioc_iff_integrableOn_Ioo] at hi
    have hi' : IntegrableOn (fun p : ℝ ↦ p ^ (m + k - 1) * (1 - p) ^ α) (Ioo (0 : ℝ) 1) volume := by
      refine hi.congr_fun (fun p _ ↦ ?_) measurableSet_Ioo
      dsimp only
      rw [hmk1, Real.rpow_natCast, add_sub_cancel_right]
    exact (hi'.const_mul (Nat.choose (m + k) k : ℝ)).congr
      (Eventually.of_forall fun p ↦ by dsimp only; ring)
  have hnn_p : ∀ᵐ p ∂volume.restrict (Ioo (0 : ℝ) 1),
      0 ≤ (Nat.choose (m + k) k : ℝ) * p ^ (m + k - 1) * (1 - p) ^ α :=
    (ae_restrict_mem measurableSet_Ioo).mono fun p hp ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1.le _))
        (Real.rpow_nonneg (sub_nonneg.mpr hp.2.le) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_p hnn_p,
    ← ENNReal.ofReal_mul (mul_nonneg hα.le (Nat.cast_nonneg _))]
  congr 1
  have hmul := MeasureTheory.integral_const_mul
    ((k.factorial : ℝ) * (Nat.choose (m + k) k : ℝ))
    (fun p : ℝ ↦ p ^ (m + k - 1) * (1 - p) ^ α) (μ := volume.restrict (Ioo (0 : ℝ) 1))
  rw [TauCeti.Probability.yuleSimonWeightReal_def, hbeta,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
    mul_right_comm α, mul_assoc α, ← hmul, mul_assoc α,
    ← MeasureTheory.integral_const_mul]
  conv_rhs => rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun p ↦ by ring)

private lemma ring_choose_neg_add_one_mul_neg_one_pow (k m : ℕ) :
    Ring.choose (-(k + 1 : ℝ)) m * (-1 : ℝ) ^ m = (Nat.choose (m + k) k : ℝ) := by
  rw [Ring.choose_eq_smul, smul_eq_mul, descPochhammer_int_smeval_eq_eval,
    descPochhammer_eval_eq_prod_range]
  have hprod : ∏ j ∈ Finset.range m, (-(k + 1 : ℝ) - (j : ℝ)) =
      (-1 : ℝ) ^ m * ∏ j ∈ Finset.range m, ((m + k : ℕ) - (j : ℝ)) := by
    have h1 : ∏ j ∈ Finset.range m, (-(k + 1 : ℝ) - (j : ℝ)) =
        ∏ j ∈ Finset.range m, ((-1 : ℝ) * ((k + 1 + j : ℕ) : ℝ)) :=
      Finset.prod_congr rfl fun j _ ↦ by push_cast; ring
    rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    rw [← Finset.prod_range_reflect (fun j ↦ ((m + k : ℕ) - (j : ℝ))) m]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj_lt : j < m := Finset.mem_range.mp hj
    rw [Nat.cast_add, Nat.cast_sub (by omega : j ≤ m - 1), Nat.cast_sub (by omega : 1 ≤ m)]
    push_cast
    ring
  rw [hprod, ← descPochhammer_eval_eq_prod_range, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, Nat.choose_symm_add]
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  field_simp [hfac]
  rw [← pow_mul, mul_comm m 2, pow_mul, neg_one_sq, one_pow, one_mul]

private lemma lintegral_tsum_choose_add_eq_beta {α : ℝ} {k : ℕ} (hk : 1 ≤ k) (hkα : (k : ℝ) < α) :
    ∫⁻ p in Ioo (0 : ℝ) 1,
        ∑' m : ℕ, ENNReal.ofReal ((Nat.choose (m + k) k : ℝ) * p ^ (m + k - 1) * (1 - p) ^ α) =
      ENNReal.ofReal (ProbabilityTheory.beta (α - k) k) := by
  have hcongr : ∀ᵐ p ∂volume.restrict (Ioo (0 : ℝ) 1),
      (∑' m : ℕ, ENNReal.ofReal ((Nat.choose (m + k) k : ℝ) * p ^ (m + k - 1) * (1 - p) ^ α)) =
      ENNReal.ofReal (p ^ ((k : ℝ) - 1) * (1 - p) ^ ((α - k) - 1)) := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun p hp ↦ ?_
    have hp_abs : |p| < 1 := abs_lt.mpr ⟨by linarith [hp.1], hp.2⟩
    have hbin := ProbabilityTheory.hasSum_choose_mul_neg_pow (-(k + 1 : ℝ)) hp_abs
    have hsum_m : HasSum (fun m : ℕ ↦ (Nat.choose (m + k) k : ℝ) * p ^ m)
        ((1 - p) ^ (-(k + 1 : ℝ))) :=
      hbin.congr_fun fun m ↦ by rw [ring_choose_neg_add_one_mul_neg_one_pow k m]
    have hsum_full := hsum_m.mul_right (p ^ (k - 1) * (1 - p) ^ α)
    have hsumm_m : Summable (fun m : ℕ ↦
        (Nat.choose (m + k) k : ℝ) * p ^ (m + k - 1) * (1 - p) ^ α) :=
      hsum_full.summable.congr fun m ↦ by
        have hmk : m + k - 1 = (k - 1) + m := by omega
        rw [hmk, pow_add]
        ring
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1.le _))
        (Real.rpow_nonneg (sub_nonneg.mpr hp.2.le) _)) hsumm_m]
    congr 1
    have htsum_congr : (∑' m : ℕ, (Nat.choose (m + k) k : ℝ) * p ^ (m + k - 1) * (1 - p) ^ α) =
        ∑' m : ℕ, (Nat.choose (m + k) k : ℝ) * p ^ m * (p ^ (k - 1) * (1 - p) ^ α) :=
      tsum_congr fun m ↦ by
        have hmk : m + k - 1 = (k - 1) + m := by omega
        rw [hmk, pow_add]
        ring
    rw [htsum_congr, hsum_full.tsum_eq]
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
    rw [← Real.rpow_natCast p (k - 1), hk1,
      mul_left_comm ((1 - p) ^ (-(k + 1 : ℝ))),
      ← Real.rpow_add (sub_pos.mpr hp.2)]
    congr 2
    ring
  rw [lintegral_congr_ae hcongr]
  have hb := TauCeti.integral_rpow_mul_one_sub_rpow (Nat.cast_pos.mpr hk) (sub_pos.mpr hkα)
  have hint_b : IntegrableOn (fun p : ℝ ↦ p ^ ((k : ℝ) - 1) * (1 - p) ^ ((α - k) - 1))
      (Ioo (0 : ℝ) 1) volume := by
    have hi := (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (Nat.cast_pos.mpr hk)
      (sub_pos.mpr hkα) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)).1
    rwa [integrableOn_Ioc_iff_integrableOn_Ioo] at hi
  have hnn_b : ∀ᵐ p ∂volume.restrict (Ioo (0 : ℝ) 1),
      0 ≤ p ^ ((k : ℝ) - 1) * (1 - p) ^ ((α - k) - 1) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun p hp ↦
      mul_nonneg (Real.rpow_nonneg hp.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hp.2.le) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_b hnn_b, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, hb, ProbabilityTheory.beta_comm]

private lemma tsum_yuleSimon_descFactorial_ofReal {α : ℝ} {k : ℕ} (hk : 1 ≤ k) (hkα : (k : ℝ) < α) :
    (∑' m : ℕ, ENNReal.ofReal (TauCeti.Probability.yuleSimonWeightReal α (m + k) *
      ((m + k).descFactorial k : ℝ))) =
    ENNReal.ofReal (α * (k.factorial : ℝ) * ProbabilityTheory.beta (α - k) k) := by
  have hα : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg k) hkα
  rw [tsum_congr (yuleSimon_descFactorial_term_ofReal hα hk), ENNReal.tsum_mul_left,
    ← lintegral_tsum (f := fun m p ↦
      ENNReal.ofReal ((Nat.choose (m + k) k : ℝ) * p ^ (m + k - 1) * (1 - p) ^ α))
      (fun m ↦ (Measurable.ennreal_ofReal
        ((measurable_const.mul (measurable_id.pow_const _)).mul
          ((measurable_const.sub measurable_id).pow_const α))).aemeasurable.restrict),
    lintegral_tsum_choose_add_eq_beta hk hkα,
    ← ENNReal.ofReal_mul (mul_nonneg hα.le (Nat.cast_nonneg _))]

/-- **Example 3 falling factorial moment**: for $k \ge 1$ and $k < \alpha$,
$\mathbb{E}[(X_0)_k] = \alpha k! \mathrm{B}(\alpha - k, k)$. -/
theorem integral_descFactorial_yuleSimon {α : ℝ} {k : ℕ} (hk : 1 ≤ k) (hkα : (k : ℝ) < α) :
    ∫ ω, (descPochhammer ℝ k).eval (canonicalIIDSeq 0 ω)
        ∂canonicalIIDMeasure (yuleSimonRealMeasure α) =
      α * (k.factorial : ℝ) * ProbabilityTheory.beta (α - k) k := by
  have hα : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg k) hkα
  have := isProbabilityMeasure_yuleSimonRealMeasure hα
  have := TauCeti.Probability.isProbabilityMeasure_yuleSimonMeasure hα
  have hX := isIIDPosSeq_yuleSimon hα
  have hmap : (canonicalIIDMeasure (yuleSimonRealMeasure α)).map (canonicalIIDSeq 0) =
      yuleSimonRealMeasure α := by
    rw [canonicalIIDMeasure_def, canonicalIIDSeq_def, Measure.infinitePi_map_eval]
  have hint : Integrable (fun n : ℕ ↦ (descPochhammer ℝ k).eval (n : ℝ))
      (TauCeti.Probability.yuleSimonMeasure α) := by
    have h1 := (integrable_descFactorial_yuleSimon_iff hα k).mpr hkα
    change Integrable ((fun x : ℝ ↦ (descPochhammer ℝ k).eval x) ∘ canonicalIIDSeq 0)
      (canonicalIIDMeasure (yuleSimonRealMeasure α)) at h1
    rw [← integrable_map_measure (descPochhammer ℝ k).continuous.aestronglyMeasurable
      (hX.measurable 0).aemeasurable, hmap, yuleSimonRealMeasure_def,
      MeasurableEmbedding.natCast.integrable_map_iff] at h1
    exact h1
  have hsumm : Summable (fun n : ℕ ↦
      TauCeti.Probability.yuleSimonWeightReal α n * (n.descFactorial k : ℝ)) := by
    rw [TauCeti.Probability.yuleSimonMeasure_eq_sum_dirac hα,
      integrable_sum_dirac_iff (TauCeti.Probability.yuleSimonWeight_ne_top α)] at hint
    refine hint.congr fun n ↦ ?_
    rw [TauCeti.Probability.yuleSimonWeight_toReal hα.le, descPochhammer_eval_eq_descFactorial,
      Real.norm_natCast]
  have hlhs_eq : ∫ ω, (descPochhammer ℝ k).eval (canonicalIIDSeq 0 ω)
      ∂canonicalIIDMeasure (yuleSimonRealMeasure α) =
      ∑' n : ℕ, TauCeti.Probability.yuleSimonWeightReal α n * (n.descFactorial k : ℝ) := by
    have hcomp : (∫ ω, (descPochhammer ℝ k).eval (canonicalIIDSeq 0 ω)
        ∂canonicalIIDMeasure (yuleSimonRealMeasure α)) =
        ∫ x, (descPochhammer ℝ k).eval x ∂(yuleSimonRealMeasure α) := by
      conv_rhs => rw [← lawX_canonicalIID (yuleSimonRealMeasure α)]
      exact integral_comp_X_zero hX (g := fun x : ℝ ↦ (descPochhammer ℝ k).eval x)
        (descPochhammer ℝ k).continuous.measurable
    rw [hcomp, yuleSimonRealMeasure_def, MeasurableEmbedding.natCast.integral_map]
    simp_rw [descPochhammer_eval_eq_descFactorial]
    rw [TauCeti.Probability.yuleSimonMeasure_eq_sum_dirac hα,
      integral_sum_dirac (TauCeti.Probability.yuleSimonWeight_ne_top α)]
    refine tsum_congr fun n ↦ ?_
    rw [smul_eq_mul, TauCeti.Probability.yuleSimonWeight_toReal hα.le]
  have hsplit_real : (∑' n : ℕ, TauCeti.Probability.yuleSimonWeightReal α n *
      (n.descFactorial k : ℝ)) =
      ∑' m : ℕ, TauCeti.Probability.yuleSimonWeightReal α (m + k) *
        ((m + k).descFactorial k : ℝ) := by
    have hs := hsumm.sum_add_tsum_nat_add k
    have hzero_head : (∑ n ∈ Finset.range k,
        TauCeti.Probability.yuleSimonWeightReal α n * (n.descFactorial k : ℝ)) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        rw [Nat.descFactorial_of_lt (Finset.mem_range.mp hn), Nat.cast_zero, mul_zero]
    linarith
  have hsumm_shift : Summable (fun m : ℕ ↦
      TauCeti.Probability.yuleSimonWeightReal α (m + k) * ((m + k).descFactorial k : ℝ)) :=
    (summable_nat_add_iff k).mpr hsumm
  have hlhs_nn : 0 ≤ ∑' m : ℕ,
      TauCeti.Probability.yuleSimonWeightReal α (m + k) * ((m + k).descFactorial k : ℝ) :=
    tsum_nonneg fun m ↦
      mul_nonneg (TauCeti.Probability.yuleSimonWeightReal_nonneg hα.le (m + k))
        (Nat.cast_nonneg _)
  have hrhs_nn : 0 ≤ α * (k.factorial : ℝ) * ProbabilityTheory.beta (α - k) k :=
    mul_nonneg (mul_nonneg hα.le (Nat.cast_nonneg _))
      (ProbabilityTheory.beta_pos (sub_pos.mpr hkα) (Nat.cast_pos.mpr hk)).le
  rw [hlhs_eq, hsplit_real, ← ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn,
    ENNReal.ofReal_tsum_of_nonneg (fun m ↦
      mul_nonneg (TauCeti.Probability.yuleSimonWeightReal_nonneg hα.le (m + k))
        (Nat.cast_nonneg _)) hsumm_shift,
    tsum_yuleSimon_descFactorial_ofReal hk hkα]

/-- **Example 3 mean**: $\mu = \mathbb{E}[X_0] = \alpha / (\alpha - 1)$ for $\alpha > 1$. -/
theorem meanX_yuleSimon {α : ℝ} (hα : 1 < α) :
    meanX (canonicalIIDMeasure (yuleSimonRealMeasure α)) canonicalIIDSeq = α / (α - 1) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have := isProbabilityMeasure_yuleSimonRealMeasure hα0
  have hX := isIIDPosSeq_yuleSimon hα0
  rw [meanX_def, show (∫ ω, canonicalIIDSeq 0 ω
      ∂canonicalIIDMeasure (yuleSimonRealMeasure α)) =
      ∫ ω, id (canonicalIIDSeq 0 ω)
        ∂canonicalIIDMeasure (yuleSimonRealMeasure α) from rfl,
    integral_comp_X_zero hX measurable_id, lawX_canonicalIID, yuleSimonRealMeasure_def]
  exact TauCeti.Probability.integral_id_map_cast_yuleSimonMeasure hα

/-- **Example 3 second falling factorial moment**:
$\mathbb{E}[(X_0)_2] = 2\alpha / ((\alpha - 1)(\alpha - 2))$ for $\alpha > 2$. -/
theorem secondDescFactorial_yuleSimon {α : ℝ} (hα : 2 < α) :
    ∫ ω, (descPochhammer ℝ 2).eval (canonicalIIDSeq 0 ω)
        ∂canonicalIIDMeasure (yuleSimonRealMeasure α) =
      2 * α / ((α - 1) * (α - 2)) := by
  rw [integral_descFactorial_yuleSimon (k := 2) (by norm_num) (by exact_mod_cast hα)]
  have h1 : α - 1 ≠ 0 := by linarith
  have h2 : α - 2 ≠ 0 := by linarith
  have hΓ : Real.Gamma α = (α - 1) * ((α - 2) * Real.Gamma (α - 2)) := by
    calc Real.Gamma α = Real.Gamma ((α - 1) + 1) := by ring_nf
      _ = (α - 1) * Real.Gamma (α - 1) := Real.Gamma_add_one h1
      _ = (α - 1) * Real.Gamma ((α - 2) + 1) := by ring_nf
      _ = (α - 1) * ((α - 2) * Real.Gamma (α - 2)) := by rw [Real.Gamma_add_one h2]
  rw [ProbabilityTheory.beta, Nat.cast_ofNat, Nat.factorial_two, Nat.cast_ofNat, Real.Gamma_two,
    show α - 2 + 2 = α by ring, hΓ]
  field_simp [h1, h2, (Real.Gamma_pos_of_pos (by linarith : 0 < α - 2)).ne']

/-- **Example 3 second moment**:
$\rho = \mathbb{E}[X_0^2] = \alpha^2 / ((\alpha - 1)(\alpha - 2))$ for $\alpha > 2$. -/
theorem secondMomentX_yuleSimon {α : ℝ} (hα : 2 < α) :
    secondMomentX (canonicalIIDMeasure (yuleSimonRealMeasure α)) canonicalIIDSeq =
      α ^ 2 / ((α - 1) * (α - 2)) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 1 < α := by linarith
  have := isProbabilityMeasure_yuleSimonRealMeasure hα0
  have hX := isIIDPosSeq_yuleSimon hα0
  have ht := hasRegularTail_yuleSimon hα0
  have hint1 := (integrable_of_hasRegularTail_gt_one hX ht hα1).1
  have hint2 := (integrable_sq_of_hasRegularTail_gt_two hX ht hα).1
  have hdesc := secondDescFactorial_yuleSimon hα
  have heval : (fun ω ↦ (descPochhammer ℝ 2).eval (canonicalIIDSeq 0 ω)) =
      fun ω ↦ (canonicalIIDSeq 0 ω) ^ 2 - canonicalIIDSeq 0 ω := funext fun ω ↦ by
    simp [descPochhammer_succ_right]; ring
  rw [heval, integral_sub hint2 hint1, ← secondMomentX_def, ← meanX_def,
    meanX_yuleSimon hα1] at hdesc
  have h1 : α - 1 ≠ 0 := by linarith
  have h2 : α - 2 ≠ 0 := by linarith
  have hsm : secondMomentX (canonicalIIDMeasure (yuleSimonRealMeasure α)) canonicalIIDSeq =
      2 * α / ((α - 1) * (α - 2)) + α / (α - 1) := by linarith
  rw [hsm]
  field_simp [h1, h2]
  ring

/-- **Example 3, Case $\alpha > 2$**: the Yule–Simon model lies in the continuous-time domain of
attraction of Kingman's coalescent with $c_N \sim \frac{\alpha - 1}{(\alpha - 2) N}$ and
$c_N \to 0$. -/
theorem yuleSimon_regime_gt_two {α : ℝ} (hα : 2 < α) :
    InContinuousDomainOfAttraction
        (fun N ↦ modelPhi (canonicalIIDMeasure (yuleSimonRealMeasure α)) canonicalIIDSeq (N + 1))
        (fun N ↦ modelCoalescenceProb (canonicalIIDMeasure (yuleSimonRealMeasure α))
          canonicalIIDSeq (N + 1))
        kingmanCoalescentLaw ∧
      ((fun N : ℕ ↦ modelCoalescenceProb (canonicalIIDMeasure (yuleSimonRealMeasure α))
          canonicalIIDSeq N) ~[atTop]
        (fun N : ℕ ↦ (α - 1) / ((α - 2) * (N : ℝ)))) ∧
      Tendsto (fun N : ℕ ↦ modelCoalescenceProb (canonicalIIDMeasure (yuleSimonRealMeasure α))
        canonicalIIDSeq N) atTop (𝓝 0) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 1 < α := by linarith
  have := isProbabilityMeasure_yuleSimonRealMeasure hα0
  have hX := isIIDPosSeq_yuleSimon hα0
  obtain ⟨hdom, hsim, hzero⟩ :=
    hX.theorem1_part_i_of_hasRegularTail (hasRegularTail_yuleSimon hα0) hα
  refine ⟨hdom, hsim.trans (EventuallyEq.isEquivalent (Eventually.of_forall fun N ↦ ?_)), hzero⟩
  rw [meanX_yuleSimon hα1, secondMomentX_yuleSimon hα]
  have hα_ne : α ≠ 0 := hα0.ne'
  have h1 : α - 1 ≠ 0 := by linarith
  have h2 : α - 2 ≠ 0 := by linarith
  field_simp [hα_ne, h1, h2]

/-- **Example 3, Case $\alpha = 2$**: the Yule–Simon model lies in the continuous-time domain of
attraction of Kingman's coalescent with $c_N \sim \frac{\log N}{N}$ and $c_N \to 0$. -/
theorem yuleSimon_regime_two :
    InContinuousDomainOfAttraction
        (fun N ↦ modelPhi (canonicalIIDMeasure (yuleSimonRealMeasure 2)) canonicalIIDSeq (N + 1))
        (fun N ↦ modelCoalescenceProb (canonicalIIDMeasure (yuleSimonRealMeasure 2))
          canonicalIIDSeq (N + 1))
        kingmanCoalescentLaw ∧
      ((fun N : ℕ ↦ modelCoalescenceProb (canonicalIIDMeasure (yuleSimonRealMeasure 2))
          canonicalIIDSeq N) ~[atTop]
        (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ))) ∧
      Tendsto (fun N : ℕ ↦ modelCoalescenceProb (canonicalIIDMeasure (yuleSimonRealMeasure 2))
        canonicalIIDSeq N) atTop (𝓝 0) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have := isProbabilityMeasure_yuleSimonRealMeasure h2pos
  have hX := isIIDPosSeq_yuleSimon h2pos
  have ht := hasRegularTail_yuleSimon h2pos
  have hΓ3 : Real.Gamma ((2 : ℝ) + 1) = 2 := by
    rw [show (2 : ℝ) + 1 = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hdiv : Tendsto (logIntegralStar (fun _ ↦ Real.Gamma ((2 : ℝ) + 1))) atTop atTop := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.Gamma ((2 : ℝ) + 1) * Real.log x) atTop atTop :=
      Real.tendsto_log_atTop.const_mul_atTop (by rw [hΓ3]; norm_num)
    exact h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦
      (logIntegralStar_const _ hx).symm)
  obtain ⟨hdom, hsim, hzero⟩ :=
    hX.theorem1_part_ii_divergent ht (locallyIntegrableOn_const _) hdiv
  refine ⟨hdom, hsim.trans (EventuallyEq.isEquivalent ((eventually_ge_atTop (1 : ℕ)).mono
    fun N hN ↦ ?_)), hzero⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  dsimp only
  rw [logIntegralStar_const _ hNpos, hΓ3, meanX_yuleSimon (by norm_num : (1 : ℝ) < 2)]
  ring

/-- **Example 3, Case $1 < \alpha < 2$**: the Yule–Simon model lies in the continuous-time domain
of attraction of the $\mathrm{Beta}(2 - \alpha, \alpha)$-coalescent with
$c_N \sim \frac{\Gamma(2 - \alpha) (\Gamma(\alpha + 1))^2}{(\alpha / (\alpha - 1))^\alpha
N^{\alpha - 1}}$ and $c_N \to 0$. -/
theorem yuleSimon_regime_Ioo_one_two {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    InContinuousDomainOfAttraction
        (fun N ↦ modelPhi (canonicalIIDMeasure (yuleSimonRealMeasure α)) canonicalIIDSeq (N + 1))
        (fun N ↦ modelCoalescenceProb (canonicalIIDMeasure (yuleSimonRealMeasure α))
          canonicalIIDSeq (N + 1))
        (betaCoalescentLaw α) ∧
      ((fun N : ℕ ↦ modelCoalescenceProb (canonicalIIDMeasure (yuleSimonRealMeasure α))
          canonicalIIDSeq N) ~[atTop]
        (fun N : ℕ ↦ Real.Gamma (2 - α) * (Real.Gamma (α + 1)) ^ 2 /
          ((α / (α - 1)) ^ α * (N : ℝ) ^ (α - 1)))) ∧
      Tendsto (fun N : ℕ ↦ modelCoalescenceProb (canonicalIIDMeasure (yuleSimonRealMeasure α))
        canonicalIIDSeq N) atTop (𝓝 0) := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have := isProbabilityMeasure_yuleSimonRealMeasure hα0
  have hX := isIIDPosSeq_yuleSimon hα0
  have ht := hasRegularTail_yuleSimon hα0
  refine ⟨hX.inContinuousDomainOfAttraction_beta_of_hasRegularTail ht hα1 hα2, ?_,
    hX.tendsto_modelCoalescenceProb_zero_of_hasRegularTail_Ioo ht hα1 hα2⟩
  refine (hX.isEquivalent_modelCoalescenceProb_of_hasRegularTail_Ioo ht hα1 hα2).trans
    (EventuallyEq.isEquivalent (Eventually.of_forall fun N ↦ ?_))
  rw [meanX_yuleSimon hα1, Real.rpow_neg (by positivity)]
  ring

/-- **Example 3, Case $\alpha = 1$ log-integral scaling**: for $a_N := \Gamma(2) N \log N$,
$\ell^*(a_N) \sim a_N / N$ as $N \to \infty$ where $\ell \equiv \Gamma(2) = 1$. -/
theorem yuleSimon_one_logIntegralStar_isEquivalent :
    let a : ℕ → ℝ := fun N ↦ Real.Gamma 2 * (N : ℝ) * Real.log (N : ℝ)
    (fun N : ℕ ↦ logIntegralStar (fun _ ↦ Real.Gamma 2) (a N)) ~[atTop]
      (fun N : ℕ ↦ a N / (N : ℝ)) := by
  intro a
  have hlog2 := Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop
  have hsum : (fun x : ℝ ↦ Real.log x + Real.log (Real.log x)) ~[atTop] Real.log :=
    (IsEquivalent.refl.add_isLittleO hlog2).congr'
      (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun _ ↦ rfl)
  have hsum_nat := hsum.comp_tendsto tendsto_natCast_atTop_atTop
  refine (hsum_nat.congr_left ((eventually_ge_atTop (3 : ℕ)).mono fun N hN ↦ ?_)).congr_right
    ((eventually_ge_atTop (3 : ℕ)).mono fun N hN ↦ ?_)
  · have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    have hN0 : (0 : ℝ) < N := zero_lt_one.trans hN1
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
    have ha_pos : 0 < a N := by
      change 0 < Real.Gamma 2 * (N : ℝ) * Real.log (N : ℝ)
      rw [Real.Gamma_two]; positivity
    dsimp only [Function.comp_apply]
    rw [logIntegralStar_const _ ha_pos]
    change Real.log (N : ℝ) + Real.log (Real.log (N : ℝ)) =
      Real.Gamma 2 * Real.log (Real.Gamma 2 * (N : ℝ) * Real.log (N : ℝ))
    rw [Real.Gamma_two, one_mul, one_mul, Real.log_mul hN0.ne' hlog_pos.ne']
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [Function.comp_apply]
    change Real.log (N : ℝ) = (Real.Gamma 2 * (N : ℝ) * Real.log (N : ℝ)) / (N : ℝ)
    rw [Real.Gamma_two, one_mul, mul_div_cancel_left₀ _ hN0]

/-- **Example 3, Case $\alpha = 1$**: the Yule–Simon model lies in the continuous-time domain of
attraction of the Bolthausen–Sznitman coalescent (equivalently $\mathrm{Beta}(1, 1)$) with
$c_N \sim 1 / \log N$ and $c_N \to 0$. -/
theorem yuleSimon_regime_one :
    InContinuousDomainOfAttraction
        (fun N ↦ modelPhi (canonicalIIDMeasure (yuleSimonRealMeasure 1)) canonicalIIDSeq (N + 1))
        (fun N ↦ modelCoalescenceProb (canonicalIIDMeasure (yuleSimonRealMeasure 1))
          canonicalIIDSeq (N + 1))
        bolthausenSznitmanCoalescentLaw ∧
      ((fun N : ℕ ↦ modelCoalescenceProb (canonicalIIDMeasure (yuleSimonRealMeasure 1))
          canonicalIIDSeq N) ~[atTop]
        (fun N : ℕ ↦ 1 / Real.log (N : ℝ))) ∧
      Tendsto (fun N : ℕ ↦ modelCoalescenceProb (canonicalIIDMeasure (yuleSimonRealMeasure 1))
        canonicalIIDSeq N) atTop (𝓝 0) := by
  have := isProbabilityMeasure_yuleSimonRealMeasure zero_lt_one
  have hX := isIIDPosSeq_yuleSimon zero_lt_one
  have ht := hasRegularTail_yuleSimon zero_lt_one
  have hnot : ¬ Integrable (canonicalIIDSeq 0) (canonicalIIDMeasure (yuleSimonRealMeasure 1)) := by
    have hiff := integrable_descFactorial_yuleSimon_iff zero_lt_one 1
    have hnot1 : ¬ ((1 : ℕ) : ℝ) < 1 := by norm_num
    rw [← hiff] at hnot1
    exact fun hint ↦ hnot1 (hint.congr (Eventually.of_forall fun ω ↦ by simp))
  let a₀ : ℕ → ℝ := fun N ↦ Real.Gamma 2 * (N : ℝ) * Real.log (N : ℝ)
  let a : ℕ → ℝ := fun N ↦ if N ≤ 1 then 1 else a₀ N
  have ha_pos : ∀ N : ℕ, 0 < a N := fun N ↦ by
    dsimp only [a, a₀]
    split_ifs with hN
    · exact zero_lt_one
    · have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
      rw [Real.Gamma_two]
      exact mul_pos (mul_pos one_pos (zero_lt_one.trans hN1)) (Real.log_pos hN1)
  have ha_top : Tendsto a atTop atTop := by
    have he3 : (1 : ℝ) ≤ Real.log 3 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    refine tendsto_atTop_mono' atTop ((eventually_ge_atTop (3 : ℕ)).mono fun N hN ↦ ?_)
      tendsto_natCast_atTop_atTop
    have hN3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
    have hlog3 : (1 : ℝ) ≤ Real.log (N : ℝ) := he3.trans (Real.log_le_log (by norm_num) hN3)
    dsimp only [a, a₀]
    rw [ite_eq_right_iff.mpr (by omega), Real.Gamma_two, one_mul]
    exact le_mul_of_one_le_right (by positivity) hlog3
  have ha_eq_a₀ : a =ᶠ[atTop] a₀ := (eventually_ge_atTop 2).mono fun N hN ↦ by
    dsimp only [a]; rw [ite_eq_right_iff.mpr (by omega)]
  have hℓ2 : (fun _ : ℝ ↦ Real.Gamma ((1 : ℝ) + 1)) = fun _ : ℝ ↦ Real.Gamma 2 := by
    norm_num
  have ha_eq : (fun N : ℕ ↦ logIntegralStar (fun _ ↦ Real.Gamma ((1 : ℝ) + 1)) (a N)) ~[atTop]
      (fun N : ℕ ↦ a N / (N : ℝ)) := by
    rw [hℓ2]
    refine (yuleSimon_one_logIntegralStar_isEquivalent.congr_left
      (ha_eq_a₀.mono fun N hN ↦ by dsimp only [a₀] at hN; dsimp only; rw [hN.symm])).congr_right
      (ha_eq_a₀.mono fun N hN ↦ by dsimp only [a₀] at hN; dsimp only; rw [hN.symm])
  obtain ⟨hc1, _⟩ := hX.isEquivalent_modelCoalescenceProb_of_hasRegularTail_one_infinite_mean
    ht (locallyIntegrableOn_const _) hnot ha_pos ha_top ha_eq
  have hlog2 := Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop
  have hsum_nat : (fun N : ℕ ↦ Real.log (N : ℝ) + Real.log (Real.log (N : ℝ))) ~[atTop]
      (fun N : ℕ ↦ Real.log (N : ℝ)) :=
    ((IsEquivalent.refl.add_isLittleO hlog2).congr'
      (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun _ ↦ rfl)).comp_tendsto
      tendsto_natCast_atTop_atTop
  have hinv_nat := hsum_nat.inv
  have hrat_eq : (fun N : ℕ ↦ Real.Gamma ((1 : ℝ) + 1) /
      logIntegralStar (fun _ ↦ Real.Gamma ((1 : ℝ) + 1)) (a N)) ~[atTop]
      (fun N : ℕ ↦ 1 / Real.log (N : ℝ)) := by
    refine (hinv_nat.congr_left ((eventually_ge_atTop 3).mono fun N hN ↦ ?_)).congr_right
      (Eventually.of_forall fun N ↦ by simp)
    have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    have hN0 : (0 : ℝ) < N := zero_lt_one.trans hN1
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
    have haN : a N = (N : ℝ) * Real.log (N : ℝ) := by
      dsimp only [a, a₀]
      rw [ite_eq_right_iff.mpr (by omega), Real.Gamma_two, one_mul]
    have hΓ11 : Real.Gamma ((1 : ℝ) + 1) = 1 := by norm_num
    rw [hΓ11, logIntegralStar_const _ (ha_pos N), haN, one_mul, Real.log_mul hN0.ne' hlog_pos.ne',
      Pi.inv_apply, inv_eq_one_div]
  exact ⟨hX.inContinuousDomainOfAttraction_bolthausenSznitman_of_hasRegularTail ht,
    hc1.trans hrat_eq, hX.tendsto_modelCoalescenceProb_zero_of_hasRegularTail_one ht⟩

/-- **Example 3, Case $0 < \alpha < 1$**: the Yule–Simon model lies in the discrete-time domain of
attraction of the Poisson–Dirichlet $\mathrm{PD}(\alpha, 0)$-coalescent and satisfies
$c_N \to 1 - \alpha$ as $N \to \infty$. -/
theorem yuleSimon_regime_Ioo_zero_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    InDiscreteDomainOfAttraction
        (fun N ↦ modelPhi (canonicalIIDMeasure (yuleSimonRealMeasure α)) canonicalIIDSeq (N + 1))
        (poissonDirichletZeroDiscreteCoalescentLaw hα0 hα1) ∧
      Tendsto (fun N : ℕ ↦ modelCoalescenceProb (canonicalIIDMeasure (yuleSimonRealMeasure α))
        canonicalIIDSeq N) atTop (𝓝 (1 - α)) := by
  have := isProbabilityMeasure_yuleSimonRealMeasure hα0
  have hX := isIIDPosSeq_yuleSimon hα0
  have ht := hasRegularTail_yuleSimon hα0
  exact ⟨hX.inDiscreteDomainOfAttraction_poissonDirichletZero_of_hasRegularTail hα0 hα1 ht,
    hX.tendsto_modelCoalescenceProb_of_hasRegularTail_Ioo_zero_one hα0 hα1 ht⟩

end YuleSimonExample

end Papers.arxiv_2106_10939
