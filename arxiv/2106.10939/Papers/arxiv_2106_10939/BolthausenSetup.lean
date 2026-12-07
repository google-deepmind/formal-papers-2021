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

public import PaperLib.Analysis.Asymptotics.KaramataInverse
public import Papers.arxiv_2106_10939.BetaRegime

import PaperLib.Probability.Moments.BinghamDoney
import PaperLib.Probability.Moments.LaplaceMoments
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Bolthausen–Sznitman Regime Setup and Finite-Mean Subcase

This module formalizes the finite-mean subcase of Theorem 1(iv) and the Karamata / Potter-bound
analytic setup for the infinite-mean $\alpha = 1$ regime of Thierry Huillet and Martin Möhle,
*Asymptotic genealogies for a class of generalized Wright–Fisher models* (`arXiv:2106.10939v2`).

## Main declarations

All declarations below belong to namespace `Papers.arxiv_2106_10939`:

* `IsIIDPosSeq.isEquivalent_modelPhi_one_of_hasRegularTail_one_integrable`,
  `IsIIDPosSeq.isEquivalent_modelCoalescenceProb_of_hasRegularTail_one_integrable`:
  Theorem 1(iv) finite-mean asymptotics ($\alpha = 1$, $\mathbb{E}[X_0] < \infty$).
* `m1_isEquivalent_logIntegralStar_of_not_integrable`, `exists_seq_m1_isEquivalent_div`,
  `exists_delta_potter_and_gamma`, `isRegularlyVaryingAtZero_prod_integral_pow_mul_exp_one`:
  scaling sequence and Potter-bound domination for infinite-mean $\alpha = 1$.

## Source correspondence

* `main.tex` (`arXiv:2106.10939v2`), Section 2
  (`\label{main}`(iv), lines 441–447) and Section 4 (lines 1299–1424).

## Formalization notes

See `Papers/arxiv_2106_10939/README.md` (`## Formalization Notes`) for the finite-mean
$\alpha = 1$ edge case.
-/

public section

namespace Papers.arxiv_2106_10939

open scoped ENNReal Topology Asymptotics
open MeasureTheory ProbabilityTheory Filter Set Asymptotics

section BolthausenRegime

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

/-- Measurability of the marginal Laplace transform `laplaceX μ X`. -/
lemma measurable_laplaceX [SFinite μ] (hX : IsIIDPosSeq μ X) :
    Measurable (laplaceX μ X) := by
  simpa only [laplaceX_def] using ((measurable_fst.neg.mul
    ((hX.measurable 0).comp measurable_snd)).exp).stronglyMeasurable.integral_prod_right.measurable

/-- Exponential upper bound on powers of `laplaceX μ X u`. -/
lemma laplaceX_pow_le_exp [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    {u : ℝ} (hu : 0 ≤ u) (m : ℕ) {c : ℝ} (hc : c ≤ (m : ℝ) * (1 - laplaceX μ X u)) :
    (laplaceX μ X u) ^ m ≤ Real.exp (-c) :=
  calc (laplaceX μ X u) ^ m
      ≤ (Real.exp (-(1 - laplaceX μ X u))) ^ m := pow_le_pow_left₀ (hX.laplaceX_pos hu).le
        (by simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(1 - laplaceX μ X u))) _
    _ = Real.exp (-((m : ℝ) * (1 - laplaceX μ X u))) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-c) := Real.exp_le_exp.mpr (neg_le_neg hc)

/-- Rescaling change of variables for localized Laplace weight-moment integrals. -/
lemma integral_Ioo_laplace_change_scale (hX : IsIIDPosSeq μ X)
    {δ s : ℝ} (hs : 0 < s) (N j : ℕ) (k : Fin j → ℕ) :
    (∫ u in Ioo (0 : ℝ) δ, u ^ ((∑ i : Fin j, (k i : ℝ)) - 1) * (laplaceX μ X u) ^ (N - j) *
      ∏ i : Fin j, ∫ ω, (X 0 ω) ^ (k i) * Real.exp (-u * X 0 ω) ∂μ) =
    s ^ (∑ i : Fin j, (k i : ℝ)) * ∫ t in Ioi (0 : ℝ), (Ioo (0 : ℝ) (δ / s)).indicator
      (fun t ↦ t ^ ((∑ i : Fin j, (k i : ℝ)) - 1) * (laplaceX μ X (s * t)) ^ (N - j) *
        ∏ i : Fin j, ∫ x, x ^ (k i) * Real.exp (-(s * t) * x) ∂(lawX μ X)) t := by
  let φ : ℝ → ℝ := fun u ↦ ∏ i : Fin j, ∫ x, x ^ (k i) * Real.exp (-u * x) ∂(lawX μ X)
  let G : ℝ → ℝ := (Ioo (0 : ℝ) δ).indicator
    (fun u ↦ u ^ ((∑ i : Fin j, (k i : ℝ)) - 1) * (laplaceX μ X u) ^ (N - j) * φ u)
  have hLHS : (∫ u in Ioo (0 : ℝ) δ, u ^ ((∑ i : Fin j, (k i : ℝ)) - 1) *
      (laplaceX μ X u) ^ (N - j) *
      ∏ i : Fin j, ∫ ω, (X 0 ω) ^ (k i) * Real.exp (-u * X 0 ω) ∂μ) = ∫ u in Ioi 0, G u := by
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
    congr 1; ext u; by_cases hm : u ∈ Ioo (0 : ℝ) δ
    · simp only [G, Set.indicator_of_mem hm, Set.indicator_of_mem (show u ∈ Ioi 0 from hm.1), φ]
      congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [lawX_def]
      exact (integral_map (hX.measurable 0).aemeasurable ((measurable_id.pow_const (k i)).mul
        (measurable_id.const_mul (-u)).exp).aestronglyMeasurable).symm
    · by_cases hm0 : u ∈ Ioi (0 : ℝ) <;> simp [G, hm, hm0]
  have hcov := integral_comp_mul_left_Ioi' (g := G) 0 hs; rw [mul_zero, smul_eq_mul] at hcov
  rw [hLHS, ← hcov, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht0 : 0 < t) ↦ ?_; dsimp [G, φ]
  have hmem : s * t ∈ Ioo (0 : ℝ) δ ↔ t ∈ Ioo (0 : ℝ) (δ / s) := by
    simp only [mem_Ioo, mul_pos_iff_of_pos_left hs, lt_div_iff₀' hs]
  by_cases hm : t ∈ Ioo (0 : ℝ) (δ / s)
  · rw [Set.indicator_of_mem (hmem.mpr hm), Set.indicator_of_mem hm,
      Real.mul_rpow hs.le ht0.le, Real.rpow_sub hs, Real.rpow_one]; field_simp [hs.ne']
  · rw [Set.indicator_of_notMem (mt hmem.mp hm), Set.indicator_of_notMem hm, mul_zero, mul_zero]

/-- When $\alpha = 1$ and $\mathbb{E}[X_0] < \infty$, $\ell(x) \to 0$ as $x \to \infty$. -/
lemma HasRegularTail.tendsto_zero_of_one_of_integrable [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X 1 ℓ)
    (hint : Integrable (X 0) μ) : Tendsto ℓ atTop (𝓝 0) := by
  have hdom : Tendsto (fun x : ℝ ↦ ∫ ω, {ω' | x < X 0 ω'}.indicator (X 0) ω ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (F := fun x ω ↦ {ω' | x < X 0 ω'}.indicator (X 0) ω) (f := fun _ ↦ (0 : ℝ))
      (fun ω ↦ ‖X 0 ω‖) (Eventually.of_forall fun x ↦ hint.aestronglyMeasurable.indicator
        (measurableSet_lt measurable_const (hX.measurable 0)))
      (Eventually.of_forall fun x ↦ Eventually.of_forall fun ω ↦ by
        by_cases hω : x < X 0 ω <;> simp [hω])
      hint.norm (Eventually.of_forall fun ω ↦ tendsto_const_nhds.congr'
        ((eventually_gt_atTop (X 0 ω)).mono fun x hx ↦ by
          dsimp only; rw [Set.indicator_of_notMem (not_lt.mpr hx.le)]))
  have htail_lim : Tendsto (fun x : ℝ ↦ x * μ.real {ω | x < X 0 ω}) atTop (𝓝 0) := by
    refine squeeze_zero' ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦
      mul_nonneg hx measureReal_nonneg) (Eventually.of_forall fun x ↦ ?_) hdom
    have hm : MeasurableSet {ω | x < X 0 ω} := measurableSet_lt measurable_const (hX.measurable 0)
    rw [integral_indicator hm, mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _)) hint.integrableOn hm
      fun _ hω ↦ hω.le
  exact (((IsEquivalent.refl (u := id)).mul ht.tail_equiv).trans (EventuallyEq.isEquivalent
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
      dsimp [Pi.mul_apply, id_eq]; rw [Real.rpow_neg_one]; field_simp [hx.ne']))).tendsto_nhds
    htail_lim

/-- **Theorem 1(iv) (finite-mean single-merger asymptotics)**: when `HasRegularTail μ X 1 ℓ` and
$\mathbb{E}[X_0] < \infty$, $\Phi_1^{(N)}(k) \sim \frac{\ell(N)}{(k - 1)\,\mathbb{E}[X_0]}$
for every $k \ge 2$. -/
theorem IsIIDPosSeq.isEquivalent_modelPhi_one_of_hasRegularTail_one_integrable
    [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X) {ℓ : ℝ → ℝ}
    (ht : HasRegularTail μ X 1 ℓ) (hint : Integrable (X 0) μ) {k : ℕ} (hk : 2 ≤ k) :
    (fun N : ℕ ↦ modelPhi μ X N 1 ![k]) ~[atTop]
      (fun N ↦ (1 / ((k : ℝ) - 1)) * ℓ (N : ℝ) / meanX μ X) := by
  have hk1 : 0 < (k : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
  have hΓk : Real.Gamma (k : ℝ) = ((k : ℝ) - 1) * Real.Gamma ((k : ℝ) - 1) := by
    simpa only [sub_add_cancel] using Real.Gamma_add_one hk1.ne'
  have hbeta : beta ((k : ℝ) - 1) 1 = 1 / ((k : ℝ) - 1) := by
    rw [beta, Real.Gamma_one, mul_one, sub_add_cancel, hΓk]
    field_simp [hk1.ne', (Real.Gamma_pos_of_pos hk1).ne']
  refine (isEquivalent_modelPhi_one_of_integrable hX le_rfl hint ht (by linarith)).trans
    (EventuallyEq.isEquivalent (Eventually.of_forall fun _ ↦ ?_))
  dsimp only; rw [one_mul, hbeta, sub_self, Real.rpow_zero, div_one,
    Real.rpow_neg (hX.meanX_pos hint).le, Real.rpow_one]; ring

/-- **Theorem 1(iv) (finite-mean coalescence probability)**: when `HasRegularTail μ X 1 ℓ` and
$\mathbb{E}[X_0] < \infty$, $c_N \sim \ell(N) / \mathbb{E}[X_0]$ as $N \to \infty$. -/
theorem IsIIDPosSeq.isEquivalent_modelCoalescenceProb_of_hasRegularTail_one_integrable
    [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X) {ℓ : ℝ → ℝ}
    (ht : HasRegularTail μ X 1 ℓ) (hint : Integrable (X 0) μ) :
    (fun N : ℕ ↦ modelCoalescenceProb μ X N) ~[atTop] (fun N ↦ ℓ (N : ℝ) / meanX μ X) :=
  ((hX.isEquivalent_modelPhi_one_of_hasRegularTail_one_integrable ht hint (k := 2)
    le_rfl).congr_left (Eventually.of_forall fun N ↦
      (modelCoalescenceProb_eq_modelPhi μ X N).symm)).trans
    (EventuallyEq.isEquivalent (Eventually.of_forall fun _ ↦ by norm_num))

private lemma not_integrable_implies_tendsto_integral_tail_atTop [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) (hnot : ¬ Integrable (X 0) μ) :
    Tendsto (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, (lawX μ X).real (Ioi t)) atTop atTop := by
  let ν := lawX μ X; have : IsProbabilityMeasure ν := hX.isProbabilityMeasure_lawX
  let m₁ : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, ν.real (Ioi t)
  have hm_mono : MonotoneOn m₁ (Ici 0) := fun x _ y _ hxy ↦ by
    have ht : ∀ a b, IntervalIntegrable (fun t ↦ ν.real (Ioi t)) volume a b := fun _ _ ↦
      Antitone.intervalIntegrable fun _ _ h ↦ measureReal_mono (Ioi_subset_Ioi h)
    dsimp [m₁]; linarith [intervalIntegral.integral_add_adjacent_intervals (ht 0 x) (ht x y),
      intervalIntegral.integral_nonneg (μ := volume) (f := fun t ↦ ν.real (Ioi t))
        hxy fun _ _ ↦ ENNReal.toReal_nonneg]
  have htop_ν : ∫⁻ x : ℝ, ‖x‖ₑ ∂ν = ⊤ := by
    by_contra hlt; exact hnot ((integrable_map_measure measurable_id.aestronglyMeasurable
      (hX.measurable 0).aemeasurable).mp (lawX_def μ X ▸
        ⟨measurable_id.aestronglyMeasurable, lt_top_iff_ne_top.mpr hlt⟩))
  have hsup : (fun x : ℝ ↦ ⨆ n : ℕ, (Iic (n : ℝ)).indicator (fun y : ℝ ↦ ‖y‖ₑ) x) =
      fun x : ℝ ↦ ‖x‖ₑ := funext fun x ↦ by
    obtain ⟨n, hn⟩ := exists_nat_ge x
    exact le_antisymm (iSup_le fun _ ↦ Set.indicator_le_self _ _ x)
      (le_iSup_of_le n (by rw [Set.indicator_of_mem (mem_Iic.mpr hn)]))
  have hlint_sup : (⨆ n : ℕ, ∫⁻ x, (Iic (n : ℝ)).indicator (fun y : ℝ ↦ ‖y‖ₑ) x ∂ν) = ⊤ := by
    rw [← lintegral_iSup (fun _ ↦ measurable_eNorm.indicator measurableSet_Iic)
      (fun a b hab x ↦ by
        by_cases hx : x ≤ (a : ℝ)
        · rw [Set.indicator_of_mem (mem_Iic.mpr hx),
            Set.indicator_of_mem (mem_Iic.mpr (hx.trans (Nat.cast_le.mpr hab)))]
        · rw [Set.indicator_of_notMem (by simpa using hx)]; exact zero_le), hsup, htop_ν]
  have hae0 : ∀ᵐ x ∂ν, 0 ≤ x := by
    rw [ae_iff, show {x : ℝ | ¬ 0 ≤ x} = Iio 0 by ext x; simp]; exact hX.lawX_Iio_zero
  have hle_m : ∀ n : ℕ, ∫⁻ x, (Iic (n : ℝ)).indicator (fun y : ℝ ↦ ‖y‖ₑ) x ∂ν ≤
      ENNReal.ofReal (m₁ (n : ℝ)) := fun n ↦ by
    rw [lintegral_indicator measurableSet_Iic]
    have hnn : ∀ᵐ x ∂ν.restrict (Iic (n : ℝ)), 0 ≤ x := ae_restrict_of_ae hae0
    have hint_n : Integrable (fun a : ℝ ↦ a) (ν.restrict (Iic (n : ℝ))) :=
      Integrable.of_bound measurable_id.aestronglyMeasurable (n : ℝ) (by
        filter_upwards [ae_restrict_mem measurableSet_Iic, hnn] with x hxn hx0
        rw [Real.norm_of_nonneg hx0]; exact hxn)
    rw [lintegral_congr_ae (hnn.mono fun _ hx ↦ Real.eNorm_eq_ofReal hx),
      ← ofReal_integral_eq_lintegral_ofReal hint_n hnn]
    refine ENNReal.ofReal_le_ofReal ?_; change ∫ x in Iic (n : ℝ), x ∂ν ≤ m₁ (n : ℝ)
    rw [setIntegral_Iic_id_eq hX.lawX_Iio_zero (Nat.cast_nonneg n)]
    exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg n) ENNReal.toReal_nonneg)
  rw [tendsto_atTop_atTop]; intro B; by_contra hnot_B; push Not at hnot_B
  have hsup_le : ⨆ n : ℕ, ∫⁻ x, (Iic (n : ℝ)).indicator (fun y : ℝ ↦ ‖y‖ₑ) x ∂ν ≤
      ENNReal.ofReal (max B 0) := iSup_le fun n ↦ (hle_m n).trans (ENNReal.ofReal_le_ofReal <| by
    obtain ⟨x, hx, hxB⟩ := hnot_B (n : ℝ)
    exact (hm_mono (Nat.cast_nonneg n) ((Nat.cast_nonneg n).trans hx) hx).trans
      (hxB.le.trans (le_max_left B 0)))
  rw [hlint_sup] at hsup_le; exact not_lt_of_ge hsup_le ENNReal.ofReal_lt_top

private lemma locallyIntegrableOn_ell_div_id {ℓ : ℝ → ℝ}
    (hloc : LocallyIntegrableOn ℓ (Ici 1) volume) :
    LocallyIntegrableOn (fun t ↦ ℓ t / t) (Ici 1) volume :=
  (hloc.mul_continuousOn (continuousOn_id.inv₀ fun _ (h : 1 ≤ _) ↦
    (zero_lt_one.trans_le h).ne') isClosed_Ici.isLocallyClosed).congr
    (ae_of_all _ fun _ ↦ (div_eq_mul_inv _ _).symm)

private lemma tendsto_integral_tail_atTop_iff_tendsto_logIntegralStar_atTop
    [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X) {ℓ : ℝ → ℝ}
    (ht : HasRegularTail μ X 1 ℓ) (hloc : LocallyIntegrableOn ℓ (Ici 1) volume) :
    Tendsto (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, (lawX μ X).real (Ioi t)) atTop atTop ↔
      Tendsto (logIntegralStar ℓ) atTop atTop := by
  let ν := lawX μ X; have : IsProbabilityMeasure ν := hX.isProbabilityMeasure_lawX
  let m₁ : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, ν.real (Ioi t)
  have hint_m : ∀ a b, IntervalIntegrable (fun t ↦ ν.real (Ioi t)) volume a b := fun _ _ ↦
    Antitone.intervalIntegrable fun _ _ h ↦ measureReal_mono (Ioi_subset_Ioi h)
  have hint_ℓ : ∀ {a b}, 1 ≤ a → 1 ≤ b → IntervalIntegrable (fun t ↦ ℓ t / t) volume a b :=
    fun {a b} ha hb ↦ intervalIntegrable_iff.mpr (((locallyIntegrableOn_ell_div_id
      hloc).integrableOn_compact_subset (fun t (h : t ∈ uIcc a b) ↦ (le_min ha hb).trans h.1)
      isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hlim_ratio : Tendsto (fun t : ℝ ↦ ν.real (Ioi t) / (ℓ t / t)) atTop (𝓝 1) :=
    ((isEquivalent_iff_tendsto_one ((eventually_gt_atTop (0 : ℝ)).mono fun t ht0 ↦
      mul_ne_zero (Real.rpow_pos_of_pos ht0 (-1 : ℝ)).ne' (ht.pos t ht0).ne')).mp
      (ht.lawX_tail_equiv hX)).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t _ ↦ by
        dsimp [Pi.div_apply, ν]; rw [Real.rpow_neg_one, inv_mul_eq_div])
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp <|
    (hlim_ratio.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) one_lt_two)).and
      (eventually_ge_atTop (1 : ℝ))
  have hT₁1 : 1 ≤ T₁ := (hT₁ T₁ le_rfl).2
  have hcomp : ∀ x ≥ T₁, (1 / 2) * (logIntegralStar ℓ x - logIntegralStar ℓ T₁) ≤ m₁ x - m₁ T₁ ∧
      m₁ x - m₁ T₁ ≤ 2 * (logIntegralStar ℓ x - logIntegralStar ℓ T₁) := fun x hx ↦ by
    have hm_sub : m₁ x - m₁ T₁ = ∫ t in T₁..x, ν.real (Ioi t) := by
      dsimp [m₁]; linarith [intervalIntegral.integral_add_adjacent_intervals
        (hint_m 0 T₁) (hint_m T₁ x)]
    have hs_sub : logIntegralStar ℓ x - logIntegralStar ℓ T₁ = ∫ t in T₁..x, ℓ t / t := by
      simp only [logIntegralStar_apply]; linarith [intervalIntegral.integral_add_adjacent_intervals
        (hint_ℓ le_rfl hT₁1) (hint_ℓ hT₁1 (hT₁1.trans hx))]
    rw [hm_sub, hs_sub, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    exact ⟨intervalIntegral.integral_mono_on hx ((hint_ℓ hT₁1 (hT₁1.trans hx)).const_mul (1 / 2))
      (hint_m T₁ x) fun t ht_int ↦ by
        obtain ⟨h_mem, ht1⟩ := hT₁ t ht_int.1
        exact (le_div_iff₀ (div_pos (ht.pos t (zero_lt_one.trans_le ht1))
          (zero_lt_one.trans_le ht1))).mp h_mem.1.le,
      intervalIntegral.integral_mono_on hx (hint_m T₁ x)
        ((hint_ℓ hT₁1 (hT₁1.trans hx)).const_mul 2) fun t ht_int ↦ by
          obtain ⟨h_mem, ht1⟩ := hT₁ t ht_int.1
          exact ((div_le_iff₀ (div_pos (ht.pos t (zero_lt_one.trans_le ht1))
            (zero_lt_one.trans_le ht1))).mp h_mem.2.le).trans_eq (by ring)⟩
  constructor <;> intro h_top <;> rw [tendsto_atTop_atTop] at h_top ⊢ <;> intro B
  · obtain ⟨M, hM⟩ := h_top (2 * (B - logIntegralStar ℓ T₁) + m₁ T₁)
    exact ⟨max T₁ M, fun x hx ↦ by
      linarith [(hcomp x ((le_max_left T₁ M).trans hx)).2, hM x ((le_max_right T₁ M).trans hx)]⟩
  · obtain ⟨M, hM⟩ := h_top (2 * (B - m₁ T₁) + logIntegralStar ℓ T₁)
    exact ⟨max T₁ M, fun x hx ↦ by
      linarith [(hcomp x ((le_max_left T₁ M).trans hx)).1, hM x ((le_max_right T₁ M).trans hx)]⟩

/-- Asymptotic equivalence $m_1(x) \sim \ell^*(x)$ when $\alpha = 1$ and
$\mathbb{E}[X_0] = \infty$. -/
lemma m1_isEquivalent_logIntegralStar_of_not_integrable [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X 1 ℓ)
    (hloc : LocallyIntegrableOn ℓ (Ici 1) volume) (hnot : ¬ Integrable (X 0) μ) :
    (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, (lawX μ X).real (Ioi t)) ~[atTop] logIntegralStar ℓ := by
  have : IsProbabilityMeasure (lawX μ X) := hX.isProbabilityMeasure_lawX
  exact (isEquivalent_integral_tail_inv_of_divergent ht.slowlyVarying
    (locallyIntegrableOn_ell_div_id hloc)
    (((tendsto_integral_tail_atTop_iff_tendsto_logIntegralStar_atTop hX ht hloc).mp
      (not_integrable_implies_tendsto_integral_tail_atTop hX hnot)).congr fun _ ↦
        logIntegralStar_apply _ _) (ht.lawX_tail_equiv hX)).congr_right
    (Eventually.of_forall fun _ ↦ (logIntegralStar_apply _ _).symm)

/-- Existence of scaling $a_N \to \infty$ with $m_1(a_N) \sim a_N / N$. -/
lemma exists_seq_m1_isEquivalent_div [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X 1 ℓ) :
    let m₁ : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, (lawX μ X).real (Ioi t)
    ∃ a : ℕ → ℝ, (∀ N : ℕ, 0 < a N) ∧ Tendsto a atTop atTop ∧
      ((fun N : ℕ ↦ m₁ (a N)) ~[atTop] (fun N ↦ a N / (N : ℝ))) := by
  intro m₁; have : IsProbabilityMeasure (lawX μ X) := hX.isProbabilityMeasure_lawX
  have hbd := isEquivalent_setIntegral_Iic_id_of_tail_inv hX.lawX_Iio_zero ht.measurable
    ht.slowlyVarying (ht.lawX_tail_equiv hX)
  let f : ℝ → ℝ := fun x ↦ 1 / (1 - laplaceX μ X x⁻¹)
  have hf_mono : MonotoneOn f (Ioi 0) := fun x hx y hy hxy ↦ by
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · rfl
    · have hψ_lt1 : laplaceX μ X y⁻¹ < 1 := (hX.strictAntiOn_laplaceX le_rfl (inv_pos.mpr hy).le
        (inv_pos.mpr hy)).trans_eq (laplaceX_zero μ X)
      exact one_div_le_one_div_of_le (sub_pos.mpr hψ_lt1) (sub_le_sub_left
        (hX.strictAntiOn_laplaceX (inv_pos.mpr hy).le (inv_pos.mpr hx).le
          (inv_strictAnti₀ hx hlt)).le 1)
  have hf_eq : f ~[atTop] (fun x ↦ x / m₁ x) := by
    have h1 : (fun x : ℝ ↦ 1 - laplaceX μ X x⁻¹) ~[atTop] (fun x ↦ x⁻¹ * m₁ x) :=
      ((hbd.2.2.2.1.comp_tendsto tendsto_inv_atTop_nhdsGT_zero).congr_left
        (Eventually.of_forall fun x ↦ by
          dsimp [Function.comp_apply]; rw [← hX.laplaceX_eq_integral_lawX])).congr_right
        (Eventually.of_forall fun x ↦ by dsimp [Function.comp_apply]; rw [inv_inv])
    exact (h1.inv.congr_left (Eventually.of_forall fun _ ↦ (one_div _).symm)).congr_right
      ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ by
        dsimp [Pi.inv_apply]; rw [mul_inv, inv_inv, div_eq_mul_inv])
  have hf_rv : IsRegularlyVarying f 1 := by
    have hdiv := (isRegularlyVarying_rpow 1).div hbd.1.isRegularlyVarying; rw [sub_zero] at hdiv
    exact (hdiv.congr (Eventually.of_forall fun x ↦ by
      dsimp [m₁]; rw [Real.rpow_one])).of_isEquivalent hf_eq
  have hinv := hf_rv.isAsymptoticInverseAtTop_generalizedInverse zero_lt_one hf_mono
  let a : ℕ → ℝ := fun N ↦ max 1 (generalizedInverse f (N : ℝ))
  have ha_top := tendsto_atTop_mono (fun N ↦ le_max_right 1 _)
    (hinv.1.comp tendsto_natCast_atTop_atTop)
  have hfa : (fun N : ℕ ↦ f (a N)) ~[atTop] (fun N ↦ (N : ℝ)) :=
    (hinv.2.comp_tendsto tendsto_natCast_atTop_atTop).congr_left
      (((hinv.1.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (1 : ℝ))).mono fun N hN ↦ by
          dsimp [Function.comp_apply, a] at hN ⊢; rw [max_eq_right hN])
  refine ⟨a, fun N ↦ zero_lt_one.trans_le (le_max_left 1 _), ha_top,
    ((IsEquivalent.refl (u := a)).div ((hf_eq.comp_tendsto ha_top).symm.trans hfa)).congr_left ?_⟩
  filter_upwards [ha_top.eventually hbd.1.eventually_ne_zero] with N _
  dsimp [Pi.div_apply, Function.comp_apply]
  rw [div_div_eq_mul_div,
    mul_div_cancel_left₀ _ (zero_lt_one.trans_le (le_max_left 1 _) : 0 < a N).ne']

/-- Integrability of $t^s \exp(-\frac{1}{4} t^{3/4})$ on $(1, \infty)$. -/
lemma integrableOn_Ioi_one_rpow_mul_exp_three_quarters (s : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ s * Real.exp (-(1 / 4) * t ^ (3 / 4 : ℝ))) (Ioi 1) volume := by
  let m : ℕ := Nat.ceil (4 * (max s 0 + 2) / 3); let fac : ℝ := Nat.factorial m
  have hm_bound : s + 2 ≤ (3 / 4 : ℝ) * (m : ℝ) := by
    have := Nat.le_ceil (4 * (max s 0 + 2) / 3); linarith [le_max_left s 0]
  refine ((integrableOn_Ioi_rpow_of_lt (by linarith : s - (3 / 4 : ℝ) * (m : ℝ) < -1)
    zero_lt_one).const_mul (fac * 4 ^ m)).mono' (((measurable_id.pow_const s).mul
      (((measurable_id.pow_const (3 / 4 : ℝ)).const_mul
        (-(1 / 4 : ℝ))).exp)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
  have ht0 := zero_lt_one.trans ht
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_pos _).le)]
  have hinv := inv_anti₀ (div_pos (pow_pos (by positivity : 0 < (1 / 4 : ℝ) * t ^ (3 / 4 : ℝ)) m)
    (Nat.cast_pos.mpr (Nat.factorial_pos m)))
    (Real.pow_div_factorial_le_exp ((1 / 4 : ℝ) * t ^ (3 / 4 : ℝ)) (by positivity) m)
  rw [← Real.exp_neg, ← neg_mul] at hinv
  have hinv' : Real.exp (-(1 / 4) * t ^ (3 / 4 : ℝ)) ≤ fac * 4 ^ m * t ^ (-(3 / 4 : ℝ) * m) := by
    refine hinv.trans_eq ?_
    rw [inv_div, mul_pow, one_div, inv_pow, ← Real.rpow_natCast (t ^ (3 / 4 : ℝ)) m,
      ← Real.rpow_mul ht0.le, show -(3 / 4 : ℝ) * m = -((3 / 4 : ℝ) * m) by ring,
      Real.rpow_neg ht0.le]
    dsimp [fac]
    field_simp [(pow_pos (by norm_num : (0 : ℝ) < 4) m).ne', (Real.rpow_pos_of_pos ht0 _).ne']
  calc t ^ s * Real.exp (-(1 / 4) * t ^ (3 / 4 : ℝ))
      ≤ t ^ s * (fac * 4 ^ m * t ^ (-(3 / 4 : ℝ) * m)) :=
        mul_le_mul_of_nonneg_left hinv' (Real.rpow_nonneg ht0.le _)
    _ = (fac * 4 ^ m) * t ^ (s - (3 / 4 : ℝ) * m) := by
        rw [← mul_left_comm, ← Real.rpow_add ht0, show s + -(3 / 4 : ℝ) * m = s - 3 / 4 * m by ring]

/-- Exponential limit for $(\psi_N)^{N - j}$ when $(N - j)(1 - \psi_N) \to c$. -/
lemma tendsto_pow_sub_of_mul_one_sub_tendsto {ψ : ℕ → ℝ} {j : ℕ} {c : ℝ}
    (hψ_pos : ∀ N, 0 < ψ N) (hψ_lt : ∀ N, ψ N < 1)
    (hmul : Tendsto (fun N : ℕ ↦ ((N - j : ℕ) : ℝ) * (1 - ψ N)) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ ↦ (ψ N) ^ (N - j)) atTop (𝓝 (Real.exp (-c))) := by
  have h10 : Tendsto (fun N : ℕ ↦ 1 - ψ N) atTop (𝓝 0) :=
    (hmul.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat j))).congr'
      ((eventually_ge_atTop (j + 1)).mono fun N hN ↦ by
        dsimp [Function.comp_apply]
        rw [mul_div_cancel_left₀ _ (Nat.cast_pos.mpr (by omega : 0 < N - j)).ne'])
  have hψ_lim1 : Tendsto ψ atTop (𝓝 1) := by
    simpa only [sub_zero, sub_sub_cancel] using (tendsto_const_nhds (x := (1 : ℝ))).sub h10
  have hlog_slope : Tendsto (fun y : ℝ ↦ Real.log y / (y - 1)) (𝓝[≠] (1 : ℝ)) (𝓝 1) := by
    have hd := Real.hasDerivAt_log one_ne_zero; rw [inv_one] at hd
    exact hd.tendsto_slope.congr fun y ↦ by rw [slope_def_field, Real.log_one, sub_zero]
  have hlog_prod : Tendsto (fun N : ℕ ↦ ((N - j : ℕ) : ℝ) * Real.log (ψ N)) atTop (𝓝 (-c)) := by
    have hp := hmul.neg.mul (hlog_slope.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hψ_lim1, Eventually.of_forall fun N ↦ (hψ_lt N).ne⟩))
    rw [mul_one] at hp
    refine hp.congr' (Eventually.of_forall fun N ↦ ?_); dsimp [Function.comp_apply]
    field_simp [sub_ne_zero.mpr (hψ_lt N).ne]; ring
  exact ((Real.continuous_exp.tendsto (-c)).comp hlog_prod).congr' (Eventually.of_forall fun N ↦ by
    dsimp [Function.comp_apply]; rw [Real.exp_nat_mul, Real.exp_log (hψ_pos N)])

/-- Potter-bound domination and $\Gamma(j)$ limit in the $\alpha = 1$ regime. -/
lemma exists_delta_potter_and_gamma [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X 1 ℓ) {a : ℕ → ℝ} (ha_pos : ∀ N : ℕ, 0 < a N)
    (ha_top : Tendsto a atTop atTop)
    (ha_m1 : (fun N : ℕ ↦ ∫ t in (0 : ℝ)..(a N), (lawX μ X).real (Ioi t)) ~[atTop]
      (fun N ↦ a N / (N : ℝ))) {j : ℕ} (hj : 1 ≤ j) :
    ∃ δ > 0,
      (∀ᶠ N : ℕ in atTop, ∀ t : ℝ, 1 ≤ t → t < δ * a N →
        (laplaceX μ X (t / a N)) ^ (N - j) ≤ Real.exp (-(1 / 4) * t ^ (3 / 4 : ℝ))) ∧
      Tendsto (fun N : ℕ ↦ ∫ t in Ioi (0 : ℝ), (Ioo (0 : ℝ) (δ * a N)).indicator
          (fun s ↦ s ^ ((j : ℝ) - 1) * (laplaceX μ X (s / a N)) ^ (N - j)) t)
        atTop (𝓝 (Real.Gamma j)) := by
  let ν := lawX μ X; have : IsProbabilityMeasure ν := hX.isProbabilityMeasure_lawX
  let m₁ : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, ν.real (Ioi t)
  have hbd := isEquivalent_setIntegral_Iic_id_of_tail_inv hX.lawX_Iio_zero ht.measurable
    ht.slowlyVarying (ht.lawX_tail_equiv hX)
  let L : ℝ → ℝ := fun u ↦ u⁻¹ * (1 - laplaceX μ X u)
  have hL_eq : L ~[𝓝[>] (0 : ℝ)] (fun u ↦ m₁ u⁻¹) :=
    ((IsEquivalent.refl (u := Inv.inv)).mul (hbd.2.2.2.1.congr_left (Eventually.of_forall
      fun _ ↦ by dsimp [ν]; rw [← hX.laplaceX_eq_integral_lawX]))).trans
      (EventuallyEq.isEquivalent (eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ by
        dsimp [Pi.mul_apply]; rw [← mul_assoc, inv_mul_cancel₀ hu.ne', one_mul]))
  obtain ⟨δ, hδ_pos, hL_pos, hL_pot⟩ := ((isSlowlyVarying_iff_isSlowlyVaryingAtZero_inv.mp
    hbd.1).of_isEquivalent hL_eq).exists_potter_bound (measurable_inv.mul
    (measurable_const.sub (measurable_laplaceX hX))) one_lt_two (by norm_num : (0 : ℝ) < 1 / 4)
  have hNj_eq : (fun N : ℕ ↦ ((N - j : ℕ) : ℝ)) ~[atTop] (fun N ↦ (N : ℝ)) :=
    ((IsEquivalent.refl (u := fun N : ℕ ↦ (N : ℝ))).add_isLittleO
      ((isLittleO_const_id_atTop (-(j : ℝ))).comp_tendsto tendsto_natCast_atTop_atTop)).congr_left
      ((eventually_ge_atTop j).mono fun N hNj ↦ by
        simp only [Pi.add_apply, Function.comp_apply]; rw [Nat.cast_sub hNj]; ring)
  have h1sub_scale : ∀ t > (0 : ℝ),
      (fun N : ℕ ↦ ((N - j : ℕ) : ℝ) * (1 - laplaceX μ X (t / a N))) ~[atTop]
        (fun _ : ℕ ↦ t) := fun t ht0 ↦ by
    have hta : Tendsto (fun N ↦ t / a N) atTop (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_const_nhds.div_atTop ha_top, Eventually.of_forall fun N ↦ div_pos ht0 (ha_pos N)⟩
    have hm_t : (fun N ↦ m₁ (a N / t)) ~[atTop] (fun N ↦ m₁ (a N)) :=
      isEquivalent_of_tendsto_one (((hbd.1.tendsto_div (inv_pos.mpr ht0)).comp ha_top).congr
        fun N ↦ by dsimp [Function.comp_apply, Pi.div_apply]; rw [div_eq_inv_mul (a N) t])
    have hlap : (fun N ↦ 1 - laplaceX μ X (t / a N)) ~[atTop] (fun N ↦ (t / a N) * m₁ (a N / t)) :=
      ((hbd.2.2.2.1.comp_tendsto hta).congr_left (Eventually.of_forall fun N ↦ by
        dsimp [Function.comp_apply, ν]; rw [← hX.laplaceX_eq_integral_lawX])).congr_right
        (Eventually.of_forall fun N ↦ by dsimp [Function.comp_apply]; rw [inv_div])
    have h2 : (fun N ↦ 1 - laplaceX μ X (t / a N)) ~[atTop] (fun N ↦ t / (N : ℝ)) :=
      (hlap.trans ((IsEquivalent.refl (u := fun N ↦ t / a N)).mul (hm_t.trans ha_m1))).trans
        (EventuallyEq.isEquivalent (Eventually.of_forall fun N ↦ by
          dsimp [Pi.mul_apply]; field_simp [(ha_pos N).ne']))
    exact (hNj_eq.mul h2).trans (EventuallyEq.isEquivalent ((eventually_ge_atTop 1).mono
      fun N hN ↦ by dsimp [Pi.mul_apply]; field_simp [(Nat.cast_pos.mpr hN).ne']))
  have hN_sub_psi1 : Tendsto (fun N : ℕ ↦ ((N - j : ℕ) : ℝ) * (1 - laplaceX μ X (a N)⁻¹))
      atTop (𝓝 1) := (isEquivalent_const_iff_tendsto one_ne_zero).mp
    ((h1sub_scale 1 zero_lt_one).congr_left (Eventually.of_forall fun _ ↦ by simp only [one_div]))
  have hpot_exp : ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, 1 ≤ t → t < δ * a N →
      (laplaceX μ X (t / a N)) ^ (N - j) ≤ Real.exp (-(1 / 4) * t ^ (3 / 4 : ℝ)) := by
    filter_upwards [eventually_ge_atTop j, ha_top.eventually (eventually_ge_atTop (1 / δ)),
      hN_sub_psi1.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with N _ haδ hNj_low t ht1 htδ
    have haN := ha_pos N; have ht0 := zero_lt_one.trans_le ht1
    have h1a : (a N)⁻¹ ∈ Ioc 0 δ :=
      ⟨inv_pos.mpr haN, (inv_le_comm₀ haN hδ_pos).mpr (by simpa only [one_div] using haδ)⟩
    have hta : t / a N ∈ Ioc 0 δ := ⟨div_pos ht0 haN, (div_le_iff₀ haN).mpr htδ.le⟩
    have hp := hL_pot (t / a N) hta (a N)⁻¹ h1a
    rw [show (a N)⁻¹ / (t / a N) = t⁻¹ by field_simp [haN.ne', ht0.ne'],
      max_rpow_eq_of_le_one (inv_pos.mpr ht0) (inv_le_one_of_one_le₀ ht1) (by norm_num),
      Real.rpow_neg (inv_pos.mpr ht0).le, Real.inv_rpow ht0.le, inv_inv] at hp
    have hL_low : (1 / 2) * t ^ (-(1 / 4 : ℝ)) * L (a N)⁻¹ ≤ L (t / a N) := by
      have h1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ (hL_pos (t / a N) hta)).mp hp)
        (by positivity : 0 ≤ (1 / 2) * t ^ (-(1 / 4 : ℝ)))
      have h2 : (1 / 2) * t ^ (-(1 / 4 : ℝ)) * (2 * t ^ (1 / 4 : ℝ) * L (t / a N)) =
          L (t / a N) := by
        rw [← mul_assoc, show (1 / 2) * t ^ (-(1 / 4 : ℝ)) * (2 * t ^ (1 / 4 : ℝ)) =
          t ^ (-(1 / 4 : ℝ)) * t ^ (1 / 4 : ℝ) by ring, ← Real.rpow_add ht0, neg_add_cancel,
          Real.rpow_zero, one_mul]
      linarith
    have h1sub_low : (1 / 2) * t ^ (3 / 4 : ℝ) * (1 - laplaceX μ X (a N)⁻¹) ≤
        1 - laplaceX μ X (t / a N) := by
      have hmul := mul_le_mul_of_nonneg_left hL_low (div_pos ht0 haN).le
      have htpow : t * t ^ (-(1 / 4 : ℝ)) = t ^ (3 / 4 : ℝ) := by
        nth_rw 1 [← Real.rpow_one t]; rw [← Real.rpow_add ht0]; norm_num
      dsimp [L] at hmul
      calc (1 / 2) * t ^ (3 / 4 : ℝ) * (1 - laplaceX μ X (a N)⁻¹)
          = (t / a N) * ((1 / 2) * t ^ (-(1 / 4 : ℝ)) *
              ((a N)⁻¹⁻¹ * (1 - laplaceX μ X (a N)⁻¹))) := by rw [← htpow]; field_simp [haN.ne']
        _ ≤ (t / a N) * ((t / a N)⁻¹ * (1 - laplaceX μ X (t / a N))) := hmul
        _ = 1 - laplaceX μ X (t / a N) := by
            rw [← mul_assoc, mul_inv_cancel₀ (div_pos ht0 haN).ne', one_mul]
    have hNj_1sub : (1 / 4 : ℝ) * t ^ (3 / 4 : ℝ) ≤
        ((N - j : ℕ) : ℝ) * (1 - laplaceX μ X (t / a N)) := by
      have h1 := mul_le_mul_of_nonneg_right hNj_low.le
        (by positivity : 0 ≤ (1 / 2 : ℝ) * t ^ (3 / 4 : ℝ))
      linarith [mul_le_mul_of_nonneg_left h1sub_low (Nat.cast_nonneg (N - j))]
    simpa only [neg_mul] using laplaceX_pow_le_exp hX (div_pos ht0 haN).le (N - j) hNj_1sub
  refine ⟨δ, hδ_pos, hpot_exp, ?_⟩
  let bound : ℝ → ℝ := fun t ↦ if t ≤ 1 then t ^ ((j : ℝ) - 1) else
    t ^ ((j : ℝ) - 1) * Real.exp (-(1 / 4) * t ^ (3 / 4 : ℝ))
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
  have hbound_int : IntegrableOn bound (Ioi 0) volume :=
    (Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)).symm ▸
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (r := (j : ℝ) - 1) (by linarith))).congr_fun
        (fun t ht ↦ by dsimp [bound]; simp only [ht.2, ↓reduceIte]) measurableSet_Ioc).union
        ((integrableOn_Ioi_one_rpow_mul_exp_three_quarters ((j : ℝ) - 1)).congr_fun
          (fun t (ht : 1 < t) ↦ by dsimp [bound]; simp only [not_le.mpr ht, ↓reduceIte])
          measurableSet_Ioi)
  rw [show Real.Gamma j = ∫ t in Ioi (0 : ℝ), t ^ ((j : ℝ) - 1) * Real.exp (-t) by
    simpa only [div_self one_ne_zero, Real.one_rpow, one_mul] using
      (Real.integral_rpow_mul_exp_neg_mul_Ioi (by exact_mod_cast hj : (0 : ℝ) < j)
        zero_lt_one).symm]
  refine tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall fun N ↦ (((measurable_id.pow_const ((j : ℝ) - 1)).mul
      (((measurable_laplaceX hX).comp (measurable_id.div_const (a N))).pow_const
        (N - j))).indicator measurableSet_Ioo).aestronglyMeasurable)
    ?_ hbound_int ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht0 : 0 < t) ↦ ?_)
  · filter_upwards [hpot_exp] with N hN_pot
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht0 : 0 < t)
    by_cases hm : t ∈ Ioo (0 : ℝ) (δ * a N)
    · rw [Set.indicator_of_mem hm, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _)
        (pow_nonneg (hX.laplaceX_pos (div_pos ht0 (ha_pos N)).le).le _))]
      dsimp [bound]; split_ifs with ht1
      · exact mul_le_of_le_one_right (Real.rpow_nonneg ht0.le _)
          (pow_le_one₀ (hX.laplaceX_pos (div_pos ht0 (ha_pos N)).le).le
            (hX.laplaceX_le_one (div_pos ht0 (ha_pos N)).le))
      · exact mul_le_mul_of_nonneg_left (hN_pot t (lt_of_not_ge ht1).le hm.2)
          (Real.rpow_nonneg ht0.le _)
    · rw [Set.indicator_of_notMem hm, norm_zero]; dsimp [bound]; split_ifs <;> positivity
  · have hexp_lim := tendsto_pow_sub_of_mul_one_sub_tendsto
      (fun N ↦ hX.laplaceX_pos (div_pos ht0 (ha_pos N)).le)
      (fun N ↦ (hX.strictAntiOn_laplaceX le_rfl (div_pos ht0 (ha_pos N)).le
        (div_pos ht0 (ha_pos N))).trans_eq (laplaceX_zero μ X))
      ((isEquivalent_const_iff_tendsto ht0.ne').mp (h1sub_scale t ht0))
    refine ((tendsto_const_nhds (x := t ^ ((j : ℝ) - 1))).mul hexp_lim).congr' ?_
    filter_upwards [(ha_top.const_mul_atTop hδ_pos).eventually (eventually_gt_atTop t)] with N hN
    rw [Set.indicator_of_mem (⟨ht0, hN⟩ : t ∈ Ioo (0 : ℝ) (δ * a N))]

/-- Product of powers with fixed positive base equals base to the sum of exponents. -/
lemma prod_rpow_const {ι : Type*} (s : Finset ι) {x : ℝ} (hx : 0 < x) (f : ι → ℝ) :
    ∏ i ∈ s, x ^ (f i) = x ^ (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.prod_cons, Finset.sum_cons, ih, ← Real.rpow_add hx]

/-- Regular variation at $0^+$ and uniform cutoff boundedness for Laplace-moment products. -/
lemma isRegularlyVaryingAtZero_prod_integral_pow_mul_exp_one [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X 1 ℓ)
    {j : ℕ} {k : Fin j → ℕ} (hk : ∀ i, 2 ≤ k i) :
    let ν := lawX μ X
    let φ : ℝ → ℝ := fun u ↦ ∏ i : Fin j, ∫ x, x ^ (k i) * Real.exp (-u * x) ∂ν
    IsRegularlyVaryingAtZero φ ((j : ℝ) - ∑ i : Fin j, (k i : ℝ)) ∧ Measurable φ ∧
    (∀ δ > 0, ∀ x₁ ∈ Ioc (0 : ℝ) δ, BddAbove ((fun u ↦ |φ u|) '' Icc x₁ δ)) := by
  intro ν φ; have : IsProbabilityMeasure ν := hX.isProbabilityMeasure_lawX
  have hneg := hX.lawX_Iio_zero
  have hpos_ν : ν (Ioi 0) ≠ 0 := by rw [hX.lawX_Ioi_zero]; exact one_ne_zero
  have hbd := isEquivalent_setIntegral_Iic_id_of_tail_inv hneg ht.measurable ht.slowlyVarying
    (ht.lawX_tail_equiv hX)
  let ρ : ℝ := (j : ℝ) - ∑ i : Fin j, (k i : ℝ)
  have hφ_eq : φ ~[𝓝[>] (0 : ℝ)]
      (fun u ↦ (∏ i : Fin j, Real.Gamma ((k i : ℝ) - 1)) * u ^ ρ * (ℓ u⁻¹) ^ j) := by
    refine (Asymptotics.IsEquivalent.finsetProd (s := (Finset.univ : Finset (Fin j)))
      fun i _ ↦ hbd.2.2.2.2.2 (k i) (hk i)).trans
      (EventuallyEq.isEquivalent (eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ ?_))
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [prod_rpow_const Finset.univ hu, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hc_pos : 0 < ∏ i : Fin j, Real.Gamma ((k i : ℝ) - 1) := Finset.prod_pos fun i _ ↦
    Real.Gamma_pos_of_pos (by have : (2 : ℝ) ≤ (k i : ℝ) := Nat.ofNat_le_cast.mpr (hk i); linarith)
  have hrv_zero : IsRegularlyVaryingAtZero
      (fun u ↦ (∏ i : Fin j, Real.Gamma ((k i : ℝ) - 1)) * u ^ ρ * (ℓ u⁻¹) ^ j) ρ := by
    rw [isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv]
    simpa only [inv_inv] using (((ht.slowlyVarying.rpow_const (j : ℝ) |>.congr
      ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦
        Real.rpow_natCast (ℓ x) j)).const_mul hc_pos).rpow_mul (-ρ)).congr
      ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
        dsimp; rw [Real.inv_rpow hx.le, Real.rpow_neg hx.le]; ring)
  refine ⟨hrv_zero.of_isEquivalent hφ_eq, Finset.measurable_prod Finset.univ fun i _ ↦
    (((measurable_snd.pow_const (k i)).mul ((measurable_fst.neg.mul
      measurable_snd).exp)).stronglyMeasurable).integral_prod_right.measurable,
    fun _ _ x₁ hx₁ ↦ ⟨φ x₁, ?_⟩⟩
  rintro _ ⟨u, hu, rfl⟩; have hu0 : 0 < u := hx₁.1.trans_le hu.1; dsimp [φ]
  rw [abs_of_nonneg (Finset.prod_nonneg fun i _ ↦
    (integral_pow_mul_exp_neg_mul_pos hneg hpos_ν hu0 (k i)).le)]
  exact Finset.prod_le_prod₀
    (fun i _ ↦ (integral_pow_mul_exp_neg_mul_pos hneg hpos_ν hu0 (k i)).le)
    fun i _ ↦ antitoneOn_integral_pow_mul_exp_neg_mul hneg (k i) hx₁.1 hu0 hu.1


end BolthausenRegime

end Papers.arxiv_2106_10939
