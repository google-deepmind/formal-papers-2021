module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Cohen, Amit Daniely, Yoel Drori, Tomer
   Koren, Mariano Schain, "Asynchronous Stochastic Optimization Robust to Arbitrary Delays",
   arXiv:2106.11879v1, https://arxiv.org/abs/2106.11879. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2106_11879.ConvexModel
public import Papers.arxiv_2106_11879.NonconvexModel

import PaperLib.Probability.StochasticApproximation.MartingaleDifference
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Convex Picky SGD: Convergence Analysis

Formalization of the low-noise, high-noise, main convergence, and high-probability amplification
theorems from Appendix Section A (`` in `supplementary_neurips.tex`) of
*Asynchronous Stochastic Optimization Robust to Arbitrary Delays* (`arXiv:2106.11879v2`).

## Main declarations

* `Papers.arxiv_2106_11879.convex_update_count_lower_bound`: deterministic lower bound
  $k \ge T / (4(\tau + 1))$ on the number of gradient steps taken on a failed trajectory.
* `Papers.arxiv_2106_11879.convex_no_noise_horizon_le` (`\cref{lem:convex-no-noise}`):
  low-noise ($\sigma^2 \le 2\beta\epsilon$) failure-horizon bound
  $T \le 512 \beta F^2 (\tau + 1) / \epsilon$.
* `Papers.arxiv_2106_11879.convex_staleness_bound_norm_sub`
  (`\cref{lem:convex-staleness-bound}`): high-noise ($2\beta\epsilon < \sigma^2$) iterate drift
  bound $\mathbb{E}\|x_{t+k} - x_t\| \le \sqrt{\sum_{i=t}^{t+k-1}\mathbb{E}\Delta_i} +
  \sqrt{32\beta/\epsilon}\sum_{i=t}^{t+k-1}\mathbb{E}\Delta_i$.
* `Papers.arxiv_2106_11879.convex_descent_guarantee` (`\cref{corr:convex-descent-guarantee}`):
  exact per-step descent guarantee ($\sum_{i=t-d_t}^{t-1}\mathbb{E}\Delta_i < \epsilon/(400\beta)
  \implies \mathbb{E}\Delta_t \ge \epsilon^2/(128\sigma^2)$) and $(1/800)$ tradeoff in the
  high-noise regime.
* `Papers.arxiv_2106_11879.convex_improvements_tradeoff`
  (`\cref{lem:convex-improvements-tradeoff}`): aggregate descent bound and failure-horizon
  estimate $T \le 1600 F^2 (\tau\beta / \epsilon + \sigma^2 / \epsilon^2)$.
* `Papers.arxiv_2106_11879.pickyConvex_convergence` and
  `Papers.arxiv_2106_11879.pickyConvex_convergence_avgDelay` (`\cref{thm:convex-main}`):
  main convex convergence theorem showing $\mathbb{P}(\exists t < T, f(x_t) - f(x_\star) \le
  \epsilon) \ge 1/2$ for $T \ge 1600 F^2 (\sigma^2/\epsilon^2 + \beta(\tau + 1)/\epsilon)$.
* `Papers.arxiv_2106_11879.pickyConvex_high_prob` and
  `Papers.arxiv_2106_11879.pickyConvex_high_prob_delta` (`supplementary_neurips.tex:55`):
  independent-repetition high-probability amplification on `Fin m → Ω` yielding success probability
  $\ge 1 - (1/2)^m$ and $\ge 1 - \delta$.

## Source correspondence

* ``: `convex_no_noise_horizon_le`.
* ``: `convex_staleness_bound_norm_sub`.
* ``: `convex_descent_guarantee`.
* ``: `convex_improvements_tradeoff`.
* `` and `supplementary_neurips.tex:55`: `pickyConvex_convergence`,
  `pickyConvex_convergence_avgDelay`, `pickyConvex_high_prob`, `pickyConvex_high_prob_delta`.

## Formalization Notes

* `` (`supplementary_neurips.tex:415-417`) drops a factor
  of $1/2$ when bounding $\frac{1}{2}\sum_{t : d_t \le 2\tau}$ via the $1/800$ step bound; applying
  the parametric descent bound at threshold $\epsilon / (128\beta)$ yields $T / 1024 \ge T / 1600$,
  establishing `\cref{lem:convex-improvements-tradeoff}` with its exact stated constant $1/1600$.
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2106_11879

section LowNoiseAnalysis

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma good_delay_count_ge_half {T : ℕ} {τ : ℝ} (hτ0 : 0 ≤ τ)
    {d : ℕ → ℕ} (hsum : ∑ t ∈ Finset.range T, (d t : ℝ) ≤ (T : ℝ) * τ) :
    (T : ℝ) / 2 ≤ (((Finset.range T).filter (fun t ↦ (d t : ℝ) ≤ 2 * τ)).card : ℝ) := by
  let G := (Finset.range T).filter (fun t ↦ (d t : ℝ) ≤ 2 * τ)
  let B := (Finset.range T).filter (fun t ↦ ¬ (d t : ℝ) ≤ 2 * τ)
  have hpart : G.card + B.card = T := by
    rw [Finset.card_filter_add_card_filter_not (s := Finset.range T), Finset.card_range]
  have hB_le : (B.card : ℝ) ≤ (T : ℝ) / 2 := by
    rcases hτ0.eq_or_lt with rfl | hτpos
    · have hB_empty : B = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro t ht
        rw [not_not]
        have h1 : (d t : ℝ) ≤ ∑ s ∈ Finset.range T, (d s : ℝ) :=
          Finset.single_le_sum (fun s _ ↦ Nat.cast_nonneg (d s)) ht
        linarith [show (T : ℝ) * 0 = 0 from mul_zero _]
      rw [hB_empty, Finset.card_empty, Nat.cast_zero]; positivity
    · have hmul : (B.card : ℝ) * (2 * τ) ≤ ∑ t ∈ B, (d t : ℝ) := by
        calc (B.card : ℝ) * (2 * τ) = ∑ _t ∈ B, (2 * τ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ t ∈ B, (d t : ℝ) := Finset.sum_le_sum fun t ht ↦
              (not_le.mp (Finset.mem_filter.mp ht).2).le
      have hB_sum : ∑ t ∈ B, (d t : ℝ) ≤ (T : ℝ) * τ :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ ↦ Nat.cast_nonneg _)).trans hsum
      exact le_of_mul_le_mul_right (by linarith) (by positivity : 0 < 2 * τ)
  have hpartR : (G.card : ℝ) + (B.card : ℝ) = (T : ℝ) := by exact_mod_cast hpart
  linarith

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private lemma convex_update_count_lower_bound_deterministic
    {T : ℕ} {τ : ℝ} (hτ0 : 0 ≤ τ)
    {d : ℕ → ℕ} (hd : ∀ t, d t ≤ t) (hsum : ∑ t ∈ Finset.range T, (d t : ℝ) ≤ (T : ℝ) * τ)
    {x : ℕ → E} {ind : ℕ → ℝ}
    (hind0 : ∀ t < T, ind t = 0 → x (t + 1) = x t)
    (hind_eq : ∀ t < T, x t = x (t - d t) → ind t = 1)
    (hind_01 : ∀ t < T, ind t = 0 ∨ ind t = 1) :
    (T : ℝ) / (4 * (τ + 1)) ≤ ∑ t ∈ Finset.range T, ind t := by
  classical
  cases T with
  | zero => simp
  | succ m =>
    let T := m + 1
    let S := (Finset.range T).filter (fun t ↦ ind t = 1)
    let G := (Finset.range T).filter (fun t ↦ (d t : ℝ) ≤ 2 * τ)
    have h0S : 0 ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos m), ?_⟩
      exact hind_eq 0 (Nat.succ_pos m) (by rw [Nat.eq_zero_of_le_zero (hd 0), Nat.sub_zero])
    have hsub : G ⊆ S.biUnion (fun s ↦ Finset.Icc s (s + ⌊2 * τ⌋₊)) := by
      intro t ht
      have htT : t < T := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
      have hdt_le : (d t : ℝ) ≤ 2 * τ := (Finset.mem_filter.mp ht).2
      by_cases htS : t ∈ S
      · exact Finset.mem_biUnion.mpr ⟨t, htS, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right _ _⟩⟩
      · let S_le := S.filter (· ≤ t)
        have hS_ne : S_le.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0S, Nat.zero_le t⟩⟩
        let s := S_le.max' hS_ne
        have hs_mem := Finset.max'_mem S_le hS_ne
        have hsS := (Finset.mem_filter.mp hs_mem).1
        have hst : s < t := lt_of_le_of_ne (Finset.mem_filter.mp hs_mem).2 fun h ↦ htS (h ▸ hsS)
        have hconst : ∀ j, s + 1 ≤ j → j ≤ t → x j = x (s + 1) := by
          intro j hj1 hj2
          induction j, hj1 using Nat.le_induction with
          | base => rfl
          | succ k hk ih =>
            have hkt : k ≤ t := Nat.le_of_succ_le hj2
            have hk_lt : k < T := lt_of_le_of_lt hkt htT
            have hk_not_S : k ∉ S := fun hkS ↦ by
              have := Finset.le_max' S_le k (Finset.mem_filter.mpr ⟨hkS, hkt⟩); omega
            have hkind0 : ind k = 0 := by
              rcases hind_01 k hk_lt with h0 | h1
              · exact h0
              · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, h1⟩) hk_not_S
            rw [hind0 k hk_lt hkind0, ih hkt]
        have htd_lt : t - d t < s + 1 := by
          by_contra hge; rw [not_lt] at hge
          have heq : x t = x (t - d t) := by
            rw [hconst t (Nat.succ_le_of_lt hst) le_rfl, hconst (t - d t) hge (Nat.sub_le t (d t))]
          exact htS (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htT, hind_eq t htT heq⟩)
        have hdt_floor : d t ≤ ⌊2 * τ⌋₊ := Nat.le_floor hdt_le
        exact Finset.mem_biUnion.mpr ⟨s, hsS, Finset.mem_Icc.mpr ⟨hst.le, by omega⟩⟩
    have hcard_icc : ∀ s, (Finset.Icc s (s + ⌊2 * τ⌋₊)).card = ⌊2 * τ⌋₊ + 1 := fun s ↦ by
      rw [Nat.card_Icc]; omega
    have hcard_le : G.card ≤ S.card * (⌊2 * τ⌋₊ + 1) := by
      calc G.card ≤ (S.biUnion (fun s ↦ Finset.Icc s (s + ⌊2 * τ⌋₊))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ s ∈ S, (Finset.Icc s (s + ⌊2 * τ⌋₊)).card := Finset.card_biUnion_le
        _ = S.card * (⌊2 * τ⌋₊ + 1) := by simp_rw [hcard_icc, Finset.sum_const, smul_eq_mul]
    have hG_half := good_delay_count_ge_half hτ0 hsum
    have hfloor_le : (⌊2 * τ⌋₊ : ℝ) ≤ 2 * τ := Nat.floor_le (by positivity)
    have hcardR : (G.card : ℝ) ≤ (S.card : ℝ) * (2 * (τ + 1)) :=
      (by exact_mod_cast hcard_le : (G.card : ℝ) ≤ (S.card : ℝ) * ((⌊2 * τ⌋₊ : ℝ) + 1)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
    have hsum_ind : ∑ t ∈ Finset.range T, ind t = (S.card : ℝ) := by
      have hsplit : ∑ t ∈ Finset.range T, ind t =
          ∑ t ∈ Finset.range T, if ind t = 1 then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rcases hind_01 t (Finset.mem_range.mp ht) with h | h <;> simp [h]
      rw [hsplit, Finset.sum_boole, Finset.filter_congr (fun _ _ ↦ Iff.rfl)]
    rw [hsum_ind, div_le_iff₀ (by positivity)]; linarith

/-- On any failed trajectory `ω` (`∀ t < T, ε < f (xStop t ω) - f xStar`), the stopped convex
variant takes at least `T / (4 * (τ + 1))` updates. -/
theorem convex_update_count_lower_bound
    (f : E → ℝ) (xStar : E) (d : ℕ → ℕ) (hd : ∀ t, d t ≤ t)
    (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E)
    {T : ℕ} {τ : ℝ} (hτ0 : 0 ≤ τ) (hsum : ∑ t ∈ Finset.range T, (d t : ℝ) ≤ (T : ℝ) * τ)
    (ω : Ω)
    (hfail : ∀ t < T, ε < f (pickyConvexStoppedIter f xStar d β ε η x₀ g t ω) - f xStar) :
    (T : ℝ) / (4 * (τ + 1)) ≤
      ∑ t ∈ Finset.range T, convexUpdateInd f xStar d β ε η x₀ g t ω := by
  refine convex_update_count_lower_bound_deterministic (E := E) hτ0 hd hsum
    (x := fun t ↦ pickyConvexStoppedIter f xStar d β ε η x₀ g t ω) ?_ ?_ ?_
  · intro t _ h0
    have hnot := (convexUpdateInd_eq_zero_iff f xStar d β ε η x₀ g t ω).mp h0
    rw [pickyConvexStoppedIter_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  · intro t ht heq
    refine (convexUpdateInd_eq_one_iff f xStar d β ε η x₀ g t ω).mpr ⟨?_, hfail t ht⟩
    rw [heq, sub_self, norm_zero]; exact Real.sqrt_nonneg _
  · intro t _; exact convexUpdateInd_zero_or_one f xStar d β ε η x₀ g t ω

/-- Low-noise convex failure-horizon bound: when `σ ^ 2 ≤ 2 * β * ε`, if convex Picky SGD fails
with probability at least `1 / 2` over `[0, T)`, then `T ≤ 512 * β * F ^ 2 * (τ + 1) / ε`. -/
theorem convex_no_noise_horizon_le [CompleteSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {β ε σ F : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hσ0 : 0 ≤ σ)
    (hσ : σ ^ 2 ≤ 2 * β * ε) {f : E → ℝ} {gradf : E → E}
    (hf : TauCeti.HasLipschitzGrad β f gradf) (hconv : ConvexOn ℝ Set.univ f)
    {xStar : E} (hmin : IsMinOn f Set.univ xStar)
    {d : ℕ → ℕ} {x₀ : Ω → E} {g : ℕ → Ω → E}
    (hmodel : IsDelayedStochasticGrad P ℱ gradf d x₀
      (pickyConvexIter d β ε (pickyConvexStepSize β ε σ) x₀ g) g σ)
    (hF : ∀ ω, ‖x₀ ω - xStar‖ ≤ F) {T : ℕ} {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : ∑ t ∈ Finset.range T, (d t : ℝ) ≤ (T : ℝ) * τ)
    (hfail : (1 / 2 : ℝ) ≤ P.real
      {ω | ∀ t < T, ε < f (pickyConvexIter d β ε (pickyConvexStepSize β ε σ) x₀ g t ω) -
        f xStar}) :
    (T : ℝ) ≤ 512 * β * F ^ 2 * (τ + 1) / ε := by
  set η := pickyConvexStepSize β ε σ
  set xStop := pickyConvexStoppedIter f xStar d β ε η x₀ g
  set ind := convexUpdateInd f xStar d β ε η x₀ g
  have hηeq : η = 1 / (16 * β) := pickyConvexStepSize_of_le hσ
  have ⟨hd, hx₀_meas, hx₀_L2, hg_meas, hg_L2, _, _⟩ := hmodel
  have hsum_drop_le := sum_convexStepDrop_integral_le ε hf xStar (d := d) hx₀_meas hx₀_L2
    hg_meas hg_L2 hF η T
  have hterm_int : ∀ t, Integrable (fun ω ↦ ind t ω * (f (xStop (t - d t) ω) - f xStar)) P :=
    fun t ↦ integrable_ind_mul_subopt hf xStar d ε η hx₀_meas hx₀_L2 hg_meas hg_L2 t
  have hsum_ge : (η / 4) *
      ∫ ω, ∑ t ∈ Finset.range T, ind t ω * (f (xStop (t - d t) ω) - f xStar) ∂P ≤ F ^ 2 := by
    have h1 : (η / 4) * ∑ t ∈ Finset.range T,
        ∫ ω, ind t ω * (f (xStop (t - d t) ω) - f xStar) ∂P ≤ F ^ 2 := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun t _ ↦
        convexStepDrop_integral_ge hβ hε hσ0 hf hconv hmin hmodel t).trans hsum_drop_le
    rw [← integral_finsetSum _ (fun t _ ↦ hterm_int t)] at h1
    have heq_int : ∫ ω, ∑ t ∈ Finset.range T, ind t ω * (f (xStop (t - d t) ω) - f xStar) ∂P =
        ∫ ω, (∑ t ∈ Finset.range T, fun ω ↦ ind t ω * (f (xStop (t - d t) ω) - f xStar)) ω ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ by simp)
    simpa only [← heq_int] using h1
  let Efail : Set Ω := {ω | ∀ t < T, ε < f (xStop t ω) - f xStar}
  have hEfail_prob : (1 / 2 : ℝ) ≤ P.real Efail := by
    rwa [show Efail = {ω | ∀ t < T, ε < f (pickyConvexIter d β ε η x₀ g t ω) - f xStar} from by
      ext ω; exact (forall_subopt_gt_iff_stopped f xStar d β ε η x₀ g hd T ω).symm]
  have hxStop_adp :=
    stronglyAdapted_pickyConvexStoppedIter hf.continuous xStar d β ε η hx₀_meas hg_meas
  have hEfail_meas : MeasurableSet Efail := by
    rw [show Efail = ⋂ t ∈ Finset.range T, {ω | ε < f (xStop t ω) - f xStar} from by
      ext ω; simp [Efail]]
    refine Finset.measurableSet_biInter _ fun t _ ↦ measurableSet_lt measurable_const ?_
    exact (((hf.continuous.comp_stronglyMeasurable (hxStop_adp t)).sub
      stronglyMeasurable_const).mono (ℱ.le t)).measurable
  let c : ℝ := ε * (T : ℝ) / (4 * (τ + 1))
  have hpt : ∀ ω, Efail.indicator (fun _ ↦ c) ω ≤
      ∑ t ∈ Finset.range T, ind t ω * (f (xStop (t - d t) ω) - f xStar) := fun ω ↦ by
    by_cases hω : ω ∈ Efail
    · rw [Set.indicator_of_mem hω]
      have hcnt := convex_update_count_lower_bound f xStar d hd β ε η x₀ g hτ0 hτ ω hω
      calc c = ε * ((T : ℝ) / (4 * (τ + 1))) := by simp only [c]; ring
        _ ≤ ε * ∑ t ∈ Finset.range T, ind t ω := mul_le_mul_of_nonneg_left hcnt hε.le
        _ = ∑ t ∈ Finset.range T, ε * ind t ω := Finset.mul_sum _ _ _
        _ ≤ ∑ t ∈ Finset.range T, ind t ω * (f (xStop (t - d t) ω) - f xStar) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            have hlt := hω (t - d t) (lt_of_le_of_lt (Nat.sub_le t (d t)) (Finset.mem_range.mp ht))
            nlinarith [convexUpdateInd_nonneg f xStar d β ε η x₀ g t ω]
    · rw [Set.indicator_of_notMem hω]
      exact Finset.sum_nonneg fun t _ ↦ mul_nonneg
        (convexUpdateInd_nonneg f xStar d β ε η x₀ g t ω) (sub_nonneg.mpr (hmin (Set.mem_univ _)))
  have hsum_int : Integrable
      (fun ω ↦ ∑ t ∈ Finset.range T, ind t ω * (f (xStop (t - d t) ω) - f xStar)) P := by
    rw [show (fun ω ↦ ∑ t ∈ Finset.range T, ind t ω * (f (xStop (t - d t) ω) - f xStar)) =
        ∑ t ∈ Finset.range T, fun ω ↦ ind t ω * (f (xStop (t - d t) ω) - f xStar) from by
      ext; simp]
    exact integrable_finsetSum' (Finset.range T) (fun t _ ↦ hterm_int t)
  have hint_le : (1 / 2 : ℝ) * c ≤
      ∫ ω, ∑ t ∈ Finset.range T, ind t ω * (f (xStop (t - d t) ω) - f xStar) ∂P := by
    have h1 := mul_le_mul_of_nonneg_right hEfail_prob (by dsimp only [c]; positivity : 0 ≤ c)
    have h2 : ∫ ω, Efail.indicator (fun _ ↦ c) ω ∂P = P.real Efail * c := by
      rw [integral_indicator hEfail_meas, setIntegral_const, smul_eq_mul, measureReal_def]
    linarith [integral_mono ((integrable_const c).indicator hEfail_meas) hsum_int hpt]
  have hmain : (η / 4) * ((1 / 2 : ℝ) * c) ≤ F ^ 2 :=
    (mul_le_mul_of_nonneg_left hint_le (by rw [hηeq]; positivity)).trans hsum_ge
  rw [hηeq] at hmain
  have hT_bd : (T : ℝ) * ε / (512 * β * (τ + 1)) ≤ F ^ 2 := by
    have heq : (1 / (16 * β) / 4) * ((1 / 2 : ℝ) * c) = (T : ℝ) * ε / (512 * β * (τ + 1)) := by
      simp only [c]; field_simp [hβ.ne']; ring
    linarith
  rw [div_le_iff₀ (by positivity)] at hT_bd; rw [le_div_iff₀ hε]; linarith

end LowNoiseAnalysis

section L2MomentHelper

private lemma integral_norm_le_sqrt_integral_norm_sq {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → E} (hY_L2 : MemLp Y 2 P) :
    ∫ ω, ‖Y ω‖ ∂P ≤ Real.sqrt (∫ ω, ‖Y ω‖ ^ 2 ∂P) := by
  let c : ℝ := ∫ ω, ‖Y ω‖ ∂P
  have hY1 : Integrable (fun ω ↦ ‖Y ω‖) P := (hY_L2.integrable one_le_two).norm
  have hY2 : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P := hY_L2.integrable_norm_pow (by norm_num)
  have hint_nn : 0 ≤ ∫ ω, ‖Y ω‖ ^ 2 - (2 * c) * ‖Y ω‖ + c ^ 2 ∂P :=
    integral_nonneg fun ω ↦ by
      rw [show ‖Y ω‖ ^ 2 - (2 * c) * ‖Y ω‖ + c ^ 2 = (‖Y ω‖ - c) ^ 2 by ring]
      exact sq_nonneg _
  have hsub := integral_sub hY2 (hY1.const_mul (2 * c))
  have hadd := integral_add (hY2.sub (hY1.const_mul (2 * c))) (integrable_const (c ^ 2))
  simp only [Pi.sub_apply] at hsub hadd
  rw [hadd, hsub, integral_const_mul, integral_const, probReal_univ, smul_eq_mul] at hint_nn
  exact Real.le_sqrt_of_sq_le (by dsimp only [c] at hint_nn; linarith)

end L2MomentHelper

section HighNoiseAnalysis

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma pickyConvexStoppedIter_sub_eq_sum
    (f : E → ℝ) (gradf : E → E) (xStar : E) (d : ℕ → ℕ) (hd : ∀ t, d t ≤ t)
    (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E) (t k : ℕ) (ω : Ω) :
    let xOrig := pickyConvexIter d β ε η x₀ g
    let xStop := pickyConvexStoppedIter f xStar d β ε η x₀ g
    let w := convexUpdateInd f xStar d β ε η x₀ g
    let N := fun s ω' ↦ g s ω' - gradf (xOrig (s - d s) ω')
    xStop t ω - xStop (t + k) ω =
      η • (∑ i ∈ Finset.Ico t (t + k), w i ω • gradf (xStop (i - d i) ω)) +
        η • (weightedNoiseSum w N (t + k) ω - weightedNoiseSum w N t ω) := by
  intro xOrig xStop w N
  rw [weightedNoiseSum_sub_of_le w N (Nat.le_add_right t k)]
  induction k with
  | zero => simp [xStop]
  | succ m ih =>
    have hsplit : xStop t ω - xStop (t + (m + 1)) ω =
        (xStop t ω - xStop (t + m) ω) + (xStop (t + m) ω - xStop (t + m + 1) ω) := by
      rw [add_assoc]; abel
    have hstep : xStop (t + m) ω - xStop (t + m + 1) ω =
        η • (w (t + m) ω • gradf (xStop ((t + m) - d (t + m)) ω)) +
          η • (w (t + m) ω • N (t + m) ω) := by
      dsimp only [xStop, w]; rw [pickyConvexStoppedIter_succ]
      by_cases hc : ‖pickyConvexStoppedIter f xStar d β ε η x₀ g (t + m) ω -
          pickyConvexStoppedIter f xStar d β ε η x₀ g ((t + m) - d (t + m)) ω‖ ≤
            Real.sqrt (ε / (8 * β)) ∧
          ε < f (pickyConvexStoppedIter f xStar d β ε η x₀ g (t + m) ω) - f xStar
      · have hw1 := (convexUpdateInd_eq_one_iff f xStar d β ε η x₀ g (t + m) ω).mpr hc
        have hgt := convexUpdateInd_eq_one_implies_forall_le_gt f xStar d β ε η x₀ g (t + m) ω hw1
        have heq_orig := pickyConvexIter_eq_pickyConvexStoppedIter_of_forall_lt f xStar d β ε η x₀ g
          hd ω (fun s hs ↦ hgt s (hs.le.trans (Nat.sub_le (t + m) (d (t + m)))))
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h, hw1, one_smul, one_smul]
        dsimp only [N, xOrig, xStop]; rw [heq_orig, ← smul_add, add_sub_cancel]; abel
      · have hw0 := (convexUpdateInd_eq_zero_iff f xStar d β ε η x₀ g (t + m) ω).mpr hc
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc, hw0, zero_smul, zero_smul, smul_zero,
          add_zero, sub_self]
    rw [hsplit, ih, hstep, ← add_assoc (t : ℕ) m 1,
      Finset.sum_Ico_succ_top (Nat.le_add_right t m),
      Finset.sum_Ico_succ_top (Nat.le_add_right t m), smul_add, smul_add]
    abel

/-- High-noise convex iterate staleness bound:
for all `t` and `k` in the high-noise regime `2 * β * ε < σ ^ 2`,
`E‖x_stop (t + k) - x_stop t‖ ≤ √(∑_{i=t}^{t+k-1} E[Δ_i]) + √(32 * β / ε) * ∑_{i=t}^{t+k-1} E[Δ_i]`.
-/
theorem convex_staleness_bound_norm_sub [CompleteSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {β ε σ : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (hσ0 : 0 ≤ σ) (hσ : 2 * β * ε < σ ^ 2)
    {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad β f gradf)
    (hconv : ConvexOn ℝ Set.univ f) {xStar : E} (hmin : IsMinOn f Set.univ xStar)
    {d : ℕ → ℕ} {x₀ : Ω → E} {g : ℕ → Ω → E}
    (hmodel : IsDelayedStochasticGrad P ℱ gradf d x₀
      (pickyConvexIter d β ε (pickyConvexStepSize β ε σ) x₀ g) g σ)
    (t k : ℕ) :
    ∫ ω, ‖pickyConvexStoppedIter f xStar d β ε (pickyConvexStepSize β ε σ) x₀ g (t + k) ω -
        pickyConvexStoppedIter f xStar d β ε (pickyConvexStepSize β ε σ) x₀ g t ω‖ ∂P ≤
      Real.sqrt (∑ i ∈ Finset.Ico t (t + k),
        ∫ ω, convexStepDrop f xStar d β ε (pickyConvexStepSize β ε σ) x₀ g i ω ∂P) +
      Real.sqrt (32 * β / ε) * ∑ i ∈ Finset.Ico t (t + k),
        ∫ ω, convexStepDrop f xStar d β ε (pickyConvexStepSize β ε σ) x₀ g i ω ∂P := by
  set η := pickyConvexStepSize β ε σ
  have hηeq : η = ε / (8 * σ ^ 2) := pickyConvexStepSize_of_lt hσ
  have hσpos : 0 < σ := by
    by_contra hle; rw [le_antisymm (not_lt.mp hle) hσ0] at hσ; nlinarith
  have hηpos : 0 < η := by rw [hηeq]; positivity
  set xOrig := pickyConvexIter d β ε η x₀ g
  set xStop := pickyConvexStoppedIter f xStar d β ε η x₀ g
  set w := convexUpdateInd f xStar d β ε η x₀ g
  let N : ℕ → Ω → E := fun i ω ↦ g i ω - gradf (xOrig (i - d i) ω)
  have ⟨hd, hx₀_meas, hx₀_L2, hg_meas, hg_L2, hg_unbiased, hg_var⟩ := hmodel
  have hxOrig_adp := stronglyAdapted_pickyConvexIter d β ε η hx₀_meas hg_meas
  have hxOrig_L2 := memLp_pickyConvexIter d β ε η hx₀_meas hx₀_L2 hg_meas hg_L2
  have hxStop_L2 :=
    memLp_pickyConvexStoppedIter hf.continuous xStar d β ε η hx₀_meas hx₀_L2 hg_meas hg_L2
  have hw_adp : StronglyAdapted ℱ w := fun i ↦
    stronglyMeasurable_convexUpdateInd hf.continuous xStar d β ε η hx₀_meas hg_meas i
  have hN_L2 : ∀ i, MemLp (N i) 2 P := fun i ↦
    (hg_L2 i).sub (memLp_grad_of_hasLipschitzGrad hf (hxOrig_L2 (i - d i)))
  have hN_md : IsMartingaleDifference N ℱ P := isMartingaleDifference_iff.mpr ⟨fun i ↦
      (hg_meas i).sub (hf.continuous_grad.comp_stronglyMeasurable
        ((hxOrig_adp (i - d i)).mono (ℱ.mono (Nat.le_trans (Nat.sub_le i (d i)) (Nat.le_succ i))))),
    fun i ↦ (hN_L2 i).integrable one_le_two,
    delayedNoise_condExp_zero hf hxOrig_adp hxOrig_L2 hg_L2 hg_unbiased⟩
  have hwN_L2 : ∀ i, MemLp (fun ω ↦ w i ω • N i ω) 2 P := fun i ↦ by
    refine (hN_L2 i).norm.mono' (((hw_adp i).mono (ℱ.le i)).smul
        ((hN_md.stronglyMeasurable_succ i).mono (ℱ.le (i + 1)))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (norm_convexUpdateInd_le_one f xStar d β ε η x₀ g i ω)
  have hdiff_int : Integrable (fun ω ↦ ‖xStop (t + k) ω - xStop t ω‖) P :=
    (((hxStop_L2 (t + k)).sub (hxStop_L2 t)).integrable one_le_two).norm
  have hgrad_int : ∀ i, Integrable (fun ω ↦ w i ω * ‖gradf (xStop (i - d i) ω)‖) P := fun i ↦
    (((memLp_grad_of_hasLipschitzGrad hf (hxStop_L2 (i - d i))).norm).integrable
      one_le_two).bdd_mul ((hw_adp i).mono (ℱ.le i)).aestronglyMeasurable
      (ae_of_all P (norm_convexUpdateInd_le_one f xStar d β ε η x₀ g i))
  have hnoise_L2 := (memLp_weightedNoiseSum hwN_L2 (t + k)).sub (memLp_weightedNoiseSum hwN_L2 t)
  have hnoise_int :
      Integrable (fun ω ↦ ‖weightedNoiseSum w N (t + k) ω - weightedNoiseSum w N t ω‖) P :=
    (hnoise_L2.integrable one_le_two).norm
  have hsum_i : Integrable (fun ω ↦
      ∑ i ∈ Finset.Ico t (t + k), w i ω * ‖gradf (xStop (i - d i) ω)‖) P := by
    rw [show (fun ω ↦ ∑ i ∈ Finset.Ico t (t + k), w i ω * ‖gradf (xStop (i - d i) ω)‖) =
        ∑ i ∈ Finset.Ico t (t + k), fun ω ↦ w i ω * ‖gradf (xStop (i - d i) ω)‖ from by
      ext; simp]
    exact integrable_finsetSum' _ (fun i _ ↦ hgrad_int i)
  have hpt : ∀ ω, ‖xStop (t + k) ω - xStop t ω‖ ≤
      η * (∑ i ∈ Finset.Ico t (t + k), w i ω * ‖gradf (xStop (i - d i) ω)‖) +
        η * ‖weightedNoiseSum w N (t + k) ω - weightedNoiseSum w N t ω‖ := fun ω ↦ by
    rw [norm_sub_rev, pickyConvexStoppedIter_sub_eq_sum f gradf xStar d hd β ε η x₀ g t k ω]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hηpos.le]
    gcongr
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (convexUpdateInd_nonneg f xStar d β ε η x₀ g i ω)]
  have hint_le : ∫ ω, ‖xStop (t + k) ω - xStop t ω‖ ∂P ≤
      η * (∑ i ∈ Finset.Ico t (t + k), ∫ ω, w i ω * ‖gradf (xStop (i - d i) ω)‖ ∂P) +
        η * ∫ ω, ‖weightedNoiseSum w N (t + k) ω - weightedNoiseSum w N t ω‖ ∂P := by
    have hm : ∫ ω, ‖xStop (t + k) ω - xStop t ω‖ ∂P ≤ ∫ ω,
        η * (∑ i ∈ Finset.Ico t (t + k), w i ω * ‖gradf (xStop (i - d i) ω)‖) +
          η * ‖weightedNoiseSum w N (t + k) ω - weightedNoiseSum w N t ω‖ ∂P :=
      integral_mono hdiff_int ((hsum_i.const_mul η).add (hnoise_int.const_mul η)) hpt
    have hadd := integral_add (hsum_i.const_mul η) (hnoise_int.const_mul η)
    rwa [hadd, integral_const_mul, integral_const_mul,
      integral_finsetSum _ (fun i _ ↦ hgrad_int i)] at hm
  have hterm1 : η * ∑ i ∈ Finset.Ico t (t + k), ∫ ω, w i ω * ‖gradf (xStop (i - d i) ω)‖ ∂P ≤
      Real.sqrt (32 * β / ε) * ∑ i ∈ Finset.Ico t (t + k),
        ∫ ω, convexStepDrop f xStar d β ε η x₀ g i ω ∂P := by
    have hint_grad : ∀ i, ∫ ω, w i ω * ‖gradf (xStop (i - d i) ω)‖ ∂P ≤
        Real.sqrt (2 * β / ε) * ∫ ω, w i ω * (f (xStop (i - d i) ω) - f xStar) ∂P := fun i ↦ by
      have hsub_int := integrable_ind_mul_subopt hf xStar d ε η hx₀_meas hx₀_L2 hg_meas hg_L2 i
      rw [← integral_const_mul]
      refine integral_mono (hgrad_int i) (hsub_int.const_mul _) fun ω ↦ ?_
      rcases convexUpdateInd_zero_or_one f xStar d β ε η x₀ g i ω with h0 | h1
      · simp [w, h0]
      · have hgt := convexUpdateInd_eq_one_implies_forall_le_gt f xStar d β ε η x₀ g i ω h1
          (i - d i) (Nat.sub_le i (d i))
        have hsq := hf.norm_grad_sq_le_two_mul_sub_of_isMin hmin (xStop (i - d i) ω)
        have hsub_nn : 0 ≤ f (xStop (i - d i) ω) - f xStar := (hε.trans hgt).le
        have hle_sq : ‖gradf (xStop (i - d i) ω)‖ ^ 2 ≤
            (Real.sqrt (2 * β / ε) * (f (xStop (i - d i) ω) - f xStar)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity),
            show (2 * β / ε) * (f (xStop (i - d i) ω) - f xStar) ^ 2 =
              (2 * β * (f (xStop (i - d i) ω) - f xStar)) *
                ((f (xStop (i - d i) ω) - f xStar) / ε) by field_simp [hε.ne']]
          exact hsq.trans (le_mul_of_one_le_right (mul_nonneg (by positivity) hsub_nn)
            ((one_le_div hε).mpr hgt.le))
        simpa [w, h1] using
          le_of_sq_le_sq hle_sq (mul_nonneg (Real.sqrt_nonneg _) hsub_nn)
    have hcoef : 4 * Real.sqrt (2 * β / ε) = Real.sqrt (32 * β / ε) := by
      have hsq : (4 * Real.sqrt (2 * β / ε)) ^ 2 = 32 * β / ε := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [← hsq, Real.sqrt_sq (by positivity)]
    calc η * ∑ i ∈ Finset.Ico t (t + k), ∫ ω, w i ω * ‖gradf (xStop (i - d i) ω)‖ ∂P
        ≤ η * ∑ i ∈ Finset.Ico t (t + k),
            Real.sqrt (2 * β / ε) * ∫ ω, w i ω * (f (xStop (i - d i) ω) - f xStar) ∂P :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hint_grad i) hηpos.le
      _ = (4 * Real.sqrt (2 * β / ε)) * ∑ i ∈ Finset.Ico t (t + k),
            ((η / 4) * ∫ ω, w i ω * (f (xStop (i - d i) ω) - f xStar) ∂P) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
      _ ≤ Real.sqrt (32 * β / ε) * ∑ i ∈ Finset.Ico t (t + k),
            ∫ ω, convexStepDrop f xStar d β ε η x₀ g i ω ∂P := by
          rw [← hcoef]
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ convexStepDrop_integral_ge hβ hε hσ0 hf hconv hmin
              hmodel i) (by positivity)
  have hterm2 : η * ∫ ω, ‖weightedNoiseSum w N (t + k) ω - weightedNoiseSum w N t ω‖ ∂P ≤
      Real.sqrt (∑ i ∈ Finset.Ico t (t + k),
        ∫ ω, convexStepDrop f xStar d β ε η x₀ g i ω ∂P) := by
    have hpyth := hN_md.integral_norm_weightedNoiseSum_sub_sq_eq hw_adp hwN_L2
      (Nat.le_add_right t k)
    have hl1_le := integral_norm_le_sqrt_integral_norm_sq hnoise_L2
    have hvar_step : ∀ i, ∫ ω, w i ω ^ 2 * ‖N i ω‖ ^ 2 ∂P ≤
        (4 * σ ^ 2 / (η * ε)) * ∫ ω, convexStepDrop f xStar d β ε η x₀ g i ω ∂P := fun i ↦ by
      have hN_sq_i : Integrable (fun ω ↦ ‖N i ω‖ ^ 2) P :=
        (hN_L2 i).integrable_norm_pow (by norm_num)
      have hwN_sq_i : Integrable (fun ω ↦ w i ω * ‖N i ω‖ ^ 2) P :=
        hN_sq_i.bdd_mul ((hw_adp i).mono (ℱ.le i)).aestronglyMeasurable
          (ae_of_all P (norm_convexUpdateInd_le_one f xStar d β ε η x₀ g i))
      have hw_int_i : Integrable (w i) P :=
        integrable_convexUpdateInd P hf.continuous xStar d β ε η hx₀_meas hg_meas i
      have hsq_eq : (fun ω ↦ w i ω ^ 2 * ‖N i ω‖ ^ 2) = fun ω ↦ w i ω * ‖N i ω‖ ^ 2 := by
        ext ω
        rcases convexUpdateInd_zero_or_one f xStar d β ε η x₀ g i ω with h | h <;> simp [w, h]
      have hpull_ce : P[fun ω ↦ w i ω * ‖N i ω‖ ^ 2 | ℱ i] =ᵐ[P]
          fun ω ↦ w i ω * P[fun ω' ↦ ‖N i ω'‖ ^ 2 | ℱ i] ω :=
        condExp_mul_of_stronglyMeasurable_left (hw_adp i) hwN_sq_i hN_sq_i
      have hce_le : P[fun ω ↦ w i ω * ‖N i ω‖ ^ 2 | ℱ i] ≤ᵐ[P] fun ω ↦ w i ω * σ ^ 2 := by
        filter_upwards [hpull_ce, hg_var i] with ω hp hv
        rw [hp]
        exact mul_le_mul_of_nonneg_left hv (convexUpdateInd_nonneg f xStar d β ε η x₀ g i ω)
      have h1 : ∫ ω, w i ω ^ 2 * ‖N i ω‖ ^ 2 ∂P ≤ σ ^ 2 * ∫ ω, w i ω ∂P := by
        rw [hsq_eq, ← integral_condExp (ℱ.le i)]
        calc ∫ ω, P[fun ω' ↦ w i ω' * ‖N i ω'‖ ^ 2 | ℱ i] ω ∂P
            ≤ ∫ ω, w i ω * σ ^ 2 ∂P :=
              integral_mono_ae integrable_condExp (hw_int_i.mul_const _) hce_le
          _ = σ ^ 2 * ∫ ω, w i ω ∂P := by
              rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all P fun ω ↦ mul_comm _ _)
      have hsub_int := integrable_ind_mul_subopt hf xStar d ε η hx₀_meas hx₀_L2 hg_meas hg_L2 i
      have h2 : ∫ ω, w i ω ∂P ≤
          (1 / ε) * ∫ ω, w i ω * (f (xStop (i - d i) ω) - f xStar) ∂P := by
        rw [← integral_const_mul]
        refine integral_mono hw_int_i (hsub_int.const_mul _) fun ω ↦ ?_
        rcases convexUpdateInd_zero_or_one f xStar d β ε η x₀ g i ω with h0 | h1'
        · simp [w, h0]
        · have hgt := convexUpdateInd_eq_one_implies_forall_le_gt f xStar d β ε η x₀ g i ω h1'
            (i - d i) (Nat.sub_le i (d i))
          rw [show w i ω = 1 from h1', one_mul]
          simpa only [one_div, inv_mul_eq_div] using (one_le_div hε).mpr hgt.le
      have h3 := convexStepDrop_integral_ge hβ hε hσ0 hf hconv hmin hmodel i
      have hcomb : ∫ ω, w i ω * (f (xStop (i - d i) ω) - f xStar) ∂P ≤
          (4 / η) * ∫ ω, convexStepDrop f xStar d β ε η x₀ g i ω ∂P := by
        have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4 / η)
        rwa [← mul_assoc, show (4 / η) * (η / 4) = 1 by field_simp [hηpos.ne'], one_mul] at h4
      calc ∫ ω, w i ω ^ 2 * ‖N i ω‖ ^ 2 ∂P ≤ σ ^ 2 * ∫ ω, w i ω ∂P := h1
        _ ≤ σ ^ 2 * ((1 / ε) * ((4 / η) *
              ∫ ω, convexStepDrop f xStar d β ε η x₀ g i ω ∂P)) :=
            mul_le_mul_of_nonneg_left
              (h2.trans (mul_le_mul_of_nonneg_left hcomb (by positivity))) (sq_nonneg σ)
        _ = (4 * σ ^ 2 / (η * ε)) * ∫ ω, convexStepDrop f xStar d β ε η x₀ g i ω ∂P := by ring
    have hsum_sq : η ^ 2 * ∫ ω, ‖weightedNoiseSum w N (t + k) ω - weightedNoiseSum w N t ω‖ ^ 2 ∂P ≤
        ∑ i ∈ Finset.Ico t (t + k), ∫ ω, convexStepDrop f xStar d β ε η x₀ g i ω ∂P := by
      rw [hpyth]
      have h1 : ∑ i ∈ Finset.Ico t (t + k), ∫ ω, w i ω ^ 2 * ‖N i ω‖ ^ 2 ∂P ≤
          (4 * σ ^ 2 / (η * ε)) * ∑ i ∈ Finset.Ico t (t + k),
            ∫ ω, convexStepDrop f xStar d β ε η x₀ g i ω ∂P := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hvar_step i
      have hcoef : η ^ 2 * (4 * σ ^ 2 / (η * ε)) = 1 / 2 := by
        rw [hηeq]; field_simp [hε.ne', hσpos.ne']; ring
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.Ico t (t + k),
          ∫ ω, convexStepDrop f xStar d β ε η x₀ g i ω ∂P :=
        Finset.sum_nonneg fun i _ ↦
          convexStepDrop_integral_nonneg hβ hε hσ0 hf hconv hmin hmodel i
      calc η ^ 2 * ∑ i ∈ Finset.Ico t (t + k), ∫ ω, w i ω ^ 2 * ‖N i ω‖ ^ 2 ∂P
          ≤ η ^ 2 * ((4 * σ ^ 2 / (η * ε)) * ∑ i ∈ Finset.Ico t (t + k),
              ∫ ω, convexStepDrop f xStar d β ε η x₀ g i ω ∂P) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg η)
        _ = (1 / 2 : ℝ) * ∑ i ∈ Finset.Ico t (t + k),
              ∫ ω, convexStepDrop f xStar d β ε η x₀ g i ω ∂P := by rw [← mul_assoc, hcoef]
        _ ≤ ∑ i ∈ Finset.Ico t (t + k), ∫ ω, convexStepDrop f xStar d β ε η x₀ g i ω ∂P :=
            mul_le_of_le_one_left hsum_nn (by norm_num)
    refine Real.le_sqrt_of_sq_le ?_
    have h2 := pow_le_pow_left₀ (integral_nonneg fun _ ↦ norm_nonneg _) hl1_le 2
    rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at h2
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg η)).trans hsum_sq
  exact hint_le.trans ((add_le_add hterm1 hterm2).trans_eq (add_comm _ _))

private lemma convex_descent_guarantee_of_bound [CompleteSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {β ε σ c q : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (hσ0 : 0 ≤ σ) (hσ : 2 * β * ε < σ ^ 2)
    (hcq : Real.sqrt (8 * c) + 16 * c ≤ 1 - q)
    {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad β f gradf)
    (hconv : ConvexOn ℝ Set.univ f) {xStar : E} (hmin : IsMinOn f Set.univ xStar)
    {d : ℕ → ℕ} {x₀ : Ω → E} {g : ℕ → Ω → E}
    (hmodel : IsDelayedStochasticGrad P ℱ gradf d x₀
      (pickyConvexIter d β ε (pickyConvexStepSize β ε σ) x₀ g) g σ)
    {T t : ℕ} (ht : t < T)
    (hfail : (1 / 2 : ℝ) ≤ P.real
      {ω | ∀ s < T, ε < f (pickyConvexIter d β ε (pickyConvexStepSize β ε σ) x₀ g s ω) -
        f xStar})
    (hS_lt : ∑ i ∈ Finset.Ico (t - d t) t,
      ∫ ω, convexStepDrop f xStar d β ε (pickyConvexStepSize β ε σ) x₀ g i ω ∂P <
        c * ε / β) :
    (q - 1 / 2) * ε ^ 2 / (32 * σ ^ 2) ≤
      ∫ ω, convexStepDrop f xStar d β ε (pickyConvexStepSize β ε σ) x₀ g t ω ∂P := by
  set η := pickyConvexStepSize β ε σ
  set xStop := pickyConvexStoppedIter f xStar d β ε η x₀ g
  set ind := convexUpdateInd f xStar d β ε η x₀ g t
  let S := ∑ i ∈ Finset.Ico (t - d t) t, ∫ ω, convexStepDrop f xStar d β ε η x₀ g i ω ∂P
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦
    convexStepDrop_integral_nonneg hβ hε hσ0 hf hconv hmin hmodel i
  have hc0 : 0 ≤ c := by
    have hlt : 0 < c * ε / β := hS_nn.trans_lt hS_lt
    exact ((mul_pos_iff_of_pos_right hε).mp ((div_pos_iff_of_pos_right hβ).mp hlt)).le
  have ⟨hd, hx₀_meas, hx₀_L2, hg_meas, hg_L2, _, _⟩ := hmodel
  have hxStop_adp :=
    stronglyAdapted_pickyConvexStoppedIter hf.continuous xStar d β ε η hx₀_meas hg_meas
  have hxStop_L2 :=
    memLp_pickyConvexStoppedIter hf.continuous xStar d β ε η hx₀_meas hx₀_L2 hg_meas hg_L2
  have hstale := convex_staleness_bound_norm_sub hβ hε hσ0 hσ hf hconv hmin hmodel (t - d t) (d t)
  rw [Nat.sub_add_cancel (hd t)] at hstale
  let r : ℝ := Real.sqrt (ε / (8 * β))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_S : Real.sqrt S ≤ Real.sqrt (8 * c) * r := by
    have h1 : S ≤ (8 * c) * (ε / (8 * β)) := hS_lt.le.trans_eq (by ring)
    calc Real.sqrt S ≤ Real.sqrt ((8 * c) * (ε / (8 * β))) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (8 * c) * r := Real.sqrt_mul (by positivity) _
  have hlin_S : Real.sqrt (32 * β / ε) * S ≤ (16 * c) * r := by
    have h2 : Real.sqrt (32 * β / ε) * (c * ε / β) = (16 * c) * r := by
      have hsq : (Real.sqrt (32 * β / ε) * (c * ε / β)) ^ 2 = ((16 * c) * r) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp [hβ.ne', hε.ne']; ring
      exact (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
        (mul_nonneg (by positivity) hr_pos.le)).mp hsq
    exact (mul_le_mul_of_nonneg_left hS_lt.le (Real.sqrt_nonneg _)).trans_eq h2
  have hE_norm : ∫ ω, ‖xStop t ω - xStop (t - d t) ω‖ ∂P ≤ r * (1 - q) :=
    hstale.trans ((add_le_add hsqrt_S hlin_S).trans
      (by nlinarith [mul_le_mul_of_nonneg_right hcq hr_pos.le]))
  let A : Set Ω := {ω | ‖xStop t ω - xStop (t - d t) ω‖ ≤ r}
  let B : Set Ω := {ω | ε < f (xStop t ω) - f xStar}
  have hA_meas : MeasurableSet A := measurableSet_le
    (((hxStop_adp t).sub ((hxStop_adp (t - d t)).mono
      (ℱ.mono (Nat.sub_le t (d t))))).mono (ℱ.le t)).norm.measurable measurable_const
  have hB_meas : MeasurableSet B := measurableSet_lt measurable_const
    (((hf.continuous.comp_stronglyMeasurable (hxStop_adp t)).sub
      stronglyMeasurable_const).mono (ℱ.le t)).measurable
  have hAc_le : P.real Aᶜ ≤ 1 - q := by
    have hdiff_int : Integrable (fun ω ↦ ‖xStop t ω - xStop (t - d t) ω‖) P :=
      (((hxStop_L2 t).sub (hxStop_L2 (t - d t))).integrable one_le_two).norm
    have hmark : r * P.real {ω | r ≤ ‖xStop t ω - xStop (t - d t) ω‖} ≤
        ∫ ω, ‖xStop t ω - xStop (t - d t) ω‖ ∂P := by
      simpa [measureReal_def] using mul_meas_ge_le_integral_of_nonneg
        (ae_of_all P fun ω ↦ norm_nonneg _) hdiff_int r
    have hsub_Ac : Aᶜ ⊆ {ω | r ≤ ‖xStop t ω - xStop (t - d t) ω‖} := fun ω hω ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, A] at hω; exact hω.le
    exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_left (measureReal_mono hsub_Ac)
      hr_pos.le).trans (hmark.trans hE_norm)) hr_pos
  have hB_ge : (1 / 2 : ℝ) ≤ P.real B := by
    have hEfail_eq : {ω | ∀ s < T, ε < f (xStop s ω) - f xStar} =
        {ω | ∀ s < T, ε < f (pickyConvexIter d β ε η x₀ g s ω) - f xStar} := by
      ext ω; exact (forall_subopt_gt_iff_stopped f xStar d β ε η x₀ g hd T ω).symm
    exact hfail.trans (by rw [← hEfail_eq]; exact measureReal_mono fun ω hω ↦ hω t ht)
  have hAB_ge : q - 1 / 2 ≤ P.real (A ∩ B) := by
    have hB_sub : B ⊆ (A ∩ B) ∪ Aᶜ := fun ω hω ↦ by
      by_cases hA : ω ∈ A
      · exact Or.inl ⟨hA, hω⟩
      · exact Or.inr hA
    have hunion : P.real B ≤ P.real (A ∩ B) + P.real Aᶜ := by
      have h12 : P B ≤ P (A ∩ B) + P Aᶜ :=
        (measure_mono hB_sub).trans (measure_union_le (μ := P) (A ∩ B) Aᶜ)
      have hto := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top P (A ∩ B), measure_ne_top P Aᶜ⟩) h12
      rwa [ENNReal.toReal_add (measure_ne_top P (A ∩ B)) (measure_ne_top P Aᶜ)] at hto
    linarith
  have hind_int : ∫ ω, ind ω ∂P = P.real (A ∩ B) := by
    have hind_eq : ind = (A ∩ B).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; dsimp only [ind]
      by_cases hω : ω ∈ A ∩ B
      · rw [Set.indicator_of_mem hω, (convexUpdateInd_eq_one_iff f xStar d β ε η x₀ g t ω).mpr hω]
      · rw [Set.indicator_of_notMem hω,
          (convexUpdateInd_eq_zero_iff f xStar d β ε η x₀ g t ω).mpr hω]
    rw [hind_eq, integral_indicator (hA_meas.inter hB_meas), setIntegral_const, smul_eq_mul,
      mul_one, measureReal_def]
  have hint_subopt : ε * P.real (A ∩ B) ≤
      ∫ ω, ind ω * (f (xStop (t - d t) ω) - f xStar) ∂P := by
    have hind_int_ok :=
      integrable_convexUpdateInd P hf.continuous xStar d β ε η hx₀_meas hg_meas t
    have hsub_int_ok := integrable_ind_mul_subopt hf xStar d ε η hx₀_meas hx₀_L2 hg_meas hg_L2 t
    rw [← hind_int, ← integral_const_mul]
    refine integral_mono (hind_int_ok.const_mul ε) hsub_int_ok fun ω ↦ ?_
    rcases convexUpdateInd_zero_or_one f xStar d β ε η x₀ g t ω with h0 | h1
    · simp [ind, h0]
    · have hgt := convexUpdateInd_eq_one_implies_forall_le_gt f xStar d β ε η x₀ g t ω h1
        (t - d t) (Nat.sub_le t (d t))
      simpa [ind, h1] using hgt.le
  have hηeq : η = ε / (8 * σ ^ 2) := pickyConvexStepSize_of_lt hσ
  have hηpos : 0 < η := pickyConvexStepSize_pos hβ hε
  calc (q - 1 / 2) * ε ^ 2 / (32 * σ ^ 2) = (η / 4) * (ε * (q - 1 / 2)) := by rw [hηeq]; ring
    _ ≤ (η / 4) * (ε * P.real (A ∩ B)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAB_ge hε.le) (by positivity)
    _ ≤ (η / 4) * ∫ ω, ind ω * (f (xStop (t - d t) ω) - f xStar) ∂P :=
        mul_le_mul_of_nonneg_left hint_subopt (by positivity)
    _ ≤ ∫ ω, convexStepDrop f xStar d β ε η x₀ g t ω ∂P :=
        convexStepDrop_integral_ge hβ hε hσ0 hf hconv hmin hmodel t

/-- High-noise convex per-step descent guarantee:
in the high-noise regime `2 * β * ε < σ ^ 2`, if failure probability is `≥ 1 / 2` on `[0, T)` and
`t < T`, then `∑_{i=t-d_t}^{t-1} E[Δ_i] < ε / (400 * β)` implies `ε ^ 2 / (128 * σ ^ 2) ≤ E[Δ_t]`,
and for any `0 < τ`, `(1 / 800) * min (ε / (τ * β)) (ε ^ 2 / σ ^ 2) ≤ E[Δ_t] + (1 / (2 * τ)) * ∑`.
-/
theorem convex_descent_guarantee [CompleteSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {β ε σ : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hσ0 : 0 ≤ σ)
    (hσ : 2 * β * ε < σ ^ 2) {f : E → ℝ} {gradf : E → E}
    (hf : TauCeti.HasLipschitzGrad β f gradf) (hconv : ConvexOn ℝ Set.univ f)
    {xStar : E} (hmin : IsMinOn f Set.univ xStar)
    {d : ℕ → ℕ} {x₀ : Ω → E} {g : ℕ → Ω → E}
    (hmodel : IsDelayedStochasticGrad P ℱ gradf d x₀
      (pickyConvexIter d β ε (pickyConvexStepSize β ε σ) x₀ g) g σ)
    {T t : ℕ} (ht : t < T)
    (hfail : (1 / 2 : ℝ) ≤ P.real
      {ω | ∀ s < T, ε < f (pickyConvexIter d β ε (pickyConvexStepSize β ε σ) x₀ g s ω) -
        f xStar}) :
    (∑ i ∈ Finset.Ico (t - d t) t,
        ∫ ω, convexStepDrop f xStar d β ε (pickyConvexStepSize β ε σ) x₀ g i ω ∂P <
      ε / (400 * β) →
      ε ^ 2 / (128 * σ ^ 2) ≤
        ∫ ω, convexStepDrop f xStar d β ε (pickyConvexStepSize β ε σ) x₀ g t ω ∂P) ∧
    (∀ {τ : ℝ}, 0 < τ →
      (1 / 800 : ℝ) * min (ε / (τ * β)) (ε ^ 2 / σ ^ 2) ≤
        ∫ ω, convexStepDrop f xStar d β ε (pickyConvexStepSize β ε σ) x₀ g t ω ∂P +
          (1 / (2 * τ)) * ∑ i ∈ Finset.Ico (t - d t) t,
            ∫ ω, convexStepDrop f xStar d β ε (pickyConvexStepSize β ε σ) x₀ g i ω ∂P) := by
  set η := pickyConvexStepSize β ε σ
  let S := ∑ i ∈ Finset.Ico (t - d t) t, ∫ ω, convexStepDrop f xStar d β ε η x₀ g i ω ∂P
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦
    convexStepDrop_integral_nonneg hβ hε hσ0 hf hconv hmin hmodel i
  have hlt_impl : S < ε / (400 * β) →
      ε ^ 2 / (128 * σ ^ 2) ≤ ∫ ω, convexStepDrop f xStar d β ε η x₀ g t ω ∂P := by
    intro hS_lt
    have hcq : Real.sqrt (8 * (1 / 400 : ℝ)) + 16 * (1 / 400 : ℝ) ≤ 1 - 3 / 4 := by
      have hsq : Real.sqrt (8 * (1 / 400 : ℝ)) ≤ 3 / 20 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      linarith
    have hS_lt' : S < (1 / 400 : ℝ) * ε / β := hS_lt.trans_eq (by ring)
    have hres := convex_descent_guarantee_of_bound hβ hε hσ0 hσ hcq hf hconv hmin hmodel
      ht hfail hS_lt'
    linarith [show ((3 / 4 : ℝ) - 1 / 2) * ε ^ 2 / (32 * σ ^ 2) = ε ^ 2 / (128 * σ ^ 2) by ring]
  refine ⟨hlt_impl, fun {τ} hτ ↦ ?_⟩
  have hΔ_nn := convexStepDrop_integral_nonneg hβ hε hσ0 hf hconv hmin hmodel t
  by_cases hS : S < ε / (400 * β)
  · calc (1 / 800 : ℝ) * min (ε / (τ * β)) (ε ^ 2 / σ ^ 2)
        ≤ (1 / 800 : ℝ) * (ε ^ 2 / σ ^ 2) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      _ ≤ ε ^ 2 / (128 * σ ^ 2) := by
          have hnn : 0 ≤ ε ^ 2 / σ ^ 2 := by positivity
          linarith [show (1 / 800 : ℝ) * (ε ^ 2 / σ ^ 2) = (1 / 800 : ℝ) * (ε ^ 2 / σ ^ 2) from rfl,
            show ε ^ 2 / (128 * σ ^ 2) = (1 / 128 : ℝ) * (ε ^ 2 / σ ^ 2) by ring]
      _ ≤ ∫ ω, convexStepDrop f xStar d β ε η x₀ g t ω ∂P := hlt_impl hS
      _ ≤ ∫ ω, convexStepDrop f xStar d β ε η x₀ g t ω ∂P + (1 / (2 * τ)) * S :=
          le_add_of_nonneg_right (mul_nonneg (by positivity) hS_nn)
  · calc (1 / 800 : ℝ) * min (ε / (τ * β)) (ε ^ 2 / σ ^ 2)
        ≤ (1 / 800 : ℝ) * (ε / (τ * β)) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      _ = (1 / (2 * τ)) * (ε / (400 * β)) := by ring
      _ ≤ (1 / (2 * τ)) * S := mul_le_mul_of_nonneg_left (not_lt.mp hS) (by positivity)
      _ ≤ ∫ ω, convexStepDrop f xStar d β ε η x₀ g t ω ∂P + (1 / (2 * τ)) * S :=
          le_add_of_nonneg_left hΔ_nn

/-- High-noise convex aggregate improvements tradeoff:
in the high-noise regime `2 * β * ε < σ ^ 2`, if convex Picky SGD fails with probability at least
`1 / 2` over `[0, T)`, then for `0 < τ` we have
`(T / 1600) * min (ε / (τ * β)) (ε ^ 2 / σ ^ 2) ≤ ∑ t < T, E[Δ_t]`, and for all `0 ≤ τ`,
`T ≤ 1600 * F ^ 2 * (τ * β / ε + σ ^ 2 / ε ^ 2)`. -/
theorem convex_improvements_tradeoff [CompleteSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {β ε σ F : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hσ0 : 0 ≤ σ)
    (hσ : 2 * β * ε < σ ^ 2) {f : E → ℝ} {gradf : E → E}
    (hf : TauCeti.HasLipschitzGrad β f gradf) (hconv : ConvexOn ℝ Set.univ f)
    {xStar : E} (hmin : IsMinOn f Set.univ xStar)
    {d : ℕ → ℕ} {x₀ : Ω → E} {g : ℕ → Ω → E}
    (hmodel : IsDelayedStochasticGrad P ℱ gradf d x₀
      (pickyConvexIter d β ε (pickyConvexStepSize β ε σ) x₀ g) g σ)
    (hF : ∀ ω, ‖x₀ ω - xStar‖ ≤ F) {T : ℕ} {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : ∑ t ∈ Finset.range T, (d t : ℝ) ≤ (T : ℝ) * τ)
    (hfail : (1 / 2 : ℝ) ≤ P.real
      {ω | ∀ t < T, ε < f (pickyConvexIter d β ε (pickyConvexStepSize β ε σ) x₀ g t ω) -
        f xStar}) :
    (0 < τ → (T : ℝ) / 1600 * min (ε / (τ * β)) (ε ^ 2 / σ ^ 2) ≤
        ∑ t ∈ Finset.range T,
          ∫ ω, convexStepDrop f xStar d β ε (pickyConvexStepSize β ε σ) x₀ g t ω ∂P) ∧
      (T : ℝ) ≤ 1600 * F ^ 2 * (τ * β / ε + σ ^ 2 / ε ^ 2) := by
  set η := pickyConvexStepSize β ε σ
  let a : ℕ → ℝ := fun i ↦ ∫ ω, convexStepDrop f xStar d β ε η x₀ g i ω ∂P
  have ha_nn : ∀ i, 0 ≤ a i := fun i ↦
    convexStepDrop_integral_nonneg hβ hε hσ0 hf hconv hmin hmodel i
  have ⟨_, hx₀_meas, hx₀_L2, hg_meas, hg_L2, _, _⟩ := hmodel
  have hsum_F2 := sum_convexStepDrop_integral_le ε hf xStar (d := d) hx₀_meas hx₀_L2 hg_meas hg_L2
    hF η T
  have hσpos : 0 < σ := by
    by_contra hle; rw [le_antisymm (not_lt.mp hle) hσ0] at hσ; nlinarith
  have h128_step : ∀ t < T, ∑ i ∈ Finset.Ico (t - d t) t, a i < ε / (128 * β) →
      ε ^ 2 / (256 * σ ^ 2) ≤ a t := fun t ht hS_lt ↦ by
    have hcq : Real.sqrt (8 * (1 / 128 : ℝ)) + 16 * (1 / 128 : ℝ) ≤ 1 - 5 / 8 := by
      rw [show 8 * (1 / 128 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    have hres := convex_descent_guarantee_of_bound hβ hε hσ0 hσ hcq hf hconv hmin hmodel
      ht hfail (hS_lt.trans_eq (by ring))
    linarith [show ((5 / 8 : ℝ) - 1 / 2) * ε ^ 2 / (32 * σ ^ 2) = ε ^ 2 / (256 * σ ^ 2) by ring]
  rcases hτ0.eq_or_lt with rfl | hτpos
  · have hd_zero : ∀ t ∈ Finset.range T, d t = 0 := fun t ht ↦ by
      have h0 := (Finset.single_le_sum (fun s _ ↦ Nat.cast_nonneg (d s)) ht).trans
        (by simpa using hτ)
      exact Nat.eq_zero_of_le_zero (by exact_mod_cast h0)
    have hterm : ∀ t ∈ Finset.range T, ε ^ 2 / (256 * σ ^ 2) ≤ a t := fun t ht ↦ by
      refine h128_step t (Finset.mem_range.mp ht) ?_
      rw [hd_zero t ht, Nat.sub_zero, Finset.Ico_self, Finset.sum_empty]; positivity
    have h256 : (T : ℝ) * (ε ^ 2 / (256 * σ ^ 2)) ≤ F ^ 2 := by
      calc (T : ℝ) * (ε ^ 2 / (256 * σ ^ 2)) =
            ∑ _t ∈ Finset.range T, (ε ^ 2 / (256 * σ ^ 2)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ t ∈ Finset.range T, a t := Finset.sum_le_sum hterm
        _ ≤ F ^ 2 := hsum_F2
    have h1600 : (T : ℝ) * (ε ^ 2 / (1600 * σ ^ 2)) ≤ F ^ 2 :=
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity)
        (by nlinarith [sq_pos_of_pos hσpos])) (Nat.cast_nonneg T)).trans h256
    have hT_le : (T : ℝ) ≤ 1600 * F ^ 2 * (0 * β / ε + σ ^ 2 / ε ^ 2) := by
      rw [show 1600 * F ^ 2 * (0 * β / ε + σ ^ 2 / ε ^ 2) = 1600 * F ^ 2 * σ ^ 2 / ε ^ 2 by ring,
        le_div_iff₀ (sq_pos_of_pos hε)]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)] at h1600; linarith
    exact ⟨fun h ↦ absurd h (lt_irrefl 0), hT_le⟩
  · let G := (Finset.range T).filter (fun t ↦ (d t : ℝ) ≤ 2 * τ)
    have hG_sum_le : ∑ t ∈ G, (1 / (2 * τ)) * (∑ i ∈ Finset.Ico (t - d t) t, a i) ≤
        ∑ i ∈ Finset.range T, a i := by
      rw [← Finset.mul_sum, one_div, inv_mul_le_iff₀ (by positivity : 0 < 2 * τ)]
      have h1 : ∀ t ∈ G, ∑ i ∈ Finset.Ico (t - d t) t, a i =
          ∑ i ∈ Finset.range T, if i ∈ Finset.Ico (t - d t) t then a i else 0 := fun t ht ↦ by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        have htT := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
        exact ⟨fun h ↦ ⟨lt_trans h.2 htT, h⟩, fun h ↦ h.2⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm
      rw [← Finset.sum_filter]
      let Gi := G.filter (fun t ↦ i ∈ Finset.Ico (t - d t) t)
      have hGi_sub : Gi ⊆ Finset.Ioc i (i + ⌊2 * τ⌋₊) := fun t ht ↦ by
        have htG := (Finset.mem_filter.mp ht).1
        have hIco := Finset.mem_Ico.mp (Finset.mem_filter.mp ht).2
        exact Finset.mem_Ioc.mpr ⟨hIco.2, (Nat.sub_le_iff_le_add.mp hIco.1).trans
          (Nat.add_le_add_left (Nat.le_floor (Finset.mem_filter.mp htG).2) i)⟩
      have hcard : (Gi.card : ℝ) ≤ 2 * τ := by
        have h2 : Gi.card ≤ ⌊2 * τ⌋₊ := by
          simpa only [Nat.card_Ioc, Nat.add_sub_cancel_left] using Finset.card_le_card hGi_sub
        exact (by exact_mod_cast h2 : (Gi.card : ℝ) ≤ (⌊2 * τ⌋₊ : ℝ)).trans
          (Nat.floor_le (by positivity))
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (ha_nn i)
    have hG_self_le : ∑ t ∈ G, a t ≤ ∑ t ∈ Finset.range T, a t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ ha_nn _)
    have hhalf_sum : (1 / 2 : ℝ) * ∑ t ∈ G,
        (a t + (1 / (2 * τ)) * ∑ i ∈ Finset.Ico (t - d t) t, a i) ≤ ∑ t ∈ Finset.range T, a t := by
      rw [Finset.sum_add_distrib]; linarith
    have hG_term : ∀ t ∈ G, (1 / 256 : ℝ) * min (ε / (τ * β)) (ε ^ 2 / σ ^ 2) ≤
        a t + (1 / (2 * τ)) * ∑ i ∈ Finset.Ico (t - d t) t, a i := fun t ht ↦ by
      have htT := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
      have hS_nn : 0 ≤ ∑ i ∈ Finset.Ico (t - d t) t, a i :=
        Finset.sum_nonneg fun i _ ↦ ha_nn i
      by_cases hS : ∑ i ∈ Finset.Ico (t - d t) t, a i < ε / (128 * β)
      · calc (1 / 256 : ℝ) * min (ε / (τ * β)) (ε ^ 2 / σ ^ 2)
            ≤ (1 / 256 : ℝ) * (ε ^ 2 / σ ^ 2) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
          _ = ε ^ 2 / (256 * σ ^ 2) := by ring
          _ ≤ a t := h128_step t htT hS
          _ ≤ a t + (1 / (2 * τ)) * ∑ i ∈ Finset.Ico (t - d t) t, a i :=
              le_add_of_nonneg_right (mul_nonneg (by positivity) hS_nn)
      · calc (1 / 256 : ℝ) * min (ε / (τ * β)) (ε ^ 2 / σ ^ 2)
            ≤ (1 / 256 : ℝ) * (ε / (τ * β)) :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
          _ = (1 / (2 * τ)) * (ε / (128 * β)) := by ring
          _ ≤ (1 / (2 * τ)) * ∑ i ∈ Finset.Ico (t - d t) t, a i :=
              mul_le_mul_of_nonneg_left (not_lt.mp hS) (by positivity)
          _ ≤ a t + (1 / (2 * τ)) * ∑ i ∈ Finset.Ico (t - d t) t, a i :=
              le_add_of_nonneg_left (ha_nn t)
    have hmin_nn : 0 ≤ min (ε / (τ * β)) (ε ^ 2 / σ ^ 2) := le_min (by positivity) (by positivity)
    have hsum_1024 : (T : ℝ) / 1024 * min (ε / (τ * β)) (ε ^ 2 / σ ^ 2) ≤
        ∑ t ∈ Finset.range T, a t := by
      calc (T : ℝ) / 1024 * min (ε / (τ * β)) (ε ^ 2 / σ ^ 2)
          = (1 / 2 : ℝ) * (((T : ℝ) / 2) *
              ((1 / 256 : ℝ) * min (ε / (τ * β)) (ε ^ 2 / σ ^ 2))) := by ring
        _ ≤ (1 / 2 : ℝ) * ((G.card : ℝ) *
              ((1 / 256 : ℝ) * min (ε / (τ * β)) (ε ^ 2 / σ ^ 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (good_delay_count_ge_half hτ0 hτ) (by positivity)) (by norm_num)
        _ = (1 / 2 : ℝ) * ∑ _t ∈ G, ((1 / 256 : ℝ) * min (ε / (τ * β)) (ε ^ 2 / σ ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (1 / 2 : ℝ) * ∑ t ∈ G, (a t + (1 / (2 * τ)) * ∑ i ∈ Finset.Ico (t - d t) t, a i) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hG_term) (by norm_num)
        _ ≤ ∑ t ∈ Finset.range T, a t := hhalf_sum
    have hsum_1600 : (T : ℝ) / 1600 * min (ε / (τ * β)) (ε ^ 2 / σ ^ 2) ≤
        ∑ t ∈ Finset.range T, a t :=
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (Nat.cast_nonneg T) (by norm_num)
        (by norm_num)) hmin_nn).trans hsum_1024
    have hT_le : (T : ℝ) ≤ 1600 * F ^ 2 * (τ * β / ε + σ ^ 2 / ε ^ 2) := by
      have hbd := hsum_1600.trans hsum_F2
      rcases le_total (ε / (τ * β)) (ε ^ 2 / σ ^ 2) with hle | hle
      · rw [min_eq_left hle, show (T : ℝ) / 1600 * (ε / (τ * β)) =
            (T : ℝ) * ε / (1600 * τ * β) by ring, div_le_iff₀ (by positivity)] at hbd
        have h1 : (T : ℝ) ≤ 1600 * F ^ 2 * (τ * β / ε) := by
          rw [show 1600 * F ^ 2 * (τ * β / ε) = 1600 * F ^ 2 * τ * β / ε by ring, le_div_iff₀ hε]
          linarith
        linarith [show 0 ≤ 1600 * F ^ 2 * (σ ^ 2 / ε ^ 2) by positivity]
      · rw [min_eq_right hle, show (T : ℝ) / 1600 * (ε ^ 2 / σ ^ 2) =
            (T : ℝ) * ε ^ 2 / (1600 * σ ^ 2) by ring, div_le_iff₀ (by positivity)] at hbd
        have h1 : (T : ℝ) ≤ 1600 * F ^ 2 * (σ ^ 2 / ε ^ 2) := by
          rw [show 1600 * F ^ 2 * (σ ^ 2 / ε ^ 2) = 1600 * F ^ 2 * σ ^ 2 / ε ^ 2 by ring,
            le_div_iff₀ (sq_pos_of_pos hε)]
          linarith
        linarith [show 0 ≤ 1600 * F ^ 2 * (τ * β / ε) by positivity]
    exact ⟨fun _ ↦ hsum_1600, hT_le⟩

end HighNoiseAnalysis

section MainTheorem

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Main convergence theorem for convex Picky SGD:
for a convex `β`-smooth function `f` with global minimizer `xStar`, initial distance bound
`‖x₀ ω - xStar‖ ≤ F`, positive horizon `0 < T`, average delay bound
`∑ t ∈ Finset.range T, (d t : ℝ) ≤ T * τ` (`0 ≤ τ`), and step size
`η = pickyConvexStepSize β ε σ`, if `1600 * F ^ 2 * (σ ^ 2 / ε ^ 2 + β * (τ + 1) / ε) ≤ T`,
then with probability at least `1 / 2`, some `t < T` satisfies `f (x_t) - f (xStar) ≤ ε`. -/
theorem pickyConvex_convergence [CompleteSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {β ε σ F : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hσ0 : 0 ≤ σ)
    {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad β f gradf)
    (hconv : ConvexOn ℝ Set.univ f) {xStar : E} (hmin : IsMinOn f Set.univ xStar)
    {d : ℕ → ℕ} {x₀ : Ω → E} {g : ℕ → Ω → E}
    (hmodel : IsDelayedStochasticGrad P ℱ gradf d x₀
      (pickyConvexIter d β ε (pickyConvexStepSize β ε σ) x₀ g) g σ)
    (hF : ∀ ω, ‖x₀ ω - xStar‖ ≤ F) {T : ℕ} (hT_pos : 0 < T)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : ∑ t ∈ Finset.range T, (d t : ℝ) ≤ (T : ℝ) * τ)
    (hT : 1600 * F ^ 2 * (σ ^ 2 / ε ^ 2 + β * (τ + 1) / ε) ≤ (T : ℝ)) :
    (1 / 2 : ℝ) ≤ P.real
      {ω | ∃ t < T, f (pickyConvexIter d β ε (pickyConvexStepSize β ε σ) x₀ g t ω) -
        f xStar ≤ ε} := by
  set η := pickyConvexStepSize β ε σ
  set xOrig := pickyConvexIter d β ε η x₀ g
  let Esucc : Set Ω := {ω | ∃ t < T, f (xOrig t ω) - f xStar ≤ ε}
  let Efail : Set Ω := {ω | ∀ t < T, ε < f (xOrig t ω) - f xStar}
  have ⟨_, hx₀_meas, _, hg_meas, _, _, _⟩ := hmodel
  have hxOrig_adp := stronglyAdapted_pickyConvexIter d β ε η hx₀_meas hg_meas
  have hEsucc_meas : MeasurableSet Esucc := by
    rw [show Esucc = ⋃ t ∈ Finset.range T, {ω | f (xOrig t ω) - f xStar ≤ ε} from by
      ext ω; simp [Esucc]]
    refine Finset.measurableSet_biUnion _ fun t _ ↦ measurableSet_le ?_ measurable_const
    exact (((hf.continuous.comp_stronglyMeasurable (hxOrig_adp t)).sub
      stronglyMeasurable_const).mono (ℱ.le t)).measurable
  have hcompl : Esuccᶜ = Efail := by
    ext ω; simp only [Set.mem_compl_iff, Esucc, Efail, Set.mem_ofPred_eq, not_exists, not_and,
      not_le]
  by_contra hlt; rw [not_le] at hlt
  have hfail : (1 / 2 : ℝ) ≤ P.real Efail := by
    have h1 := probReal_compl_eq_one_sub hEsucc_meas (μ := P); rw [hcompl] at h1; linarith
  have hT_real_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
  have hF0_or : F = 0 ∨ 0 < F ^ 2 :=
    if hFz : F = 0 then Or.inl hFz else Or.inr (sq_pos_of_ne_zero hFz)
  by_cases hσ : σ ^ 2 ≤ 2 * β * ε
  · have hT_le := convex_no_noise_horizon_le hβ hε hσ0 hσ hf hconv hmin hmodel hF hτ0 hτ hfail
    rcases hF0_or with rfl | hF2_pos
    · norm_num at hT_le; linarith
    · have h512 : 512 * β * F ^ 2 * (τ + 1) / ε < 1600 * F ^ 2 * (β * (τ + 1) / ε) := by
        have hmain_pos : 0 < F ^ 2 * (β * (τ + 1) / ε) := by positivity
        rw [show 512 * β * F ^ 2 * (τ + 1) / ε = 512 * (F ^ 2 * (β * (τ + 1) / ε)) by ring,
          show 1600 * F ^ 2 * (β * (τ + 1) / ε) = 1600 * (F ^ 2 * (β * (τ + 1) / ε)) by ring]
        linarith
      linarith [show 0 ≤ 1600 * F ^ 2 * (σ ^ 2 / ε ^ 2) by positivity]
  · have hlt_σ : 2 * β * ε < σ ^ 2 := not_le.mp hσ
    have hT_le := (convex_improvements_tradeoff hβ hε hσ0 hlt_σ hf hconv hmin hmodel hF
      hτ0 hτ hfail).2
    rcases hF0_or with rfl | hF2_pos
    · norm_num at hT_le; linarith
    · have hpos : 0 < 1600 * F ^ 2 * (β / ε) := by positivity
      have heq : 1600 * F ^ 2 * (σ ^ 2 / ε ^ 2 + β * (τ + 1) / ε) =
          1600 * F ^ 2 * (τ * β / ε + σ ^ 2 / ε ^ 2) + 1600 * F ^ 2 * (β / ε) := by ring
      linarith

/-- Specialization of `pickyConvex_convergence` to the exact empirical average delay
`τ = (∑ t ∈ Finset.range T, (d t : ℝ)) / T`. -/
theorem pickyConvex_convergence_avgDelay [CompleteSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {β ε σ F : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hσ0 : 0 ≤ σ)
    {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad β f gradf)
    (hconv : ConvexOn ℝ Set.univ f) {xStar : E} (hmin : IsMinOn f Set.univ xStar)
    {d : ℕ → ℕ} {x₀ : Ω → E} {g : ℕ → Ω → E}
    (hmodel : IsDelayedStochasticGrad P ℱ gradf d x₀
      (pickyConvexIter d β ε (pickyConvexStepSize β ε σ) x₀ g) g σ)
    (hF : ∀ ω, ‖x₀ ω - xStar‖ ≤ F) {T : ℕ} (hT_pos : 0 < T)
    (hT : 1600 * F ^ 2 * (σ ^ 2 / ε ^ 2 +
      β * ((∑ t ∈ Finset.range T, (d t : ℝ)) / T + 1) / ε) ≤ (T : ℝ)) :
    (1 / 2 : ℝ) ≤ P.real
      {ω | ∃ t < T, f (pickyConvexIter d β ε (pickyConvexStepSize β ε σ) x₀ g t ω) -
        f xStar ≤ ε} := by
  have hT_posR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
  exact pickyConvex_convergence hβ hε hσ0 hf hconv hmin hmodel hF hT_pos
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hT_posR.le)
    (by rw [mul_div_cancel₀ _ hT_posR.ne']) hT

private lemma pickyConvexIter_comp {Ω' : Type*}
    (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E) (π : Ω' → Ω) (t : ℕ) (ω' : Ω') :
    pickyConvexIter d β ε η (fun a ↦ x₀ (π a)) (fun s a ↦ g s (π a)) t ω' =
      pickyConvexIter d β ε η x₀ g t (π ω') := by
  induction t using Nat.strong_induction_on with
  | ind k ih =>
      cases k with
      | zero => simp [pickyConvexIter_zero]
      | succ m =>
          rw [pickyConvexIter_succ, pickyConvexIter_succ,
            ih m (Nat.lt_succ_self m), ih (m - d m) (Nat.lt_succ_of_le (Nat.sub_le m (d m)))]

private lemma prob_exists_pi_ge_one_sub_pow_convex {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Set Ω} (hS_meas : MeasurableSet S) (hS_prob : (1 / 2 : ℝ) ≤ P.real S) (m : ℕ) :
    1 - (1 / 2 : ℝ) ^ m ≤
      (Measure.pi (fun _ : Fin m ↦ P)).real {ωs : Fin m → Ω | ∃ j : Fin m, ωs j ∈ S} := by
  let P_m : Measure (Fin m → Ω) := Measure.pi (fun _ : Fin m ↦ P)
  let E_all : Set (Fin m → Ω) := Set.univ.pi (fun _ : Fin m ↦ Sᶜ)
  let E_ex : Set (Fin m → Ω) := {ωs : Fin m → Ω | ∃ j : Fin m, ωs j ∈ S}
  have hE_eq : E_ex = E_allᶜ := by ext ωs; simp [E_ex, E_all]
  have hE_all_meas : MeasurableSet E_all := MeasurableSet.univ_pi fun _ ↦ hS_meas.compl
  have hPm_real : P_m.real E_all = (P.real Sᶜ) ^ m := by
    rw [measureReal_def, show P_m E_all = (P Sᶜ) ^ m by simp [P_m, E_all, Measure.pi_pi],
      ENNReal.toReal_pow, ← measureReal_def]
  have hSc_le : P.real Sᶜ ≤ 1 / 2 := by rw [measureReal_compl hS_meas, probReal_univ]; linarith
  have hpow_le : P_m.real E_all ≤ (1 / 2 : ℝ) ^ m :=
    hPm_real.trans_le (pow_le_pow_left₀ measureReal_nonneg hSc_le m)
  change 1 - (1 / 2 : ℝ) ^ m ≤ P_m.real E_ex
  rw [hE_eq, measureReal_compl hE_all_meas, probReal_univ]; linarith

/-- High-probability amplification for convex Picky SGD:
running `m` independent copies of convex Picky SGD on `Fin m → Ω` under `Measure.pi` achieves
suboptimality `f (x_t) - f xStar ≤ ε` in at least one copy with probability `≥ 1 - (1 / 2) ^ m`. -/
theorem pickyConvex_high_prob [CompleteSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {β ε σ F : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hσ0 : 0 ≤ σ)
    {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad β f gradf)
    (hconv : ConvexOn ℝ Set.univ f) {xStar : E} (hmin : IsMinOn f Set.univ xStar)
    {d : ℕ → ℕ} {x₀ : Ω → E} {g : ℕ → Ω → E}
    (hmodel : IsDelayedStochasticGrad P ℱ gradf d x₀
      (pickyConvexIter d β ε (pickyConvexStepSize β ε σ) x₀ g) g σ)
    (hF : ∀ ω, ‖x₀ ω - xStar‖ ≤ F) {T : ℕ} (hT_pos : 0 < T)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : ∑ t ∈ Finset.range T, (d t : ℝ) ≤ (T : ℝ) * τ)
    (hT : 1600 * F ^ 2 * (σ ^ 2 / ε ^ 2 + β * (τ + 1) / ε) ≤ (T : ℝ)) (m : ℕ) :
    1 - (1 / 2 : ℝ) ^ m ≤ (Measure.pi (fun _ : Fin m ↦ P)).real {ωs : Fin m → Ω |
      ∃ (j : Fin m) (t : ℕ), t < T ∧
        f (pickyConvexIter d β ε (pickyConvexStepSize β ε σ)
          (fun a ↦ x₀ (a j)) (fun s a ↦ g s (a j)) t ωs) - f xStar ≤ ε} := by
  set η := pickyConvexStepSize β ε σ
  have ⟨_, hx₀_meas, _, hg_meas, _, _, _⟩ := hmodel
  have hxOrig_adp := stronglyAdapted_pickyConvexIter d β ε η hx₀_meas hg_meas
  let S : Set Ω := {ω | ∃ t < T, f (pickyConvexIter d β ε η x₀ g t ω) - f xStar ≤ ε}
  have hS_meas : MeasurableSet S := by
    rw [show S = ⋃ t ∈ Finset.range T,
      {ω | f (pickyConvexIter d β ε η x₀ g t ω) - f xStar ≤ ε} from by ext ω; simp [S]]
    refine Finset.measurableSet_biUnion _ fun t _ ↦ measurableSet_le ?_ measurable_const
    exact (((hf.continuous.comp_stronglyMeasurable (hxOrig_adp t)).sub
      stronglyMeasurable_const).mono (ℱ.le t)).measurable
  have hsingle := pickyConvex_convergence hβ hε hσ0 hf hconv hmin hmodel hF hT_pos hτ0 hτ hT
  have hamp := prob_exists_pi_ge_one_sub_pow_convex hS_meas hsingle m
  have hev_eq : {ωs : Fin m → Ω | ∃ (j : Fin m) (t : ℕ), t < T ∧
        f (pickyConvexIter d β ε η (fun a ↦ x₀ (a j)) (fun s a ↦ g s (a j)) t ωs) -
          f xStar ≤ ε} =
      {ωs : Fin m → Ω | ∃ j : Fin m, ωs j ∈ S} := by
    ext ωs; simp only [S]
    refine exists_congr fun j ↦ exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
    rw [pickyConvexIter_comp d β ε η x₀ g (fun a ↦ a j) t ωs]
  rwa [hev_eq]

/-- Target-confidence amplification (`1 - δ` form) for convex Picky SGD:
for any `0 < δ`, taking `m` independent repetitions with `Real.log (1 / δ) / Real.log 2 ≤ m`
guarantees convex Picky SGD finds an `ε`-optimal iterate with probability `≥ 1 - δ`. -/
theorem pickyConvex_high_prob_delta [CompleteSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {β ε σ F δ : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hσ0 : 0 ≤ σ)
    (hδ : 0 < δ) {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad β f gradf)
    (hconv : ConvexOn ℝ Set.univ f) {xStar : E} (hmin : IsMinOn f Set.univ xStar)
    {d : ℕ → ℕ} {x₀ : Ω → E} {g : ℕ → Ω → E}
    (hmodel : IsDelayedStochasticGrad P ℱ gradf d x₀
      (pickyConvexIter d β ε (pickyConvexStepSize β ε σ) x₀ g) g σ)
    (hF : ∀ ω, ‖x₀ ω - xStar‖ ≤ F) {T m : ℕ} (hT_pos : 0 < T)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : ∑ t ∈ Finset.range T, (d t : ℝ) ≤ (T : ℝ) * τ)
    (hT : 1600 * F ^ 2 * (σ ^ 2 / ε ^ 2 + β * (τ + 1) / ε) ≤ (T : ℝ))
    (hm : Real.log (1 / δ) / Real.log 2 ≤ (m : ℝ)) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m ↦ P)).real {ωs : Fin m → Ω |
      ∃ (j : Fin m) (t : ℕ), t < T ∧
        f (pickyConvexIter d β ε (pickyConvexStepSize β ε σ)
          (fun a ↦ x₀ (a j)) (fun s a ↦ g s (a j)) t ωs) - f xStar ≤ ε} := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_le : Real.log (1 / δ) ≤ Real.log ((2 : ℝ) ^ m) := by
    rw [Real.log_pow]; exact (div_le_iff₀ hlog2).mp hm
  have hpow_ge : 1 / δ ≤ (2 : ℝ) ^ m :=
    (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le
  have hpow_le : (1 / 2 : ℝ) ^ m ≤ δ := by
    simpa [one_div, inv_pow] using inv_anti₀ (by positivity) hpow_ge
  linarith [pickyConvex_high_prob hβ hε hσ0 hf hconv hmin hmodel hF hT_pos hτ0 hτ hT m]

end MainTheorem

end Papers.arxiv_2106_11879
