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

public import Papers.arxiv_2106_11879.NonconvexModel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

import PaperLib.Probability.StochasticApproximation.MartingaleDifference
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Non-Convex Picky SGD: Convergence Analysis and High-Probability Amplification

Formalization of Sections 3 and 4 of *Asynchronous Stochastic Optimization Robust to Arbitrary
Delays* (`arXiv:2106.11879v2`), proving the main non-convex convergence theorem (`\cref{thm:main}`)
and its high-probability amplification remark via independent repetitions on product spaces.

## Main declarations

* `Papers.arxiv_2106_11879.update_count_lower_bound`,
  `Papers.arxiv_2106_11879.stopped_failure_implies_many_updates`, and
  `Papers.arxiv_2106_11879.failure_implies_many_updates` (`\cref{lem:update-lower-bound}`):
  deterministic lower bound $k \ge T / (4(\tau + 1))$ on the number of gradient updates performed
  before an $\epsilon$-stationary point is reached.
* `Papers.arxiv_2106_11879.no_noise_horizon_le` (`\cref{lem:no-noise}`): low-noise
  ($\sigma \le \epsilon$) failure-horizon bound $T \le 128 \beta F (\tau + 1) / \epsilon^2$.
* `Papers.arxiv_2106_11879.staleness_bound_norm_sub` (`\cref{lem:staleness-bound}`):
  expected iterate drift bound
  $\mathbb{E}\|x_{t+k} - x_t\| \le \sqrt{\frac{1}{\beta}\sum_{i=t}^{t+k-1}\mathbb{E}\Delta_i}
  + \frac{4}{\epsilon}\sum_{i=t}^{t+k-1}\mathbb{E}\Delta_i$, proved via the Hilbert-space
  martingale-difference Pythagorean identity `integral_norm_weightedNoiseSum_sub_sq_eq`.
* `Papers.arxiv_2106_11879.nonconvex_descent_guarantee` and
  `Papers.arxiv_2106_11879.nonconvex_descent_tradeoff_step` (`\cref{corr:descent-guarantee}`):
  per-step descent-or-history tradeoff in the high-noise regime $\epsilon < \sigma$.
* `Papers.arxiv_2106_11879.improvements_tradeoff_sum_ge` and
  `Papers.arxiv_2106_11879.high_noise_horizon_le` (`\cref{lem:improvements-tradeoff}`):
  aggregate descent bound $\sum_{t < T} \mathbb{E}\Delta_t \ge \frac{T}{500\beta}
  \min\{\epsilon^2/\tau, \epsilon^4/\sigma^2\}$ and horizon bound.
* `Papers.arxiv_2106_11879.picky_sgd_nonconvex_convergence` (`\cref{thm:main}`): main convergence
  theorem establishing $\mathbb{P}(\exists t < T, \|\nabla f(x_t)\| \le \epsilon) \ge 1/2$ for
  $T \ge 500\beta F(\sigma^2/\epsilon^4 + (\tau + 1)/\epsilon^2)$.
* `Papers.arxiv_2106_11879.picky_sgd_nonconvex_high_prob` and
  `Papers.arxiv_2106_11879.picky_sgd_nonconvex_high_prob_delta`: independent-repetition
  amplification on product spaces `Fin m → Ω` yielding success probability $\ge 1 - (1/2)^m$
  and $\ge 1 - \delta$ for $m \ge \log_2(1/\delta)$.

## Source correspondence

* `paper_main.tex`, ``: `update_count_lower_bound`,
  `stopped_failure_implies_many_updates`, `failure_implies_many_updates`.
* `paper_main.tex`, ``: `no_noise_horizon_le`.
* `paper_main.tex`, ``: `staleness_bound_norm_sub`.
* `paper_main.tex`, ``: `nonconvex_descent_guarantee`,
  `nonconvex_descent_tradeoff_step`.
* `paper_main.tex`, ``: `improvements_tradeoff_sum_ge`,
  `high_noise_horizon_le`.
* `paper_main.tex`, `` and Section 3 (line 321):
  `picky_sgd_nonconvex_convergence`, `picky_sgd_nonconvex_high_prob`,
  `picky_sgd_nonconvex_high_prob_delta`.

## Formalization Notes

* In `paper_main.tex` line 718 (`\cref{lem:improvements-tradeoff}`), the proof drops a factor of
  `1/2` when passing from `(1/2) * ∑ (...)` to the `1/(250 β)` lower bound. The stated bound
  `T / (500 β) * min (ε^2 / τ) (ε^4 / σ^2)` remains valid by using threshold `c = 1/64`, delay
  cutoff `3 * τ`, and convex weights `(2/5, 3/5)` giving `2/3 * 1/(320 β) = 1/(480 β) ≥ 1/(500 β)`.
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2106_11879

section UpdateLowerBound

/-- Deterministic update-count lower bound:
if a subset `S ⊆ Finset.range T` contains `0` (when `0 < T`), satisfies the gap bound `t - u ≤ d t`
whenever `u < t` is the previous element of `S` before `t ∉ S`, and `(∑ t < T, d t) = T * τ`,
then `S.card ≥ T / (4 * (τ + 1))`. -/
theorem update_count_lower_bound {T : ℕ} {d : ℕ → ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hd_sum : (∑ t ∈ Finset.range T, (d t : ℝ)) = (T : ℝ) * τ)
    {S : Finset ℕ} (hS_sub : S ⊆ Finset.range T) (h0 : 0 < T → 0 ∈ S)
    (hgap : ∀ t ∈ Finset.range T, t ∉ S → ∀ u ∈ S, u < t →
      (∀ s, u < s → s ≤ t → s ∉ S) → t - u ≤ d t) :
    (T : ℝ) / (4 * (τ + 1)) ≤ (S.card : ℝ) := by
  by_cases hT : T = 0
  · subst hT
    simp
  have hTpos : 0 < T := Nat.pos_of_ne_zero hT
  have h0S : 0 ∈ S := h0 hTpos
  rcases hτ.eq_or_lt with rfl | hτpos
  · rw [mul_zero] at hd_sum
    have hd0 : ∀ t ∈ Finset.range T, d t = 0 := by
      have hre := (Finset.sum_eq_zero_iff_of_nonneg
        (fun t _ ↦ (Nat.cast_nonneg (d t) : (0 : ℝ) ≤ d t))).mp hd_sum
      intro t ht
      exact Nat.cast_eq_zero.mp (hre t ht)
    have hSeq : S = Finset.range T := by
      apply Finset.Subset.antisymm hS_sub
      intro t ht
      by_contra htS
      let A := S.filter (fun u ↦ u ≤ t)
      have hAne : A.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0S, Nat.zero_le t⟩⟩
      let u := A.max' hAne
      have huA : u ∈ A := Finset.max'_mem A hAne
      have huS : u ∈ S := (Finset.mem_filter.mp huA).1
      have hut : u ≤ t := (Finset.mem_filter.mp huA).2
      have hult : u < t := lt_of_le_of_ne hut fun heq ↦ htS (heq ▸ huS)
      have hnone : ∀ s, u < s → s ≤ t → s ∉ S := fun s hus hst hsS ↦
        (Nat.not_lt_of_ge (Finset.le_max' A s (Finset.mem_filter.mpr ⟨hsS, hst⟩))) hus
      have hle := hgap t ht htS u huS hult hnone
      rw [hd0 t ht] at hle
      omega
    rw [hSeq, Finset.card_range]
    have hTnn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
    rw [div_le_iff₀ (by positivity)]
    linarith
  · let Q := (Finset.range T).filter (fun t ↦ (d t : ℝ) < 2 * τ)
    let B := (Finset.range T).filter (fun t ↦ ¬ (d t : ℝ) < 2 * τ)
    have hQB : Q.card + B.card = T := by
      have hdisj : Disjoint Q B := Finset.disjoint_filter.mpr fun t _ h1 h2 ↦ h2 h1
      have hunion : Q ∪ B = Finset.range T := by
        ext t
        simp only [Q, B, Finset.mem_union, Finset.mem_filter]
        by_cases h : (d t : ℝ) < 2 * τ <;> simp [h]
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
    have hB_le : (B.card : ℝ) * (2 * τ) ≤ (T : ℝ) * τ := by
      calc (B.card : ℝ) * (2 * τ)
          = ∑ _ ∈ B, (2 * τ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ t ∈ B, (d t : ℝ) := Finset.sum_le_sum fun t ht ↦
            not_lt.mp (Finset.mem_filter.mp ht).2
        _ ≤ ∑ t ∈ Finset.range T, (d t : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) (fun t _ _ ↦ Nat.cast_nonneg (d t))
        _ = (T : ℝ) * τ := hd_sum
    have hQ_ge : (T : ℝ) / 2 ≤ (Q.card : ℝ) := by
      have hQB_r : (Q.card : ℝ) + (B.card : ℝ) = (T : ℝ) := by exact_mod_cast hQB
      nlinarith
    let m : ℕ := Nat.floor (2 * τ)
    have hQ_sub : Q ⊆ S.biUnion (fun v ↦ Finset.Icc v (v + m)) := by
      intro t htQ
      have ht : t ∈ Finset.range T := (Finset.mem_filter.mp htQ).1
      have hdt : (d t : ℝ) < 2 * τ := (Finset.mem_filter.mp htQ).2
      let A := S.filter (fun u ↦ u ≤ t)
      have hAne : A.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0S, Nat.zero_le t⟩⟩
      let u := A.max' hAne
      have huA : u ∈ A := Finset.max'_mem A hAne
      have huS : u ∈ S := (Finset.mem_filter.mp huA).1
      have hut : u ≤ t := (Finset.mem_filter.mp huA).2
      have htu : t ≤ u + m := by
        by_cases htS : t ∈ S
        · have hle : t ≤ u := Finset.le_max' A t (Finset.mem_filter.mpr ⟨htS, le_rfl⟩)
          omega
        · have hult : u < t := lt_of_le_of_ne hut fun heq ↦ htS (heq ▸ huS)
          have hnone : ∀ s, u < s → s ≤ t → s ∉ S := fun s hus hst hsS ↦
            (Nat.not_lt_of_ge (Finset.le_max' A s (Finset.mem_filter.mpr ⟨hsS, hst⟩))) hus
          have hle := hgap t ht htS u huS hult hnone
          have hdm : d t ≤ m := Nat.le_floor hdt.le
          omega
      exact Finset.mem_biUnion.mpr ⟨u, huS, Finset.mem_Icc.mpr ⟨hut, htu⟩⟩
    have hQ_card : Q.card ≤ S.card * (m + 1) := by
      calc Q.card
          ≤ (S.biUnion (fun v ↦ Finset.Icc v (v + m))).card := Finset.card_le_card hQ_sub
        _ ≤ ∑ v ∈ S, (Finset.Icc v (v + m)).card := Finset.card_biUnion_le
        _ = ∑ _ ∈ S, (m + 1) := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [Nat.card_Icc]
            omega
        _ = S.card * (m + 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hm_le : (m : ℝ) ≤ 2 * τ := Nat.floor_le (by positivity)
    have hQ_real : (Q.card : ℝ) ≤ (S.card : ℝ) * (2 * (τ + 1)) := by
      have h1 : (Q.card : ℝ) ≤ (S.card : ℝ) * ((m : ℝ) + 1) := by exact_mod_cast hQ_card
      have h2 : (S.card : ℝ) * ((m : ℝ) + 1) ≤ (S.card : ℝ) * (2 * (τ + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        linarith
      exact h1.trans h2
    rw [div_le_iff₀ (by positivity)]
    linarith

private lemma nonconvexUpdateInd_eq_one_iff {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (gradf : E → E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E)
    (t : ℕ) (ω : Ω) :
    nonconvexUpdateInd gradf d β ε η x₀ g t ω = 1 ↔
      ‖pickyNonconvexStoppedIter gradf d β ε η x₀ g t ω -
          pickyNonconvexStoppedIter gradf d β ε η x₀ g (t - d t) ω‖ ≤ ε / (2 * β) ∧
        ε < ‖gradf (pickyNonconvexStoppedIter gradf d β ε η x₀ g t ω)‖ := by
  rw [nonconvexUpdateInd_def]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h1 ↦ by norm_num at h1, fun hc ↦ absurd hc h⟩

private lemma nonconvexUpdateInd_eq_zero_iff {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (gradf : E → E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E)
    (t : ℕ) (ω : Ω) :
    nonconvexUpdateInd gradf d β ε η x₀ g t ω = 0 ↔
      ¬ (‖pickyNonconvexStoppedIter gradf d β ε η x₀ g t ω -
            pickyNonconvexStoppedIter gradf d β ε η x₀ g (t - d t) ω‖ ≤ ε / (2 * β) ∧
          ε < ‖gradf (pickyNonconvexStoppedIter gradf d β ε η x₀ g t ω)‖) := by
  rw [nonconvexUpdateInd_def]
  split_ifs with h
  · exact ⟨fun h0 ↦ by norm_num at h0, fun hc ↦ absurd h hc⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

private lemma nonconvexUpdateInd_eq_zero_of_ne_one {Ω E : Type*} [NormedAddCommGroup E]
    [Module ℝ E] (gradf : E → E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E)
    (t : ℕ) (ω : Ω) (hne : nonconvexUpdateInd gradf d β ε η x₀ g t ω ≠ 1) :
    nonconvexUpdateInd gradf d β ε η x₀ g t ω = 0 := by
  rw [nonconvexUpdateInd_def] at hne ⊢
  split_ifs at hne ⊢
  · exact absurd rfl hne
  · rfl

/-- Stopped-trajectory update-count lower bound:
if the stopped variant of Picky SGD fails to find an `ε`-stationary point during `[0, T)`, then
the total number of gradient updates `∑ t < T, nonconvexUpdateInd ... t ω` is at least
`T / (4 * (τ + 1))`. -/
theorem stopped_failure_implies_many_updates {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {gradf : E → E} {d : ℕ → ℕ} {β ε η τ : ℝ} {x₀ : Ω → E} {g : ℕ → Ω → E} {T : ℕ}
    (hβ : 0 < β) (hε : 0 < ε) (hτ : 0 ≤ τ) (hd : ∀ t, d t ≤ t)
    (hd_sum : (∑ t ∈ Finset.range T, (d t : ℝ)) = (T : ℝ) * τ) (ω : Ω)
    (hfail : ∀ t < T, ε < ‖gradf (pickyNonconvexStoppedIter gradf d β ε η x₀ g t ω)‖) :
    (T : ℝ) / (4 * (τ + 1)) ≤ ∑ t ∈ Finset.range T, nonconvexUpdateInd gradf d β ε η x₀ g t ω := by
  classical
  let xStop := pickyNonconvexStoppedIter gradf d β ε η x₀ g
  let ind := nonconvexUpdateInd gradf d β ε η x₀ g
  let S := (Finset.range T).filter (fun t ↦ ind t ω = 1)
  have hS_sub : S ⊆ Finset.range T := Finset.filter_subset _ _
  have h0 : 0 < T → 0 ∈ S := by
    intro hTpos
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hTpos, ?_⟩
    rw [nonconvexUpdateInd_eq_one_iff]
    have hd0 : d 0 = 0 := Nat.eq_zero_of_le_zero (hd 0)
    rw [Nat.zero_sub, sub_self, norm_zero]
    exact ⟨by positivity, hfail 0 hTpos⟩
  have hgap : ∀ t ∈ Finset.range T, t ∉ S → ∀ u ∈ S, u < t →
      (∀ s, u < s → s ≤ t → s ∉ S) → t - u ≤ d t := by
    intro t ht htS u _ hut hnone
    have hconst : ∀ s, u + 1 ≤ s → s ≤ t → xStop s ω = xStop (u + 1) ω := by
      intro s hs1 hst
      induction s, hs1 using Nat.le_induction with
      | base => rfl
      | succ r hr ih =>
        have hr_lt : r < t := hst
        have hr_range : r ∈ Finset.range T :=
          Finset.mem_range.mpr (hr_lt.trans (Finset.mem_range.mp ht))
        have hr_notS : r ∉ S := hnone r hr hr_lt.le
        have hnot1 : ind r ω ≠ 1 := fun h1 ↦ hr_notS (Finset.mem_filter.mpr ⟨hr_range, h1⟩)
        have hnot_cond : ¬ (‖xStop r ω - xStop (r - d r) ω‖ ≤ ε / (2 * β) ∧
            ε < ‖gradf (xStop r ω)‖) := by
          intro hc
          exact hnot1 ((nonconvexUpdateInd_eq_one_iff gradf d β ε η x₀ g r ω).mpr hc)
        have hstep : xStop (r + 1) ω = xStop r ω := by
          change pickyNonconvexStoppedIter gradf d β ε η x₀ g (r + 1) ω = _
          rw [pickyNonconvexStoppedIter_succ]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot_cond
        rw [hstep, ih (Nat.le_of_lt hr_lt)]
    by_contra hlt
    rw [not_le] at hlt
    have h1 : u + 1 ≤ t - d t := by omega
    have h2 : t - d t ≤ t := Nat.sub_le t (d t)
    have h_eq1 : xStop t ω = xStop (u + 1) ω := hconst t (by omega) le_rfl
    have h_eq2 : xStop (t - d t) ω = xStop (u + 1) ω := hconst (t - d t) h1 h2
    have ht_cond : ‖xStop t ω - xStop (t - d t) ω‖ ≤ ε / (2 * β) ∧
        ε < ‖gradf (xStop t ω)‖ := by
      refine ⟨?_, hfail t (Finset.mem_range.mp ht)⟩
      rw [h_eq1, h_eq2, sub_self, norm_zero]
      positivity
    exact htS (Finset.mem_filter.mpr
      ⟨ht, (nonconvexUpdateInd_eq_one_iff gradf d β ε η x₀ g t ω).mpr ht_cond⟩)
  have hcard := update_count_lower_bound hτ hd_sum hS_sub h0 hgap
  have hsum_eq : ∑ t ∈ Finset.range T, ind t ω = (S.card : ℝ) := by
    have hpt : ∀ t ∈ Finset.range T, ind t ω = if t ∈ S then (1 : ℝ) else 0 := by
      intro t ht
      by_cases h1 : ind t ω = 1
      · have htS : t ∈ S := Finset.mem_filter.mpr ⟨ht, h1⟩
        rw [h1, ite_eq_left_iff.mpr fun h ↦ absurd htS h]
      · have htS : t ∉ S := fun h ↦ h1 (Finset.mem_filter.mp h).2
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h htS]
        exact nonconvexUpdateInd_eq_zero_of_ne_one gradf d β ε η x₀ g t ω h1
    rw [Finset.sum_congr rfl hpt, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS_sub,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith

/-- Direct Picky SGD trajectory update-count lower bound: if `pickyNonconvexIter` fails to find
an `ε`-stationary point during `[0, T)`, then the number of gradient updates taken on `[0, T)` is
at least `T / (4 * (τ + 1))`. -/
theorem failure_implies_many_updates {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {gradf : E → E} {d : ℕ → ℕ} {β ε η τ : ℝ} {x₀ : Ω → E} {g : ℕ → Ω → E} {T : ℕ}
    (hβ : 0 < β) (hε : 0 < ε) (hτ : 0 ≤ τ) (hd : ∀ t, d t ≤ t)
    (hd_sum : (∑ t ∈ Finset.range T, (d t : ℝ)) = (T : ℝ) * τ) (ω : Ω)
    (hfail : ∀ t < T, ε < ‖gradf (pickyNonconvexIter d β ε η x₀ g t ω)‖) :
    (T : ℝ) / (4 * (τ + 1)) ≤ ∑ t ∈ Finset.range T,
      (if ‖pickyNonconvexIter d β ε η x₀ g t ω -
          pickyNonconvexIter d β ε η x₀ g (t - d t) ω‖ ≤ ε / (2 * β) then (1 : ℝ) else 0) := by
  classical
  have hfailStop := (forall_grad_norm_gt_iff_stopped gradf d β ε η x₀ g hd T ω).mp hfail
  have heq_iter : ∀ s < T, pickyNonconvexIter d β ε η x₀ g s ω =
      pickyNonconvexStoppedIter gradf d β ε η x₀ g s ω := fun s hs ↦
    pickyNonconvexIter_eq_pickyNonconvexStoppedIter_of_forall_lt gradf d β ε η x₀ g hd ω
      (fun u hu ↦ hfailStop u (hu.trans hs))
  refine (stopped_failure_implies_many_updates hβ hε hτ hd hd_sum ω hfailStop).trans_eq
    (Finset.sum_congr rfl fun t ht ↦ ?_)
  have htT := Finset.mem_range.mp ht
  rw [nonconvexUpdateInd_def, heq_iter t htT,
    heq_iter (t - d t) (lt_of_le_of_lt (Nat.sub_le t (d t)) htT)]
  simp [hfailStop t htT]

end UpdateLowerBound

section CommonHelpers

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma integrable_nonconvexUpdateInd {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {gradf : E → E} (hgrad_cont : Continuous gradf)
    (d : ℕ → ℕ) (β ε η : ℝ) {x₀ : Ω → E} (hx₀_meas : StronglyMeasurable[ℱ 0] x₀)
    {g : ℕ → Ω → E} (hg_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t)) (t : ℕ) :
    Integrable (nonconvexUpdateInd gradf d β ε η x₀ g t) P := by
  have hind_meas := stronglyMeasurable_nonconvexUpdateInd hgrad_cont d β ε η hx₀_meas hg_meas t
  refine (integrable_const (1 : ℝ)).mono' (hind_meas.mono (ℱ.le t)).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (nonconvexUpdateInd_nonneg _ _ _ _ _ _ _ _ _)]
  exact nonconvexUpdateInd_le_one _ _ _ _ _ _ _ _ _

private lemma integral_ind_le_stepDrop [CompleteSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {β ε σ : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hσ0 : 0 ≤ σ)
    {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad β f gradf)
    {d : ℕ → ℕ} {x₀ : Ω → E} {g : ℕ → Ω → E}
    (hmodel : IsDelayedStochasticGrad P ℱ gradf d x₀
      (pickyNonconvexIter d β ε (pickyNonconvexStepSize β ε σ) x₀ g) g σ)
    (t : ℕ) :
    (pickyNonconvexStepSize β ε σ / 4) * ε ^ 2 *
        ∫ ω, nonconvexUpdateInd gradf d β ε (pickyNonconvexStepSize β ε σ) x₀ g t ω ∂P ≤
      ∫ ω, nonconvexStepDrop f gradf d β ε (pickyNonconvexStepSize β ε σ) x₀ g t ω ∂P := by
  set η := pickyNonconvexStepSize β ε σ
  set xStop := pickyNonconvexStoppedIter gradf d β ε η x₀ g
  set ind := nonconvexUpdateInd gradf d β ε η x₀ g
  obtain ⟨_, hx₀_meas, hx₀_L2, hg_meas, hg_L2, _, _⟩ := id hmodel
  have hge := nonconvexStepDrop_integral_ge hβ hε hσ0 hf hmodel t
  have hxStop_L2 := memLp_pickyNonconvexStoppedIter hf.continuous_grad d β ε η hx₀_meas hx₀_L2
    hg_meas hg_L2
  have hgrad_sq_int : Integrable (fun ω ↦ ‖gradf (xStop (t - d t) ω)‖ ^ 2) P :=
    (memLp_grad_of_hasLipschitzGrad hf (hxStop_L2 (t - d t))).integrable_norm_pow (by norm_num)
  have hind_meas :=
    stronglyMeasurable_nonconvexUpdateInd hf.continuous_grad d β ε η hx₀_meas hg_meas t
  have hbd_ind : ∀ ω, ‖ind t ω‖ ≤ 1 := fun ω ↦ by
    rw [Real.norm_of_nonneg (nonconvexUpdateInd_nonneg _ _ _ _ _ _ _ _ _)]
    exact nonconvexUpdateInd_le_one _ _ _ _ _ _ _ _ _
  have hrhs_int : Integrable (fun ω ↦ ind t ω * ‖gradf (xStop (t - d t) ω)‖ ^ 2) P :=
    hgrad_sq_int.bdd_mul (hind_meas.mono (ℱ.le t)).aestronglyMeasurable
      (Eventually.of_forall hbd_ind)
  have hlhs_int : Integrable (fun ω ↦ ε ^ 2 * ind t ω) P :=
    (integrable_nonconvexUpdateInd hf.continuous_grad d β ε η hx₀_meas hg_meas t).const_mul (ε ^ 2)
  have hpt : ∀ ω, ε ^ 2 * ind t ω ≤ ind t ω * ‖gradf (xStop (t - d t) ω)‖ ^ 2 := fun ω ↦ by
    by_cases h1 : ind t ω = 1
    · have hgt := nonconvexUpdateInd_eq_one_implies_forall_le_gt gradf d β ε η x₀ g t ω h1
        (t - d t) (Nat.sub_le t (d t))
      have hsq : ε ^ 2 ≤ ‖gradf (xStop (t - d t) ω)‖ ^ 2 := pow_le_pow_left₀ hε.le hgt.le 2
      rw [h1, mul_one, one_mul]
      exact hsq
    · have h0 : ind t ω = 0 := nonconvexUpdateInd_eq_zero_of_ne_one gradf d β ε η x₀ g t ω h1
      rw [h0, mul_zero, zero_mul]
  have hint := integral_mono hlhs_int hrhs_int hpt
  rw [integral_const_mul] at hint
  have hη0 := pickyNonconvexStepSize_nonneg hβ.le (ε := ε) (σ := σ)
  have hmul := mul_le_mul_of_nonneg_left hint (div_nonneg hη0 (by norm_num : (0 : ℝ) ≤ 4))
  change (η / 4) * (ε ^ 2 * ∫ ω, ind t ω ∂P) ≤
    (η / 4) * ∫ ω, ind t ω * ‖gradf (xStop (t - d t) ω)‖ ^ 2 ∂P at hmul
  linarith

private lemma measurableSet_stoppedFailure {ℱ : Filtration ℕ mΩ}
    {gradf : E → E} (hgrad_cont : Continuous gradf)
    (d : ℕ → ℕ) (β ε η : ℝ) {x₀ : Ω → E} (hx₀_meas : StronglyMeasurable[ℱ 0] x₀)
    {g : ℕ → Ω → E} (hg_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t)) (T : ℕ) :
    MeasurableSet {ω | ∀ t < T,
      ε < ‖gradf (pickyNonconvexStoppedIter gradf d β ε η x₀ g t ω)‖} := by
  have hadp := stronglyAdapted_pickyNonconvexStoppedIter hgrad_cont d β ε η hx₀_meas hg_meas
  have hset : {ω | ∀ t < T, ε < ‖gradf (pickyNonconvexStoppedIter gradf d β ε η x₀ g t ω)‖} =
      ⋂ (t : ℕ) (_ : t < T),
        {ω | ε < ‖gradf (pickyNonconvexStoppedIter gradf d β ε η x₀ g t ω)‖} := by
    ext ω; simp
  rw [hset]
  exact MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_lt measurable_const
      (hgrad_cont.comp_stronglyMeasurable ((hadp t).mono (ℱ.le t))).norm.measurable

private lemma measurableSet_iterSuccess {ℱ : Filtration ℕ mΩ}
    {gradf : E → E} (hgrad_cont : Continuous gradf)
    (d : ℕ → ℕ) (β ε η : ℝ) {x₀ : Ω → E} (hx₀_meas : StronglyMeasurable[ℱ 0] x₀)
    {g : ℕ → Ω → E} (hg_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (g t)) (T : ℕ) :
    MeasurableSet {ω | ∃ t < T,
      ‖gradf (pickyNonconvexIter d β ε η x₀ g t ω)‖ ≤ ε} := by
  have hadp := stronglyAdapted_pickyNonconvexIter d β ε η hx₀_meas hg_meas
  have hset : {ω | ∃ t < T, ‖gradf (pickyNonconvexIter d β ε η x₀ g t ω)‖ ≤ ε} =
      ⋃ (t : ℕ) (_ : t < T), {ω | ‖gradf (pickyNonconvexIter d β ε η x₀ g t ω)‖ ≤ ε} := by
    ext ω; simp
  rw [hset]
  exact MeasurableSet.iUnion fun t ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_le
      (hgrad_cont.comp_stronglyMeasurable ((hadp t).mono (ℱ.le t))).norm.measurable
      measurable_const

private lemma nonempty_of_isProbabilityMeasure (P : Measure Ω) [IsProbabilityMeasure P] :
    Nonempty Ω := by
  by_contra hemp
  have huniv : Set.univ = (∅ : Set Ω) := Set.eq_empty_of_forall_notMem fun ω _ ↦ hemp ⟨ω⟩
  have h1 := measure_univ (μ := P)
  rw [huniv, measure_empty] at h1
  exact zero_ne_one h1

end CommonHelpers

section LowNoiseRegime

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Low-noise non-convex failure-horizon bound:
when `σ ≤ ε`, if the objective `f` is nonnegative with `f(x₀ ω) ≤ F` and Picky SGD fails to find
an `ε`-stationary point in `[0, T)` with probability at least `1 / 2`, then
`T ≤ 128 * β * F * (τ + 1) / ε ^ 2`. -/
theorem no_noise_horizon_le [CompleteSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {β ε σ F τ : ℝ} {T : ℕ}
    (hβ : 0 < β) (hε : 0 < ε) (hσ0 : 0 ≤ σ) (hσε : σ ≤ ε) (hτ0 : 0 ≤ τ)
    {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad β f gradf)
    (hf_nonneg : ∀ x, 0 ≤ f x) {d : ℕ → ℕ} {x₀ : Ω → E} {g : ℕ → Ω → E}
    (hF : ∀ ω, f (x₀ ω) ≤ F)
    (hd_sum : (∑ t ∈ Finset.range T, (d t : ℝ)) = (T : ℝ) * τ)
    (hmodel : IsDelayedStochasticGrad P ℱ gradf d x₀
      (pickyNonconvexIter d β ε (pickyNonconvexStepSize β ε σ) x₀ g) g σ)
    (hfail : (1 / 2 : ℝ) ≤ P.real {ω | ∀ t < T,
      ε < ‖gradf (pickyNonconvexIter d β ε (pickyNonconvexStepSize β ε σ) x₀ g t ω)‖}) :
    (T : ℝ) ≤ 128 * β * F * (τ + 1) / ε ^ 2 := by
  set η := pickyNonconvexStepSize β ε σ
  set xStop := pickyNonconvexStoppedIter gradf d β ε η x₀ g
  set ind := nonconvexUpdateInd gradf d β ε η x₀ g
  obtain ⟨hd, hx₀_meas, hx₀_L2, hg_meas, hg_L2, _, _⟩ := id hmodel
  have hη_eq : η = 1 / (4 * β) := pickyNonconvexStepSize_of_le hσε
  have hstep : ∀ t, (ε ^ 2 / (16 * β)) * ∫ ω, ind t ω ∂P ≤
      ∫ ω, nonconvexStepDrop f gradf d β ε η x₀ g t ω ∂P := by
    intro t
    have hle := integral_ind_le_stepDrop hβ hε hσ0 hf hmodel t
    change (η / 4) * ε ^ 2 * ∫ ω, ind t ω ∂P ≤
      ∫ ω, nonconvexStepDrop f gradf d β ε η x₀ g t ω ∂P at hle
    have hcoeff : (η / 4) * ε ^ 2 = ε ^ 2 / (16 * β) := by rw [hη_eq]; ring
    rwa [← hcoeff]
  have hsum_drop := sum_nonconvexStepDrop_integral_le ε hf hf_nonneg (d := d) hx₀_meas hx₀_L2
    hg_meas hg_L2 hF η T
  have hind_int : ∀ t, Integrable (ind t) P :=
    integrable_nonconvexUpdateInd hf.continuous_grad d β ε η hx₀_meas hg_meas
  have hsum_ind_le : (ε ^ 2 / (16 * β)) * ∫ ω, (∑ t ∈ Finset.range T, ind t ω) ∂P ≤ F := by
    have h1 := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hstep t
    rw [← Finset.mul_sum, ← integral_finsetSum (Finset.range T) (fun t _ ↦ hind_int t)] at h1
    exact h1.trans hsum_drop
  let A : Set Ω := {ω | ∀ t < T, ε < ‖gradf (xStop t ω)‖}
  have hA_eq : A = {ω | ∀ t < T,
      ε < ‖gradf (pickyNonconvexIter d β ε η x₀ g t ω)‖} := by
    ext ω
    exact (forall_grad_norm_gt_iff_stopped gradf d β ε η x₀ g hd T ω).symm
  have hfail_A : (1 / 2 : ℝ) ≤ P.real A := by rwa [hA_eq]
  have hA_meas : MeasurableSet A :=
    measurableSet_stoppedFailure hf.continuous_grad d β ε η hx₀_meas hg_meas T
  have hsum_int : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, ind t ω) P := by
    have h : (fun ω ↦ ∑ t ∈ Finset.range T, ind t ω) = ∑ t ∈ Finset.range T, ind t := by
      ext ω; simp
    rw [h]
    exact integrable_finsetSum' (Finset.range T) (fun t _ ↦ hind_int t)
  have hset_le : ∫ ω in A, (∑ t ∈ Finset.range T, ind t ω) ∂P ≤
      ∫ ω, (∑ t ∈ Finset.range T, ind t ω) ∂P :=
    setIntegral_le_integral hsum_int
      (ae_of_all P fun ω ↦ Finset.sum_nonneg fun t _ ↦ nonconvexUpdateInd_nonneg _ _ _ _ _ _ _ _ _)
  have hset_ge : P.real A * ((T : ℝ) / (4 * (τ + 1))) ≤
      ∫ ω in A, (∑ t ∈ Finset.range T, ind t ω) ∂P := by
    have hmono := setIntegral_mono_on (integrableOn_const (measure_ne_top P A))
      hsum_int.integrableOn hA_meas (fun ω hω ↦
        stopped_failure_implies_many_updates hβ hε hτ0 hd hd_sum ω hω)
    simpa [setIntegral_const, smul_eq_mul] using hmono
  have hT_nn : 0 ≤ (T : ℝ) / (4 * (τ + 1)) := by positivity
  have h_all : (1 / 2 : ℝ) * ((T : ℝ) / (4 * (τ + 1))) ≤
      ∫ ω, (∑ t ∈ Finset.range T, ind t ω) ∂P :=
    (mul_le_mul_of_nonneg_right hfail_A hT_nn).trans (hset_ge.trans hset_le)
  have hcomb : (ε ^ 2 / (16 * β)) * ((1 / 2 : ℝ) * ((T : ℝ) / (4 * (τ + 1)))) ≤ F :=
    (mul_le_mul_of_nonneg_left h_all (by positivity)).trans hsum_ind_le
  rw [le_div_iff₀ (sq_pos_of_pos hε)]
  have hpos_den : 0 < 128 * β * (τ + 1) := by positivity
  have hmul : (T : ℝ) * ε ^ 2 = (128 * β * (τ + 1)) *
      ((ε ^ 2 / (16 * β)) * ((1 / 2 : ℝ) * ((T : ℝ) / (4 * (τ + 1))))) := by
    field_simp [hβ.ne', (by positivity : (τ + 1) ≠ 0)]
    ring
  nlinarith

end LowNoiseRegime

section StalenessBound

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
private lemma integral_norm_le_sqrt_integral_norm_sq {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → E} (hY : MemLp Y 2 P) :
    ∫ ω, ‖Y ω‖ ∂P ≤ Real.sqrt (∫ ω, ‖Y ω‖ ^ 2 ∂P) := by
  let u : Ω → ℝ := fun ω ↦ ‖Y ω‖
  let m : ℝ := ∫ ω, u ω ∂P
  have hu_int : Integrable u P := (hY.integrable one_le_two).norm
  have hu2_int : Integrable (fun ω ↦ u ω ^ 2) P := hY.integrable_norm_pow (by norm_num)
  have hvar_nn : 0 ≤ ∫ ω, (u ω - m) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  have hvar_eq : ∫ ω, (u ω - m) ^ 2 ∂P = (∫ ω, u ω ^ 2 ∂P) - m ^ 2 := by
    have hexp : (fun ω ↦ (u ω - m) ^ 2) =
        fun ω ↦ (u ω ^ 2 - (2 * m) * u ω) + m ^ 2 := by
      ext ω; ring
    have h1 := integral_add (hu2_int.sub (hu_int.const_mul (2 * m))) (integrable_const (m ^ 2))
    have h2 := integral_sub hu2_int (hu_int.const_mul (2 * m))
    simp only [Pi.sub_apply, integral_const_mul, integral_const, probReal_univ,
      smul_eq_mul] at h1 h2
    rw [hexp, h1, h2]
    ring
  rw [hvar_eq] at hvar_nn
  exact Real.le_sqrt_of_sq_le (by linarith)

private lemma isMartingaleDifference_delayedNoise [CompleteSpace E] {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {β ε η σ : ℝ} {f : E → ℝ} {gradf : E → E}
    (hf : TauCeti.HasLipschitzGrad β f gradf) {d : ℕ → ℕ} {x₀ : Ω → E}
    {xOrig g : ℕ → Ω → E} (hxOrig_eq : xOrig = pickyNonconvexIter d β ε η x₀ g)
    (hmodel : IsDelayedStochasticGrad P ℱ gradf d x₀ xOrig g σ) :
    IsMartingaleDifference (fun t ω ↦ g t ω - gradf (xOrig (t - d t) ω)) ℱ P ∧
      ∀ t, MemLp (fun ω ↦ g t ω - gradf (xOrig (t - d t) ω)) 2 P := by
  obtain ⟨hd, hx₀_meas, hx₀_L2, hg_meas, hg_L2, hg_unbiased, _⟩ := id hmodel
  have hxOrig_adp : StronglyAdapted ℱ xOrig := by
    rw [hxOrig_eq]
    exact stronglyAdapted_pickyNonconvexIter d β ε η hx₀_meas hg_meas
  have hxOrig_L2 : ∀ t, MemLp (xOrig t) 2 P := by
    rw [hxOrig_eq]
    exact memLp_pickyNonconvexIter d β ε η hx₀_meas hx₀_L2 hg_meas hg_L2
  have hgrad_meas : ∀ t, StronglyMeasurable[ℱ t] (fun ω ↦ gradf (xOrig (t - d t) ω)) := fun t ↦
    hf.continuous_grad.comp_stronglyMeasurable
      ((hxOrig_adp (t - d t)).mono (ℱ.mono (Nat.sub_le t (d t))))
  have hgrad_L2 : ∀ t, MemLp (fun ω ↦ gradf (xOrig (t - d t) ω)) 2 P := fun t ↦
    memLp_grad_of_hasLipschitzGrad hf (hxOrig_L2 (t - d t))
  have hN_L2 : ∀ t, MemLp (fun ω ↦ g t ω - gradf (xOrig (t - d t) ω)) 2 P := fun t ↦
    (hg_L2 t).sub (hgrad_L2 t)
  refine ⟨isMartingaleDifference_iff.mpr
    ⟨fun t ↦ (hg_meas t).sub ((hgrad_meas t).mono (ℱ.mono (Nat.le_succ t))),
      fun t ↦ (hN_L2 t).integrable one_le_two, fun t ↦ ?_⟩, hN_L2⟩
  change P[g t - (fun ω ↦ gradf (xOrig (t - d t) ω)) | ℱ t] =ᵐ[P] 0
  have hsub := condExp_sub ((hg_L2 t).integrable one_le_two)
    ((hgrad_L2 t).integrable one_le_two) (ℱ t)
  have hce := condExp_of_stronglyMeasurable (ℱ.le t) (hgrad_meas t)
    ((hgrad_L2 t).integrable one_le_two)
  filter_upwards [hsub, hg_unbiased t] with ω hs hu
  simp only [Pi.sub_apply, Pi.zero_apply] at hs hu ⊢
  rw [hs, hu, hce, sub_self]

private lemma pickyNonconvexStoppedIter_sub_eq
    (gradf : E → E) (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E)
    (hd : ∀ t, d t ≤ t) (t k : ℕ) (ω : Ω) :
    pickyNonconvexStoppedIter gradf d β ε η x₀ g (t + k) ω -
        pickyNonconvexStoppedIter gradf d β ε η x₀ g t ω =
      -(η • (∑ i ∈ Finset.Ico t (t + k),
          nonconvexUpdateInd gradf d β ε η x₀ g i ω •
            gradf (pickyNonconvexStoppedIter gradf d β ε η x₀ g (i - d i) ω) +
          ∑ i ∈ Finset.Ico t (t + k),
            nonconvexUpdateInd gradf d β ε η x₀ g i ω •
              (g i ω - gradf (pickyNonconvexIter d β ε η x₀ g (i - d i) ω)))) := by
  set xOrig := pickyNonconvexIter d β ε η x₀ g
  set xStop := pickyNonconvexStoppedIter gradf d β ε η x₀ g
  set ind := nonconvexUpdateInd gradf d β ε η x₀ g
  let N : ℕ → Ω → E := fun i ω' ↦ g i ω' - gradf (xOrig (i - d i) ω')
  have hstep : ∀ i, xStop (i + 1) ω - xStop i ω =
      -(η • (ind i ω • gradf (xStop (i - d i) ω) + ind i ω • N i ω)) := by
    intro i
    change pickyNonconvexStoppedIter gradf d β ε η x₀ g (i + 1) ω - xStop i ω = _
    rw [pickyNonconvexStoppedIter_succ]
    by_cases hc : ‖xStop i ω - xStop (i - d i) ω‖ ≤ ε / (2 * β) ∧ ε < ‖gradf (xStop i ω)‖
    · have hind1 : ind i ω = 1 :=
        (nonconvexUpdateInd_eq_one_iff gradf d β ε η x₀ g i ω).mpr hc
      have hgt := nonconvexUpdateInd_eq_one_implies_forall_le_gt gradf d β ε η x₀ g i ω hind1
      have heq_orig : xOrig (i - d i) ω = xStop (i - d i) ω :=
        pickyNonconvexIter_eq_pickyNonconvexStoppedIter_of_forall_lt gradf d β ε η x₀ g hd ω
          (fun s hs ↦ hgt s (hs.le.trans (Nat.sub_le i (d i))))
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h, hind1, one_smul, one_smul]
      dsimp only [N]
      rw [heq_orig, add_sub_cancel]
      abel
    · have hind0 : ind i ω = 0 :=
        (nonconvexUpdateInd_eq_zero_iff gradf d β ε η x₀ g i ω).mpr hc
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc, hind0, zero_smul, zero_smul, add_zero,
        smul_zero, neg_zero, sub_self]
  induction k with
  | zero => simp
  | succ m ih =>
    have hsplit : xStop (t + (m + 1)) ω - xStop t ω =
        (xStop ((t + m) + 1) ω - xStop (t + m) ω) + (xStop (t + m) ω - xStop t ω) := by
      rw [add_assoc]; abel
    rw [hsplit, hstep (t + m), ih, show t + (m + 1) = (t + m) + 1 by omega,
      Finset.sum_Ico_succ_top (Nat.le_add_right t m),
      Finset.sum_Ico_succ_top (Nat.le_add_right t m)]
    simp only [smul_add, neg_add]
    abel

/-- High-noise non-convex iterate staleness bound:
in the high-noise regime `ε < σ`, for all `t, k : ℕ`,
`∫ ω, ‖x_stop (t + k) ω - x_stop t ω‖ ∂P ≤ Real.sqrt ((1 / β) * ∑ i ∈ Ico t (t + k), E[Δ_i])
+ (4 / ε) * ∑ i ∈ Ico t (t + k), E[Δ_i]`. -/
theorem staleness_bound_norm_sub [CompleteSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {β ε σ : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hσε : ε < σ)
    {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad β f gradf)
    {d : ℕ → ℕ} {x₀ : Ω → E} {g : ℕ → Ω → E}
    (hmodel : IsDelayedStochasticGrad P ℱ gradf d x₀
      (pickyNonconvexIter d β ε (pickyNonconvexStepSize β ε σ) x₀ g) g σ)
    (t k : ℕ) :
    ∫ ω, ‖pickyNonconvexStoppedIter gradf d β ε (pickyNonconvexStepSize β ε σ) x₀ g (t + k) ω -
        pickyNonconvexStoppedIter gradf d β ε (pickyNonconvexStepSize β ε σ) x₀ g t ω‖ ∂P ≤
      Real.sqrt ((1 / β) * ∑ i ∈ Finset.Ico t (t + k),
          ∫ ω, nonconvexStepDrop f gradf d β ε (pickyNonconvexStepSize β ε σ) x₀ g i ω ∂P) +
        (4 / ε) * ∑ i ∈ Finset.Ico t (t + k),
          ∫ ω, nonconvexStepDrop f gradf d β ε (pickyNonconvexStepSize β ε σ) x₀ g i ω ∂P := by
  set η := pickyNonconvexStepSize β ε σ
  set xStop := pickyNonconvexStoppedIter gradf d β ε η x₀ g
  set ind := nonconvexUpdateInd gradf d β ε η x₀ g
  let N : ℕ → Ω → E :=
    fun i ω ↦ g i ω - gradf (pickyNonconvexIter d β ε η x₀ g (i - d i) ω)
  obtain ⟨hd, hx₀_meas, hx₀_L2, hg_meas, hg_L2, _, hg_var⟩ := id hmodel
  have hη0 : 0 ≤ η := pickyNonconvexStepSize_nonneg hβ.le
  have hη_eq : η = ε ^ 2 / (4 * β * σ ^ 2) := pickyNonconvexStepSize_of_lt hσε
  have hσpos : 0 < σ := hε.trans hσε
  have hσ0 : 0 ≤ σ := hσpos.le
  obtain ⟨hN_md, hN_L2⟩ := isMartingaleDifference_delayedNoise hf rfl hmodel
  have hxStop_L2 := memLp_pickyNonconvexStoppedIter hf.continuous_grad d β ε η hx₀_meas hx₀_L2
    hg_meas hg_L2
  have hind_adp : StronglyAdapted ℱ ind :=
    stronglyMeasurable_nonconvexUpdateInd hf.continuous_grad d β ε η hx₀_meas hg_meas
  have hbd_ind : ∀ i ω, ‖ind i ω‖ ≤ 1 := fun i ω ↦ by
    rw [Real.norm_of_nonneg (nonconvexUpdateInd_nonneg _ _ _ _ _ _ _ _ _)]
    exact nonconvexUpdateInd_le_one _ _ _ _ _ _ _ _ _
  have hwN_L2 : ∀ i, MemLp (fun ω ↦ ind i ω • N i ω) 2 P := fun i ↦ by
    refine (hN_L2 i).norm.mono'
      (((hind_adp i).mono (ℱ.le i)).smul
        (((hN_md.stronglyMeasurable_succ i).mono (ℱ.le (i + 1))))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hbd_ind i ω)
  have hxStop_adp :=
    stronglyAdapted_pickyNonconvexStoppedIter hf.continuous_grad d β ε η hx₀_meas hg_meas
  have hwg_L2 : ∀ i, MemLp (fun ω ↦ ind i ω • gradf (xStop (i - d i) ω)) 2 P := fun i ↦ by
    have hgi_L2 := memLp_grad_of_hasLipschitzGrad hf (hxStop_L2 (i - d i))
    have hgi_meas : StronglyMeasurable[ℱ i] (fun ω ↦ gradf (xStop (i - d i) ω)) :=
      hf.continuous_grad.comp_stronglyMeasurable
        ((hxStop_adp (i - d i)).mono (ℱ.mono (Nat.sub_le i (d i))))
    refine hgi_L2.norm.mono' (((hind_adp i).smul hgi_meas).mono (ℱ.le i)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hbd_ind i ω)
  let S_G : Ω → E := fun ω ↦ ∑ i ∈ Finset.Ico t (t + k), ind i ω • gradf (xStop (i - d i) ω)
  let S_N : Ω → E := fun ω ↦ weightedNoiseSum ind N (t + k) ω - weightedNoiseSum ind N t ω
  have hS_G_int : Integrable S_G P := by
    have h : S_G = ∑ i ∈ Finset.Ico t (t + k), fun ω ↦ ind i ω • gradf (xStop (i - d i) ω) := by
      ext ω; simp [S_G]
    rw [h]
    exact integrable_finsetSum' _ fun i _ ↦ (hwg_L2 i).integrable one_le_two
  have hS_N_L2 : MemLp S_N 2 P :=
    (memLp_weightedNoiseSum hwN_L2 (t + k)).sub (memLp_weightedNoiseSum hwN_L2 t)
  have hS_N_int : Integrable S_N P := hS_N_L2.integrable one_le_two
  have hdiff_int : Integrable (fun ω ↦ ‖xStop (t + k) ω - xStop t ω‖) P :=
    ((hxStop_L2 (t + k)).sub (hxStop_L2 t)).integrable one_le_two |>.norm
  have hpt : ∀ ω, ‖xStop (t + k) ω - xStop t ω‖ ≤ η * ‖S_N ω‖ + η * ‖S_G ω‖ := fun ω ↦ by
    have heq := pickyNonconvexStoppedIter_sub_eq gradf d β ε η x₀ g hd t k ω
    have hSN_eq : S_N ω = ∑ i ∈ Finset.Ico t (t + k), ind i ω • N i ω :=
      weightedNoiseSum_sub_of_le ind N (Nat.le_add_right t k) ω
    change ‖xStop (t + k) ω - xStop t ω‖ ≤ η * ‖S_N ω‖ + η * ‖S_G ω‖
    rw [heq, norm_neg, norm_smul, Real.norm_of_nonneg hη0, hSN_eq]
    have htri : ‖S_G ω + ∑ i ∈ Finset.Ico t (t + k), ind i ω • N i ω‖ ≤
        ‖∑ i ∈ Finset.Ico t (t + k), ind i ω • N i ω‖ + ‖S_G ω‖ := by
      rw [add_comm]; exact norm_add_le _ _
    nlinarith [mul_le_mul_of_nonneg_left htri hη0]
  have hint_le : ∫ ω, ‖xStop (t + k) ω - xStop t ω‖ ∂P ≤
      η * ∫ ω, ‖S_N ω‖ ∂P + η * ∫ ω, ‖S_G ω‖ ∂P := by
    have hadd_int : Integrable (fun ω ↦ η * ‖S_N ω‖ + η * ‖S_G ω‖) P :=
      (hS_N_int.norm.const_mul η).add (hS_G_int.norm.const_mul η)
    have h := integral_mono hdiff_int hadd_int hpt
    rwa [integral_add (hS_N_int.norm.const_mul η) (hS_G_int.norm.const_mul η),
      integral_const_mul, integral_const_mul] at h
  have hnoise_bound : η * ∫ ω, ‖S_N ω‖ ∂P ≤ Real.sqrt ((1 / β) * ∑ i ∈ Finset.Ico t (t + k),
      ∫ ω, nonconvexStepDrop f gradf d β ε η x₀ g i ω ∂P) := by
    have hcs := integral_norm_le_sqrt_integral_norm_sq hS_N_L2
    have hpyth := hN_md.integral_norm_weightedNoiseSum_sub_sq_eq hind_adp hwN_L2
      (Nat.le_add_right t k)
    have hterm_noise : ∀ i, η ^ 2 * ∫ ω, ind i ω ^ 2 * ‖N i ω‖ ^ 2 ∂P ≤
        (1 / β) * ∫ ω, nonconvexStepDrop f gradf d β ε η x₀ g i ω ∂P := by
      intro i
      have hN_sq_int : Integrable (fun ω ↦ ‖N i ω‖ ^ 2) P :=
        (hN_L2 i).integrable_norm_pow (by norm_num)
      have hiN_sq_int : Integrable (fun ω ↦ ind i ω * ‖N i ω‖ ^ 2) P :=
        hN_sq_int.bdd_mul ((hind_adp i).mono (ℱ.le i)).aestronglyMeasurable
          (Eventually.of_forall (hbd_ind i))
      have hind_sq : (fun ω ↦ ind i ω ^ 2 * ‖N i ω‖ ^ 2) = fun ω ↦ ind i ω * ‖N i ω‖ ^ 2 := by
        ext ω
        dsimp only [ind]; rw [nonconvexUpdateInd_def]
        split_ifs <;> simp
      have hce_mul := condExp_mul_of_stronglyMeasurable_left (hind_adp i) hiN_sq_int hN_sq_int
      have hind_int_i :=
        integrable_nonconvexUpdateInd (P := P) hf.continuous_grad d β ε η hx₀_meas hg_meas i
      have hce_le : P[fun ω ↦ ind i ω * ‖N i ω‖ ^ 2 | ℱ i] ≤ᵐ[P] fun ω ↦ σ ^ 2 * ind i ω := by
        filter_upwards [hce_mul, hg_var i] with ω hm hv
        simp only [Pi.mul_apply] at hm
        change P[ind i * fun ω ↦ ‖N i ω‖ ^ 2 | ℱ i] ω ≤ σ ^ 2 * ind i ω
        rw [hm]
        calc ind i ω * P[fun ω' ↦ ‖N i ω'‖ ^ 2 | ℱ i] ω
            ≤ ind i ω * σ ^ 2 :=
              mul_le_mul_of_nonneg_left hv (nonconvexUpdateInd_nonneg _ _ _ _ _ _ _ _ _)
          _ = σ ^ 2 * ind i ω := mul_comm _ _
      have hint_var : ∫ ω, ind i ω ^ 2 * ‖N i ω‖ ^ 2 ∂P ≤ σ ^ 2 * ∫ ω, ind i ω ∂P := by
        rw [hind_sq, ← integral_condExp (ℱ.le i)]
        have h1 := integral_mono_ae integrable_condExp (hind_int_i.const_mul (σ ^ 2)) hce_le
        rwa [integral_const_mul] at h1
      have hdrop := integral_ind_le_stepDrop hβ hε hσ0 hf hmodel i
      have hcoeff : η ^ 2 * σ ^ 2 = (1 / β) * ((η / 4) * ε ^ 2) := by
        rw [hη_eq]
        field_simp [hβ.ne', hσpos.ne']
      calc η ^ 2 * ∫ ω, ind i ω ^ 2 * ‖N i ω‖ ^ 2 ∂P
          ≤ η ^ 2 * (σ ^ 2 * ∫ ω, ind i ω ∂P) :=
            mul_le_mul_of_nonneg_left hint_var (sq_nonneg η)
        _ = (1 / β) * ((η / 4) * ε ^ 2 * ∫ ω, ind i ω ∂P) := by rw [← mul_assoc, hcoeff]; ring
        _ ≤ (1 / β) * ∫ ω, nonconvexStepDrop f gradf d β ε η x₀ g i ω ∂P :=
            mul_le_mul_of_nonneg_left hdrop (by positivity)
    have hsum_sq : η ^ 2 * ∫ ω, ‖S_N ω‖ ^ 2 ∂P ≤
        (1 / β) * ∑ i ∈ Finset.Ico t (t + k),
          ∫ ω, nonconvexStepDrop f gradf d β ε η x₀ g i ω ∂P := by
      change η ^ 2 * ∫ ω, ‖weightedNoiseSum ind N (t + k) ω - weightedNoiseSum ind N t ω‖ ^ 2 ∂P ≤
        _
      rw [hpyth, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ hterm_noise i
    calc η * ∫ ω, ‖S_N ω‖ ∂P
        ≤ η * Real.sqrt (∫ ω, ‖S_N ω‖ ^ 2 ∂P) := mul_le_mul_of_nonneg_left hcs hη0
      _ = Real.sqrt (η ^ 2) * Real.sqrt (∫ ω, ‖S_N ω‖ ^ 2 ∂P) := by rw [Real.sqrt_sq hη0]
      _ = Real.sqrt (η ^ 2 * ∫ ω, ‖S_N ω‖ ^ 2 ∂P) := by
          rw [← Real.sqrt_mul (sq_nonneg η)]
      _ ≤ Real.sqrt ((1 / β) * ∑ i ∈ Finset.Ico t (t + k),
            ∫ ω, nonconvexStepDrop f gradf d β ε η x₀ g i ω ∂P) := Real.sqrt_le_sqrt hsum_sq
  have hdrift_bound : η * ∫ ω, ‖S_G ω‖ ∂P ≤ (4 / ε) * ∑ i ∈ Finset.Ico t (t + k),
      ∫ ω, nonconvexStepDrop f gradf d β ε η x₀ g i ω ∂P := by
    have hnorm_sum : ∀ ω, ‖S_G ω‖ ≤
        ∑ i ∈ Finset.Ico t (t + k), ind i ω * ‖gradf (xStop (i - d i) ω)‖ := fun ω ↦ by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (nonconvexUpdateInd_nonneg _ _ _ _ _ _ _ _ _)]
    have hterm_pt : ∀ i ω, ind i ω * ‖gradf (xStop (i - d i) ω)‖ ≤
        (1 / ε) * (ind i ω * ‖gradf (xStop (i - d i) ω)‖ ^ 2) := fun i ω ↦ by
      by_cases h1 : ind i ω = 1
      · have hgt := nonconvexUpdateInd_eq_one_implies_forall_le_gt gradf d β ε η x₀ g i ω h1
          (i - d i) (Nat.sub_le i (d i))
        rw [h1, one_mul, one_mul, one_div, inv_mul_eq_div, le_div_iff₀ hε, sq]
        exact mul_le_mul_of_nonneg_left hgt.le (norm_nonneg _)
      · have h0 : ind i ω = 0 := nonconvexUpdateInd_eq_zero_of_ne_one gradf d β ε η x₀ g i ω h1
        rw [h0, zero_mul, zero_mul, mul_zero]
    have hterm_int : ∀ i, Integrable (fun ω ↦ ind i ω * ‖gradf (xStop (i - d i) ω)‖) P :=
      fun i ↦ (hwg_L2 i).integrable one_le_two |>.norm |>.congr (Eventually.of_forall fun ω ↦ by
        dsimp only
        rw [norm_smul, Real.norm_of_nonneg (nonconvexUpdateInd_nonneg _ _ _ _ _ _ _ _ _)])
    have hsum_int : Integrable (fun ω ↦ ∑ i ∈ Finset.Ico t (t + k),
        ind i ω * ‖gradf (xStop (i - d i) ω)‖) P := by
      have h : (fun ω ↦ ∑ i ∈ Finset.Ico t (t + k), ind i ω * ‖gradf (xStop (i - d i) ω)‖) =
          ∑ i ∈ Finset.Ico t (t + k), fun ω ↦ ind i ω * ‖gradf (xStop (i - d i) ω)‖ := by
        ext ω; simp
      rw [h]
      exact integrable_finsetSum' _ fun i _ ↦ hterm_int i
    have hint1 : ∫ ω, ‖S_G ω‖ ∂P ≤ ∑ i ∈ Finset.Ico t (t + k),
        ∫ ω, ind i ω * ‖gradf (xStop (i - d i) ω)‖ ∂P := by
      have h := integral_mono hS_G_int.norm hsum_int hnorm_sum
      have hfi := integral_finsetSum (Finset.Ico t (t + k)) (fun i _ ↦ hterm_int i)
      exact h.trans_eq hfi
    have hint2 : ∀ i, η * ∫ ω, ind i ω * ‖gradf (xStop (i - d i) ω)‖ ∂P ≤
        (4 / ε) * ∫ ω, nonconvexStepDrop f gradf d β ε η x₀ g i ω ∂P := by
      intro i
      have hgrad_sq_int : Integrable (fun ω ↦ ‖gradf (xStop (i - d i) ω)‖ ^ 2) P :=
        (memLp_grad_of_hasLipschitzGrad hf (hxStop_L2 (i - d i))).integrable_norm_pow (by norm_num)
      have hrhs_int : Integrable (fun ω ↦ ind i ω * ‖gradf (xStop (i - d i) ω)‖ ^ 2) P :=
        hgrad_sq_int.bdd_mul ((hind_adp i).mono (ℱ.le i)).aestronglyMeasurable
          (Eventually.of_forall (hbd_ind i))
      have hmono := integral_mono (hterm_int i) (hrhs_int.const_mul (1 / ε)) (hterm_pt i)
      rw [integral_const_mul] at hmono
      have hge := nonconvexStepDrop_integral_ge hβ hε hσ0 hf hmodel i
      calc η * ∫ ω, ind i ω * ‖gradf (xStop (i - d i) ω)‖ ∂P
          ≤ η * ((1 / ε) * ∫ ω, ind i ω * ‖gradf (xStop (i - d i) ω)‖ ^ 2 ∂P) :=
            mul_le_mul_of_nonneg_left hmono hη0
        _ = (4 / ε) * ((η / 4) * ∫ ω, ind i ω * ‖gradf (xStop (i - d i) ω)‖ ^ 2 ∂P) := by
            ring
        _ ≤ (4 / ε) * ∫ ω, nonconvexStepDrop f gradf d β ε η x₀ g i ω ∂P :=
            mul_le_mul_of_nonneg_left hge (by positivity)
    calc η * ∫ ω, ‖S_G ω‖ ∂P
        ≤ η * ∑ i ∈ Finset.Ico t (t + k), ∫ ω, ind i ω * ‖gradf (xStop (i - d i) ω)‖ ∂P :=
          mul_le_mul_of_nonneg_left hint1 hη0
      _ = ∑ i ∈ Finset.Ico t (t + k), η * ∫ ω, ind i ω * ‖gradf (xStop (i - d i) ω)‖ ∂P :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ Finset.Ico t (t + k),
            (4 / ε) * ∫ ω, nonconvexStepDrop f gradf d β ε η x₀ g i ω ∂P :=
          Finset.sum_le_sum fun i _ ↦ hint2 i
      _ = (4 / ε) * ∑ i ∈ Finset.Ico t (t + k),
            ∫ ω, nonconvexStepDrop f gradf d β ε η x₀ g i ω ∂P :=
          (Finset.mul_sum _ _ _).symm
  linarith

end StalenessBound

section HighNoiseRegime

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma descent_guarantee_of_bound [CompleteSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {β ε σ c q : ℝ} {T t : ℕ}
    (hβ : 0 < β) (hε : 0 < ε) (hσε : ε < σ)
    (hcq : Real.sqrt c + 4 * c ≤ (1 - q) / 2) (ht : t < T)
    {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad β f gradf)
    {d : ℕ → ℕ} {x₀ : Ω → E} {g : ℕ → Ω → E}
    (hmodel : IsDelayedStochasticGrad P ℱ gradf d x₀
      (pickyNonconvexIter d β ε (pickyNonconvexStepSize β ε σ) x₀ g) g σ)
    (hfail : (1 / 2 : ℝ) ≤ P.real {ω | ∀ s < T,
      ε < ‖gradf (pickyNonconvexIter d β ε (pickyNonconvexStepSize β ε σ) x₀ g s ω)‖})
    (hsmall : ∑ i ∈ Finset.Ico (t - d t) t,
      ∫ ω, nonconvexStepDrop f gradf d β ε (pickyNonconvexStepSize β ε σ) x₀ g i ω ∂P <
        c * ε ^ 2 / β) :
    (q - 1 / 2) * ε ^ 4 / (16 * σ ^ 2 * β) ≤
      ∫ ω, nonconvexStepDrop f gradf d β ε (pickyNonconvexStepSize β ε σ) x₀ g t ω ∂P := by
  set η := pickyNonconvexStepSize β ε σ
  set xStop := pickyNonconvexStoppedIter gradf d β ε η x₀ g
  set ind := nonconvexUpdateInd gradf d β ε η x₀ g
  obtain ⟨hd, hx₀_meas, hx₀_L2, hg_meas, hg_L2, _, _⟩ := id hmodel
  have hσpos : 0 < σ := hε.trans hσε
  have hσ0 : 0 ≤ σ := hσpos.le
  have hη_eq : η = ε ^ 2 / (4 * β * σ ^ 2) := pickyNonconvexStepSize_of_lt hσε
  let S_drop := ∑ i ∈ Finset.Ico (t - d t) t,
    ∫ ω, nonconvexStepDrop f gradf d β ε η x₀ g i ω ∂P
  have hS_nn : 0 ≤ S_drop := Finset.sum_nonneg fun i _ ↦
    nonconvexStepDrop_integral_nonneg hβ hε hσ0 hf hmodel i
  have hstale := staleness_bound_norm_sub hβ hε hσε hf hmodel (t - d t) (d t)
  have hadd : (t - d t) + d t = t := Nat.sub_add_cancel (hd t)
  rw [hadd] at hstale
  have hdist_int_le : ∫ ω, ‖xStop t ω - xStop (t - d t) ω‖ ∂P ≤ (1 - q) * (ε / (2 * β)) := by
    have hc0 : 0 ≤ c := by
      have hlt : 0 < c * ε ^ 2 / β := hS_nn.trans_lt hsmall
      have hpos : 0 < c * ε ^ 2 := (div_pos_iff_of_pos_right hβ).mp hlt
      exact ((mul_pos_iff_of_pos_right (sq_pos_of_pos hε)).mp hpos).le
    have h1 : Real.sqrt ((1 / β) * S_drop) ≤ (ε / β) * Real.sqrt c := by
      have hmul : (1 / β) * S_drop ≤ (ε / β) ^ 2 * c := by
        have hlt : S_drop ≤ c * ε ^ 2 / β := hsmall.le
        calc (1 / β) * S_drop ≤ (1 / β) * (c * ε ^ 2 / β) :=
              mul_le_mul_of_nonneg_left hlt (by positivity)
          _ = (ε / β) ^ 2 * c := by ring
      calc Real.sqrt ((1 / β) * S_drop)
          ≤ Real.sqrt ((ε / β) ^ 2 * c) := Real.sqrt_le_sqrt hmul
        _ = Real.sqrt ((ε / β) ^ 2) * Real.sqrt c := Real.sqrt_mul (sq_nonneg _) c
        _ = (ε / β) * Real.sqrt c := by rw [Real.sqrt_sq (by positivity)]
    have h2 : (4 / ε) * S_drop ≤ (ε / β) * (4 * c) := by
      have hlt : S_drop ≤ c * ε ^ 2 / β := hsmall.le
      calc (4 / ε) * S_drop ≤ (4 / ε) * (c * ε ^ 2 / β) :=
            mul_le_mul_of_nonneg_left hlt (by positivity)
        _ = (ε / β) * (4 * c) := by field_simp [hε.ne', hβ.ne']
    calc ∫ ω, ‖xStop t ω - xStop (t - d t) ω‖ ∂P
        ≤ Real.sqrt ((1 / β) * S_drop) + (4 / ε) * S_drop := hstale
      _ ≤ (ε / β) * Real.sqrt c + (ε / β) * (4 * c) := add_le_add h1 h2
      _ = (ε / β) * (Real.sqrt c + 4 * c) := by ring
      _ ≤ (ε / β) * ((1 - q) / 2) := mul_le_mul_of_nonneg_left hcq (by positivity)
      _ = (1 - q) * (ε / (2 * β)) := by ring
  let B : Set Ω := {ω | ‖xStop t ω - xStop (t - d t) ω‖ ≤ ε / (2 * β)}
  have hxStop_adp :=
    stronglyAdapted_pickyNonconvexStoppedIter hf.continuous_grad d β ε η hx₀_meas hg_meas
  have hxStop_L2 := memLp_pickyNonconvexStoppedIter hf.continuous_grad d β ε η hx₀_meas hx₀_L2
    hg_meas hg_L2
  have hdiff_meas : Measurable (fun ω ↦ ‖xStop t ω - xStop (t - d t) ω‖) :=
    (((hxStop_adp t).mono (ℱ.le t)).sub
      ((hxStop_adp (t - d t)).mono (ℱ.le (t - d t)))).norm.measurable
  have hB_meas : MeasurableSet B := measurableSet_le hdiff_meas measurable_const
  have hdiff_int : Integrable (fun ω ↦ ‖xStop t ω - xStop (t - d t) ω‖) P :=
    ((hxStop_L2 t).sub (hxStop_L2 (t - d t))).integrable one_le_two |>.norm
  have hmarkov : P.real Bᶜ ≤ 1 - q := by
    have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ ↦ norm_nonneg _)
      hdiff_int (ε / (2 * β))
    have hsub : Bᶜ ⊆ {ω | ε / (2 * β) ≤ ‖xStop t ω - xStop (t - d t) ω‖} := by
      intro ω hω
      change ¬ ‖xStop t ω - xStop (t - d t) ω‖ ≤ ε / (2 * β) at hω
      exact (not_le.mp hω).le
    have hm_le := measureReal_mono hsub (measure_ne_top P _)
    have hthresh : 0 < ε / (2 * β) := by positivity
    have hmul_le : (ε / (2 * β)) * P.real Bᶜ ≤ (1 - q) * (ε / (2 * β)) :=
      (mul_le_mul_of_nonneg_left hm_le hthresh.le).trans (hmk.trans hdist_int_le)
    rw [mul_comm (1 - q)] at hmul_le
    exact le_of_mul_le_mul_left hmul_le hthresh
  let A : Set Ω := {ω | ∀ s < T, ε < ‖gradf (xStop s ω)‖}
  have hA_eq : A = {ω | ∀ s < T,
      ε < ‖gradf (pickyNonconvexIter d β ε η x₀ g s ω)‖} := by
    ext ω
    exact (forall_grad_norm_gt_iff_stopped gradf d β ε η x₀ g hd T ω).symm
  have hfail_A : (1 / 2 : ℝ) ≤ P.real A := by rwa [hA_eq]
  have hA_meas : MeasurableSet A :=
    measurableSet_stoppedFailure hf.continuous_grad d β ε η hx₀_meas hg_meas T
  have hAB_ge : q - 1 / 2 ≤ P.real (A ∩ B) := by
    have hdecomp : P.real (A ∩ B) + P.real (A \ B) = P.real A := by
      rw [← measureReal_union (Set.disjoint_iff.mpr fun ω ⟨h1, h2⟩ ↦ h2.2 h1.2)
          (hA_meas.diff hB_meas) (measure_ne_top P _) (measure_ne_top P _),
        Set.inter_union_sdiff]
    have hdiff_le : P.real (A \ B) ≤ P.real Bᶜ :=
      measureReal_mono (fun ω hω ↦ hω.2) (measure_ne_top P _)
    linarith
  let E_ind : Set Ω := {ω | ind t ω = 1}
  have hE_sub : A ∩ B ⊆ E_ind := by
    intro ω ⟨hωA, hωB⟩
    exact (nonconvexUpdateInd_eq_one_iff gradf d β ε η x₀ g t ω).mpr ⟨hωB, hωA t ht⟩
  have hE_meas : MeasurableSet E_ind :=
    (((stronglyMeasurable_nonconvexUpdateInd hf.continuous_grad d β ε η hx₀_meas hg_meas t).mono
      (ℱ.le t)).measurable) (measurableSet_singleton 1)
  have hE_ge : q - 1 / 2 ≤ P.real E_ind :=
    hAB_ge.trans (measureReal_mono hE_sub (measure_ne_top P _))
  have hind_int :=
    integrable_nonconvexUpdateInd (P := P) hf.continuous_grad d β ε η hx₀_meas hg_meas t
  have hind_ge_prob : P.real E_ind ≤ ∫ ω, ind t ω ∂P := by
    have hset_le : ∫ ω in E_ind, ind t ω ∂P ≤ ∫ ω, ind t ω ∂P :=
      setIntegral_le_integral hind_int
        (ae_of_all P fun ω ↦ nonconvexUpdateInd_nonneg _ _ _ _ _ _ _ _ _)
    have hset_eq : ∫ ω in E_ind, ind t ω ∂P = P.real E_ind := by
      have hcongr : ∫ ω in E_ind, ind t ω ∂P = ∫ _ in E_ind, (1 : ℝ) ∂P :=
        setIntegral_congr_fun hE_meas fun ω hω ↦ hω
      rw [hcongr, setIntegral_const, smul_eq_mul, mul_one]
    linarith
  have hind_ge : q - 1 / 2 ≤ ∫ ω, ind t ω ∂P := hE_ge.trans hind_ge_prob
  have hstep := integral_ind_le_stepDrop hβ hε hσ0 hf hmodel t
  have hcoeff : (η / 4) * ε ^ 2 = ε ^ 4 / (16 * σ ^ 2 * β) := by
    rw [hη_eq]; ring
  have hη0 : 0 ≤ η := pickyNonconvexStepSize_nonneg hβ.le
  calc (q - 1 / 2) * ε ^ 4 / (16 * σ ^ 2 * β)
      = ((η / 4) * ε ^ 2) * (q - 1 / 2) := by rw [hcoeff]; ring
    _ ≤ ((η / 4) * ε ^ 2) * ∫ ω, ind t ω ∂P :=
        mul_le_mul_of_nonneg_left hind_ge (by positivity)
    _ ≤ ∫ ω, nonconvexStepDrop f gradf d β ε η x₀ g t ω ∂P := hstep

/-- Per-step non-convex descent guarantee:
in the high-noise regime `ε < σ`, if Picky SGD fails with probability at least `1 / 2` and the
recent expected objective drop `∑ i ∈ Ico (t - d t) t, E[Δ_i]` is `< ε ^ 2 / (125 * β)`, then
the step `t` achieves expected decrease `E[Δ_t] ≥ ε ^ 4 / (64 * σ ^ 2 * β)`. -/
theorem nonconvex_descent_guarantee [CompleteSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {β ε σ : ℝ} {T t : ℕ}
    (hβ : 0 < β) (hε : 0 < ε) (hσε : ε < σ) (ht : t < T)
    {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad β f gradf)
    {d : ℕ → ℕ} {x₀ : Ω → E} {g : ℕ → Ω → E}
    (hmodel : IsDelayedStochasticGrad P ℱ gradf d x₀
      (pickyNonconvexIter d β ε (pickyNonconvexStepSize β ε σ) x₀ g) g σ)
    (hfail : (1 / 2 : ℝ) ≤ P.real {ω | ∀ s < T,
      ε < ‖gradf (pickyNonconvexIter d β ε (pickyNonconvexStepSize β ε σ) x₀ g s ω)‖})
    (hsmall : ∑ i ∈ Finset.Ico (t - d t) t,
      ∫ ω, nonconvexStepDrop f gradf d β ε (pickyNonconvexStepSize β ε σ) x₀ g i ω ∂P <
        ε ^ 2 / (125 * β)) :
    ε ^ 4 / (64 * σ ^ 2 * β) ≤
      ∫ ω, nonconvexStepDrop f gradf d β ε (pickyNonconvexStepSize β ε σ) x₀ g t ω ∂P := by
  have hcq : Real.sqrt (1 / 125 : ℝ) + 4 * (1 / 125 : ℝ) ≤ (1 - 3 / 4 : ℝ) / 2 := by
    have hsq : Real.sqrt (1 / 125 : ℝ) ≤ 93 / 1000 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hsmall' : ∑ i ∈ Finset.Ico (t - d t) t,
      ∫ ω, nonconvexStepDrop f gradf d β ε (pickyNonconvexStepSize β ε σ) x₀ g i ω ∂P <
        (1 / 125 : ℝ) * ε ^ 2 / β := by
    convert hsmall using 1; ring
  have hres := descent_guarantee_of_bound hβ hε hσε hcq ht hf
    hmodel hfail hsmall'
  linarith [show ((3 / 4 : ℝ) - 1 / 2) * ε ^ 4 / (16 * σ ^ 2 * β) = ε ^ 4 / (64 * σ ^ 2 * β)
    by ring]

/-- Per-step non-convex descent tradeoff:
under `ε < σ`, `0 < τ`, and failure probability `≥ 1 / 2`, every `t < T` satisfies
`E[Δ_t] + (1 / (2 * τ)) * ∑ i ∈ Ico (t - d t) t, E[Δ_i] ≥`
`(1 / (250 * β)) * min (ε^2 / τ) (ε^4 / σ^2)`. -/
theorem nonconvex_descent_tradeoff_step [CompleteSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {β ε σ τ : ℝ} {T t : ℕ}
    (hβ : 0 < β) (hε : 0 < ε) (hσε : ε < σ) (hτ : 0 < τ) (ht : t < T)
    {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad β f gradf)
    {d : ℕ → ℕ} {x₀ : Ω → E} {g : ℕ → Ω → E}
    (hmodel : IsDelayedStochasticGrad P ℱ gradf d x₀
      (pickyNonconvexIter d β ε (pickyNonconvexStepSize β ε σ) x₀ g) g σ)
    (hfail : (1 / 2 : ℝ) ≤ P.real {ω | ∀ s < T,
      ε < ‖gradf (pickyNonconvexIter d β ε (pickyNonconvexStepSize β ε σ) x₀ g s ω)‖}) :
    (1 / (250 * β)) * min (ε ^ 2 / τ) (ε ^ 4 / σ ^ 2) ≤
      ∫ ω, nonconvexStepDrop f gradf d β ε (pickyNonconvexStepSize β ε σ) x₀ g t ω ∂P +
        (1 / (2 * τ)) * ∑ i ∈ Finset.Ico (t - d t) t,
          ∫ ω, nonconvexStepDrop f gradf d β ε (pickyNonconvexStepSize β ε σ) x₀ g i ω ∂P := by
  set η := pickyNonconvexStepSize β ε σ
  have hσ0 : 0 ≤ σ := (hε.trans hσε).le
  have hΔ_nn : 0 ≤ ∫ ω, nonconvexStepDrop f gradf d β ε η x₀ g t ω ∂P :=
    nonconvexStepDrop_integral_nonneg hβ hε hσ0 hf hmodel t
  have hS_nn : 0 ≤ ∑ i ∈ Finset.Ico (t - d t) t,
      ∫ ω, nonconvexStepDrop f gradf d β ε η x₀ g i ω ∂P :=
    Finset.sum_nonneg fun i _ ↦ nonconvexStepDrop_integral_nonneg hβ hε hσ0 hf hmodel i
  by_cases hsmall : ∑ i ∈ Finset.Ico (t - d t) t,
      ∫ ω, nonconvexStepDrop f gradf d β ε η x₀ g i ω ∂P < ε ^ 2 / (125 * β)
  · have hdesc := nonconvex_descent_guarantee hβ hε hσε ht hf hmodel hfail hsmall
    have hmin : (1 / (250 * β)) * min (ε ^ 2 / τ) (ε ^ 4 / σ ^ 2) ≤ ε ^ 4 / (64 * σ ^ 2 * β) := by
      have h1 : (1 / (250 * β)) * min (ε ^ 2 / τ) (ε ^ 4 / σ ^ 2) ≤
          (1 / (250 * β)) * (ε ^ 4 / σ ^ 2) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      have h2 : (1 / (250 * β)) * (ε ^ 4 / σ ^ 2) ≤ ε ^ 4 / (64 * σ ^ 2 * β) := by
        have hpos : 0 ≤ ε ^ 4 / (σ ^ 2 * β) := by positivity
        linarith [show (1 / (250 * β)) * (ε ^ 4 / σ ^ 2) = (1 / 250 : ℝ) * (ε ^ 4 / (σ ^ 2 * β))
            by ring,
          show ε ^ 4 / (64 * σ ^ 2 * β) = (1 / 64 : ℝ) * (ε ^ 4 / (σ ^ 2 * β)) by ring]
      exact h1.trans h2
    linarith [mul_nonneg (by positivity : 0 ≤ 1 / (2 * τ)) hS_nn]
  · rw [not_lt] at hsmall
    have hmin : (1 / (250 * β)) * min (ε ^ 2 / τ) (ε ^ 4 / σ ^ 2) ≤
        (1 / (2 * τ)) * (ε ^ 2 / (125 * β)) := by
      have h1 : (1 / (250 * β)) * min (ε ^ 2 / τ) (ε ^ 4 / σ ^ 2) ≤
          (1 / (250 * β)) * (ε ^ 2 / τ) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      have h2 : (1 / (250 * β)) * (ε ^ 2 / τ) = (1 / (2 * τ)) * (ε ^ 2 / (125 * β)) := by ring
      linarith
    have h2 : (1 / (2 * τ)) * (ε ^ 2 / (125 * β)) ≤ (1 / (2 * τ)) * ∑ i ∈ Finset.Ico (t - d t) t,
        ∫ ω, nonconvexStepDrop f gradf d β ε η x₀ g i ω ∂P :=
      mul_le_mul_of_nonneg_left hsmall (by positivity)
    linarith

/-- Aggregate non-convex improvement lower bound:
in the high-noise regime `ε < σ` with `0 < τ`, if Picky SGD fails on `[0, T)` with probability at
least `1 / 2`, then
`∑ t < T, E[Δ_t] ≥ (T / (500 * β)) * min (ε ^ 2 / τ) (ε ^ 4 / σ ^ 2)`. -/
theorem improvements_tradeoff_sum_ge [CompleteSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {β ε σ τ : ℝ} {T : ℕ}
    (hβ : 0 < β) (hε : 0 < ε) (hσε : ε < σ) (hτ : 0 < τ)
    {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad β f gradf)
    {d : ℕ → ℕ} {x₀ : Ω → E} {g : ℕ → Ω → E}
    (hd_sum : (∑ t ∈ Finset.range T, (d t : ℝ)) = (T : ℝ) * τ)
    (hmodel : IsDelayedStochasticGrad P ℱ gradf d x₀
      (pickyNonconvexIter d β ε (pickyNonconvexStepSize β ε σ) x₀ g) g σ)
    (hfail : (1 / 2 : ℝ) ≤ P.real {ω | ∀ t < T,
      ε < ‖gradf (pickyNonconvexIter d β ε (pickyNonconvexStepSize β ε σ) x₀ g t ω)‖}) :
    ((T : ℝ) / (500 * β)) * min (ε ^ 2 / τ) (ε ^ 4 / σ ^ 2) ≤
      ∑ t ∈ Finset.range T,
        ∫ ω, nonconvexStepDrop f gradf d β ε (pickyNonconvexStepSize β ε σ) x₀ g t ω ∂P := by
  set η := pickyNonconvexStepSize β ε σ
  let ΔExp : ℕ → ℝ := fun i ↦ ∫ ω, nonconvexStepDrop f gradf d β ε η x₀ g i ω ∂P
  have hσ0 : 0 ≤ σ := (hε.trans hσε).le
  have hΔ_nn : ∀ i, 0 ≤ ΔExp i := fun i ↦ nonconvexStepDrop_integral_nonneg hβ hε hσ0 hf hmodel i
  let B3 := (Finset.range T).filter (fun t ↦ (d t : ℝ) ≤ 3 * τ)
  let Bgt := (Finset.range T).filter (fun t ↦ ¬ (d t : ℝ) ≤ 3 * τ)
  have hB3_sub : B3 ⊆ Finset.range T := Finset.filter_subset _ _
  have hB_card : B3.card + Bgt.card = T := by
    have hdisj : Disjoint B3 Bgt := Finset.disjoint_filter.mpr fun t _ h1 h2 ↦ h2 h1
    have hunion : B3 ∪ Bgt = Finset.range T := by
      ext t
      simp only [B3, Bgt, Finset.mem_union, Finset.mem_filter]
      by_cases h : (d t : ℝ) ≤ 3 * τ <;> simp [h]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  have hBgt_le : (Bgt.card : ℝ) * (3 * τ) ≤ (T : ℝ) * τ := by
    calc (Bgt.card : ℝ) * (3 * τ)
        = ∑ _ ∈ Bgt, (3 * τ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Bgt, (d t : ℝ) := Finset.sum_le_sum fun t ht ↦
          (not_le.mp (Finset.mem_filter.mp ht).2).le
      _ ≤ ∑ t ∈ Finset.range T, (d t : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) (fun t _ _ ↦ Nat.cast_nonneg (d t))
      _ = (T : ℝ) * τ := hd_sum
  have hB3_ge : (2 / 3 : ℝ) * (T : ℝ) ≤ (B3.card : ℝ) := by
    have hcard_r : (B3.card : ℝ) + (Bgt.card : ℝ) = (T : ℝ) := by exact_mod_cast hB_card
    nlinarith
  have hsum_direct : ∑ t ∈ B3, ΔExp t ≤ ∑ t ∈ Finset.range T, ΔExp t :=
    Finset.sum_le_sum_of_subset_of_nonneg hB3_sub (fun i _ _ ↦ hΔ_nn i)
  have hdouble : ∑ t ∈ B3, ∑ i ∈ Finset.Ico (t - d t) t, ΔExp i ≤
      (3 * τ) * ∑ i ∈ Finset.range T, ΔExp i := by
    have hsub_rng : ∀ t ∈ B3, Finset.Ico (t - d t) t ⊆ Finset.range T := by
      intro t ht i hi
      exact Finset.mem_range.mpr
        ((Finset.mem_Ico.mp hi).2.trans (Finset.mem_range.mp (hB3_sub ht)))
    have hrewrite : ∀ t ∈ B3, ∑ i ∈ Finset.Ico (t - d t) t, ΔExp i =
        ∑ i ∈ Finset.range T, if i ∈ Finset.Ico (t - d t) t then ΔExp i else 0 := by
      intro t ht
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (hsub_rng t ht)]
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
    have hper_i : ∀ i ∈ Finset.range T,
        ∑ t ∈ B3, (if i ∈ Finset.Ico (t - d t) t then ΔExp i else 0) ≤ (3 * τ) * ΔExp i := by
      intro i _
      let C := B3.filter (fun t ↦ i ∈ Finset.Ico (t - d t) t)
      have hC_sub : C ⊆ Finset.Icc (i + 1) (i + Nat.floor (3 * τ)) := by
        intro t htC
        have htB : t ∈ B3 := (Finset.mem_filter.mp htC).1
        have hico : t - d t ≤ i ∧ i < t := Finset.mem_Ico.mp (Finset.mem_filter.mp htC).2
        have hdt : (d t : ℝ) ≤ 3 * τ := (Finset.mem_filter.mp htB).2
        have hdm : d t ≤ Nat.floor (3 * τ) := Nat.le_floor hdt
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hC_card : (C.card : ℝ) ≤ 3 * τ := by
        have hc1 : C.card ≤ (Finset.Icc (i + 1) (i + Nat.floor (3 * τ))).card :=
          Finset.card_le_card hC_sub
        have hc2 : (Finset.Icc (i + 1) (i + Nat.floor (3 * τ))).card = Nat.floor (3 * τ) := by
          rw [Nat.card_Icc]; omega
        have hc3 : (C.card : ℝ) ≤ (Nat.floor (3 * τ) : ℝ) := by exact_mod_cast hc1.trans_eq hc2
        exact hc3.trans (Nat.floor_le (by positivity))
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hC_card (hΔ_nn i)
    calc ∑ i ∈ Finset.range T, ∑ t ∈ B3, (if i ∈ Finset.Ico (t - d t) t then ΔExp i else 0)
        ≤ ∑ i ∈ Finset.range T, (3 * τ) * ΔExp i := Finset.sum_le_sum hper_i
      _ = (3 * τ) * ∑ i ∈ Finset.range T, ΔExp i := (Finset.mul_sum _ _ _).symm
  have hsum_hist : ∑ t ∈ B3, (1 / (3 * τ)) * ∑ i ∈ Finset.Ico (t - d t) t, ΔExp i ≤
      ∑ i ∈ Finset.range T, ΔExp i := by
    rw [← Finset.mul_sum]
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact hdouble
  have hcombo_le : ∑ t ∈ B3, ((2 / 5 : ℝ) * ΔExp t +
      (3 / 5 : ℝ) * ((1 / (3 * τ)) * ∑ i ∈ Finset.Ico (t - d t) t, ΔExp i)) ≤
      ∑ t ∈ Finset.range T, ΔExp t := by
    calc ∑ t ∈ B3, ((2 / 5 : ℝ) * ΔExp t +
            (3 / 5 : ℝ) * ((1 / (3 * τ)) * ∑ i ∈ Finset.Ico (t - d t) t, ΔExp i))
        = (2 / 5 : ℝ) * ∑ t ∈ B3, ΔExp t +
            (3 / 5 : ℝ) * ∑ t ∈ B3, (1 / (3 * τ)) * ∑ i ∈ Finset.Ico (t - d t) t, ΔExp i := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ (2 / 5 : ℝ) * ∑ t ∈ Finset.range T, ΔExp t +
            (3 / 5 : ℝ) * ∑ t ∈ Finset.range T, ΔExp t := by
          gcongr
      _ = ∑ t ∈ Finset.range T, ΔExp t := by ring
  have hper_t : ∀ t ∈ B3, (1 / (320 * β)) * min (ε ^ 2 / τ) (ε ^ 4 / σ ^ 2) ≤
      (2 / 5 : ℝ) * ΔExp t +
        (3 / 5 : ℝ) * ((1 / (3 * τ)) * ∑ i ∈ Finset.Ico (t - d t) t, ΔExp i) := by
    intro t htB
    have ht : t < T := Finset.mem_range.mp (hB3_sub htB)
    have hS_nn : 0 ≤ ∑ i ∈ Finset.Ico (t - d t) t, ΔExp i :=
      Finset.sum_nonneg fun i _ ↦ hΔ_nn i
    by_cases hsmall : ∑ i ∈ Finset.Ico (t - d t) t, ΔExp i < ε ^ 2 / (64 * β)
    · have hcq : Real.sqrt (1 / 64 : ℝ) + 4 * (1 / 64 : ℝ) ≤ (1 - 5 / 8 : ℝ) / 2 := by
        rw [show (1 / 64 : ℝ) = (1 / 8 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        norm_num
      have hsmall' : ∑ i ∈ Finset.Ico (t - d t) t, ΔExp i < (1 / 64 : ℝ) * ε ^ 2 / β := by
        convert hsmall using 1; ring
      have hdesc := descent_guarantee_of_bound hβ hε hσε hcq ht hf
        hmodel hfail hsmall'
      have hdesc' : ε ^ 4 / (128 * σ ^ 2 * β) ≤ ΔExp t := by
        convert hdesc using 1; ring
      have hmin : (1 / (320 * β)) * min (ε ^ 2 / τ) (ε ^ 4 / σ ^ 2) ≤
          (2 / 5 : ℝ) * (ε ^ 4 / (128 * σ ^ 2 * β)) := by
        have h1 : (1 / (320 * β)) * min (ε ^ 2 / τ) (ε ^ 4 / σ ^ 2) ≤
            (1 / (320 * β)) * (ε ^ 4 / σ ^ 2) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        have h2 : (1 / (320 * β)) * (ε ^ 4 / σ ^ 2) =
            (2 / 5 : ℝ) * (ε ^ 4 / (128 * σ ^ 2 * β)) := by ring
        linarith
      nlinarith [mul_nonneg (by positivity : 0 ≤ (3 / 5 : ℝ) * (1 / (3 * τ))) hS_nn]
    · rw [not_lt] at hsmall
      have hmin : (1 / (320 * β)) * min (ε ^ 2 / τ) (ε ^ 4 / σ ^ 2) ≤
          (3 / 5 : ℝ) * ((1 / (3 * τ)) * (ε ^ 2 / (64 * β))) := by
        have h1 : (1 / (320 * β)) * min (ε ^ 2 / τ) (ε ^ 4 / σ ^ 2) ≤
            (1 / (320 * β)) * (ε ^ 2 / τ) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        have h2 : (1 / (320 * β)) * (ε ^ 2 / τ) =
            (3 / 5 : ℝ) * ((1 / (3 * τ)) * (ε ^ 2 / (64 * β))) := by ring
        linarith
      have h2 : (3 / 5 : ℝ) * ((1 / (3 * τ)) * (ε ^ 2 / (64 * β))) ≤
          (3 / 5 : ℝ) * ((1 / (3 * τ)) * ∑ i ∈ Finset.Ico (t - d t) t, ΔExp i) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsmall (by positivity)) (by positivity)
      linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 5) (hΔ_nn t)]
  have hmin_nn : 0 ≤ min (ε ^ 2 / τ) (ε ^ 4 / σ ^ 2) :=
    le_min (by positivity) (by positivity)
  have hB3_sum : (B3.card : ℝ) * ((1 / (320 * β)) * min (ε ^ 2 / τ) (ε ^ 4 / σ ^ 2)) ≤
      ∑ t ∈ Finset.range T, ΔExp t := by
    calc (B3.card : ℝ) * ((1 / (320 * β)) * min (ε ^ 2 / τ) (ε ^ 4 / σ ^ 2))
        = ∑ _ ∈ B3, ((1 / (320 * β)) * min (ε ^ 2 / τ) (ε ^ 4 / σ ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ B3, ((2 / 5 : ℝ) * ΔExp t +
            (3 / 5 : ℝ) * ((1 / (3 * τ)) * ∑ i ∈ Finset.Ico (t - d t) t, ΔExp i)) :=
          Finset.sum_le_sum hper_t
      _ ≤ ∑ t ∈ Finset.range T, ΔExp t := hcombo_le
  have hfinal_coeff : ((T : ℝ) / (500 * β)) * min (ε ^ 2 / τ) (ε ^ 4 / σ ^ 2) ≤
      (B3.card : ℝ) * ((1 / (320 * β)) * min (ε ^ 2 / τ) (ε ^ 4 / σ ^ 2)) := by
    have h1 : ((T : ℝ) / (500 * β)) ≤ (2 / 3 : ℝ) * (T : ℝ) * (1 / (320 * β)) := by
      have hT_nn : 0 ≤ (T : ℝ) / β := by positivity
      linarith [show ((T : ℝ) / (500 * β)) = (1 / 500 : ℝ) * ((T : ℝ) / β) by ring,
        show (2 / 3 : ℝ) * (T : ℝ) * (1 / (320 * β)) = (1 / 480 : ℝ) * ((T : ℝ) / β) by ring]
    have h2 : (2 / 3 : ℝ) * (T : ℝ) * (1 / (320 * β)) ≤ (B3.card : ℝ) * (1 / (320 * β)) :=
      mul_le_mul_of_nonneg_right hB3_ge (by positivity)
    calc ((T : ℝ) / (500 * β)) * min (ε ^ 2 / τ) (ε ^ 4 / σ ^ 2)
        ≤ ((B3.card : ℝ) * (1 / (320 * β))) * min (ε ^ 2 / τ) (ε ^ 4 / σ ^ 2) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) hmin_nn
      _ = (B3.card : ℝ) * ((1 / (320 * β)) * min (ε ^ 2 / τ) (ε ^ 4 / σ ^ 2)) := by ring
  exact hfinal_coeff.trans hB3_sum

private lemma high_noise_zero_delay_horizon_le [CompleteSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {β ε σ F : ℝ} {T : ℕ}
    (hβ : 0 < β) (hε : 0 < ε) (hσε : ε < σ)
    {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad β f gradf)
    (hf_nonneg : ∀ x, 0 ≤ f x) {d : ℕ → ℕ} {x₀ : Ω → E} {g : ℕ → Ω → E}
    (hF : ∀ ω, f (x₀ ω) ≤ F)
    (hd_sum : (∑ t ∈ Finset.range T, (d t : ℝ)) = 0)
    (hmodel : IsDelayedStochasticGrad P ℱ gradf d x₀
      (pickyNonconvexIter d β ε (pickyNonconvexStepSize β ε σ) x₀ g) g σ)
    (hfail : (1 / 2 : ℝ) ≤ P.real {ω | ∀ t < T,
      ε < ‖gradf (pickyNonconvexIter d β ε (pickyNonconvexStepSize β ε σ) x₀ g t ω)‖}) :
    (T : ℝ) ≤ 64 * β * F * (σ ^ 2 / ε ^ 4) := by
  obtain ⟨_, hx₀_meas, hx₀_L2, hg_meas, hg_L2, _, _⟩ := id hmodel
  have hd0 : ∀ t ∈ Finset.range T, d t = 0 := by
    have hre := (Finset.sum_eq_zero_iff_of_nonneg
      (fun t _ ↦ (Nat.cast_nonneg (d t) : (0 : ℝ) ≤ d t))).mp hd_sum
    intro t ht
    exact Nat.cast_eq_zero.mp (hre t ht)
  have hstep : ∀ t ∈ Finset.range T, ε ^ 4 / (64 * σ ^ 2 * β) ≤
      ∫ ω, nonconvexStepDrop f gradf d β ε (pickyNonconvexStepSize β ε σ) x₀ g t ω ∂P := by
    intro t ht
    have hIco : Finset.Ico (t - d t) t = ∅ := by
      rw [hd0 t ht, Nat.sub_zero, Finset.Ico_self]
    refine nonconvex_descent_guarantee hβ hε hσε (Finset.mem_range.mp ht) hf hmodel hfail ?_
    rw [hIco, Finset.sum_empty]
    positivity
  have hsum_ge : (T : ℝ) * (ε ^ 4 / (64 * σ ^ 2 * β)) ≤ ∑ t ∈ Finset.range T,
      ∫ ω, nonconvexStepDrop f gradf d β ε (pickyNonconvexStepSize β ε σ) x₀ g t ω ∂P := by
    calc (T : ℝ) * (ε ^ 4 / (64 * σ ^ 2 * β))
        = ∑ _ ∈ Finset.range T, (ε ^ 4 / (64 * σ ^ 2 * β)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range T,
            ∫ ω, nonconvexStepDrop f gradf d β ε (pickyNonconvexStepSize β ε σ) x₀ g t ω ∂P :=
          Finset.sum_le_sum hstep
  have hsum_le := sum_nonconvexStepDrop_integral_le ε hf hf_nonneg (d := d) hx₀_meas hx₀_L2
    hg_meas hg_L2 hF (pickyNonconvexStepSize β ε σ) T
  have hle : (T : ℝ) * (ε ^ 4 / (64 * σ ^ 2 * β)) ≤ F := hsum_ge.trans hsum_le
  have hσpos : 0 < σ := hε.trans hσε
  have hdiv : (T : ℝ) ≤ F / (ε ^ 4 / (64 * σ ^ 2 * β)) :=
    (le_div_iff₀ (by positivity)).mpr hle
  have heq : F / (ε ^ 4 / (64 * σ ^ 2 * β)) = 64 * β * F * (σ ^ 2 / ε ^ 4) := by
    field_simp [hε.ne', hσpos.ne', hβ.ne']
  linarith

/-- High-noise non-convex failure-horizon bound:
if `ε < σ`, `0 ≤ τ`, `f ≥ 0`, `f(x₀ ω) ≤ F`, and Picky SGD fails on `[0, T)` with probability at
least `1 / 2`, then `T ≤ 500 * β * F * (τ / ε ^ 2 + σ ^ 2 / ε ^ 4)`. -/
theorem high_noise_horizon_le [CompleteSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {β ε σ F τ : ℝ} {T : ℕ}
    (hβ : 0 < β) (hε : 0 < ε) (hσε : ε < σ) (hτ0 : 0 ≤ τ)
    {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad β f gradf)
    (hf_nonneg : ∀ x, 0 ≤ f x) {d : ℕ → ℕ} {x₀ : Ω → E} {g : ℕ → Ω → E}
    (hF : ∀ ω, f (x₀ ω) ≤ F)
    (hd_sum : (∑ t ∈ Finset.range T, (d t : ℝ)) = (T : ℝ) * τ)
    (hmodel : IsDelayedStochasticGrad P ℱ gradf d x₀
      (pickyNonconvexIter d β ε (pickyNonconvexStepSize β ε σ) x₀ g) g σ)
    (hfail : (1 / 2 : ℝ) ≤ P.real {ω | ∀ t < T,
      ε < ‖gradf (pickyNonconvexIter d β ε (pickyNonconvexStepSize β ε σ) x₀ g t ω)‖}) :
    (T : ℝ) ≤ 500 * β * F * (τ / ε ^ 2 + σ ^ 2 / ε ^ 4) := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have hF_nn : 0 ≤ F := (hf_nonneg (x₀ ω₀)).trans (hF ω₀)
  have hσpos : 0 < σ := hε.trans hσε
  rcases hτ0.eq_or_lt with rfl | hτ
  · have hd0 : (∑ t ∈ Finset.range T, (d t : ℝ)) = 0 := by simpa using hd_sum
    have hzero := high_noise_zero_delay_horizon_le hβ hε hσε hf hf_nonneg hF hd0 hmodel hfail
    have hnn : 0 ≤ β * F * (σ ^ 2 / ε ^ 4) := by positivity
    linarith [show 64 * β * F * (σ ^ 2 / ε ^ 4) = 64 * (β * F * (σ ^ 2 / ε ^ 4)) by ring,
      show 500 * β * F * (0 / ε ^ 2 + σ ^ 2 / ε ^ 4) = 500 * (β * F * (σ ^ 2 / ε ^ 4)) by ring]
  · obtain ⟨_, hx₀_meas, hx₀_L2, hg_meas, hg_L2, _, _⟩ := id hmodel
    have hsum_ge := improvements_tradeoff_sum_ge hβ hε hσε hτ hf hd_sum hmodel hfail
    have hsum_le := sum_nonconvexStepDrop_integral_le ε hf hf_nonneg (d := d) hx₀_meas hx₀_L2
      hg_meas hg_L2 hF (pickyNonconvexStepSize β ε σ) T
    have hle : ((T : ℝ) / (500 * β)) * min (ε ^ 2 / τ) (ε ^ 4 / σ ^ 2) ≤ F :=
      hsum_ge.trans hsum_le
    rcases le_total (ε ^ 2 / τ) (ε ^ 4 / σ ^ 2) with hmin | hmin
    · rw [min_eq_left hmin] at hle
      have h1 : (T : ℝ) ≤ 500 * β * F * (τ / ε ^ 2) := by
        have hmul : ((T : ℝ) * (ε ^ 2 / τ)) / (500 * β) ≤ F := by convert hle using 1; ring
        rw [div_le_iff₀ (by positivity)] at hmul
        have hdiv : (T : ℝ) ≤ F * (500 * β) / (ε ^ 2 / τ) :=
          (le_div_iff₀ (by positivity)).mpr hmul
        have heq : F * (500 * β) / (ε ^ 2 / τ) = 500 * β * F * (τ / ε ^ 2) := by
          field_simp [hε.ne', hτ.ne']
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left
        (by linarith [show 0 ≤ σ ^ 2 / ε ^ 4 by positivity]) (by positivity))
    · rw [min_eq_right hmin] at hle
      have h1 : (T : ℝ) ≤ 500 * β * F * (σ ^ 2 / ε ^ 4) := by
        have hmul : ((T : ℝ) * (ε ^ 4 / σ ^ 2)) / (500 * β) ≤ F := by convert hle using 1; ring
        rw [div_le_iff₀ (by positivity)] at hmul
        have hdiv : (T : ℝ) ≤ F * (500 * β) / (ε ^ 4 / σ ^ 2) :=
          (le_div_iff₀ (by positivity)).mpr hmul
        have heq : F * (500 * β) / (ε ^ 4 / σ ^ 2) = 500 * β * F * (σ ^ 2 / ε ^ 4) := by
          field_simp [hε.ne', hσpos.ne']
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left
        (by linarith [show 0 ≤ τ / ε ^ 2 by positivity]) (by positivity))

end HighNoiseRegime

section MainConvergence

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Main non-convex convergence theorem for Picky SGD:
if Picky SGD is initialized at `x₀` with `f(x₀ ω) ≤ F` on a nonnegative `β`-smooth function `f`
and run for `T ≥ 500 * β * F * (σ ^ 2 / ε ^ 4 + (τ + 1) / ε ^ 2)` steps (`T > 0`) with step size
`η = pickyNonconvexStepSize β ε σ` and average delay `τ = (1 / T) * ∑ t < T, d t`, then with
probability at least `1 / 2`, some iterate `x_t` (`t < T`) satisfies `‖gradf (x_t)‖ ≤ ε`. -/
theorem picky_sgd_nonconvex_convergence [CompleteSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {β ε σ F τ : ℝ} {T : ℕ}
    (hβ : 0 < β) (hε : 0 < ε) (hσ0 : 0 ≤ σ) (hT_pos : 0 < T)
    {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad β f gradf)
    (hf_nonneg : ∀ x, 0 ≤ f x) {d : ℕ → ℕ} {x₀ : Ω → E} {g : ℕ → Ω → E}
    (hF : ∀ ω, f (x₀ ω) ≤ F)
    (hd_sum : (∑ t ∈ Finset.range T, (d t : ℝ)) = (T : ℝ) * τ)
    (hT_bound : 500 * β * F * (σ ^ 2 / ε ^ 4 + (τ + 1) / ε ^ 2) ≤ (T : ℝ))
    (hmodel : IsDelayedStochasticGrad P ℱ gradf d x₀
      (pickyNonconvexIter d β ε (pickyNonconvexStepSize β ε σ) x₀ g) g σ) :
    (1 / 2 : ℝ) ≤ P.real {ω | ∃ t < T,
      ‖gradf (pickyNonconvexIter d β ε (pickyNonconvexStepSize β ε σ) x₀ g t ω)‖ ≤ ε} := by
  set η := pickyNonconvexStepSize β ε σ
  set xOrig := pickyNonconvexIter d β ε η x₀ g
  obtain ⟨_, hx₀_meas, _, hg_meas, _, _, _⟩ := id hmodel
  have hτ0 : 0 ≤ τ := by
    have hsum_nn : (0 : ℝ) ≤ ∑ t ∈ Finset.range T, (d t : ℝ) :=
      Finset.sum_nonneg fun t _ ↦ Nat.cast_nonneg (d t)
    have hT_r : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
    nlinarith
  have hF_nn : 0 ≤ F := by
    obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
    exact (hf_nonneg (x₀ ω₀)).trans (hF ω₀)
  let S_succ : Set Ω := {ω | ∃ t < T, ‖gradf (xOrig t ω)‖ ≤ ε}
  let S_fail : Set Ω := {ω | ∀ t < T, ε < ‖gradf (xOrig t ω)‖}
  have hS_fail_compl : S_fail = S_succᶜ := by
    ext ω; simp [S_succ, S_fail]
  have hS_succ_meas : MeasurableSet S_succ :=
    measurableSet_iterSuccess hf.continuous_grad d β ε η hx₀_meas hg_meas T
  by_contra hlt
  rw [not_le] at hlt
  have hfail : (1 / 2 : ℝ) ≤ P.real S_fail := by
    rw [hS_fail_compl, measureReal_compl hS_succ_meas, probReal_univ]
    linarith
  by_cases hσε : σ ≤ ε
  · have hno := no_noise_horizon_le hβ hε hσ0 hσε hτ0 hf hf_nonneg hF hd_sum hmodel hfail
    rcases hF_nn.eq_or_lt with rfl | hF_pos
    · have hT_r : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
      simp only [mul_zero, zero_mul, zero_div] at hno
      linarith
    · have hstrict : 128 * β * F * (τ + 1) / ε ^ 2 <
          500 * β * F * (σ ^ 2 / ε ^ 4 + (τ + 1) / ε ^ 2) := by
        have h1 : 128 * β * F * (τ + 1) / ε ^ 2 < 500 * β * F * ((τ + 1) / ε ^ 2) := by
          have hpos : 0 < β * F * (τ + 1) / ε ^ 2 := by positivity
          linarith [show 128 * β * F * (τ + 1) / ε ^ 2 = 128 * (β * F * (τ + 1) / ε ^ 2)
              by ring,
            show 500 * β * F * ((τ + 1) / ε ^ 2) = 500 * (β * F * (τ + 1) / ε ^ 2) by ring]
        have h2 : 500 * β * F * ((τ + 1) / ε ^ 2) ≤
            500 * β * F * (σ ^ 2 / ε ^ 4 + (τ + 1) / ε ^ 2) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
        exact h1.trans_le h2
      linarith
  · rw [not_le] at hσε
    have hhi := high_noise_horizon_le hβ hε hσε hτ0 hf hf_nonneg hF hd_sum hmodel hfail
    rcases hF_nn.eq_or_lt with rfl | hF_pos
    · have hT_r : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
      simp only [mul_zero, zero_mul] at hhi
      linarith
    · have hstrict : 500 * β * F * (τ / ε ^ 2 + σ ^ 2 / ε ^ 4) <
          500 * β * F * (σ ^ 2 / ε ^ 4 + (τ + 1) / ε ^ 2) := by
        refine mul_lt_mul_of_pos_left ?_ (by positivity)
        have h1 : τ / ε ^ 2 < (τ + 1) / ε ^ 2 :=
          div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos hε)
        linarith
      linarith

private lemma pickyNonconvexIter_comp {Ω' : Type*}
    (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E) (π : Ω' → Ω) (t : ℕ) (ω' : Ω') :
    pickyNonconvexIter d β ε η (fun a ↦ x₀ (π a)) (fun s a ↦ g s (π a)) t ω' =
      pickyNonconvexIter d β ε η x₀ g t (π ω') := by
  induction t using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp [pickyNonconvexIter_zero]
    | succ m =>
      simp only [pickyNonconvexIter_succ]
      rw [ih m (Nat.lt_succ_self m), ih (m - d m) (Nat.lt_succ_of_le (Nat.sub_le m (d m)))]

private lemma prob_exists_pi_ge_one_sub_pow {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Set Ω} (hS_meas : MeasurableSet S) (hS_prob : (1 / 2 : ℝ) ≤ P.real S) (m : ℕ) :
    1 - (1 / 2 : ℝ) ^ m ≤
      (Measure.pi (fun _ : Fin m ↦ P)).real {ωs : Fin m → Ω | ∃ j : Fin m, ωs j ∈ S} := by
  let P_m : Measure (Fin m → Ω) := Measure.pi (fun _ : Fin m ↦ P)
  let E_all : Set (Fin m → Ω) := Set.univ.pi (fun _ : Fin m ↦ Sᶜ)
  let E_ex : Set (Fin m → Ω) := {ωs : Fin m → Ω | ∃ j : Fin m, ωs j ∈ S}
  have hE_eq : E_ex = E_allᶜ := by
    ext ωs
    simp [E_ex, E_all]
  have hE_all_meas : MeasurableSet E_all := MeasurableSet.univ_pi fun _ ↦ hS_meas.compl
  have hpi : P_m E_all = (P Sᶜ) ^ m := by
    simp [P_m, E_all, Measure.pi_pi]
  have hPm_real : P_m.real E_all = (P.real Sᶜ) ^ m := by
    rw [measureReal_def, hpi, ENNReal.toReal_pow, ← measureReal_def]
  have hSc_le : P.real Sᶜ ≤ 1 / 2 := by
    rw [measureReal_compl hS_meas, probReal_univ]
    linarith
  have hpow_le : P_m.real E_all ≤ (1 / 2 : ℝ) ^ m := by
    rw [hPm_real]
    exact pow_le_pow_left₀ measureReal_nonneg hSc_le m
  change 1 - (1 / 2 : ℝ) ^ m ≤ P_m.real E_ex
  rw [hE_eq, measureReal_compl hE_all_meas, probReal_univ]
  linarith

/-- High-probability amplification via `m` independent repetitions of Picky SGD:
running `m` independent copies of Picky SGD on the product space `Fin m → Ω` under `Measure.pi`
achieves an `ε`-stationary point in at least one copy with probability at least `1 - (1/2)^m`. -/
theorem picky_sgd_nonconvex_high_prob [CompleteSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {β ε σ F τ : ℝ} {T : ℕ}
    (hβ : 0 < β) (hε : 0 < ε) (hσ0 : 0 ≤ σ) (hT_pos : 0 < T)
    {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad β f gradf)
    (hf_nonneg : ∀ x, 0 ≤ f x) {d : ℕ → ℕ} {x₀ : Ω → E} {g : ℕ → Ω → E}
    (hF : ∀ ω, f (x₀ ω) ≤ F)
    (hd_sum : (∑ t ∈ Finset.range T, (d t : ℝ)) = (T : ℝ) * τ)
    (hT_bound : 500 * β * F * (σ ^ 2 / ε ^ 4 + (τ + 1) / ε ^ 2) ≤ (T : ℝ))
    (hmodel : IsDelayedStochasticGrad P ℱ gradf d x₀
      (pickyNonconvexIter d β ε (pickyNonconvexStepSize β ε σ) x₀ g) g σ)
    (m : ℕ) :
    1 - (1 / 2 : ℝ) ^ m ≤ (Measure.pi (fun _ : Fin m ↦ P)).real {ωs : Fin m → Ω |
      ∃ (j : Fin m) (t : ℕ), t < T ∧
        ‖gradf (pickyNonconvexIter d β ε (pickyNonconvexStepSize β ε σ)
          (fun a ↦ x₀ (a j)) (fun s a ↦ g s (a j)) t ωs)‖ ≤ ε} := by
  set η := pickyNonconvexStepSize β ε σ
  obtain ⟨_, hx₀_meas, _, hg_meas, _, _, _⟩ := id hmodel
  have hsingle := picky_sgd_nonconvex_convergence hβ hε hσ0 hT_pos hf hf_nonneg hF hd_sum hT_bound
    hmodel
  let S : Set Ω := {ω | ∃ t < T, ‖gradf (pickyNonconvexIter d β ε η x₀ g t ω)‖ ≤ ε}
  have hS_meas : MeasurableSet S :=
    measurableSet_iterSuccess hf.continuous_grad d β ε η hx₀_meas hg_meas T
  have hamp := prob_exists_pi_ge_one_sub_pow hS_meas hsingle m
  have hev_eq : {ωs : Fin m → Ω | ∃ (j : Fin m) (t : ℕ), t < T ∧
        ‖gradf (pickyNonconvexIter d β ε η (fun a ↦ x₀ (a j)) (fun s a ↦ g s (a j)) t ωs)‖ ≤ ε} =
      {ωs : Fin m → Ω | ∃ j : Fin m, ωs j ∈ S} := by
    ext ωs
    simp only [S]
    refine exists_congr fun j ↦ exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
    rw [pickyNonconvexIter_comp d β ε η x₀ g (fun a ↦ a j) t ωs]
  rwa [hev_eq]

/-- Target-confidence amplification (`1 - δ` form) for non-convex Picky SGD:
for any confidence level `0 < δ`, taking `m` independent repetitions with
`Real.log (1 / δ) / Real.log 2 ≤ m` guarantees success probability at least `1 - δ`. -/
theorem picky_sgd_nonconvex_high_prob_delta [CompleteSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {β ε σ F τ δ : ℝ} {T m : ℕ}
    (hβ : 0 < β) (hε : 0 < ε) (hσ0 : 0 ≤ σ) (hT_pos : 0 < T) (hδ : 0 < δ)
    {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad β f gradf)
    (hf_nonneg : ∀ x, 0 ≤ f x) {d : ℕ → ℕ} {x₀ : Ω → E} {g : ℕ → Ω → E}
    (hF : ∀ ω, f (x₀ ω) ≤ F)
    (hd_sum : (∑ t ∈ Finset.range T, (d t : ℝ)) = (T : ℝ) * τ)
    (hT_bound : 500 * β * F * (σ ^ 2 / ε ^ 4 + (τ + 1) / ε ^ 2) ≤ (T : ℝ))
    (hmodel : IsDelayedStochasticGrad P ℱ gradf d x₀
      (pickyNonconvexIter d β ε (pickyNonconvexStepSize β ε σ) x₀ g) g σ)
    (hm : Real.log (1 / δ) / Real.log 2 ≤ (m : ℝ)) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m ↦ P)).real {ωs : Fin m → Ω |
      ∃ (j : Fin m) (t : ℕ), t < T ∧
        ‖gradf (pickyNonconvexIter d β ε (pickyNonconvexStepSize β ε σ)
          (fun a ↦ x₀ (a j)) (fun s a ↦ g s (a j)) t ωs)‖ ≤ ε} := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_le : Real.log (1 / δ) ≤ Real.log ((2 : ℝ) ^ m) := by
    rw [Real.log_pow]
    exact (div_le_iff₀ hlog2).mp hm
  have hpow_ge : 1 / δ ≤ (2 : ℝ) ^ m :=
    (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le
  have hpow_le : (1 / 2 : ℝ) ^ m ≤ δ := by
    have hinv : ((2 : ℝ) ^ m)⁻¹ ≤ (1 / δ)⁻¹ :=
      inv_anti₀ (by positivity) hpow_ge
    simpa [one_div, inv_pow] using hinv
  have hbase := picky_sgd_nonconvex_high_prob hβ hε hσ0 hT_pos hf hf_nonneg hF hd_sum hT_bound
    hmodel m
  linarith

end MainConvergence

end Papers.arxiv_2106_11879
