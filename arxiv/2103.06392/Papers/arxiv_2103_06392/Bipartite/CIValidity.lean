/-
Copyright (c) 2026 Jeffrey Arnold. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Arnold
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Harshaw, Fredrik Sävje, David
   Eisenstat, Vahab Mirrokni, Jean Pouget-Abadie, "Design and Analysis of Bipartite Experiments
   under a Linear Exposure-Response Model", arXiv:2103.06392 (v3),
   https://arxiv.org/abs/2103.06392. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_06392.Bipartite.VarConsistency
public import Papers.arxiv_2103_06392.Causalean.Experimentation.DesignBased.WaldCoverage

/-
Cor 5.4 (asymptotic validity of the Wald interval), corrected hypotheses.

The interval is `τ̂ ± z √V̂` with `Φ(z) = 1 − α/2`, `V̂` the estimator of
`VarConsistency` (`BipSeq.vhat`:
§5.1's zero-rule estimator with App. B.1's closed-form coefficients). `√` is `Real.sqrt`, which
is `0` on negative inputs, so the interval is always defined (the paper leaves negative `V̂`
undefined).

`ci_valid`: under the hypotheses of Thm 4.3 (`erl_clt`) and Thm 5.3 (`varHat_consistent`),
`Pr[τ ∈ τ̂ ± z √V̂] → 1 − α` (exact limit, as printed).
- Lower bound: `conservative_wald_liminf_of_feasible_studentized_cdf` (Causalean), fed by
  `erl_clt` and `Pr[V̂ < (1−η) Var τ̂] → 0`, which follows from `n V̂ − n Var τ̂ → 0` in
  probability and the variance floor `n Var τ̂ ≥ c`.
- Upper bound (`ci_limsup`): `Pr[V̂ > (1+η) Var τ̂] → 0` likewise, so coverage is eventually at
  most `2Φ(z√(1+η)) − 1 + o(1)`; let `η → 0`.

**Corrections to the printed hypotheses.**
1. The printed growth condition `d_out⁴ d_div¹⁰ = o(n)` has the degrees transposed relative to
   Thm 4.3 (`d_div⁴ d_out¹⁰ = o(n)`), which the proof invokes; we assume Thm 4.3's condition.
   (It implies Thm 5.3's `d_div³ d_out⁷ = o(n)`; the transposed one implies neither.)
2. `Δ = ω(n^{-1/2})` is replaced by Thm 5.3's corrected condition `d_div³ d_out³/(Δ² n) → 0`
   (see `VarConsistency`).
3. Assumption 3 (`n Var τ̂ ≥ c > 0`) is used, as the printed "Assumptions 1–4" includes it.
-/

public section

namespace Papers.arxiv_2103_06392

open scoped BigOperators Topology
open Finset Filter
open Causalean.Experimentation.DesignBased
open ProbabilityTheory (stdNormalCDF stdNormalCDF_neg continuous_stdNormalCDF)

namespace Bipartite

section Asymptotic

variable {O D C : ℕ → Type*} [∀ n, Fintype (O n)] [∀ n, DecidableEq (O n)]
  [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)] [∀ n, Fintype (C n)] [∀ n, DecidableEq (C n)]

omit [(n : ℕ) → DecidableEq (O n)] in
/-- `d_div³ d_out⁷ / n ≤ d_div⁴ d_out¹⁰ / n` when there are outcome units (degrees are then at least
one). -/
lemma growth_mono (S : BipSeq O D C) (dD dO : ℕ → ℕ) (hD : ∀ n j, (S.G n).divdeg j ≤ dD n)
    (hO : ∀ n i, (S.G n).outdeg i ≤ dO n) (n : ℕ) (hn : 0 < Fintype.card (O n)) :
    (dD n : ℝ) ^ 3 * (dO n : ℝ) ^ 7 / Fintype.card (O n) ≤
      (dD n : ℝ) ^ 4 * (dO n : ℝ) ^ 10 / Fintype.card (O n) := by
  classical
  obtain ⟨i⟩ := Fintype.card_pos_iff.1 hn
  have h2 : (1 : ℝ) ≤ dO n := by exact_mod_cast (S.G n).one_le_outdeg i |>.trans (hO n i)
  obtain ⟨j, hj⟩ := (S.G n).one_le_divdeg i
  have h1 : (1 : ℝ) ≤ dD n := by exact_mod_cast hj.trans (hD n j)
  have : (dD n : ℝ) ^ 3 ≤ (dD n : ℝ) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
  have : (dO n : ℝ) ^ 7 ≤ (dO n : ℝ) ^ 10 := pow_le_pow_right₀ h2 (by norm_num)
  gcongr

/-- The consistent variance estimator undershoots or overshoots `(1 ∓ η) Var τ̂` with vanishing
probability, given the floor `n Var τ̂ ≥ c`. -/
lemma vhat_ratio (S : BipSeq O D C) (c : ℝ) (hc : 0 < c)
    (hfloor : ∀ n, c ≤ (Fintype.card (O n) : ℝ) * S.V n)
    (hcons : FiniteDesign.TendstoInProb (fun n => S.P n)
      (fun n z => (Fintype.card (O n) : ℝ) * S.vhat n z)
      (fun n => (Fintype.card (O n) : ℝ) * S.V n))
    (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n => (S.P n).Pr (fun z => S.vhat n z < (1 - η) * S.V n)) atTop (𝓝 0) ∧
    Tendsto (fun n => (S.P n).Pr (fun z => (1 + η) * S.V n < S.vhat n z)) atTop (𝓝 0) := by
  classical
  have hnn : ∀ n, (0 : ℝ) < Fintype.card (O n) := by
    intro n
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card (O n))).lt_or_eq with h | h
    · exact h
    · have := hfloor n; rw [← h, zero_mul] at this; linarith
  have h := hcons (η * c) (mul_pos hη hc)
  constructor
  · refine squeeze_zero (fun n => (S.P n).Pr_nonneg _) (fun n => ?_) h
    refine (S.P n).Pr_mono _ _ fun z hz => ?_
    have := mul_lt_mul_of_pos_left hz (hnn n)
    have hf := hfloor n
    rw [abs_sub_comm, le_abs]
    left
    nlinarith
  · refine squeeze_zero (fun n => (S.P n).Pr_nonneg _) (fun n => ?_) h
    refine (S.P n).Pr_mono _ _ fun z hz => ?_
    have := mul_lt_mul_of_pos_left hz (hnn n)
    have hf := hfloor n
    rw [le_abs]
    left
    nlinarith

/-- **Coverage upper bound.** If the studentized ERL statistic is asymptotically standard normal
and `Pr[V̂ > (1+η) Var τ̂] → 0` for every `η > 0`, the Wald interval's coverage has limsup at most
`1 − α`, in the form: for every `a > 1 − α`, coverage is eventually below `a`. -/
lemma ci_eventually_lt (S : BipSeq O D C) (hVpos : ∀ n, 0 < S.V n)
    (hclt : ∀ t, Tendsto (fun n => (S.P n).Pr
      (fun z => (S.est n z - S.tau n) / Real.sqrt (S.V n) ≤ t)) atTop (𝓝 (stdNormalCDF t)))
    (hover : ∀ η : ℝ, 0 < η →
      Tendsto (fun n => (S.P n).Pr (fun z => (1 + η) * S.V n < S.vhat n z)) atTop (𝓝 0))
    (α z : ℝ) (hz0 : 0 ≤ z) (hz : stdNormalCDF z = 1 - α / 2) (a : ℝ) (ha : 1 - α < a) :
    ∀ᶠ n in atTop, (S.P n).Pr
      (fun ω => |S.tau n - S.est n ω| ≤ z * Real.sqrt (S.vhat n ω)) < a := by
  classical
  -- Choose `η > 0` with `2Φ(z√(1+η)) − 1 < a`.
  set g : ℝ → ℝ := fun η => 2 * stdNormalCDF (z * Real.sqrt (1 + η)) - 1 with hg
  have hgc : Tendsto (fun k : ℕ => g (1 / (k + 1))) atTop (𝓝 (1 - α)) := by
    have hseq : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hcont : Continuous g := by
      simp only [hg]
      exact ((continuous_const.mul (continuous_stdNormalCDF.comp
        (continuous_const.mul (Real.continuous_sqrt.comp
          (continuous_const.add continuous_id)))))).sub continuous_const
    have := (hcont.tendsto 0).comp hseq
    have h0 : g 0 = 1 - α := by simp only [hg, add_zero, Real.sqrt_one, mul_one, hz]; ring
    rwa [h0] at this
  obtain ⟨k, hk⟩ := (hgc.eventually (gt_mem_nhds ha)).exists
  set η : ℝ := 1 / (k + 1) with hη
  have hη0 : 0 < η := by positivity
  set c' : ℝ := z * Real.sqrt (1 + η) with hc'
  have hc'0 : 0 ≤ c' := mul_nonneg hz0 (Real.sqrt_nonneg _)
  have hband := finiteDesign_symmetricBand_tendsto (fun n => S.P n)
    (fun n ω => (S.est n ω - S.tau n) / Real.sqrt (S.V n)) stdNormalCDF hclt
    continuous_stdNormalCDF c' hc'0
  have hlim := hband.add (hover η hη0)
  rw [add_zero, stdNormalCDF_neg,
    show stdNormalCDF c' - (1 - stdNormalCDF c') = g η by simp only [hg, hc']; ring] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hk)] with n hn
  refine lt_of_le_of_lt ?_ hn
  refine le_trans ((S.P n).Pr_mono _
    (fun ω => (-c' ≤ (S.est n ω - S.tau n) / Real.sqrt (S.V n) ∧
      (S.est n ω - S.tau n) / Real.sqrt (S.V n) ≤ c') ∨ (1 + η) * S.V n < S.vhat n ω) ?_)
    (FiniteDesign.Pr_or_le (S.P n) _ _)
  intro ω hω
  by_cases hbad : (1 + η) * S.V n < S.vhat n ω
  · exact Or.inr hbad
  left
  push Not at hbad
  have hsV : 0 < Real.sqrt (S.V n) := Real.sqrt_pos.2 (hVpos n)
  have hle : |S.est n ω - S.tau n| ≤ c' * Real.sqrt (S.V n) := by
    rw [abs_sub_comm]
    refine hω.trans ?_
    rw [hc', mul_assoc, ← Real.sqrt_mul (by linarith)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbad) hz0
  have : |(S.est n ω - S.tau n) / Real.sqrt (S.V n)| ≤ c' := by
    rw [abs_div, abs_of_pos hsV, div_le_iff₀ hsV]; exact hle
  exact abs_le.1 this

/-- **Cor 5.4, with the variance floor at every `n`.** See `ci_valid`. -/
theorem ci_valid_of_forall (S : BipSeq O D C)
    (q : ℝ) (hq : 0 < q) (hpq : ∀ n, q ≤ S.p n * (1 - S.p n))
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ n k z, |S.Y n k z| ≤ M)
    (κ : ℕ) (hκ : ∀ n c, (univ.filter fun j => S.clus n j = c).card ≤ κ)
    (dD dO : ℕ → ℕ) (hD : ∀ n j, (S.G n).divdeg j ≤ dD n)
    (hO : ∀ n i, (S.G n).outdeg i ≤ dO n)
    (c : ℝ) (hc : 0 < c) (hfloor : ∀ n, c ≤ (Fintype.card (O n) : ℝ) * S.V n)
    (hgrowth : Tendsto (fun n => ((dD n : ℝ) ^ 4 * (dO n : ℝ) ^ 10) / (Fintype.card (O n) : ℝ))
      atTop (𝓝 0))
    (Δ : ℕ → ℝ) (hΔ : ∀ n, 0 < Δ n) (hΔdiag : ∀ n i, Δ n ≤ detDiag (S.P n) (S.X n) i)
    (hΔoff : ∀ n i j, i ≠ j → (S.P n).Cov (S.X n i) (S.X n j) ≠ 0 →
      Δ n ≤ detSigma (S.P n) (S.X n) i j)
    (hΔgrowth : Tendsto (fun n => (dD n : ℝ) ^ 3 * (dO n : ℝ) ^ 3 /
      (Δ n ^ 2 * Fintype.card (O n))) atTop (𝓝 0))
    (α z : ℝ) (hz0 : 0 ≤ z) (hz : stdNormalCDF z = 1 - α / 2) :
    Tendsto (fun n => (S.P n).Pr
      (fun ω => |S.tau n - S.est n ω| ≤ z * Real.sqrt (S.vhat n ω))) atTop (𝓝 (1 - α)) := by
  classical
  have hVpos : ∀ n, 0 < S.V n := by
    intro n
    have hV0 : 0 ≤ S.V n := (S.P n).E_nonneg fun z => sq_nonneg _
    rcases hV0.lt_or_eq with h | h
    · exact h
    · have := hfloor n; rw [← h, mul_zero] at this; linarith
  have hclt : ∀ t, Tendsto (fun n => (S.P n).Pr
      (fun z => (S.est n z - S.tau n) / Real.sqrt (S.V n) ≤ t)) atTop (𝓝 (stdNormalCDF t)) :=
    fun t => erl_clt S q hq hpq M hM0 hM κ hκ dD dO hD hO c hc (Eventually.of_forall hfloor)
      hgrowth t
  have hn : ∀ n, 0 < Fintype.card (O n) := fun n => card_pos_of_floor S hc (hfloor n)
  have h1 : Tendsto (fun n => (dD n : ℝ) ^ 3 * (dO n : ℝ) ^ 7 / Fintype.card (O n))
      atTop (𝓝 0) :=
    squeeze_zero (fun n => by positivity) (fun n => growth_mono S dD dO hD hO n (hn n)) hgrowth
  have hcons := (varHat_consistent S q hq hpq M hM κ hκ dD dO hD hO Δ hΔ hΔdiag hΔoff
    (Eventually.of_forall hn) h1 hΔgrowth).2
  have hratio := vhat_ratio S c hc hfloor hcons
  -- Lower bound: Causalean's feasible Wald coverage theorem.
  have hlow : 1 - α ≤ liminf (fun n => (S.P n).Pr
      (fun ω => |S.tau n - S.est n ω| ≤ z * Real.sqrt (S.vhat n ω))) atTop := by
    have h := conservative_wald_liminf_of_feasible_studentized_cdf (fun n => S.P n)
      (fun n => S.est n) (fun n => S.tau n) (fun n => S.V n) (fun _ => 1)
      (fun n => S.vhat n) (fun _ => one_pos) hVpos (fun η hη => (hratio η hη).1) α z
      (fun t => by simpa only [Real.sqrt_one, one_mul] using hclt t) hz0 hz
    simpa only [div_one] using h
  have hbdd : IsBoundedUnder (· ≥ ·) atTop (fun n => (S.P n).Pr
      (fun ω => |S.tau n - S.est n ω| ≤ z * Real.sqrt (S.vhat n ω))) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => (S.P n).Pr_nonneg _)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · exact eventually_lt_of_lt_liminf (lt_of_lt_of_le ha hlow) hbdd
  · exact ci_eventually_lt S hVpos hclt (fun η hη => (hratio η hη).2) α z hz0 hz a ha

/-- **Cor 5.4 (asymptotic validity of the Wald interval), corrected hypotheses.** Under
[Assumptions 1–3](hyp:hq,hpq,hM0,hM,hκ,hc,hfloor), [the growth condition of Thm 4.3,
`d_div⁴ d_out¹⁰ = o(n)`](hyp:hgrowth) (the printed `d_out⁴ d_div¹⁰` is transposed),
[non-degenerate exposures with determinants at least `Δₙ > 0` on correlated
pairs](hyp:hΔ,hΔdiag,hΔoff)
and [`d_div³ d_out³/(Δ² n) → 0`](hyp:hΔgrowth) (in place of `Δ = ω(n^{-1/2})`), with
[`z ≥ 0`, `Φ(z) = 1 − α/2`](hyp:hz0,hz), [the coverage of `τ̂ ± z √V̂` tends to `1 − α`](goal). -/
theorem ci_valid (S : BipSeq O D C)
    (q : ℝ) (hq : 0 < q) (hpq : ∀ n, q ≤ S.p n * (1 - S.p n))
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ n k z, |S.Y n k z| ≤ M)
    (κ : ℕ) (hκ : ∀ n c, (univ.filter fun j => S.clus n j = c).card ≤ κ)
    (dD dO : ℕ → ℕ) (hD : ∀ n j, (S.G n).divdeg j ≤ dD n)
    (hO : ∀ n i, (S.G n).outdeg i ≤ dO n)
    (c : ℝ) (hc : 0 < c) (hfloor : ∀ᶠ n in atTop, c ≤ (Fintype.card (O n) : ℝ) * S.V n)
    (hgrowth : Tendsto (fun n => ((dD n : ℝ) ^ 4 * (dO n : ℝ) ^ 10) / (Fintype.card (O n) : ℝ))
      atTop (𝓝 0))
    (Δ : ℕ → ℝ) (hΔ : ∀ n, 0 < Δ n) (hΔdiag : ∀ n i, Δ n ≤ detDiag (S.P n) (S.X n) i)
    (hΔoff : ∀ n i j, i ≠ j → (S.P n).Cov (S.X n i) (S.X n j) ≠ 0 →
      Δ n ≤ detSigma (S.P n) (S.X n) i j)
    (hΔgrowth : Tendsto (fun n => (dD n : ℝ) ^ 3 * (dO n : ℝ) ^ 3 /
      (Δ n ^ 2 * Fintype.card (O n))) atTop (𝓝 0))
    (α z : ℝ) (hz0 : 0 ≤ z) (hz : stdNormalCDF z = 1 - α / 2) :
    Tendsto (fun n => (S.P n).Pr
      (fun ω => |S.tau n - S.est n ω| ≤ z * Real.sqrt (S.vhat n ω))) atTop (𝓝 (1 - α)) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hfloor
  have h := ci_valid_of_forall (S.shift N₀) q hq (fun n => hpq (n + N₀)) M hM0
    (fun n => hM (n + N₀)) κ (fun n => hκ (n + N₀)) (fun n => dD (n + N₀))
    (fun n => dO (n + N₀)) (fun n => hD (n + N₀)) (fun n => hO (n + N₀)) c hc
    (fun n => hN₀ (n + N₀) (by omega)) (hgrowth.comp (tendsto_add_atTop_nat N₀))
    (fun n => Δ (n + N₀)) (fun n => hΔ (n + N₀)) (fun n => hΔdiag (n + N₀))
    (fun n => hΔoff (n + N₀)) (hΔgrowth.comp (tendsto_add_atTop_nat N₀)) α z hz0 hz
  exact (tendsto_add_atTop_iff_nat N₀).1 h

end Asymptotic

end Bipartite

end Papers.arxiv_2103_06392
