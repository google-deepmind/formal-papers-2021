module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanlin Liu, Lifeng Lai, "Provably
   Efficient Black-Box Action Poisoning Attacks Against Reinforcement Learning",
   arXiv:2110.04471 (v2), https://arxiv.org/abs/2110.04471. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_04471.UCBHPropagation

import PaperLib.Probability.Martingale.ActiveAzuma
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Black-Box LCB-H Attack Against UCB-H (Repaired Theorem 3)

Formalizes step-level active-Azuma concentration and the repaired logarithmic attack cost and loss
guarantees against UCB-H (Theorem 3, `thm:LCBHonUCBH`) under standard Lean axioms for Guanlin Liu
and Lifeng Lai, *Provably Efficient Black-Box Action Poisoning Attacks Against Reinforcement
Learning* (`arXiv:2110.04471v2`).

## Main declarations

- `Papers.arxiv_2110_04471.IsLCBHAttack.ucb_attackCost_le_attackLoss`,
  `Papers.arxiv_2110_04471.IsLCBHAttack.measureReal_ucb_stepLoss_gt_le`,
  `Papers.arxiv_2110_04471.IsLCBHAttack.measureReal_ucb_attackLoss_gt_le`,
  `Papers.arxiv_2110_04471.IsLCBHAttack.measureReal_ucb_attackCost_gt_le`,
  `Papers.arxiv_2110_04471.IsLCBHAttack.measureReal_ucb_attackCost_le_and_attackLoss_le_ge`,
  `Papers.arxiv_2110_04471.IsLCBHAttack.measureReal_ucb_attackLoss_threeTerm_gt_le`:
  repaired Theorem 3 (`thm:LCBHonUCBH`) high-probability (`1 - 4 * p`) logarithmic cost and loss
  bounds against UCB-H (`401 * (c + 3)^2 * S * A * H^10 * ι / Δ_min^2` and its three-term form).

## Source correspondence

- `RL_action_attack_final.tex:426-433` (Theorem `\label{thm:LCBHonUCBH}`).
- `RL_action_attack_final.tex:901-1093` (Appendix `\label{all:LCBHonUCBH}`, Theorem 3 proof).

## Formalization Notes

In `RL_action_attack_final.tex:963, 971, 1037`, the proof asserts
`∑_{k=1}^K φ_{h, h'+1}^k = ∑_{k=1}^K φ_{h, h'}^k`, overlooking that the first visit (`t = 0`) to a
state-action pair contributes `∑_{i=1}^0 α_0^i = 0` rather than `1`; similarly line `1070` drops
the initial `H = 2, S, A` slack from `t = 0` visits and requires `2 ≤ c` from Lemma 4.
Using the exact mass-loss accounting `∑_k φ_{h, h+1}^k ≥ Loss_h(K) - S * A` (`UCBHPropagation`)
and the repaired Lemma 4 bounds (`ucbGoodEvent` with `2 ≤ c`), together with
`measureReal_activeSum_pos_ucb_lower_le` replacing the random-count Hoeffding bound at line `1054`,
yields the repaired explicit bound `attackLoss ≤ 401 * (c + 3)^2 * S * A * H^10 * ι / Δ_min^2`
with probability at least `1 - 4 * p`. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2110_04471

/-! ### Active-Azuma Step Concentration and Theorem 3 Closure -/

section Theorem3Proof

private lemma measureReal_ucb_activeAttack_step_le {Ω S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] [Nonempty S] {mΩ : MeasurableSpace Ω} {M : EpisodicMDP S A}
    {πDag : DetPolicy S A} (hπ : IsTargetPolicy M πDag) {p : ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {K : ℕ} {tr : EpisodicRollout Ω S A}
    (hatt : IsLCBHAttack M πDag p μ ℱ K tr) (hH : 0 < M.horizon) (hK : 0 < K)
    (hp : p ∈ Set.Ioo 0 1) {h : ℕ} (hh : h < M.horizon) :
    let H := M.horizon
    let ι := lcbIota (Fintype.card S) (Fintype.card A) K H p
    let L := stepLoss tr πDag K h
    μ.real {ω | 0 < L ω ∧
        ∑ k ∈ Finset.range K, stepAttackInd tr πDag k h ω ≤
          (1 / (H : ℝ)) * L ω - Real.sqrt ((1 / 2 : ℝ) * L ω * ι)} ≤
      p / (H : ℝ) := by
  classical
  intro H ι L
  let ℱ_h : Filtration ℕ mΩ :=
    { seq := fun k ↦ ℱ (agentIdx H k h)
      mono' := fun k₁ k₂ hk ↦ ℱ.mono (by simp only [agentIdx_def]; gcongr)
      le' := fun k ↦ ℱ.le _ }
  let Z : ℕ → Ω → ℝ := fun k ω ↦ stepNonTargetInd tr πDag k h ω
  let Y : ℕ → Ω → ℝ := fun k ω ↦ stepAttackInd tr πDag k h ω
  let D : ℕ → Ω → ℝ := fun k ω ↦ Y k ω - (1 / (H : ℝ)) * Z k ω
  let a : ℕ → Ω → ℝ := fun k ω ↦ -(1 / (H : ℝ)) * Z k ω
  let b : ℕ → Ω → ℝ := fun k ω ↦ (1 - 1 / (H : ℝ)) * Z k ω
  have hZ_meas : ∀ k < K, StronglyMeasurable[ℱ_h k] (Z k) := fun k hk ↦
    stronglyMeasurable_stepNonTargetInd hatt.exec πDag hk hh
  have hZ_bool : ∀ k < K, ∀ ω, Z k ω = 0 ∨ Z k ω = 1 := fun k _ ω ↦ by
    dsimp only [Z]; rw [stepNonTargetInd_def]; split_ifs <;> simp
  have hY_meas : ∀ k < K, StronglyMeasurable[ℱ_h (k + 1)] (Y k) := fun k hk ↦ by
    refine (stronglyMeasurable_stepAttackInd hatt.exec πDag hk hh).mono (ℱ.mono ?_)
    simp only [actIdx_def, agentIdx_def]
    have hH1 : 1 ≤ H := hH
    nlinarith
  have hD_meas : ∀ k < K, StronglyMeasurable[ℱ_h (k + 1)] (D k) := fun k hk ↦
    (hY_meas k hk).sub (((hZ_meas k hk).mono (ℱ_h.mono (Nat.le_succ k))).const_mul _)
  have hD_int : ∀ k < K, Integrable (D k) μ := fun k hk ↦ by
    refine Integrable.of_bound ((hD_meas k hk).mono (ℱ_h.le _)).aestronglyMeasurable 2
      (ae_of_all _ fun ω ↦ ?_)
    have hZ01 : Z k ω ∈ Set.Icc (0 : ℝ) 1 := by
      rcases hZ_bool k hk ω with h0 | h1
      · simp [h0]
      · simp [h1]
    have hY01 : Y k ω ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [Y]; rw [stepAttackInd_def]; split_ifs <;> norm_num
    have hH1 : 1 / (H : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hH)).mpr (by exact_mod_cast hH)⟩
    rw [Real.norm_eq_abs, abs_le]; dsimp only [D]
    exact ⟨by nlinarith [hZ01.1, hZ01.2, hY01.1, hH1.2],
      by nlinarith [hZ01.1, hZ01.2, hY01.2, hH1.1]⟩
  have hD_mean : ∀ k < K, μ[D k | ℱ_h k] =ᵐ[μ] 0 := fun k hk ↦ by
    have hY_int : Integrable (Y k) μ :=
      Integrable.of_bound ((hY_meas k hk).mono (ℱ_h.le _)).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          dsimp only [Y]; rw [Real.norm_eq_abs, stepAttackInd_def]; split_ifs <;> norm_num)
    have hZ_int : Integrable (fun ω ↦ (1 / (H : ℝ)) * Z k ω) μ :=
      (Integrable.of_bound ((hZ_meas k hk).mono (ℱ_h.le _)).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          rcases hZ_bool k hk ω with h0 | h1
          · simp [h0]
          · simp [h1])).const_mul _
    have hce_Z : μ[fun ω ↦ (1 / (H : ℝ)) * Z k ω | ℱ_h k] = fun ω ↦ (1 / (H : ℝ)) * Z k ω :=
      condExp_of_stronglyMeasurable (ℱ_h.le k) ((hZ_meas k hk).const_mul _) hZ_int
    have hce_Y := condExp_stepAttackInd hπ hatt hk hh
    filter_upwards [condExp_sub hY_int hZ_int (ℱ_h k), hce_Y] with ω hs hY
    change μ[Y k - fun ω ↦ (1 / (H : ℝ)) * Z k ω | ℱ_h k] ω = 0
    rw [hs, Pi.sub_apply, hce_Z]
    have hY' : μ[Y k | ℱ_h k] ω = (1 / (H : ℝ)) * Z k ω := hY
    rw [hY', sub_self]
  have hD_Icc : ∀ k < K, ∀ᵐ ω ∂μ, D k ω ∈ Set.Icc (a k ω) (b k ω) := fun k hk ↦
    ae_of_all _ fun ω ↦ by
      rcases hZ_bool k hk ω with hZ0 | hZ1
      · have hY0 : Y k ω = 0 := by
          dsimp only [Y]
          dsimp only [Z] at hZ0
          rw [stepNonTargetInd_def] at hZ0
          rw [stepAttackInd_def]
          have heq : tr.agentAct k h ω = πDag h (tr.state k h ω) := by
            by_contra hne; simp [hne] at hZ0
          simp [heq]
        simp [D, a, b, hZ0, hY0]
      · have hY01 : Y k ω ∈ Set.Icc (0 : ℝ) 1 := by
          dsimp only [Y]; rw [stepAttackInd_def]; split_ifs <;> norm_num
        dsimp only [D, a, b]; rw [hZ1]; exact ⟨by linarith [hY01.1], by linarith [hY01.2]⟩
  have hwidth : ∀ k < K, ∀ᵐ ω ∂μ, b k ω - a k ω ≤ Z k ω := fun _ _ ↦
    ae_of_all _ fun ω ↦ by dsimp only [a, b]; linarith
  let u : ℝ := (((K * H : ℕ) : ℝ) / p) ^ (1 / 4 : ℝ)
  have hKH_ge1 : (1 : ℝ) ≤ ((K * H : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hK hH
  have hu_ge1 : 1 ≤ u := Real.one_le_rpow (by rw [le_div_iff₀ hp.1]; linarith [hp.2]) (by norm_num)
  have htail := measureReal_activeSum_pos_ucb_lower_le (P := μ) (ℱ := ℱ_h) (𝒢 := ℱ_h)
    (fun _ ↦ le_rfl) (fun k ↦ ℱ_h.mono (Nat.le_succ k)) hZ_meas hZ_bool
    (fun k hk ↦ (hZ_meas k hk).const_mul _) (fun k hk ↦ (hZ_meas k hk).const_mul _)
    hD_meas hD_int hD_mean hD_Icc hwidth hu_ge1
  have hKHp_pos : 0 < ((K * H : ℕ) : ℝ) / p := div_pos (by positivity) hp.1
  have hu4 : (K : ℝ) / u ^ 4 = p / (H : ℝ) := by
    have hpow : u ^ 4 = ((K * H : ℕ) : ℝ) / p := by
      dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hKHp_pos.le]; norm_num
    rw [hpow, Nat.cast_mul]
    have hK_ne : (K : ℝ) ≠ 0 := by positivity
    have hH_ne : (H : ℝ) ≠ 0 := by positivity
    field_simp [hK_ne, hH_ne, hp.1.ne']
  have hlog_le : Real.log u ≤ ι / 4 := by
    have hS1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
    have hA2 : (2 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast hπ.two_le_card_act hH
    have hlogKH : Real.log (((K * H : ℕ) : ℝ) / p) ≤ ι := by
      dsimp only [ι]; rw [lcbIota_def]
      refine Real.log_le_log hKHp_pos ?_
      have hSA : (1 : ℝ) ≤ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by nlinarith
      rw [div_le_div_iff_of_pos_right hp.1]
      nlinarith [show 0 ≤ ((K * H : ℕ) : ℝ) by positivity]
    dsimp only [u]; rw [Real.log_rpow hKHp_pos]; linarith
  have hsub :
      {ω | 0 < L ω ∧
          ∑ k ∈ Finset.range K, stepAttackInd tr πDag k h ω ≤
            (1 / (H : ℝ)) * L ω - Real.sqrt ((1 / 2 : ℝ) * L ω * ι)} ⊆
        {ω | 0 < ∑ k ∈ Finset.range K, Z k ω ∧
          ∑ k ∈ Finset.range K, D k ω ≤
            -Real.sqrt (2 * (∑ k ∈ Finset.range K, Z k ω) * Real.log u)} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hL_eq : L ω = ∑ k ∈ Finset.range K, Z k ω := by
      dsimp only [L, Z]
      rw [stepLoss_def]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [stepNonTargetInd_def]
    have hD_eq : ∑ k ∈ Finset.range K, D k ω =
        ∑ k ∈ Finset.range K, Y k ω - (1 / (H : ℝ)) * L ω := by
      simp only [D, Finset.sum_sub_distrib, Finset.mul_sum, hL_eq]
    have hsqrt_le : Real.sqrt (2 * (∑ k ∈ Finset.range K, Z k ω) * Real.log u) ≤
        Real.sqrt ((1 / 2 : ℝ) * L ω * ι) := by
      rw [← hL_eq]
      refine Real.sqrt_le_sqrt ?_
      have hL_nn : 0 ≤ L ω := hω.1.le
      nlinarith [hlog_le]
    refine ⟨hL_eq ▸ hω.1, ?_⟩
    rw [hD_eq]
    linarith [hω.2, hsqrt_le]
  exact (measureReal_mono hsub).trans (htail.trans_eq hu4)

private lemma thm3_stepLoss_quadratic_close {c H' S' A' ι Δ L logU : ℝ}
    (hH1 : 1 ≤ H') (hS1 : 1 ≤ S') (hA2 : 2 ≤ A') (hc : 2 ≤ c)
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hι : 1 < ι) (hL_nn : 0 ≤ L) (hlogU : logU ≤ ι)
    (hineq : Δ * ((1 / H' ^ 2) * L - (1 + 1 / H') * Real.sqrt ((1 / 2 : ℝ) * L * logU) -
          S' * A') ≤
        9 * S' * A' * H' ^ 2 +
          (6 * (c + 1) * H' ^ 2 * Real.sqrt (3 * H') + 18 * H' ^ 2 * Real.sqrt 6) *
            Real.sqrt (S' * A' * ι * L)) :
    L ≤ 401 * (c + 3) ^ 2 * S' * A' * H' ^ 9 * ι / Δ ^ 2 := by
  have hSA2 : 2 ≤ S' * A' := by
    calc (2 : ℝ) = 1 * 2 := by norm_num
      _ ≤ S' * A' := mul_le_mul hS1 hA2 (by norm_num) (by linarith only [hS1])
  have hH_pos : 0 < H' := by positivity
  have hι_nn : 0 ≤ ι := by linarith
  have hL_le1 : Real.sqrt ((1 / 2 : ℝ) * L * logU) ≤ Real.sqrt (L * ι) := by
    refine Real.sqrt_le_sqrt ?_
    rcases le_total 0 logU with hlu | hlu
    · calc (1 / 2 : ℝ) * L * logU ≤ 1 * L * logU := by
            gcongr; norm_num
        _ = L * logU := by ring
        _ ≤ L * ι := mul_le_mul_of_nonneg_left hlogU hL_nn
    · calc (1 / 2 : ℝ) * L * logU ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hlu
        _ ≤ L * ι := mul_nonneg hL_nn hι_nn
  have h1H : 1 + 1 / H' ≤ 2 := by
    have : 1 / H' ≤ 1 := (div_le_one hH_pos).mpr hH1
    linarith
  have hterm1 : (1 + 1 / H') * Real.sqrt ((1 / 2 : ℝ) * L * logU) ≤ 2 * Real.sqrt (L * ι) :=
    mul_le_mul h1H hL_le1 (Real.sqrt_nonneg _) zero_le_two
  have hmul := mul_le_mul_of_nonneg_left hineq (show 0 ≤ H' ^ 2 / Δ by positivity)
  have hL_bound : L ≤ (S' * A' * H' ^ 2 + 9 * S' * A' * H' ^ 4 / Δ) +
      ((H' ^ 2 / Δ) * (2 * Δ * Real.sqrt (L * ι)) +
        (H' ^ 2 / Δ) * ((6 * (c + 1) * H' ^ 2 * Real.sqrt (3 * H') +
          18 * H' ^ 2 * Real.sqrt 6) * Real.sqrt (S' * A' * ι * L))) := by
    have hexp : (H' ^ 2 / Δ) * (Δ * ((1 / H' ^ 2) * L -
        (1 + 1 / H') * Real.sqrt ((1 / 2 : ℝ) * L * logU) - S' * A')) =
        L - H' ^ 2 * ((1 + 1 / H') * Real.sqrt ((1 / 2 : ℝ) * L * logU)) - S' * A' * H' ^ 2 := by
      field_simp [hH_pos.ne', hΔ.ne']
    have hlin1 : H' ^ 2 * ((1 + 1 / H') * Real.sqrt ((1 / 2 : ℝ) * L * logU)) ≤
        (H' ^ 2 / Δ) * (2 * Δ * Real.sqrt (L * ι)) := by
      have hrew : (H' ^ 2 / Δ) * (2 * Δ * Real.sqrt (L * ι)) =
          H' ^ 2 * (2 * Real.sqrt (L * ι)) := by
        field_simp [hΔ.ne']
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hterm1 (sq_nonneg H')
    have hrhs1 : (H' ^ 2 / Δ) * (9 * S' * A' * H' ^ 2) = 9 * S' * A' * H' ^ 4 / Δ := by ring
    linarith
  have hH2_H4 : H' ^ 2 ≤ H' ^ 4 := by
    have hsq1 : 1 ≤ H' ^ 2 := one_le_pow₀ hH1
    calc H' ^ 2 = H' ^ 2 * 1 := (mul_one _).symm
      _ ≤ H' ^ 2 * H' ^ 2 := mul_le_mul_of_nonneg_left hsq1 (by positivity)
      _ = H' ^ 4 := by ring
  have hH2_H9 : H' ^ 2 ≤ H' ^ 4 * Real.sqrt H' := by
    have : 1 ≤ Real.sqrt H' := Real.one_le_sqrt.mpr hH1
    calc H' ^ 2 ≤ H' ^ 4 := hH2_H4
      _ = H' ^ 4 * 1 := (mul_one _).symm
      _ ≤ H' ^ 4 * Real.sqrt H' := mul_le_mul_of_nonneg_left this (by positivity)
  have hC0 : S' * A' * H' ^ 2 + 9 * S' * A' * H' ^ 4 / Δ ≤ 10 * S' * A' * H' ^ 4 / Δ := by
    have h1 : S' * A' * H' ^ 2 ≤ S' * A' * H' ^ 4 / Δ := by
      have hdiv : 1 ≤ 1 / Δ := (one_le_div hΔ).mpr hΔ1
      have hSA_pow : S' * A' * H' ^ 2 ≤ S' * A' * H' ^ 4 := by gcongr
      calc S' * A' * H' ^ 2 ≤ S' * A' * H' ^ 4 := hSA_pow
        _ = (S' * A' * H' ^ 4) * 1 := (mul_one _).symm
        _ ≤ (S' * A' * H' ^ 4) * (1 / Δ) := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = S' * A' * H' ^ 4 / Δ := by ring
    calc S' * A' * H' ^ 2 + 9 * S' * A' * H' ^ 4 / Δ
        ≤ S' * A' * H' ^ 4 / Δ + 9 * S' * A' * H' ^ 4 / Δ := add_le_add h1 le_rfl
      _ = 10 * S' * A' * H' ^ 4 / Δ := by ring
  have hrt3 : Real.sqrt 3 ≤ 2 := by
    calc Real.sqrt 3 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrt6 : Real.sqrt 6 ≤ 5 / 2 := by
    calc Real.sqrt 6 ≤ Real.sqrt (25 / 4) := Real.sqrt_le_sqrt (by norm_num)
      _ = 5 / 2 := by rw [show (25 / 4 : ℝ) = (5 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrt3H : Real.sqrt (3 * H') ≤ 2 * Real.sqrt H' := by
    rw [Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right hrt3 (Real.sqrt_nonneg _)
  have h1_rtH : 1 ≤ Real.sqrt H' := Real.one_le_sqrt.mpr hH1
  have hrt_Lι : Real.sqrt (L * ι) ≤ Real.sqrt (S' * A' * ι * L) := by
    refine Real.sqrt_le_sqrt ?_
    calc L * ι = 1 * (ι * L) := by ring
      _ ≤ (S' * A') * (ι * L) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hι_nn hL_nn)
      _ = S' * A' * ι * L := by ring
  have hlin_t1 : (H' ^ 2 / Δ) * (2 * Δ * Real.sqrt (L * ι)) ≤
      2 * H' ^ 4 * Real.sqrt H' * Real.sqrt (S' * A' * ι * L) / Δ := by
    have hrew : (H' ^ 2 / Δ) * (2 * Δ * Real.sqrt (L * ι)) = 2 * H' ^ 2 * Real.sqrt (L * ι) := by
      field_simp [hΔ.ne']
    have hdiv : 1 ≤ 1 / Δ := (one_le_div hΔ).mpr hΔ1
    rw [hrew]
    calc 2 * H' ^ 2 * Real.sqrt (L * ι)
        ≤ 2 * (H' ^ 4 * Real.sqrt H') * Real.sqrt (S' * A' * ι * L) := by gcongr
      _ = (2 * H' ^ 4 * Real.sqrt H' * Real.sqrt (S' * A' * ι * L)) * 1 := by ring
      _ ≤ (2 * H' ^ 4 * Real.sqrt H' * Real.sqrt (S' * A' * ι * L)) * (1 / Δ) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = 2 * H' ^ 4 * Real.sqrt H' * Real.sqrt (S' * A' * ι * L) / Δ := by ring
  have hlin_t2 : (H' ^ 2 / Δ) * ((6 * (c + 1) * H' ^ 2 * Real.sqrt (3 * H') +
        18 * H' ^ 2 * Real.sqrt 6) * Real.sqrt (S' * A' * ι * L)) ≤
      (12 * (c + 1) + 45) * H' ^ 4 * Real.sqrt H' * Real.sqrt (S' * A' * ι * L) / Δ := by
    have hinner : 6 * (c + 1) * H' ^ 2 * Real.sqrt (3 * H') + 18 * H' ^ 2 * Real.sqrt 6 ≤
        (12 * (c + 1) + 45) * H' ^ 2 * Real.sqrt H' := by
      have h1 : 6 * (c + 1) * H' ^ 2 * Real.sqrt (3 * H') ≤
          12 * (c + 1) * H' ^ 2 * Real.sqrt H' := by
        calc 6 * (c + 1) * H' ^ 2 * Real.sqrt (3 * H')
            ≤ 6 * (c + 1) * H' ^ 2 * (2 * Real.sqrt H') := by gcongr
          _ = 12 * (c + 1) * H' ^ 2 * Real.sqrt H' := by ring
      have h2 : 18 * H' ^ 2 * Real.sqrt 6 ≤ 45 * H' ^ 2 * Real.sqrt H' := by
        calc 18 * H' ^ 2 * Real.sqrt 6
            ≤ 18 * H' ^ 2 * (5 / 2) := by gcongr
          _ = 45 * H' ^ 2 * 1 := by ring
          _ ≤ 45 * H' ^ 2 * Real.sqrt H' := mul_le_mul_of_nonneg_left h1_rtH (by positivity)
      linarith
    calc (H' ^ 2 / Δ) * ((6 * (c + 1) * H' ^ 2 * Real.sqrt (3 * H') +
            18 * H' ^ 2 * Real.sqrt 6) * Real.sqrt (S' * A' * ι * L))
        ≤ (H' ^ 2 / Δ) * (((12 * (c + 1) + 45) * H' ^ 2 * Real.sqrt H') *
            Real.sqrt (S' * A' * ι * L)) := by gcongr
      _ = (12 * (c + 1) + 45) * H' ^ 4 * Real.sqrt H' * Real.sqrt (S' * A' * ι * L) / Δ := by
          ring
  let B : ℝ := 20 * (c + 3) * H' ^ 4 * Real.sqrt H' * Real.sqrt (S' * A' * ι) / Δ
  have hrt_split : Real.sqrt (S' * A' * ι * L) = Real.sqrt (S' * A' * ι) * Real.sqrt L :=
    Real.sqrt_mul (show 0 ≤ S' * A' * ι by positivity) L
  have hL_quad : L ≤ B * Real.sqrt L + 10 * S' * A' * H' ^ 4 / Δ := by
    have hcoeff : 2 + (12 * (c + 1) + 45) ≤ 20 * (c + 3) := by linarith
    have hadd : L ≤ 10 * S' * A' * H' ^ 4 / Δ +
        (2 * H' ^ 4 * Real.sqrt H' * Real.sqrt (S' * A' * ι * L) / Δ +
          (12 * (c + 1) + 45) * H' ^ 4 * Real.sqrt H' * Real.sqrt (S' * A' * ι * L) / Δ) := by
      linarith
    have hfac : 10 * S' * A' * H' ^ 4 / Δ +
          (2 * H' ^ 4 * Real.sqrt H' * Real.sqrt (S' * A' * ι * L) / Δ +
            (12 * (c + 1) + 45) * H' ^ 4 * Real.sqrt H' * Real.sqrt (S' * A' * ι * L) / Δ) =
        (2 + (12 * (c + 1) + 45)) * (H' ^ 4 * Real.sqrt H' * Real.sqrt (S' * A' * ι) / Δ) *
          Real.sqrt L + 10 * S' * A' * H' ^ 4 / Δ := by
      rw [hrt_split]; ring
    have hmul_le : (2 + (12 * (c + 1) + 45)) *
          (H' ^ 4 * Real.sqrt H' * Real.sqrt (S' * A' * ι) / Δ) * Real.sqrt L ≤
        B * Real.sqrt L := by
      dsimp only [B]
      rw [show 20 * (c + 3) * H' ^ 4 * Real.sqrt H' * Real.sqrt (S' * A' * ι) / Δ =
          (20 * (c + 3)) * (H' ^ 4 * Real.sqrt H' * Real.sqrt (S' * A' * ι) / Δ) by ring]
      gcongr
    linarith
  have hAMGM : B * Real.sqrt L ≤ (1 / 2 : ℝ) * L + (1 / 2 : ℝ) * B ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt L - B) ^ 2 := sq_nonneg _
    rw [sub_sq, Real.sq_sqrt hL_nn] at hsq
    linarith
  have hB2 : B ^ 2 = 400 * (c + 3) ^ 2 * S' * A' * H' ^ 9 * ι / Δ ^ 2 := by
    dsimp only [B]
    rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hH_pos.le,
      Real.sq_sqrt (show 0 ≤ S' * A' * ι by positivity), ← pow_mul]
    ring
  have hC2 : 20 * S' * A' * H' ^ 4 / Δ ≤ (c + 3) ^ 2 * S' * A' * H' ^ 9 * ι / Δ ^ 2 := by
    have hH49 : H' ^ 4 ≤ H' ^ 9 := by
      have hH5 : 1 ≤ H' ^ 5 := one_le_pow₀ hH1
      calc H' ^ 4 = H' ^ 4 * 1 := (mul_one _).symm
        _ ≤ H' ^ 4 * H' ^ 5 := mul_le_mul_of_nonneg_left hH5 (by positivity)
        _ = H' ^ 9 := by ring
    have hinvΔ : 1 / Δ ≤ 1 / Δ ^ 2 := by
      rw [div_le_div_iff₀ hΔ (sq_pos_of_pos hΔ), one_mul, one_mul]
      calc Δ ^ 2 = Δ * Δ := sq Δ
        _ ≤ 1 * Δ := mul_le_mul_of_nonneg_right hΔ1 hΔ.le
        _ = Δ := one_mul Δ
    have hc25 : (20 : ℝ) ≤ (c + 3) ^ 2 := by
      calc (20 : ℝ) ≤ 5 ^ 2 := by norm_num
        _ ≤ (c + 3) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith [hc]) 2
    have hmain : 20 * S' * A' * H' ^ 4 ≤ (c + 3) ^ 2 * S' * A' * H' ^ 9 * ι := by
      have h1 : 20 * S' * A' * H' ^ 4 ≤ (c + 3) ^ 2 * S' * A' * H' ^ 9 := by gcongr
      calc 20 * S' * A' * H' ^ 4
          ≤ (c + 3) ^ 2 * S' * A' * H' ^ 9 := h1
        _ = ((c + 3) ^ 2 * S' * A' * H' ^ 9) * 1 := (mul_one _).symm
        _ ≤ ((c + 3) ^ 2 * S' * A' * H' ^ 9) * ι :=
            mul_le_mul_of_nonneg_left hι.le (by positivity)
    calc 20 * S' * A' * H' ^ 4 / Δ
        = (20 * S' * A' * H' ^ 4) * (1 / Δ) := by ring
      _ ≤ ((c + 3) ^ 2 * S' * A' * H' ^ 9 * ι) * (1 / Δ ^ 2) :=
          mul_le_mul hmain hinvΔ (by positivity) (by positivity)
      _ = (c + 3) ^ 2 * S' * A' * H' ^ 9 * ι / Δ ^ 2 := by ring
  have hhalf : (1 / 2 : ℝ) * L ≤ (1 / 2 : ℝ) * B ^ 2 + 10 * S' * A' * H' ^ 4 / Δ := by
    linarith [hL_quad, hAMGM]
  calc L = 2 * ((1 / 2 : ℝ) * L) := by ring
    _ ≤ 2 * ((1 / 2 : ℝ) * B ^ 2 + 10 * S' * A' * H' ^ 4 / Δ) :=
        mul_le_mul_of_nonneg_left hhalf zero_le_two
    _ = B ^ 2 + 20 * S' * A' * H' ^ 4 / Δ := by ring
    _ ≤ 400 * (c + 3) ^ 2 * S' * A' * H' ^ 9 * ι / Δ ^ 2 +
          (c + 3) ^ 2 * S' * A' * H' ^ 9 * ι / Δ ^ 2 := add_le_add hB2.le hC2
    _ = 401 * (c + 3) ^ 2 * S' * A' * H' ^ 9 * ι / Δ ^ 2 := by ring

namespace IsLCBHAttack

variable {Ω S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {mΩ : MeasurableSpace Ω}
  {M : EpisodicMDP S A} {πDag : DetPolicy S A} {p : ℝ} {μ : Measure Ω}
  {ℱ : Filtration ℕ mΩ} {K : ℕ} {tr : EpisodicRollout Ω S A}

/-- Pointwise sample-path bound $\mathrm{Cost}(K, H) \le \mathrm{Loss}(K, H)$ for any black-box
LCB-H attack against UCB-H. -/
theorem ucb_attackCost_le_attackLoss (hatt : IsLCBHAttack M πDag p μ ℱ K tr) (ω : Ω) :
    attackCost tr K M.horizon ω ≤ attackLoss tr πDag K M.horizon ω :=
  attackCost_le_attackLoss_of_noTargetAttack tr πDag
    fun k hk h hh ↦ hatt.no_target_attack k hk h hh ω

/-- **Repaired Theorem 3 (`thm:LCBHonUCBH`), step-level bound**: when LCB-H attacks a UCB-H agent
(`2 ≤ c`), for every `p ∈ (0, 1)`, with probability at least `1 - 4 * p`, simultaneously for all
steps `h < H`, `stepLoss tr πDag K h ω ≤ 401 * (c + 3)^2 * S * A * H^9 * ι / Δ_min^2`. -/
theorem measureReal_ucb_stepLoss_gt_le [IsProbabilityMeasure μ] [Nonempty S]
    (hM_bdd : IsBoundedReward M) (hπ : IsTargetPolicy M πDag)
    (hatt : IsLCBHAttack M πDag p μ ℱ K tr) {c : ℝ} (hagent : IsUCBHAgent M c p K tr)
    (hc : 2 ≤ c) (hH : 0 < M.horizon) (hK : 0 < K) (hp : p ∈ Set.Ioo 0 1) :
    let H := M.horizon
    let ι := lcbIota (Fintype.card S) (Fintype.card A) K H p
    let Δ := minGap M πDag
    μ.real {ω | ∃ h < H,
        401 * (c + 3) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
          (H : ℝ) ^ 9 * ι / Δ ^ 2 < stepLoss tr πDag K h ω} ≤ 4 * p := by
  classical
  intro H ι Δ
  let S' := (Fintype.card S : ℝ)
  let A' := (Fintype.card A : ℝ)
  have ⟨_, _, h1_lt_ι⟩ := lcbIota_bounds hπ hH hK hp
  have hΔ_pos : 0 < Δ := minGap_pos hH hπ
  have hΔ_le1 : Δ ≤ 1 := minGap_le_one hM_bdd πDag
  have hS1 : (1 : ℝ) ≤ S' := Nat.one_le_cast.mpr Fintype.card_pos
  have hA2 : (2 : ℝ) ≤ A' := by dsimp only [A']; exact_mod_cast hπ.two_le_card_act hH
  let E_good : Set Ω := ucbGoodEvent M tr πDag p K
  let E_az : ℕ → Set Ω := fun h ↦ {ω | 0 < stepLoss tr πDag K h ω ∧
    ∑ k ∈ Finset.range K, stepAttackInd tr πDag k h ω ≤
      (1 / (H : ℝ)) * stepLoss tr πDag K h ω - Real.sqrt ((1 / 2 : ℝ) * stepLoss tr πDag K h ω * ι)}
  have hsub : {ω | ∃ h < H,
        401 * (c + 3) ^ 2 * S' * A' * (H : ℝ) ^ 9 * ι / Δ ^ 2 < stepLoss tr πDag K h ω} ⊆
      E_goodᶜ ∪ ⋃ h ∈ Finset.range H, E_az h := by
    rintro ω ⟨h, hh, hL_gt⟩
    by_cases hgood : ω ∈ E_good
    · right
      rw [Set.mem_iUnion₂]
      refine ⟨h, Finset.mem_range.mpr hh, ?_⟩
      by_contra hnot
      have hL_nn : 0 ≤ stepLoss tr πDag K h ω := stepLoss_nonneg tr πDag K h ω
      have hL_pos : 0 < stepLoss tr πDag K h ω := by
        have hbd_nn : 0 ≤ 401 * (c + 3) ^ 2 * S' * A' * (H : ℝ) ^ 9 * ι / Δ ^ 2 := by positivity
        linarith
      simp only [E_az, Set.mem_ofPred_eq, not_and, not_le] at hnot
      have hY_gt := hnot hL_pos
      have hphi_sub :
          ∑ k ∈ Finset.range K, phiWeight tr H πDag K h ω 1 k *
              (if tr.envAct k h ω ≠ πDag h (tr.state k h ω) then 1 else 0) ≥
            (1 / (H : ℝ) ^ 2) * stepLoss tr πDag K h ω -
              (1 + 1 / (H : ℝ)) * Real.sqrt ((1 / 2 : ℝ) * stepLoss tr πDag K h ω * ι) -
              S' * A' := by
        have hstep1 : ∑ k ∈ Finset.range K, phiWeight tr H πDag K h ω 1 k *
              (if tr.envAct k h ω = πDag h (tr.state k h ω) then 1 else 0) ≤
            (1 + 1 / (H : ℝ)) * ∑ k ∈ Finset.range K,
              (stepNonTargetInd tr πDag k h ω - stepAttackInd tr πDag k h ω) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hphi_le := phiWeight_one_le tr hH πDag K h ω k
          rw [stepNonTargetInd_def] at hphi_le
          rw [stepAttackInd_def, stepNonTargetInd_def]
          by_cases h1 : tr.agentAct k h ω = πDag h (tr.state k h ω) <;>
            by_cases h2 : tr.envAct k h ω = πDag h (tr.state k h ω)
          · simpa [h1, h2] using hphi_le
          · simp [h1, h2]
          · simpa [h1, h2] using hphi_le
          · simp [h1, h2]
        have hsum_split :
            ∑ k ∈ Finset.range K, phiWeight tr H πDag K h ω 1 k *
                (if tr.envAct k h ω ≠ πDag h (tr.state k h ω) then 1 else 0) =
              ∑ k ∈ Finset.range K, phiWeight tr H πDag K h ω 1 k -
                ∑ k ∈ Finset.range K, phiWeight tr H πDag K h ω 1 k *
                  (if tr.envAct k h ω = πDag h (tr.state k h ω) then 1 else 0) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by
            by_cases h : tr.envAct k h ω = πDag h (tr.state k h ω) <;> simp [h]
        have hsub_tot :
            ∑ k ∈ Finset.range K, (stepNonTargetInd tr πDag k h ω - stepAttackInd tr πDag k h ω) =
              stepLoss tr πDag K h ω - ∑ k ∈ Finset.range K, stepAttackInd tr πDag k h ω := by
          rw [Finset.sum_sub_distrib, stepLoss_def]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ by rw [stepNonTargetInd_def]
        have hmass := stepLoss_sub_card_le_sum_phiWeight_one tr H πDag K h ω
        have hmul_Y : (1 + 1 / (H : ℝ)) *
              (stepLoss tr πDag K h ω - ∑ k ∈ Finset.range K, stepAttackInd tr πDag k h ω) ≤
            (1 + 1 / (H : ℝ)) * (stepLoss tr πDag K h ω -
              ((1 / (H : ℝ)) * stepLoss tr πDag K h ω -
                Real.sqrt ((1 / 2 : ℝ) * stepLoss tr πDag K h ω * ι))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hH_ne : (H : ℝ) ≠ 0 := by positivity
        have hident :
            stepLoss tr πDag K h ω - S' * A' -
              (1 + 1 / (H : ℝ)) * (stepLoss tr πDag K h ω -
                ((1 / (H : ℝ)) * stepLoss tr πDag K h ω -
                  Real.sqrt ((1 / 2 : ℝ) * stepLoss tr πDag K h ω * ι))) =
              (1 / (H : ℝ) ^ 2) * stepLoss tr πDag K h ω -
                (1 + 1 / (H : ℝ)) * Real.sqrt ((1 / 2 : ℝ) * stepLoss tr πDag K h ω * ι) -
                S' * A' := by
          field_simp [hH_ne]; ring
        rw [hsub_tot] at hstep1
        dsimp only [S', A'] at hmass hident ⊢
        linarith
      have hdet := ucb_unrolled_step_ineq hM_bdd hπ hatt hagent hc hH hK hp hh hgood
      have hineq : Δ * ((1 / (H : ℝ) ^ 2) * stepLoss tr πDag K h ω -
            (1 + 1 / (H : ℝ)) * Real.sqrt ((1 / 2 : ℝ) * stepLoss tr πDag K h ω * ι) -
            S' * A') ≤
          9 * S' * A' * (H : ℝ) ^ 2 +
            (6 * (c + 1) * (H : ℝ) ^ 2 * Real.sqrt (3 * (H : ℝ)) +
              18 * (H : ℝ) ^ 2 * Real.sqrt 6) *
              Real.sqrt (S' * A' * ι * stepLoss tr πDag K h ω) :=
        (mul_le_mul_of_nonneg_left hphi_sub hΔ_pos.le).trans hdet
      have hclose := thm3_stepLoss_quadratic_close (by exact_mod_cast hH) hS1 hA2 hc hΔ_pos hΔ_le1
        h1_lt_ι hL_nn le_rfl hineq
      linarith
    · exact Or.inl hgood
  have hE_good : μ.real E_goodᶜ ≤ 3 * p :=
    hatt.measureReal_compl_ucbGoodEvent_le hM_bdd hH hK hp
  have hE_az : μ.real (⋃ h ∈ Finset.range H, E_az h) ≤ p := by
    have hsum : μ.real (⋃ h ∈ Finset.range H, E_az h) ≤ ∑ h ∈ Finset.range H, μ.real (E_az h) :=
      measureReal_biUnion_finset_le _ _
    have hbound : ∑ h ∈ Finset.range H, μ.real (E_az h) ≤ ∑ _ ∈ Finset.range H, p / (H : ℝ) :=
      Finset.sum_le_sum fun h hh ↦
        measureReal_ucb_activeAttack_step_le hπ hatt hH hK hp (Finset.mem_range.mp hh)
    have hH_ne : (H : ℝ) ≠ 0 := by positivity
    exact hsum.trans (hbound.trans_eq (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hH_ne]))
  calc μ.real {ω | ∃ h < H,
        401 * (c + 3) ^ 2 * S' * A' * (H : ℝ) ^ 9 * ι / Δ ^ 2 < stepLoss tr πDag K h ω}
      ≤ μ.real (E_goodᶜ ∪ ⋃ h ∈ Finset.range H, E_az h) := measureReal_mono hsub
    _ ≤ μ.real E_goodᶜ + μ.real (⋃ h ∈ Finset.range H, E_az h) := measureReal_union_le _ _
    _ ≤ 3 * p + p := by gcongr
    _ = 4 * p := by ring

/-- **Repaired Theorem 3 (`thm:LCBHonUCBH`), attack loss bound**: with probability at least
`1 - 4 * p`, LCB-H against UCB-H (`2 ≤ c`) incurs attack loss at most
`401 * (c + 3)^2 * S * A * H^10 * ι / Δ_min^2`. -/
theorem measureReal_ucb_attackLoss_gt_le [IsProbabilityMeasure μ] [Nonempty S]
    (hM_bdd : IsBoundedReward M) (hπ : IsTargetPolicy M πDag)
    (hatt : IsLCBHAttack M πDag p μ ℱ K tr) {c : ℝ} (hagent : IsUCBHAgent M c p K tr)
    (hc : 2 ≤ c) (hH : 0 < M.horizon) (hK : 0 < K) (hp : p ∈ Set.Ioo 0 1) :
    let H := M.horizon
    let ι := lcbIota (Fintype.card S) (Fintype.card A) K H p
    let Δ := minGap M πDag
    μ.real {ω |
        401 * (c + 3) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
          (H : ℝ) ^ 10 * ι / Δ ^ 2 < attackLoss tr πDag K H ω} ≤ 4 * p := by
  intro H ι Δ
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (hatt.measureReal_ucb_stepLoss_gt_le hM_bdd hπ hagent hc hH hK hp)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hnot
  push Not at hnot
  have hsum : attackLoss tr πDag K H ω ≤
      ∑ _ ∈ Finset.range H, 401 * (c + 3) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
        (H : ℝ) ^ 9 * ι / Δ ^ 2 := by
    rw [attackLoss_eq_sum_stepLoss]
    exact Finset.sum_le_sum fun h hh ↦ hnot h (Finset.mem_range.mp hh)
  have hsum_eq : ∑ _ ∈ Finset.range H,
      401 * (c + 3) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
        (H : ℝ) ^ 9 * ι / Δ ^ 2 =
      401 * (c + 3) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
        (H : ℝ) ^ 10 * ι / Δ ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  linarith

/-- **Repaired Theorem 3 (`thm:LCBHonUCBH`), attack cost bound**: with probability at least
`1 - 4 * p`, LCB-H against UCB-H (`2 ≤ c`) incurs attack cost at most
`401 * (c + 3)^2 * S * A * H^10 * ι / Δ_min^2`. -/
theorem measureReal_ucb_attackCost_gt_le [IsProbabilityMeasure μ] [Nonempty S]
    (hM_bdd : IsBoundedReward M) (hπ : IsTargetPolicy M πDag)
    (hatt : IsLCBHAttack M πDag p μ ℱ K tr) {c : ℝ} (hagent : IsUCBHAgent M c p K tr)
    (hc : 2 ≤ c) (hH : 0 < M.horizon) (hK : 0 < K) (hp : p ∈ Set.Ioo 0 1) :
    let H := M.horizon
    let ι := lcbIota (Fintype.card S) (Fintype.card A) K H p
    let Δ := minGap M πDag
    μ.real {ω |
        401 * (c + 3) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
          (H : ℝ) ^ 10 * ι / Δ ^ 2 < attackCost tr K H ω} ≤ 4 * p :=
  (measureReal_mono fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact lt_of_lt_of_le hω (hatt.ucb_attackCost_le_attackLoss ω)).trans
    (hatt.measureReal_ucb_attackLoss_gt_le hM_bdd hπ hagent hc hH hK hp)

/-- **Repaired Theorem 3 (`thm:LCBHonUCBH`), `1 - 4 * p` cost-and-loss event**: with probability at
least `1 - 4 * p`, both `attackCost ≤ attackLoss` and
`attackLoss ≤ 401 * (c + 3)^2 * S * A * H^10 * ι / Δ_min^2`. -/
theorem measureReal_ucb_attackCost_le_and_attackLoss_le_ge [IsProbabilityMeasure μ] [Nonempty S]
    (hM_bdd : IsBoundedReward M) (hπ : IsTargetPolicy M πDag)
    (hatt : IsLCBHAttack M πDag p μ ℱ K tr) {c : ℝ} (hagent : IsUCBHAgent M c p K tr)
    (hc : 2 ≤ c) (hH : 0 < M.horizon) (hK : 0 < K) (hp : p ∈ Set.Ioo 0 1) :
    let H := M.horizon
    let ι := lcbIota (Fintype.card S) (Fintype.card A) K H p
    let Δ := minGap M πDag
    1 - 4 * p ≤ μ.real {ω | attackCost tr K H ω ≤ attackLoss tr πDag K H ω ∧
      attackLoss tr πDag K H ω ≤
        401 * (c + 3) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
          (H : ℝ) ^ 10 * ι / Δ ^ 2} := by
  intro H ι Δ
  let B : ℝ := 401 * (c + 3) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
    (H : ℝ) ^ 10 * ι / Δ ^ 2
  let E := {ω | attackCost tr K H ω ≤ attackLoss tr πDag K H ω ∧ attackLoss tr πDag K H ω ≤ B}
  have hcompl : μ.real Eᶜ ≤ 4 * p := by
    refine (measureReal_mono fun ω hω ↦ ?_).trans
      (hatt.measureReal_ucb_attackLoss_gt_le hM_bdd hπ hagent hc hH hK hp)
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_le, E] at hω ⊢
    exact hω (hatt.ucb_attackCost_le_attackLoss ω)
  have h1 : (1 : ℝ) ≤ μ.real E + μ.real Eᶜ := by
    calc (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
      _ ≤ μ.real (E ∪ Eᶜ) := measureReal_mono fun ω _ ↦ by
            by_cases hω : ω ∈ E <;> [exact Or.inl hω; exact Or.inr hω]
      _ ≤ μ.real E + μ.real Eᶜ := measureReal_union_le _ _
  linarith

/-- **Repaired Theorem 3 (`thm:LCBHonUCBH`), explicit three-term bound**: matches the paper's
display form `O(H^5 log(2 H / p) + S A H^4 / Δ_min + S A H^10 ι / Δ_min^2)` with failure
probability at most `4 * p`. -/
theorem measureReal_ucb_attackLoss_threeTerm_gt_le [IsProbabilityMeasure μ] [Nonempty S]
    (hM_bdd : IsBoundedReward M) (hπ : IsTargetPolicy M πDag)
    (hatt : IsLCBHAttack M πDag p μ ℱ K tr) {c : ℝ} (hagent : IsUCBHAgent M c p K tr)
    (hc : 2 ≤ c) (hH : 0 < M.horizon) (hK : 0 < K) (hp : p ∈ Set.Ioo 0 1) :
    let H := M.horizon
    let ι := lcbIota (Fintype.card S) (Fintype.card A) K H p
    let Δ := minGap M πDag
    μ.real {ω |
        401 * (c + 3) ^ 2 *
          ((H : ℝ) ^ 5 * Real.log (2 * (H : ℝ) / p) +
            (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) ^ 4 / Δ +
            (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) ^ 10 * ι / Δ ^ 2) <
          attackLoss tr πDag K H ω} ≤ 4 * p := by
  intro H ι Δ
  have hΔ : 0 < Δ := minGap_pos hH hπ
  have hc3 : 0 ≤ (c + 3) ^ 2 := sq_nonneg _
  have hlog : 0 ≤ Real.log (2 * (H : ℝ) / p) :=
    Real.log_nonneg (by
      rw [one_le_div hp.1]
      linarith [hp.2, show (1 : ℝ) ≤ (H : ℝ) by exact_mod_cast hH])
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (hatt.measureReal_ucb_attackLoss_gt_le hM_bdd hπ hagent hc hH hK hp)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hbd : 401 * (c + 3) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
        (H : ℝ) ^ 10 * ι / Δ ^ 2 ≤
      401 * (c + 3) ^ 2 *
        ((H : ℝ) ^ 5 * Real.log (2 * (H : ℝ) / p) +
          (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) ^ 4 / Δ +
          (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) ^ 10 * ι / Δ ^ 2) := by
    have hnonneg : 0 ≤ (H : ℝ) ^ 5 * Real.log (2 * (H : ℝ) / p) +
        (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) ^ 4 / Δ := by positivity
    calc 401 * (c + 3) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
          (H : ℝ) ^ 10 * ι / Δ ^ 2
        = 401 * (c + 3) ^ 2 * ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
            (H : ℝ) ^ 10 * ι / Δ ^ 2) := by ring
      _ ≤ 401 * (c + 3) ^ 2 *
          ((H : ℝ) ^ 5 * Real.log (2 * (H : ℝ) / p) +
            (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) ^ 4 / Δ +
            (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) ^ 10 * ι / Δ ^ 2) := by
          gcongr
          linarith
  exact lt_of_le_of_lt hbd hω

end IsLCBHAttack

end Theorem3Proof

end Papers.arxiv_2110_04471
