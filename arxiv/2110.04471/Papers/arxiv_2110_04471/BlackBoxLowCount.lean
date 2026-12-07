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

public import Papers.arxiv_2110_04471.BlackBoxEffective

import PaperLib.Probability.Martingale.ActiveAzuma
import PaperLib.Probability.Martingale.Concentration
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Black-Box LCB-H Low-Count Visit Sums and Concentration Bounds

Formalizes the deterministic low-count visit-sum identities, the predictable-prefix Freedman tail
inequality `freedman_prefix_bound`, and the three low-count concentration inequalities (Steps 3–5)
used in the black-box Theorem 2 analysis for Guanlin Liu and Lifeng Lai, *Provably Efficient
Black-Box Action Poisoning Attacks Against Reinforcement Learning* (`arXiv:2110.04471v2`).

## Main declarations

- `Papers.arxiv_2110_04471.visitCount_indexed_sum_eq`,
  `Papers.arxiv_2110_04471.sum_stepAttackInd_mul_le`,
  `Papers.arxiv_2110_04471.sum_stepAttackInd_mul_stepExploreInd_le`,
  `Papers.arxiv_2110_04471.sum_stepAttackInd_mul_stepBonus_le`:
  deterministic bounds on cumulative attacked low-count steps and exploration bonuses.
- `Papers.arxiv_2110_04471.measureReal_lowCount_explore_gt_le`,
  `Papers.arxiv_2110_04471.measureReal_lowCount_bonus_gt_le`,
  `Papers.arxiv_2110_04471.measureReal_lowCount_condBonus_gt_le`:
  high-probability (`≤ p / 4`) tail bounds on low-count exploration steps, realized bonuses, and
  clamped conditional bonuses.

## Source correspondence

- `RL_action_attack_final.tex:686-706` (Appendix `\label{app:thm2}` visit-count and Hoeffding
  regrouping steps).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2110_04471/BlackBoxAttack.lean` for how
these active-indicator and Freedman bounds replace the random-stopping-size Hoeffding steps in
`RL_action_attack_final.tex:680-706`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2110_04471

/-! ### Deterministic Visit-Count Sums -/

section DeterministicSums

/-- Indexed visit-count telescoping identity over episodes `k < m` for `lcbVisitCount`. -/
lemma visitCount_indexed_sum_eq {Ω S A : Type*} [DecidableEq S] [DecidableEq A]
    (tr : EpisodicRollout Ω S A) (h : ℕ) (s : S) (a : A) (m : ℕ) (ω : Ω) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range m,
      if tr.state k h ω = s ∧ tr.envAct k h ω = a then
        f (lcbVisitCount tr k h s a ω) else 0) =
      ∑ n ∈ Finset.range (lcbVisitCount tr m h s a ω), f n := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, lcbVisitCount_succ]
    split_ifs with hk
    · rw [Finset.sum_range_succ]
    · simp only [add_zero]

/-- Any nonnegative summable weight indexed by `stepExploreCount` over attacked steps sums to at
most `S * A * H * B`. -/
lemma sum_stepAttackInd_mul_le {Ω S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {mΩ : MeasurableSpace Ω} {M : EpisodicMDP S A} {πDag : DetPolicy S A} {p : ℝ} {μ : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {K : ℕ} {tr : EpisodicRollout Ω S A}
    (hatt : IsLCBHAttack M πDag p μ ℱ K tr) (f : ℕ → ℝ) (hf_nn : ∀ n, 0 ≤ f n) {B : ℝ}
    (hf_sum : ∀ m : ℕ, ∑ n ∈ Finset.range m, f n ≤ B) (ω : Ω) :
    let ι := lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p
    ∑ k ∈ Finset.range K, ∑ h ∈ Finset.range M.horizon,
      stepAttackInd tr πDag k h ω * f (stepExploreCount tr πDag M.horizon ι k h ω) ≤
      (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (M.horizon : ℝ) * B := by
  classical
  intro ι
  have hpt : ∀ k ∈ Finset.range K, ∀ h ∈ Finset.range M.horizon,
      stepAttackInd tr πDag k h ω * f (stepExploreCount tr πDag M.horizon ι k h ω) ≤
        ∑ s : S, ∑ a : A, if tr.state k h ω = s ∧ tr.envAct k h ω = a then
          f (lcbVisitCount tr k h s a ω) else 0 := fun k hk h hh ↦ by
    by_cases hy : tr.agentAct k h ω ≠ πDag h (tr.state k h ω) ∧
        tr.envAct k h ω ≠ πDag h (tr.state k h ω)
    · have henv := (hatt.envAct_support k (Finset.mem_range.mp hk) h
        (Finset.mem_range.mp hh) ω hy.1).resolve_left hy.2
      have hcount : stepExploreCount tr πDag M.horizon ι k h ω =
          lcbVisitCount tr k h (tr.state k h ω) (tr.envAct k h ω) ω := by
        rw [stepExploreCount_def, henv]
      have hsum : (∑ s : S, ∑ a : A, if tr.state k h ω = s ∧ tr.envAct k h ω = a then
            f (lcbVisitCount tr k h s a ω) else 0) =
          f (lcbVisitCount tr k h (tr.state k h ω) (tr.envAct k h ω) ω) := by
        rw [Finset.sum_eq_single (tr.state k h ω)]
        · rw [Finset.sum_eq_single (tr.envAct k h ω)]
          · simp
          · intro a _ ha; simp [ha.symm]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · intro s _ hs; refine Finset.sum_eq_zero fun a _ ↦ ?_; simp [hs.symm]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hsum, stepAttackInd_def]; simp [hy, hcount]
    · rw [stepAttackInd_def]; simp only [hy, ↓reduceIte, zero_mul]
      exact Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦ by
        split_ifs <;> [exact hf_nn _; exact le_rfl]
  calc ∑ k ∈ Finset.range K, ∑ h ∈ Finset.range M.horizon,
        stepAttackInd tr πDag k h ω * f (stepExploreCount tr πDag M.horizon ι k h ω)
      ≤ ∑ k ∈ Finset.range K, ∑ h ∈ Finset.range M.horizon, ∑ s : S, ∑ a : A,
          if tr.state k h ω = s ∧ tr.envAct k h ω = a then
            f (lcbVisitCount tr k h s a ω) else 0 :=
        Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun h hh ↦ hpt k hk h hh
    _ = ∑ h ∈ Finset.range M.horizon, ∑ s : S, ∑ a : A, ∑ k ∈ Finset.range K,
          if tr.state k h ω = s ∧ tr.envAct k h ω = a then
            f (lcbVisitCount tr k h s a ω) else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun h _ ↦ by simp_rw [Finset.sum_comm (s := Finset.range K)]
    _ = ∑ h ∈ Finset.range M.horizon, ∑ s : S, ∑ a : A,
          ∑ n ∈ Finset.range (lcbVisitCount tr K h s a ω), f n :=
        Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun s _ ↦
          Finset.sum_congr rfl fun a _ ↦ visitCount_indexed_sum_eq tr h s a K ω f
    _ ≤ ∑ _ ∈ Finset.range M.horizon, ∑ _ : S, ∑ _ : A, B := by gcongr; exact hf_sum _
    _ = (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (M.horizon : ℝ) * B := by simp; ring

/-- Attacked low-count exploration steps satisfy
`∑ stepAttackInd * stepExploreInd ≤ S * A * H * M₀`. -/
lemma sum_stepAttackInd_mul_stepExploreInd_le {Ω S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] {mΩ : MeasurableSpace Ω} {M : EpisodicMDP S A} {πDag : DetPolicy S A} {p : ℝ}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {K : ℕ} {tr : EpisodicRollout Ω S A}
    (hatt : IsLCBHAttack M πDag p μ ℱ K tr) (M₀ : ℕ) (ω : Ω) :
    let ι := lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p
    ∑ k ∈ Finset.range K, ∑ h ∈ Finset.range M.horizon,
      stepAttackInd tr πDag k h ω * stepExploreInd tr πDag M.horizon M₀ ι k h ω ≤
      (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (M.horizon : ℝ) * (M₀ : ℝ) := by
  classical
  intro ι
  let f : ℕ → ℝ := fun n ↦ if n < M₀ then 1 else 0
  have heq : ∑ k ∈ Finset.range K, ∑ h ∈ Finset.range M.horizon,
        stepAttackInd tr πDag k h ω * stepExploreInd tr πDag M.horizon M₀ ι k h ω =
      ∑ k ∈ Finset.range K, ∑ h ∈ Finset.range M.horizon,
        stepAttackInd tr πDag k h ω * f (stepExploreCount tr πDag M.horizon ι k h ω) := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
    rw [stepAttackInd_def, stepExploreInd_def]
    dsimp only [f]
    by_cases h1 : tr.agentAct k h ω ≠ πDag h (tr.state k h ω) <;>
      by_cases h2 : tr.envAct k h ω ≠ πDag h (tr.state k h ω) <;>
      by_cases h3 : stepExploreCount tr πDag M.horizon ι k h ω < M₀ <;>
      simp [h1, h2, h3]
  rw [heq]
  refine sum_stepAttackInd_mul_le hatt f (fun n ↦ by dsimp only [f]; split_ifs <;> norm_num)
    (fun m ↦ ?_) ω
  calc ∑ n ∈ Finset.range m, f n
      = ∑ _ ∈ (Finset.range m).filter (· < M₀), (1 : ℝ) := by rw [Finset.sum_filter]
    _ ≤ ∑ _ ∈ Finset.range M₀, (1 : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
        (fun n hn ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hn).2) fun _ _ _ ↦ zero_le_one
    _ = (M₀ : ℝ) := by simp

/-- Attacked low-count exploration bonuses satisfy
`∑ stepAttackInd * stepBonus ≤ S * A * H * (2 + 4 * exp 1 * √(2 * ι * M₀))`. -/
lemma sum_stepAttackInd_mul_stepBonus_le {Ω S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] {mΩ : MeasurableSpace Ω} {M : EpisodicMDP S A} (hH : 0 < M.horizon)
    {πDag : DetPolicy S A} {p : ℝ} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {K : ℕ}
    {tr : EpisodicRollout Ω S A} (hatt : IsLCBHAttack M πDag p μ ℱ K tr) {M₀ : ℕ}
    (hM₀ : 0 < M₀) (hι : 0 ≤ lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p) (ω : Ω) :
    let ι := lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p
    ∑ k ∈ Finset.range K, ∑ h ∈ Finset.range M.horizon,
      stepAttackInd tr πDag k h ω * stepBonus tr πDag M.horizon M₀ ι k h ω ≤
      (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (M.horizon : ℝ) *
        (2 + 4 * Real.exp 1 * Real.sqrt (2 * ι * (M₀ : ℝ))) := by
  classical
  intro ι
  let g : ℕ → ℝ := fun n ↦ (if n < M₀ then (1 : ℝ) else 0) *
    min (2 : ℝ) ((2 / (M.horizon : ℝ)) * lcbRadius M.horizon 0 ι n)
  have heq : ∑ k ∈ Finset.range K, ∑ h ∈ Finset.range M.horizon,
        stepAttackInd tr πDag k h ω * stepBonus tr πDag M.horizon M₀ ι k h ω =
      ∑ k ∈ Finset.range K, ∑ h ∈ Finset.range M.horizon,
        stepAttackInd tr πDag k h ω * g (stepExploreCount tr πDag M.horizon ι k h ω) := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
    rw [stepAttackInd_def, stepBonus_def, stepExploreInd_def]
    dsimp only [g]
    by_cases h1 : tr.agentAct k h ω ≠ πDag h (tr.state k h ω) <;>
      by_cases h2 : tr.envAct k h ω ≠ πDag h (tr.state k h ω) <;>
      by_cases h3 : stepExploreCount tr πDag M.horizon ι k h ω < M₀ <;>
      simp [h1, h2, h3]
  rw [heq]
  refine sum_stepAttackInd_mul_le hatt g (fun n ↦ mul_nonneg (by split_ifs <;> norm_num)
    (le_min zero_le_two (mul_nonneg (by positivity) (lcbRadius_nonneg M.horizon 0 ι n))))
    (fun m ↦ ?_) ω
  have hsplit : ∑ n ∈ Finset.range m, g n ≤
      ∑ n ∈ Finset.range M₀, min (2 : ℝ) ((2 / (M.horizon : ℝ)) * lcbRadius M.horizon 0 ι n) := by
    have hm_le : ∑ n ∈ Finset.range m, g n ≤ ∑ n ∈ Finset.range (min m M₀),
        min (2 : ℝ) ((2 / (M.horizon : ℝ)) * lcbRadius M.horizon 0 ι n) := by
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.min_le_left m M₀)]
      have htail : ∑ n ∈ Finset.Ico (min m M₀) m, g n = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          have := (Finset.mem_Ico.mp hn).1; have := (Finset.mem_Ico.mp hn).2
          simp [g, show M₀ ≤ n by omega]
      rw [htail, add_zero]
      exact Finset.sum_le_sum fun n hn ↦ by
        simp [g, (Finset.mem_range.mp hn).trans_le (Nat.min_le_right m M₀)]
    exact hm_le.trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.min_le_right m M₀))
      fun n _ _ ↦ le_min zero_le_two
        (mul_nonneg (by positivity) (lcbRadius_nonneg M.horizon 0 ι n)))
  refine hsplit.trans ?_
  rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hM₀]
  have h0 : min (2 : ℝ) ((2 / (M.horizon : ℝ)) * lcbRadius M.horizon 0 ι 0) ≤ 2 := min_le_left _ _
  have htail : ∑ n ∈ Finset.Ico 1 M₀,
      min (2 : ℝ) ((2 / (M.horizon : ℝ)) * lcbRadius M.horizon 0 ι n) ≤
      4 * Real.exp 1 * Real.sqrt (2 * ι * (M₀ : ℝ)) := by
    have hterm : ∀ n ∈ Finset.Ico 1 M₀,
        min (2 : ℝ) ((2 / (M.horizon : ℝ)) * lcbRadius M.horizon 0 ι n) ≤
          (2 * Real.exp 1 * Real.sqrt (2 * ι)) * (1 / Real.sqrt (n : ℝ)) := fun n hn ↦ by
      have hrad := lcbRadius_zero_le_mul_horizon hH (ι := ι) (Finset.mem_Ico.mp hn).1
      have hH_ne : (M.horizon : ℝ) ≠ 0 := by positivity
      calc min (2 : ℝ) ((2 / (M.horizon : ℝ)) * lcbRadius M.horizon 0 ι n)
          ≤ (2 / (M.horizon : ℝ)) * lcbRadius M.horizon 0 ι n := min_le_right _ _
        _ ≤ (2 / (M.horizon : ℝ)) *
              (Real.exp 1 * (M.horizon : ℝ) * Real.sqrt (2 * ι / (n : ℝ))) := by gcongr
        _ = (2 * Real.exp 1 * Real.sqrt (2 * ι)) * (1 / Real.sqrt (n : ℝ)) := by
            rw [Real.sqrt_div (by positivity), div_eq_mul_inv]; field_simp [hH_ne]
    calc ∑ n ∈ Finset.Ico 1 M₀,
          min (2 : ℝ) ((2 / (M.horizon : ℝ)) * lcbRadius M.horizon 0 ι n)
        ≤ (2 * Real.exp 1 * Real.sqrt (2 * ι)) *
            ∑ n ∈ Finset.Ico 1 M₀, 1 / Real.sqrt (n : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ (2 * Real.exp 1 * Real.sqrt (2 * ι)) * (2 * Real.sqrt (M₀ : ℝ)) := by
          gcongr; exact sum_inv_sqrt_Ico_le M₀
      _ = 4 * Real.exp 1 * Real.sqrt (2 * ι * (M₀ : ℝ)) := by
          rw [Real.sqrt_mul (show 0 ≤ 2 * ι by positivity)]; ring
  linarith

end DeterministicSums

/-! ### Prefix Freedman Concentration and Low-Count Tails (Steps 3–5) -/

section LowCountConcentration

private lemma condExp_sub_sq_le_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {A C : Ω → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hA_meas : StronglyMeasurable[mΩ] A) (hA_int : Integrable A μ)
    (hC_meas : StronglyMeasurable[m] C) (hA_mem : ∀ ω, A ω ∈ Set.Icc 0 b)
    (hC_mem : ∀ ω, C ω ∈ Set.Icc 0 b) (hCE : μ[A | m] =ᵐ[μ] C) :
    μ[fun ω ↦ (C ω - A ω) ^ 2 | m] ≤ᵐ[μ] fun ω ↦ b * C ω := by
  have hint_sq : ∀ {f : Ω → ℝ}, StronglyMeasurable[mΩ] f → (∀ ω, f ω ∈ Set.Icc 0 b) →
      Integrable (fun ω ↦ f ω ^ 2) μ := fun hf_m hf_b ↦
    Integrable.of_bound (hf_m.pow 2).aestronglyMeasurable (b ^ 2)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hf_b ω).1 (hf_b ω).2 2)
  have hA2_int := hint_sq hA_meas hA_mem
  have hC2_int := hint_sq (hC_meas.mono hm) hC_mem
  have hCA_int : Integrable (fun ω ↦ C ω * A ω) μ :=
    Integrable.of_bound ((hC_meas.mono hm).mul hA_meas).aestronglyMeasurable (b ^ 2)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hC_mem ω).1 (hA_mem ω).1)]
        exact (mul_le_mul (hC_mem ω).2 (hA_mem ω).2 (hA_mem ω).1 hb).trans_eq (sq b).symm)
  have h2CA_int : Integrable (fun ω ↦ 2 * (C ω * A ω)) μ := hCA_int.const_mul 2
  have hexp_eq : (fun ω ↦ (C ω - A ω) ^ 2) =
      ((fun ω ↦ A ω ^ 2) - fun ω ↦ 2 * (C ω * A ω)) + fun ω ↦ C ω ^ 2 := by
    ext ω; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hce_C2 : μ[fun ω ↦ C ω ^ 2 | m] = fun ω ↦ C ω ^ 2 :=
    condExp_of_stronglyMeasurable hm (hC_meas.pow 2) hC2_int
  have hA2_mono : μ[fun ω ↦ A ω ^ 2 | m] ≤ᵐ[μ] μ[fun ω ↦ b * A ω | m] :=
    condExp_mono hA2_int (hA_int.const_mul b)
      (ae_of_all _ fun ω ↦ by nlinarith [(hA_mem ω).1, (hA_mem ω).2])
  filter_upwards [condExp_add (hA2_int.sub h2CA_int) hC2_int m, condExp_sub hA2_int h2CA_int m,
    condExp_smul (μ := μ) (2 : ℝ) (fun ω ↦ C ω * A ω) m,
    condExp_mul_of_stronglyMeasurable_left hC_meas hCA_int hA_int,
    hA2_mono, condExp_smul (μ := μ) b A m, hCE] with ω hadd hsub hsm2 hca ha2 hba hce
  rw [← hexp_eq] at hadd
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
    at hadd hsub hsm2 hca hba
  have hsm2' : μ[fun ω' ↦ 2 * (C ω' * A ω') | m] ω = 2 * μ[fun ω' ↦ C ω' * A ω' | m] ω := hsm2
  have hca' : μ[fun ω' ↦ C ω' * A ω' | m] ω = C ω * μ[A | m] ω := hca
  have hba' : μ[fun ω' ↦ b * A ω' | m] ω = b * μ[A | m] ω := hba
  have h1 : μ[fun ω' ↦ A ω' ^ 2 | m] ω ≤ b * C ω := ha2.trans_eq (by rw [hba', hce])
  rw [hadd, hsub, hsm2', hca', hce_C2, hce]
  nlinarith [sq_nonneg (C ω)]

private lemma freedman_prefix_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {N : ℕ} {A C : ℕ → Ω → ℝ}
    {b R_A R_C p' : ℝ} (hb : 0 < b) (hRC : 0 < R_C)
    (hε_nn : 0 ≤ R_C - b - R_A) (hp' : p' ∈ Set.Ioo 0 1)
    (hquad : 2 * Real.log (1 / p') * (b * R_C + b * (R_C - b - R_A) / 3) ≤
      (R_C - b - R_A) ^ 2)
    (hA_meas : ∀ k < N, StronglyMeasurable[ℱ (k + 1)] (A k))
    (hC_meas : ∀ k < N, StronglyMeasurable[ℱ k] (C k))
    (hA_mem : ∀ k < N, ∀ ω, A k ω ∈ Set.Icc 0 b)
    (hC_mem : ∀ k < N, ∀ ω, C k ω ∈ Set.Icc 0 b)
    (hCE : ∀ k < N, μ[A k | ℱ k] =ᵐ[μ] C k) :
    μ.real {ω | ∑ k ∈ Finset.range N, A k ω ≤ R_A ∧
      R_C < ∑ k ∈ Finset.range N, C k ω} ≤ p' := by
  classical
  let G : ℕ → Ω → ℝ := fun k ω ↦
    if k < N ∧ ∑ j ∈ Finset.range (k + 1), C j ω ≤ R_C then 1 else 0
  let inc : ℕ → Ω → ℝ := fun k ω ↦ if k < N then G k ω * (C k ω - A k ω) else 0
  let M : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, inc k ω
  have hG_sm : ∀ k, StronglyMeasurable[ℱ k] (G k) := fun k ↦ by
    by_cases hk : k < N
    · have hsum_sm : StronglyMeasurable[ℱ k] (fun ω ↦ ∑ j ∈ Finset.range (k + 1), C j ω) :=
        Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
          (hC_meas j ((Finset.mem_range.mp hj).trans_le hk)).mono
            (ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      rw [show G k = {ω | ∑ j ∈ Finset.range (k + 1), C j ω ≤ R_C}.indicator (fun _ ↦ (1 : ℝ)) by
        ext ω; simp [G, hk, Set.indicator_apply]]
      exact stronglyMeasurable_const.indicator
        (measurableSet_le hsum_sm.measurable measurable_const)
    · rw [show G k = fun _ ↦ 0 by ext ω; simp [G, hk]]; exact stronglyMeasurable_const
  have hinc_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (inc k) := fun k ↦ by
    by_cases hk : k < N
    · rw [show inc k = fun ω ↦ G k ω * (C k ω - A k ω) by ext ω; simp [inc, hk]]
      exact ((hG_sm k).mono (ℱ.mono (Nat.le_succ k))).mul
        (((hC_meas k hk).mono (ℱ.mono (Nat.le_succ k))).sub (hA_meas k hk))
    · rw [show inc k = fun _ ↦ 0 by ext ω; simp [inc, hk]]; exact stronglyMeasurable_const
  have hadp : StronglyAdapted ℱ M := fun n ↦ by
    rw [show M n = ∑ k ∈ Finset.range n, inc k by ext ω; simp [M]]
    exact Finset.stronglyMeasurable_sum _ fun k hk ↦
      (hinc_sm k).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
  have hinc_bdd : ∀ k ω, |inc k ω| ≤ b := fun k ω ↦ by
    by_cases hk : k < N
    · simp only [inc, hk, ↓reduceIte, abs_mul]
      have hG_abs : |G k ω| ≤ 1 := by dsimp only [G]; split_ifs <;> norm_num
      have hCA_abs : |C k ω - A k ω| ≤ b :=
        abs_le.mpr ⟨by linarith [(hC_mem k hk ω).1, (hA_mem k hk ω).2],
          by linarith [(hC_mem k hk ω).2, (hA_mem k hk ω).1]⟩
      nlinarith [abs_nonneg (G k ω), abs_nonneg (C k ω - A k ω)]
    · simp [inc, hk, hb.le]
  have hM0 : M 0 =ᵐ[μ] 0 := ae_of_all _ fun ω ↦ by simp [M]
  have hL2 : ∀ n, MemLp (M n) 2 μ := fun n ↦ by
    have hbdd : ∀ m ω, |M m ω| ≤ m * b := fun m ω ↦ by
      induction m with
      | zero => simp [M]
      | succ k ih =>
        have hstep : M (k + 1) ω = M k ω + inc k ω := by simp [M, Finset.sum_range_succ]
        rw [hstep]
        exact (abs_add_le _ _).trans (by push_cast; linarith [hinc_bdd k ω])
    exact MemLp.of_bound ((hadp n).mono (ℱ.le n)).aestronglyMeasurable (n * b)
      (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hbdd n ω)
  have hintM : ∀ n, Integrable (M n) μ := fun n ↦ (hL2 n).integrable one_le_two
  have hint_inc : ∀ k, Integrable (inc k) μ := fun k ↦ by
    rw [show inc k = M (k + 1) - M k by ext ω; simp [M, Finset.sum_range_succ]]
    exact (hintM (k + 1)).sub (hintM k)
  have hA_int : ∀ {k}, k < N → Integrable (A k) μ := fun {k} hk ↦
    Integrable.of_bound ((hA_meas k hk).mono (ℱ.le (k + 1))).aestronglyMeasurable b
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hA_mem k hk ω).1]; exact (hA_mem k hk ω).2)
  have hC_int : ∀ {k}, k < N → Integrable (C k) μ := fun {k} hk ↦
    Integrable.of_bound ((hC_meas k hk).mono (ℱ.le k)).aestronglyMeasurable b
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hC_mem k hk ω).1]; exact (hC_mem k hk ω).2)
  have hsup : Supermartingale M ℱ μ := by
    refine supermartingale_nat hadp hintM fun k ↦ ?_
    rw [show M (k + 1) = M k + inc k by ext ω; simp [M, Finset.sum_range_succ]]
    have hMk : μ[M k | ℱ k] = M k := condExp_of_stronglyMeasurable (ℱ.le k) (hadp k) (hintM k)
    have hce_inc : μ[inc k | ℱ k] =ᵐ[μ] 0 := by
      by_cases hk : k < N
      · have heq_i : inc k = G k * (C k - A k) := by ext ω; simp [inc, hk]
        rw [heq_i]
        have hpull := condExp_mul_of_stronglyMeasurable_left (hG_sm k)
          (heq_i ▸ hint_inc k) ((hC_int hk).sub (hA_int hk))
        have hCk : μ[C k | ℱ k] = C k :=
          condExp_of_stronglyMeasurable (ℱ.le k) (hC_meas k hk) (hC_int hk)
        filter_upwards [hpull, condExp_sub (hC_int hk) (hA_int hk) (ℱ k), hCE k hk] with ω hp hs hce
        rw [hp, Pi.mul_apply, hs, Pi.sub_apply, hCk, hce, sub_self, mul_zero, Pi.zero_apply]
      · rw [show inc k = 0 by ext ω; simp [inc, hk], condExp_zero]
    filter_upwards [condExp_add (hintM k) (hint_inc k) (ℱ k), hce_inc] with ω ha hi
    rw [ha, Pi.add_apply, hMk, hi, Pi.zero_apply, add_zero]
  have hqv_step : ∀ k : ℕ, μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ if k < N then G k ω * (b * C k ω) else 0 := fun k ↦ by
    by_cases hk : k < N
    · have hG_sq : ∀ ω, G k ω ^ 2 = G k ω := fun ω ↦ by dsimp only [G]; split_ifs <;> simp
      have hG_nn : ∀ ω, 0 ≤ G k ω := fun ω ↦ by dsimp only [G]; split_ifs <;> norm_num
      have hsq_eq : (fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2) =
          G k * fun ω' ↦ (C k ω' - A k ω') ^ 2 := by
        ext ω'; simp only [M, inc, hk, ↓reduceIte, Finset.sum_range_succ, add_sub_cancel_left,
          Real.norm_eq_abs, sq_abs, mul_pow, Pi.mul_apply, hG_sq]
      have hCA2_int : Integrable (fun ω' ↦ (C k ω' - A k ω') ^ 2) μ :=
        Integrable.of_bound ((((hC_meas k hk).mono (ℱ.le k)).sub
          ((hA_meas k hk).mono (ℱ.le (k + 1)))).pow 2).aestronglyMeasurable (b ^ 2)
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (abs_le.mpr ⟨by linarith [(hC_mem k hk ω).1, (hA_mem k hk ω).2],
                by linarith [(hC_mem k hk ω).2, (hA_mem k hk ω).1]⟩) 2)
      have hGCA2_int : Integrable (G k * fun ω' ↦ (C k ω' - A k ω') ^ 2) μ := by
        rw [← hsq_eq]; exact ((hL2 (k + 1)).sub (hL2 k)).integrable_norm_pow (by norm_num)
      have hpull := condExp_mul_of_stronglyMeasurable_left (hG_sm k) hGCA2_int hCA2_int
      have hvar := condExp_sub_sq_le_bound (ℱ.le k) hb.le
        ((hA_meas k hk).mono (ℱ.le (k + 1))) (hA_int hk) (hC_meas k hk)
        (hA_mem k hk) (hC_mem k hk) (hCE k hk)
      rw [hsq_eq]
      filter_upwards [hpull, hvar] with ω hp hv
      simp only [hk, ↓reduceIte, hp, Pi.mul_apply]
      exact mul_le_mul_of_nonneg_left hv (hG_nn ω)
    · rw [show (fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2) = 0 by
        ext ω'; simp [M, inc, hk, Finset.sum_range_succ], condExp_zero]
      exact ae_of_all _ fun ω ↦ by simp [hk]
  have hqv_all : ∀ᵐ ω ∂μ, ∀ n : ℕ, predictableQuadVariation M ℱ μ n ω ≤ b * R_C := by
    rw [ae_all_iff]; intro n
    filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ hqv_step k]
      with ω hqvω
    rw [predictableQuadVariation_def]
    let S_f := (Finset.range n).filter (fun k ↦ k < N ∧ ∑ j ∈ Finset.range (k + 1), C j ω ≤ R_C)
    have hsum_le : ∑ k ∈ Finset.range n, (if k < N then G k ω * (b * C k ω) else 0) ≤ b * R_C := by
      have heq : ∑ k ∈ Finset.range n, (if k < N then G k ω * (b * C k ω) else 0) =
          b * ∑ k ∈ S_f, C k ω := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases h1 : k < N <;>
          by_cases h2 : ∑ j ∈ Finset.range (k + 1), C j ω ≤ R_C <;>
          simp [G, h1, h2]
      rw [heq]; refine mul_le_mul_of_nonneg_left ?_ hb.le
      by_cases hS : S_f.Nonempty
      · have hm_spec := (Finset.mem_filter.mp (S_f.max'_mem hS)).2
        exact (Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (S_f.le_max' k hk)))
          fun j hj _ ↦
            (hC_mem j (Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) hm_spec.1) ω).1).trans
          hm_spec.2
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]; exact hRC.le
    exact (Finset.sum_le_sum hqvω).trans hsum_le
  let E_good : Set Ω := {ω | ∀ n : ℕ, predictableQuadVariation M ℱ μ n ω ≤ b * R_C}
  have hnull : μ.real E_goodᶜ = 0 := by rw [measureReal_eq_zero_iff]; exact ae_iff.mp hqv_all
  let ε : ℝ := R_C - b - R_A
  have hsub : {ω | ∑ k ∈ Finset.range N, A k ω ≤ R_A ∧ R_C < ∑ k ∈ Finset.range N, C k ω} ⊆
      {ω | ∃ n : ℕ, ε ≤ M n ω ∧ predictableQuadVariation M ℱ μ n ω ≤ b * R_C} ∪ E_goodᶜ := by
    rintro ω ⟨hAω, hCω⟩
    by_cases hg : ω ∈ E_good
    · left
      let S_exc := (Finset.range N).filter (fun m ↦ R_C < ∑ j ∈ Finset.range (m + 1), C j ω)
      have hS_ne : S_exc.Nonempty := by
        have hN0 : 0 < N := by
          by_contra h0; have h0' : N = 0 := by omega
          simp [h0'] at hCω; linarith
        refine ⟨N - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
        rwa [Nat.sub_add_cancel hN0]
      let m := S_exc.min' hS_ne
      have hm_mem := Finset.mem_filter.mp (S_exc.min'_mem hS_ne)
      have hmN : m < N := Finset.mem_range.mp hm_mem.1
      have hG_m : ∀ j < m, G j ω = 1 := fun j hj ↦ by
        have hnot : j ∉ S_exc := fun hmem ↦ (S_exc.min'_le j hmem).not_gt hj
        simp only [S_exc, Finset.mem_filter, Finset.mem_range, not_and, not_lt] at hnot
        simp [G, hj.trans hmN, hnot (hj.trans hmN)]
      have hC_sum_le : ∑ j ∈ Finset.range m, C j ω ≤ R_C := by
        rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
        · simp [hm0, hRC.le]
        · have hnot : m - 1 ∉ S_exc := fun hmem ↦ (S_exc.min'_le (m - 1) hmem).not_gt (by omega)
          simp only [S_exc, Finset.mem_filter, Finset.mem_range, not_and, not_lt] at hnot
          have hle := hnot (by omega)
          rwa [Nat.sub_add_cancel hm_pos] at hle
      have hC_gt : R_C - b < ∑ j ∈ Finset.range m, C j ω := by
        have hsplit := Finset.sum_range_succ (fun j ↦ C j ω) m
        have hCm : C m ω ≤ b := (hC_mem m hmN ω).2
        have hm2 := hm_mem.2
        linarith
      have hA_sum_le : ∑ j ∈ Finset.range m, A j ω ≤ R_A :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmN.le)
          fun j hj _ ↦ (hA_mem j (Finset.mem_range.mp hj) ω).1).trans hAω
      have hMm : ε ≤ M m ω := by
        have hMeq : M m ω = ∑ j ∈ Finset.range m, C j ω - ∑ j ∈ Finset.range m, A j ω := by
          simp only [M, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp [inc, (Finset.mem_range.mp hj).trans hmN, hG_m j (Finset.mem_range.mp hj)]
        rw [hMeq]; dsimp only [ε]; linarith
      exact ⟨m, hMm, hg m⟩
    · exact Or.inr hg
  have hfreed := hsup.measureReal_exists_ge_and_predictableQuadVariation_le hM0 hL2 hb.le
    (fun k ↦ ae_of_all _ fun ω ↦ by
      rw [show M (k + 1) ω - M k ω = inc k ω by simp [M, Finset.sum_range_succ]]
      exact (le_abs_self _).trans (hinc_bdd k ω))
    hε_nn (mul_pos hb hRC)
  have hexp_le : Real.exp (-ε ^ 2 / (2 * (b * R_C + b * ε / 3))) ≤ p' := by
    have hden : 0 < 2 * (b * R_C + b * ε / 3) := by positivity
    have hfrac : -ε ^ 2 / (2 * (b * R_C + b * ε / 3)) ≤ -Real.log (1 / p') := by
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden]; dsimp only [ε]; linarith [hquad]
    exact (Real.exp_le_exp.mpr hfrac).trans_eq (by simp [Real.log_inv, Real.exp_log hp'.1])
  calc μ.real {ω | ∑ k ∈ Finset.range N, A k ω ≤ R_A ∧ R_C < ∑ k ∈ Finset.range N, C k ω}
      ≤ μ.real ({ω | ∃ n : ℕ, ε ≤ M n ω ∧ predictableQuadVariation M ℱ μ n ω ≤ b * R_C} ∪
          E_goodᶜ) := measureReal_mono hsub
    _ ≤ μ.real {ω | ∃ n : ℕ, ε ≤ M n ω ∧ predictableQuadVariation M ℱ μ n ω ≤ b * R_C} +
          μ.real E_goodᶜ := measureReal_union_le _ _
    _ = μ.real {ω | ∃ n : ℕ, ε ≤ M n ω ∧ predictableQuadVariation M ℱ μ n ω ≤ b * R_C} := by
        rw [hnull, add_zero]
    _ ≤ Real.exp (-ε ^ 2 / (2 * (b * R_C + b * ε / 3))) := hfreed
    _ ≤ p' := hexp_le

/-- **Step 3 low-count tail bound**: the number of non-target steps with fewer than `M₀` target
exploration visits exceeds `2 * S * A * H^2 * M₀ + 2 * H^2 * ι` with probability at most `p / 4`.
-/
lemma measureReal_lowCount_explore_gt_le {Ω S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] [Nonempty S] {mΩ : MeasurableSpace Ω} {M : EpisodicMDP S A}
    {πDag : DetPolicy S A} {p : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {K : ℕ} {tr : EpisodicRollout Ω S A}
    (hπ : IsTargetPolicy M πDag) (hatt : IsLCBHAttack M πDag p μ ℱ K tr)
    (hH : 0 < M.horizon) (hK : 0 < K) (hp : p ∈ Set.Ioo 0 1) (M₀ : ℕ) :
    let ι := lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p
    μ.real {ω | 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
        (M.horizon : ℝ) ^ 2 * (M₀ : ℝ) + 2 * (M.horizon : ℝ) ^ 2 * ι <
      ∑ k ∈ Finset.range K, ∑ h ∈ Finset.range M.horizon,
        stepExploreInd tr πDag M.horizon M₀ ι k h ω} ≤ p / 4 := by
  classical
  intro ι
  let H := M.horizon
  let T := K * H
  let ℱ_step := stepFiltration ℱ H
  let Z_U : ℕ → Ω → ℝ := fun idx ω ↦ stepExploreInd tr πDag H M₀ ι (idx / H) (idx % H) ω
  let Y_U : ℕ → Ω → ℝ := fun idx ω ↦ stepAttackInd tr πDag (idx / H) (idx % H) ω
  let D_U : ℕ → Ω → ℝ := fun idx ω ↦ Y_U idx ω * Z_U idx ω - (1 / (H : ℝ)) * Z_U idx ω
  let a_U : ℕ → Ω → ℝ := fun idx ω ↦ -(1 / (H : ℝ)) * Z_U idx ω
  let b_U : ℕ → Ω → ℝ := fun idx ω ↦ (1 - 1 / (H : ℝ)) * Z_U idx ω
  have hZ_meas : ∀ idx < T, StronglyMeasurable[ℱ_step idx] (Z_U idx) := fun idx hidx ↦ by
    dsimp only [ℱ_step, Z_U]
    rw [stepFiltration_apply]
    exact stronglyMeasurable_stepExploreInd hatt.exec πDag M₀ ι
      (Nat.div_lt_of_lt_mul (by rwa [mul_comm])) (Nat.mod_lt _ hH)
  have hZ_bool : ∀ idx < T, ∀ ω, Z_U idx ω = 0 ∨ Z_U idx ω = 1 := fun idx _ ω ↦ by
    dsimp only [Z_U]; rw [stepExploreInd_def]; split_ifs <;> simp
  have hD_meas : ∀ idx < T, StronglyMeasurable[ℱ_step (idx + 1)] (D_U idx) := fun idx hidx ↦ by
    have hk : idx / H < K := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hY_m : StronglyMeasurable[ℱ_step (idx + 1)] (Y_U idx) := by
      dsimp only [ℱ_step, Y_U]
      rw [stepFiltration_apply]
      exact (stronglyMeasurable_stepAttackInd hatt.exec πDag hk (Nat.mod_lt _ hH)).mono
        (ℱ.mono actIdx_le_agentIdx_next)
    exact (hY_m.mul ((hZ_meas idx hidx).mono (ℱ_step.mono (Nat.le_succ idx)))).sub
      (((hZ_meas idx hidx).mono (ℱ_step.mono (Nat.le_succ idx))).const_mul _)
  have hD_int : ∀ idx < T, Integrable (D_U idx) μ := fun idx hidx ↦ by
    refine Integrable.of_bound ((hD_meas idx hidx).mono (ℱ_step.le _)).aestronglyMeasurable 2
      (ae_of_all _ fun ω ↦ ?_)
    have hZ01 : Z_U idx ω ∈ Set.Icc (0 : ℝ) 1 := by
      rcases hZ_bool idx hidx ω with h | h <;> simp [h]
    have hY01 : Y_U idx ω ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [Y_U]; rw [stepAttackInd_def]; split_ifs <;> norm_num
    have hH1 : 1 / (H : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hH)).mpr (by exact_mod_cast hH)⟩
    rw [Real.norm_eq_abs, abs_le]; dsimp only [D_U]
    exact ⟨by nlinarith [hZ01.1, hZ01.2, hY01.1, hH1.2],
      by nlinarith [hZ01.1, hZ01.2, hY01.2, hH1.1]⟩
  have hD_mean : ∀ idx < T, μ[D_U idx | ℱ_step idx] =ᵐ[μ] 0 := fun idx hidx ↦ by
    have hk : idx / H < K := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hh : idx % H < H := Nat.mod_lt _ hH
    have hZ_sm : StronglyMeasurable[ℱ (agentIdx H (idx / H) (idx % H))] (Z_U idx) := by
      have h := hZ_meas idx hidx
      rwa [stepFiltration_apply] at h
    have hZ_int : Integrable (fun ω ↦ (1 / (H : ℝ)) * Z_U idx ω) μ :=
      (Integrable.of_bound (hZ_sm.mono (ℱ.le _)).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by rcases hZ_bool idx hidx ω with h | h <;> simp [h])).const_mul _
    have hYZ_int : Integrable (fun ω ↦ Y_U idx ω * Z_U idx ω) μ := by
      refine Integrable.of_bound ((((stronglyMeasurable_stepAttackInd hatt.exec πDag hk hh).mono
        (ℱ.le _)).mul (hZ_sm.mono (ℱ.le _))).aestronglyMeasurable) 1 (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |Y_U idx ω| ≤ 1 := by
        dsimp only [Y_U]; rw [stepAttackInd_def]; split_ifs <;> norm_num
      have h2 : |Z_U idx ω| ≤ 1 := by rcases hZ_bool idx hidx ω with h | h <;> norm_num [h]
      exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hce_YZ := condExp_stepAttackInd_mul hπ hatt hk hh hZ_sm (B := 1)
      (fun ω ↦ by rcases hZ_bool idx hidx ω with h | h <;> norm_num [h])
      (fun ω ↦ by
        dsimp only [Z_U]
        rw [stepExploreInd_def, stepNonTargetInd_def]
        by_cases h1 : tr.agentAct (idx / H) (idx % H) ω ≠
            πDag (idx % H) (tr.state (idx / H) (idx % H) ω) <;>
          by_cases h2 : stepExploreCount tr πDag H ι (idx / H) (idx % H) ω < M₀ <;>
          simp [h1, h2])
    have hce_Z : μ[fun ω ↦ (1 / (H : ℝ)) * Z_U idx ω | ℱ_step idx] =
        fun ω ↦ (1 / (H : ℝ)) * Z_U idx ω :=
      condExp_of_stronglyMeasurable (ℱ_step.le _) ((hZ_meas idx hidx).const_mul _) hZ_int
    filter_upwards [condExp_sub hYZ_int hZ_int (ℱ_step idx), hce_YZ] with ω hs hY
    change μ[(fun ω ↦ Y_U idx ω * Z_U idx ω) - fun ω ↦ (1 / (H : ℝ)) * Z_U idx ω |
      ℱ_step idx] ω = 0
    rw [hs, Pi.sub_apply, hce_Z]
    have hY' : μ[fun ω' ↦ Y_U idx ω' * Z_U idx ω' | ℱ_step idx] ω = (1 / (H : ℝ)) * Z_U idx ω := by
      dsimp only [ℱ_step]; rwa [stepFiltration_apply]
    rw [hY', sub_self]
  let u : ℝ := (4 * (T : ℝ) / p) ^ (1 / 4 : ℝ)
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.mul_pos hK hH
  have hu_ge1 : 1 ≤ u := Real.one_le_rpow (by rw [le_div_iff₀ hp.1]; linarith [hp.2]) (by norm_num)
  have htail := measureReal_activeSum_pos_ucb_lower_le (P := μ) (ℱ := ℱ_step) (𝒢 := ℱ_step)
    (fun _ ↦ le_rfl) (fun idx ↦ ℱ_step.mono (Nat.le_succ idx)) hZ_meas hZ_bool
    (a := a_U) (b := b_U) (fun idx hidx ↦ (hZ_meas idx hidx).const_mul _)
    (fun idx hidx ↦ (hZ_meas idx hidx).const_mul _) hD_meas hD_int hD_mean
    (fun idx hidx ↦ ae_of_all _ fun ω ↦ by
      rcases hZ_bool idx hidx ω with hZ | hZ
      · simp [D_U, a_U, b_U, hZ]
      · have hY01 : Y_U idx ω = 0 ∨ Y_U idx ω = 1 := by
          dsimp only [Y_U]; rw [stepAttackInd_def]; split_ifs <;> simp
        rcases hY01 with hY | hY <;> simp [D_U, a_U, b_U, hZ, hY])
    (fun idx _ ↦ ae_of_all _ fun ω ↦ by dsimp only [a_U, b_U]; linarith) hu_ge1
  have h4Tp_pos : 0 < 4 * (T : ℝ) / p := div_pos (mul_pos (by norm_num) (by positivity)) hp.1
  have hu4 : (T : ℝ) / u ^ 4 = p / 4 := by
    have hpow : u ^ 4 = 4 * (T : ℝ) / p := by
      dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul h4Tp_pos.le]; norm_num
    rw [hpow]; have hT_ne : (T : ℝ) ≠ 0 := by positivity
    field_simp [hT_ne, hp.1.ne']
  have hι_bounds := lcbIota_bounds hπ hH hK hp
  have hlog_le : Real.log u ≤ ι / 4 := by
    have hS1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
    have hA2 : (2 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast hπ.two_le_card_act hH
    have hlog4 : Real.log (4 * (T : ℝ) / p) ≤ ι := by
      dsimp only [ι]
      rw [lcbIota_def]
      refine Real.log_le_log (div_pos (mul_pos (by norm_num)
        (Nat.cast_pos.mpr (Nat.mul_pos hK hH))) hp.1) ?_
      have hSA : (2 : ℝ) ≤ (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by nlinarith
      have hKH : (0 : ℝ) ≤ (K : ℝ) * (H : ℝ) := by positivity
      rw [div_le_div_iff_of_pos_right hp.1]; dsimp only [T]; rw [Nat.cast_mul]; nlinarith
    dsimp only [u]; rw [Real.log_rpow h4Tp_pos]; linarith
  have hsub : {ω | 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
        (H : ℝ) ^ 2 * (M₀ : ℝ) + 2 * (H : ℝ) ^ 2 * ι <
      ∑ k ∈ Finset.range K, ∑ h ∈ Finset.range H, stepExploreInd tr πDag H M₀ ι k h ω} ⊆
      {ω | 0 < ∑ idx ∈ Finset.range T, Z_U idx ω ∧
        ∑ idx ∈ Finset.range T, D_U idx ω ≤
          -Real.sqrt (2 * (∑ idx ∈ Finset.range T, Z_U idx ω) * Real.log u)} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hW_eq : ∑ idx ∈ Finset.range T, Z_U idx ω =
        ∑ k ∈ Finset.range K, ∑ h ∈ Finset.range H, stepExploreInd tr πDag H M₀ ι k h ω := by
      dsimp only [T, Z_U]
      exact sum_range_mul_eq K H hH (fun k h ↦ stepExploreInd tr πDag H M₀ ι k h ω)
    have hW_nn : 0 ≤ ∑ idx ∈ Finset.range T, Z_U idx ω :=
      Finset.sum_nonneg fun idx _ ↦ by
        dsimp only [Z_U]; rw [stepExploreInd_def]; split_ifs <;> norm_num
    have hι_nn : 0 ≤ ι := by linarith [hι_bounds.2.2]
    refine ⟨hW_eq ▸ lt_of_le_of_lt (by positivity) hω, ?_⟩
    by_contra hnot
    have hgt := not_le.mp hnot
    have hYU_le := sum_stepAttackInd_mul_stepExploreInd_le hatt M₀ ω
    have hYU_eq : ∑ idx ∈ Finset.range T, Y_U idx ω * Z_U idx ω =
        ∑ k ∈ Finset.range K, ∑ h ∈ Finset.range H,
          stepAttackInd tr πDag k h ω * stepExploreInd tr πDag H M₀ ι k h ω :=
      sum_range_mul_eq K H hH
        (fun k h ↦ stepAttackInd tr πDag k h ω * stepExploreInd tr πDag H M₀ ι k h ω)
    have hD_eq : ∑ idx ∈ Finset.range T, D_U idx ω =
        ∑ idx ∈ Finset.range T, Y_U idx ω * Z_U idx ω -
          (1 / (H : ℝ)) * ∑ idx ∈ Finset.range T, Z_U idx ω := by
      simp only [D_U, Finset.sum_sub_distrib, Finset.mul_sum]
    have hsqrt_le : (H : ℝ) * Real.sqrt (2 * (∑ idx ∈ Finset.range T, Z_U idx ω) * Real.log u) ≤
        (1 / 2 : ℝ) * ∑ idx ∈ Finset.range T, Z_U idx ω + (1 / 4 : ℝ) * (H : ℝ) ^ 2 * ι := by
      have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg hu_ge1
      have h1 : (H : ℝ) * Real.sqrt (2 * (∑ idx ∈ Finset.range T, Z_U idx ω) * Real.log u) ≤
          Real.sqrt ((∑ idx ∈ Finset.range T, Z_U idx ω) * ((H : ℝ) ^ 2 * ι / 2)) := by
        conv_lhs =>
          rw [← Real.sqrt_sq (Nat.cast_nonneg H), ← Real.sqrt_mul (sq_nonneg (H : ℝ))]
        refine Real.sqrt_le_sqrt ?_
        have hmul : 2 * (∑ idx ∈ Finset.range T, Z_U idx ω) * Real.log u ≤
            2 * (∑ idx ∈ Finset.range T, Z_U idx ω) * (ι / 4) := by gcongr
        nlinarith [sq_nonneg (H : ℝ)]
      have h2 : ((∑ idx ∈ Finset.range T, Z_U idx ω) * ((H : ℝ) ^ 2 * ι / 2)) ≤
          ((1 / 2 : ℝ) * ∑ idx ∈ Finset.range T, Z_U idx ω +
            (1 / 4 : ℝ) * (H : ℝ) ^ 2 * ι) ^ 2 := by
        nlinarith [sq_nonneg ((1 / 2 : ℝ) * ∑ idx ∈ Finset.range T, Z_U idx ω -
          (1 / 4 : ℝ) * (H : ℝ) ^ 2 * ι)]
      exact h1.trans ((Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (by positivity)))
    have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
    have hbound : ∑ idx ∈ Finset.range T, Z_U idx ω <
        (H : ℝ) * ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) * (M₀ : ℝ)) +
        (H : ℝ) * Real.sqrt (2 * (∑ idx ∈ Finset.range T, Z_U idx ω) * Real.log u) := by
      rw [hD_eq, hYU_eq] at hgt
      have hmul := mul_lt_mul_of_pos_left hgt hH_pos
      rw [mul_neg, mul_sub] at hmul
      have hsimp : (H : ℝ) * ((1 / (H : ℝ)) * ∑ idx ∈ Finset.range T, Z_U idx ω) =
          ∑ idx ∈ Finset.range T, Z_U idx ω := by field_simp [hH_pos.ne']
      have hYU_mul : (H : ℝ) * ∑ k ∈ Finset.range K, ∑ h ∈ Finset.range H,
            stepAttackInd tr πDag k h ω * stepExploreInd tr πDag H M₀ ι k h ω ≤
          (H : ℝ) * ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) * (M₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left hYU_le hH_pos.le
      linarith
    have hW_lt : ∑ idx ∈ Finset.range T, Z_U idx ω <
        2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) ^ 2 * (M₀ : ℝ) +
        2 * (H : ℝ) ^ 2 * ι := by nlinarith [sq_nonneg (H : ℝ)]
    linarith [hW_eq, hW_lt]
  exact (measureReal_mono hsub).trans (htail.trans_eq hu4)

/-- **Step 4 low-count bonus tail bound**: the total realized exploration bonus `∑ epBonus` exceeds
`R_U` with probability at most `p / 4`. -/
lemma measureReal_lowCount_bonus_gt_le {Ω S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] [Nonempty S] {mΩ : MeasurableSpace Ω} {M : EpisodicMDP S A}
    {πDag : DetPolicy S A} {p : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {K : ℕ} {tr : EpisodicRollout Ω S A}
    (hπ : IsTargetPolicy M πDag) (hatt : IsLCBHAttack M πDag p μ ℱ K tr)
    (hH : 0 < M.horizon) (hK : 0 < K) (hp : p ∈ Set.Ioo 0 1) {M₀ : ℕ} (hM₀ : 0 < M₀) :
    let H := M.horizon
    let ι := lcbIota (Fintype.card S) (Fintype.card A) K H p
    let S₀ := (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) *
      (2 + 4 * Real.exp 1 * Real.sqrt (2 * ι * (M₀ : ℝ)))
    let R_U := 2 * (H : ℝ) * S₀ + 16 * (H : ℝ) * Real.log (4 / p) + 4 * (H : ℝ)
    μ.real {ω | R_U < ∑ k ∈ Finset.range K, epBonus tr πDag H M₀ ι k ω} ≤ p / 4 := by
  classical
  intro H ι S₀ R_U
  let T := K * H
  let ℱ_step := stepFiltration ℱ H
  have hι_nn : 0 ≤ ι := by linarith [(lcbIota_bounds hπ hH hK hp).2.2]
  have hS₀_nn : 0 ≤ S₀ := by dsimp only [S₀]; positivity
  let L : ℝ := Real.log (4 / p)
  have hL_pos : 0 < L := Real.log_pos (by rw [one_lt_div hp.1]; linarith [hp.2])
  let A_r : ℕ → Ω → ℝ := fun idx ω ↦
    stepAttackInd tr πDag (idx / H) (idx % H) ω *
      stepBonus tr πDag H M₀ ι (idx / H) (idx % H) ω
  let C_r : ℕ → Ω → ℝ := fun idx ω ↦
    (1 / (H : ℝ)) * stepBonus tr πDag H M₀ ι (idx / H) (idx % H) ω
  have hC_meas : ∀ idx < T, StronglyMeasurable[ℱ_step idx] (C_r idx) := fun idx hidx ↦ by
    dsimp only [ℱ_step, C_r]
    rw [stepFiltration_apply]
    exact (stronglyMeasurable_stepBonus hatt.exec πDag M₀ ι
      (Nat.div_lt_of_lt_mul (by rwa [mul_comm])) (Nat.mod_lt _ hH)).const_mul _
  have hA_meas : ∀ idx < T, StronglyMeasurable[ℱ_step (idx + 1)] (A_r idx) := fun idx hidx ↦ by
    have hk : idx / H < K := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hh : idx % H < H := Nat.mod_lt _ hH
    have hY_m : StronglyMeasurable[ℱ_step (idx + 1)]
        (stepAttackInd tr πDag (idx / H) (idx % H)) := by
      rw [stepFiltration_apply]
      exact (stronglyMeasurable_stepAttackInd hatt.exec πDag hk hh).mono
        (ℱ.mono actIdx_le_agentIdx_next)
    have hB_m : StronglyMeasurable[ℱ_step idx]
        (stepBonus tr πDag H M₀ ι (idx / H) (idx % H)) := by
      rw [stepFiltration_apply]
      exact stronglyMeasurable_stepBonus hatt.exec πDag M₀ ι hk hh
    exact hY_m.mul (hB_m.mono (ℱ_step.mono (Nat.le_succ idx)))
  have hA_mem : ∀ idx < T, ∀ ω, A_r idx ω ∈ Set.Icc (0 : ℝ) 2 := fun idx _ ω ↦ by
    have hb := stepBonus_mem_Icc tr πDag H M₀ ι (idx / H) (idx % H) ω
    dsimp only [A_r]; rw [stepAttackInd_def]; split_ifs <;> simp [hb.1, hb.2]
  have hC_mem : ∀ idx < T, ∀ ω, C_r idx ω ∈ Set.Icc (0 : ℝ) 2 := fun idx _ ω ↦ by
    have hb := stepBonus_mem_Icc tr πDag H M₀ ι (idx / H) (idx % H) ω
    have hH1 : 1 / (H : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hH)).mpr (by exact_mod_cast hH)⟩
    exact ⟨mul_nonneg hH1.1 hb.1, (mul_le_mul hH1.2 hb.2 hb.1 zero_le_one).trans_eq (one_mul 2)⟩
  have hCE : ∀ idx < T, μ[A_r idx | ℱ_step idx] =ᵐ[μ] C_r idx := fun idx hidx ↦ by
    have hk : idx / H < K := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hh : idx % H < H := Nat.mod_lt _ hH
    dsimp only [ℱ_step]; rw [stepFiltration_apply]
    exact condExp_stepAttackInd_mul hπ hatt hk hh
      (stronglyMeasurable_stepBonus hatt.exec πDag M₀ ι hk hh) (B := 2)
      (fun ω ↦ by
        have hb := stepBonus_mem_Icc tr πDag H M₀ ι (idx / H) (idx % H) ω
        rw [abs_of_nonneg hb.1]; exact hb.2)
      (fun ω ↦ by
        rw [stepBonus_def, stepExploreInd_def, stepNonTargetInd_def]
        by_cases h1 : tr.agentAct (idx / H) (idx % H) ω ≠
            πDag (idx % H) (tr.state (idx / H) (idx % H) ω) <;>
          by_cases h2 : stepExploreCount tr πDag H ι (idx / H) (idx % H) ω < M₀ <;>
          simp [h1, h2])
  let R_C : ℝ := 2 * S₀ + 16 * L + 4
  have hRC_pos : 0 < R_C := by dsimp only [R_C]; linarith [hS₀_nn, hL_pos]
  have hε_nn : 0 ≤ R_C - 2 - S₀ := by dsimp only [R_C]; linarith
  have hquad : 2 * Real.log (1 / (p / 4)) * (2 * R_C + 2 * (R_C - 2 - S₀) / 3) ≤
      (R_C - 2 - S₀) ^ 2 := by
    rw [show 1 / (p / 4) = 4 / p by ring]
    have hdiff : (R_C - 2 - S₀) ^ 2 - 2 * L * (2 * R_C + 2 * (R_C - 2 - S₀) / 3) =
        S₀ ^ 2 + 4 * S₀ + 4 + (68 / 3 : ℝ) * S₀ * L + (136 / 3 : ℝ) * L +
          (512 / 3 : ℝ) * L ^ 2 := by dsimp only [R_C]; ring
    have hpos : 0 ≤ S₀ ^ 2 + 4 * S₀ + 4 + (68 / 3 : ℝ) * S₀ * L + (136 / 3 : ℝ) * L +
        (512 / 3 : ℝ) * L ^ 2 := by positivity
    change 2 * L * (2 * R_C + 2 * (R_C - 2 - S₀) / 3) ≤ (R_C - 2 - S₀) ^ 2; linarith
  have hp4 : p / 4 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hfreed := freedman_prefix_bound (μ := μ) (ℱ := ℱ_step) (N := T) (A := A_r) (C := C_r)
    zero_lt_two hRC_pos hε_nn hp4 hquad hA_meas hC_meas hA_mem hC_mem hCE
  have hsub : {ω | R_U < ∑ k ∈ Finset.range K, epBonus tr πDag H M₀ ι k ω} ⊆
      {ω | ∑ idx ∈ Finset.range T, A_r idx ω ≤ S₀ ∧ R_C < ∑ idx ∈ Finset.range T, C_r idx ω} :=
    fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, epBonus_def] at hω ⊢
    refine ⟨?_, ?_⟩
    · rw [sum_range_mul_eq K H hH (fun k h ↦ stepAttackInd tr πDag k h ω *
          stepBonus tr πDag H M₀ ι k h ω)]
      exact sum_stepAttackInd_mul_stepBonus_le hH hatt hM₀ hι_nn ω
    · rw [show ∑ idx ∈ Finset.range T, C_r idx ω =
          (1 / (H : ℝ)) * ∑ k ∈ Finset.range K, ∑ h ∈ Finset.range H,
            stepBonus tr πDag H M₀ ι k h ω by
        dsimp only [C_r, T]
        rw [← Finset.mul_sum, sum_range_mul_eq K H hH (fun k h ↦ stepBonus tr πDag H M₀ ι k h ω)]]
      have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
      rw [one_div, inv_mul_eq_div, lt_div_iff₀ hH_pos]
      have hR_U_eq : R_U = R_C * (H : ℝ) := by dsimp only [R_U, R_C, L]; ring
      linarith
  exact (measureReal_mono hsub).trans hfreed

/-- **Step 5 conditional-bonus tail bound**: given `∑ epBonus ≤ R_U`, the cumulative clamped
conditional bonus `∑ epCondBonus` exceeds `R_B = 2 R_U + 24 H log(4/p) + 6 H` with probability at
most `p / 4`. -/
lemma measureReal_lowCount_condBonus_gt_le {Ω S A : Type*} [Fintype S] [Fintype A]
    {mΩ : MeasurableSpace Ω} {M : EpisodicMDP S A}
    {πDag : DetPolicy S A} {p : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {K : ℕ} {tr : EpisodicRollout Ω S A}
    (hM : IsPoisonedExecution M μ ℱ K tr) (hH : 0 < M.horizon) (hp : p ∈ Set.Ioo 0 1)
    (M₀ : ℕ) (R_U : ℝ) (hRU : 0 ≤ R_U) :
    let H := M.horizon
    let ι := lcbIota (Fintype.card S) (Fintype.card A) K H p
    let R_B := 2 * R_U + 24 * (H : ℝ) * Real.log (4 / p) + 6 * (H : ℝ)
    μ.real {ω | ∑ k ∈ Finset.range K, epBonus tr πDag H M₀ ι k ω ≤ R_U ∧
      R_B < ∑ k ∈ Finset.range K, epCondBonus μ ℱ tr πDag H M₀ ι k ω} ≤ p / 4 := by
  intro H ι R_B
  let L : ℝ := Real.log (4 / p)
  have hL_pos : 0 < L := Real.log_pos (by rw [one_lt_div hp.1]; linarith [hp.2])
  have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
  have hb_pos : 0 < 2 * (H : ℝ) := by positivity
  have hHL : 0 ≤ (H : ℝ) * L := mul_nonneg hH_pos.le hL_pos.le
  have hRB_pos : 0 < R_B := by dsimp only [R_B]; linarith
  have hε_nn : 0 ≤ R_B - 2 * (H : ℝ) - R_U := by dsimp only [R_B]; linarith
  have hp4 : p / 4 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hquad : 2 * Real.log (1 / (p / 4)) *
      (2 * (H : ℝ) * R_B + 2 * (H : ℝ) * (R_B - 2 * (H : ℝ) - R_U) / 3) ≤
      (R_B - 2 * (H : ℝ) - R_U) ^ 2 := by
    rw [show 1 / (p / 4) = 4 / p by ring]
    have hdiff : (R_B - 2 * (H : ℝ) - R_U) ^ 2 -
        2 * L * (2 * (H : ℝ) * R_B + 2 * (H : ℝ) * (R_B - 2 * (H : ℝ) - R_U) / 3) =
        R_U ^ 2 + (116 / 3 : ℝ) * R_U * ((H : ℝ) * L) + 8 * R_U * (H : ℝ) +
          448 * ((H : ℝ) * L) ^ 2 + (488 / 3 : ℝ) * ((H : ℝ) * L) * (H : ℝ) +
          16 * (H : ℝ) ^ 2 := by dsimp only [R_B]; ring
    have hpos : 0 ≤ R_U ^ 2 + (116 / 3 : ℝ) * R_U * ((H : ℝ) * L) + 8 * R_U * (H : ℝ) +
        448 * ((H : ℝ) * L) ^ 2 + (488 / 3 : ℝ) * ((H : ℝ) * L) * (H : ℝ) +
        16 * (H : ℝ) ^ 2 := by positivity
    change 2 * L * (2 * (H : ℝ) * R_B + 2 * (H : ℝ) * (R_B - 2 * (H : ℝ) - R_U) / 3) ≤
      (R_B - 2 * (H : ℝ) - R_U) ^ 2
    linarith
  exact freedman_prefix_bound hb_pos hRB_pos hε_nn hp4 hquad
    (fun k hk ↦ stronglyMeasurable_epBonus hM πDag M₀ ι hk)
    (fun k _ ↦ stronglyMeasurable_epCondBonus tr πDag H M₀ ι k)
    (fun k _ ω ↦ epBonus_mem_Icc tr πDag H M₀ ι k ω)
    (fun k _ ω ↦ by
      rw [epCondBonus_def]; exact ⟨le_min (by positivity) (le_max_left _ _), min_le_left _ _⟩)
    (fun k hk ↦ condExp_epBonus_eq hM πDag M₀ ι hk)

end LowCountConcentration

end Papers.arxiv_2110_04471
