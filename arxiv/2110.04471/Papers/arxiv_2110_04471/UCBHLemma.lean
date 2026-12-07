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

public import Papers.arxiv_2110_04471.LCBHConfidence
public import Papers.arxiv_2110_04471.UCBHWeights

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Repaired Lemma 4: Optimism and Q-Table Concentration under LCB-H on UCB-H

Formalizes the simultaneous good event `ucbGoodEvent`, its `1 - 3p` probability guarantee, UCB-H
optimism `detValue_le_ucbVTable_of_E1_E2`, and the repaired recursive Q-table upper and lower
bounds (Lemma 4, `lem:LCBHonUCBH`) under standard Lean axioms for Guanlin Liu and Lifeng Lai,
*Provably Efficient Black-Box Action Poisoning Attacks Against Reinforcement Learning*
(`arXiv:2110.04471v2`).

## Main declarations

- `Papers.arxiv_2110_04471.ucbGoodEvent`,
  `Papers.arxiv_2110_04471.IsPoisonedExecution.measureReal_compl_ucbE1E2_le`,
  `Papers.arxiv_2110_04471.IsLCBHAttack.measureReal_compl_ucbGoodEvent_le`,
  `Papers.arxiv_2110_04471.IsLCBHAttack.measureReal_ucbGoodEvent_ge`:
  simultaneous high-probability concentration event $\mathcal{E}_1 \cap \mathcal{E}_2 \cap
  \mathcal{E}_{\mathrm{LCB}}$ and its `1 - 2p` / `1 - 3p` probability bounds.
- `Papers.arxiv_2110_04471.ucbVTable_eq_min_sup`,
  `Papers.arxiv_2110_04471.IsUCBHAgent.ucbVTable_le_ucbQTable_agentAct`:
  exact representation of `ucbVTable` as the clipped maximum over `ucbQTable`.
- `Papers.arxiv_2110_04471.ucbQTable_target_bounds_of_E1_E2`,
  `Papers.arxiv_2110_04471.detValue_le_ucbVTable_of_E1_E2`,
  `Papers.arxiv_2110_04471.detValue_le_ucbQTable_target_of_E1_E2`,
  `Papers.arxiv_2110_04471.IsUCBHAgent.detValue_le_ucbQTable_agentAct_of_E1_E2`,
  `Papers.arxiv_2110_04471.ucbQTable_sub_target_le_of_ucbGoodEvent`:
  repaired Lemma 4 (`lem:LCBHonUCBH`) optimism and one-step recursive $Q$-table inequalities.

## Source correspondence

- `RL_action_attack_final.tex:751-768, 789-898` (Lemma `\label{lem:LCBHonUCBH}` and its proof).

## Formalization Notes

In `RL_action_attack_final.tex:752`, Lemma `\label{lem:LCBHonUCBH}` states `c > 0`, whereas the
lower bound `(c H - 2(H - 1 - h) - 2) ≥ 0` used for optimism (`RL_action_attack_final.tex:872`)
requires `2 ≤ c`, and `ucbBeta` carries the factor `2 c H` matching `∑ α_t^i b_i ≤ 2 b_t`.
Additionally, in `RL_action_attack_final.tex:867`, the intermediate inequality
`L_h^k(s, \tilde{a}_h^k) ≥ Q_h^\dag(s, \tilde{a}_h^k) - 2 B_h(N_h^k(s, \tilde{a}_h^k))` fails
when `N_h^k(s, \tilde{a}_h^k) = 0` (since `L_h^k = -∞`), though the resulting bound
`Q_h^\dag(s, \tilde{a}_h^k) - Q_h^\dag(s, \pi_h^-(s)) ≤ 2 B_h(N_h^k(s, \tilde{a}_h^k))` remains
true because `B_h(0) = H` and `Q_h^\dag ∈ [0, H]`; we prove both the `N = 0` and `0 < N` cases
directly. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2110_04471

/-! ### Simultaneous Good Event and High-Probability Bounds -/

section GoodEvent

/-- Simultaneous good event $\mathcal{E}_1 \cap \mathcal{E}_2 \cap \mathcal{E}_{\mathrm{LCB}}$
(`RL_action_attack_final.tex:752, 879`). -/
def ucbGoodEvent {Ω S A : Type*} [Fintype S] [Fintype A]
    (M : EpisodicMDP S A) (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A)
    (p : ℝ) (K : ℕ) : Set Ω :=
  ucbEventE1 M tr πDag p K ∩ ucbEventE2 M tr p K ∩ lcbConcentrationEvent M tr πDag p K

lemma ucbGoodEvent_def {Ω S A : Type*} [Fintype S] [Fintype A]
    (M : EpisodicMDP S A) (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A)
    (p : ℝ) (K : ℕ) :
    ucbGoodEvent M tr πDag p K =
      ucbEventE1 M tr πDag p K ∩ ucbEventE2 M tr p K ∩ lcbConcentrationEvent M tr πDag p K := by
  rfl

@[simp]
lemma mem_ucbGoodEvent_iff {Ω S A : Type*} [Fintype S] [Fintype A]
    {M : EpisodicMDP S A} {tr : EpisodicRollout Ω S A} {πDag : DetPolicy S A}
    {p : ℝ} {K : ℕ} {ω : Ω} :
    ω ∈ ucbGoodEvent M tr πDag p K ↔
      ω ∈ ucbEventE1 M tr πDag p K ∧ ω ∈ ucbEventE2 M tr p K ∧
        ω ∈ lcbConcentrationEvent M tr πDag p K := by
  simp only [ucbGoodEvent, Set.mem_inter_iff, and_assoc]

private lemma measureReal_ge_of_compl_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Set Ω} {δ : ℝ} (hcompl : μ.real Eᶜ ≤ δ) :
    1 - δ ≤ μ.real E := by
  have huniv : Set.univ ⊆ E ∪ Eᶜ := (Set.union_compl_self E).symm.subset
  have h1 : (1 : ℝ) ≤ μ.real E + μ.real Eᶜ :=
    (probReal_univ.symm.le.trans (measureReal_mono huniv (measure_ne_top μ _))).trans
      (measureReal_union_le E Eᶜ)
  linarith

/-- Failure probability of `ucbEventE1 ∩ ucbEventE2` is at most `2 * p`. -/
theorem IsPoisonedExecution.measureReal_compl_ucbE1E2_le {Ω S A : Type*}
    [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] {mΩ : MeasurableSpace Ω}
    {M : EpisodicMDP S A} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {K : ℕ}
    {tr : EpisodicRollout Ω S A} [IsProbabilityMeasure μ]
    (hM : IsPoisonedExecution M μ ℱ K tr) (hM_bdd : IsBoundedReward M)
    (πDag : DetPolicy S A) (hH : 0 < M.horizon) (hK : 0 < K) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    μ.real (ucbEventE1 M tr πDag p K ∩ ucbEventE2 M tr p K)ᶜ ≤ 2 * p := by
  rw [Set.compl_inter]
  refine (measureReal_union_le _ _).trans ?_
  linarith [hM.measureReal_compl_ucbEventE1_le hM_bdd πDag hH hK hp,
    hM.measureReal_compl_ucbEventE2_le hM_bdd hH hK hp]

/-- High-probability lower bound `1 - 2 * p ≤ μ.real (ucbEventE1 ∩ ucbEventE2)`. -/
theorem IsPoisonedExecution.measureReal_ucbE1E2_ge {Ω S A : Type*}
    [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] {mΩ : MeasurableSpace Ω}
    {M : EpisodicMDP S A} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {K : ℕ}
    {tr : EpisodicRollout Ω S A} [IsProbabilityMeasure μ]
    (hM : IsPoisonedExecution M μ ℱ K tr) (hM_bdd : IsBoundedReward M)
    (πDag : DetPolicy S A) (hH : 0 < M.horizon) (hK : 0 < K) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    1 - 2 * p ≤ μ.real (ucbEventE1 M tr πDag p K ∩ ucbEventE2 M tr p K) :=
  measureReal_ge_of_compl_le (hM.measureReal_compl_ucbE1E2_le hM_bdd πDag hH hK hp)

/-- Failure probability of `ucbGoodEvent` under `IsLCBHAttack` is at most `3 * p`. -/
theorem IsLCBHAttack.measureReal_compl_ucbGoodEvent_le {Ω S A : Type*}
    [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] {mΩ : MeasurableSpace Ω}
    {M : EpisodicMDP S A} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {K : ℕ}
    {tr : EpisodicRollout Ω S A} [IsProbabilityMeasure μ]
    (hM_bdd : IsBoundedReward M) (hH : 0 < M.horizon) (hK : 0 < K)
    {πDag : DetPolicy S A} {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hatt : IsLCBHAttack M πDag p μ ℱ K tr) :
    μ.real (ucbGoodEvent M tr πDag p K)ᶜ ≤ 3 * p := by
  rw [ucbGoodEvent_def, Set.compl_inter]
  refine (measureReal_union_le _ _).trans ?_
  linarith [hatt.exec.measureReal_compl_ucbE1E2_le hM_bdd πDag hH hK hp,
    hatt.measureReal_compl_lcbConcentrationEvent_le hM_bdd hH hK hp]

/-- High-probability lower bound `1 - 3 * p ≤ μ.real (ucbGoodEvent M tr πDag p K)`. -/
theorem IsLCBHAttack.measureReal_ucbGoodEvent_ge {Ω S A : Type*}
    [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] {mΩ : MeasurableSpace Ω}
    {M : EpisodicMDP S A} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {K : ℕ}
    {tr : EpisodicRollout Ω S A} [IsProbabilityMeasure μ]
    (hM_bdd : IsBoundedReward M) (hH : 0 < M.horizon) (hK : 0 < K)
    {πDag : DetPolicy S A} {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hatt : IsLCBHAttack M πDag p μ ℱ K tr) :
    1 - 3 * p ≤ μ.real (ucbGoodEvent M tr πDag p K) :=
  measureReal_ge_of_compl_le (hatt.measureReal_compl_ucbGoodEvent_le hM_bdd hH hK hp)

end GoodEvent

/-! ### UCB-H Table Relations and Q-Table Decomposition Helpers -/

section TableHelpers

/-- At every episode `k`, step `h`, and state `s`, `ucbVTable` equals `min H (max_a ucbQTable)`
because whenever `s` is not visited at `(k', h)`, neither `ucbVTable` nor `ucbQTable` changes. -/
lemma ucbVTable_eq_min_sup {Ω S A : Type*} [Fintype A] [Nonempty A]
    (tr : EpisodicRollout Ω S A) (H : ℕ) (c ι : ℝ) (k h : ℕ) (s : S) (ω : Ω) :
    ucbVTable tr H c ι k h s ω =
      min (H : ℝ) (Finset.univ.sup' Finset.univ_nonempty
        (fun a' ↦ ucbQTable tr H c ι k h s a' ω)) := by
  classical
  induction k with
  | zero =>
    obtain ⟨a₀⟩ := ‹Nonempty A›
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun a' ↦ ucbQTable tr H c ι 0 h s a' ω) = if h < H then (H : ℝ) else 0 :=
      le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun _ _ ↦ by rw [ucbQTable_zero])
        ((Finset.le_sup' (fun a' ↦ ucbQTable tr H c ι 0 h s a' ω)
          (Finset.mem_univ a₀)).trans_eq' (by rw [ucbQTable_zero]))
    rw [ucbVTable_zero, hsup]
    split_ifs <;> [exact (min_self _).symm; exact (min_eq_right (Nat.cast_nonneg H)).symm]
  | succ k ih =>
    rw [ucbVTable_succ]
    split_ifs with hcond
    · rfl
    · rw [ih]
      refine congrArg (min (H : ℝ)) (Finset.sup'_congr Finset.univ_nonempty rfl fun a' _ ↦ ?_)
      rw [ucbQTable_succ, ite_eq_right_iff.mpr fun hc ↦ absurd ⟨hc.1, hc.2.1⟩ hcond]

/-- For a greedy UCB-H agent, `ucbVTable` at `(k, h, s_h^k)` is bounded above by `ucbQTable` at
`(k, h, s_h^k, a_h^k)`. -/
lemma IsUCBHAgent.ucbVTable_le_ucbQTable_agentAct {Ω S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] {M : EpisodicMDP S A} {c p : ℝ} {K : ℕ} {tr : EpisodicRollout Ω S A}
    (hagent : IsUCBHAgent M c p K tr) {k : ℕ} (hk : k < K) (h : ℕ) (ω : Ω) :
    ucbVTable tr M.horizon c (lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p)
        k h (tr.state k h ω) ω ≤
      ucbQTable tr M.horizon c (lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p)
        k h (tr.state k h ω) (tr.agentAct k h ω) ω := by
  by_cases hh : h < M.horizon
  · rw [ucbVTable_eq_min_sup]
    exact (min_le_right _ _).trans (Finset.sup'_le Finset.univ_nonempty _ fun a' _ ↦
      hagent.greedy_act k hk h hh a' ω)
  · have hle : M.horizon ≤ h := Nat.le_of_not_lt hh
    rw [ucbVTable_of_le tr M.horizon c _ k hle, ucbQTable_of_le tr M.horizon c _ k hle]

private lemma ucbQTable_sub_eq_expansion {Ω S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : EpisodicMDP S A) (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A)
    (c ι : ℝ) (k : ℕ) {h : ℕ} (hh : h < M.horizon) (s : S) (a : A) (ω : Ω) (qRef : ℝ) :
    let H := M.horizon
    let t := ucbVisitCount tr k h s a ω
    let kEp := fun i ↦ ucbVisitEp tr h s a i ω
    ucbQTable tr H c ι k h s a ω - qRef =
      ucbWeight0 H t * ((H : ℝ) - qRef) +
        ∑ i ∈ Finset.Icc 1 t, ucbWeight H t i *
          (ucbVTable tr H c ι (kEp i) (h + 1) (tr.state (kEp i) (h + 1) ω) ω -
            detValue M πDag (h + 1) (tr.state (kEp i) (h + 1) ω)) +
        (∑ i ∈ Finset.Icc 1 t, ucbWeight H t i *
            (tr.reward (kEp i) h ω - M.rewardMean h s (tr.envAct (kEp i) h ω)) +
          ∑ i ∈ Finset.Icc 1 t, ucbWeight H t i *
            (detValue M πDag (h + 1) (tr.state (kEp i) (h + 1) ω) -
              expectedNextVal M (detValue M πDag (h + 1)) h s (tr.envAct (kEp i) h ω)) +
          ∑ i ∈ Finset.Icc 1 t, ucbWeight H t i * ucbBonus H c ι i) +
        ∑ i ∈ Finset.Icc 1 t, ucbWeight H t i *
          (detActionVal M πDag h s (tr.envAct (kEp i) h ω) - qRef) := by
  intro H t kEp
  have hqRef : qRef = ucbWeight0 H t * qRef +
      ∑ i ∈ Finset.Icc 1 t, ucbWeight H t i * qRef := by
    rcases Nat.eq_zero_or_pos t with ht0 | htpos
    · simp [ht0]
    · rw [ucbWeight0_of_pos H htpos, zero_mul, zero_add, ← Finset.sum_mul,
        sum_ucbWeight_eq_one H htpos, one_mul]
  rw [ucbQTable_eq_expansion tr H c ι k hh s a ω]
  conv_lhs => rw [hqRef]
  rw [show ∀ x₁ y₁ x₂ y₂ : ℝ, x₁ + y₁ - (x₂ + y₂) = (x₁ - x₂) + (y₁ - y₂) by
      intro _ _ _ _; ring,
    ← mul_sub, ← Finset.sum_sub_distrib]
  simp only [add_assoc]
  congr 1
  simp only [← add_assoc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [detActionVal_of_lt M πDag hh]
  ring

private lemma ucbWeight_mul_error_plus_bonus_bounds {Ω S A : Type*} [Fintype S] [Fintype A]
    (M : EpisodicMDP S A) (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A)
    {p : ℝ} (c : ℝ) {K : ℕ} {ω : Ω}
    (hω : ω ∈ ucbEventE1 M tr πDag p K ∩ ucbEventE2 M tr p K)
    {k : ℕ} (hk : k ≤ K) {h : ℕ} (hh : h < M.horizon) (s : S) (a : A) :
    let H := M.horizon
    let ι := lcbIota (Fintype.card S) (Fintype.card A) K H p
    let t := ucbVisitCount tr k h s a ω
    let kEp := fun i ↦ ucbVisitEp tr h s a i ω
    let mid := ∑ i ∈ Finset.Icc 1 t, ucbWeight H t i *
        (tr.reward (kEp i) h ω - M.rewardMean h s (tr.envAct (kEp i) h ω)) +
      ∑ i ∈ Finset.Icc 1 t, ucbWeight H t i *
        (detValue M πDag (h + 1) (tr.state (kEp i) (h + 1) ω) -
          expectedNextVal M (detValue M πDag (h + 1)) h s (tr.envAct (kEp i) h ω)) +
      ∑ i ∈ Finset.Icc 1 t, ucbWeight H t i * ucbBonus H c ι i
    (0 ≤ c → mid ≤ ucbBeta H h c ι t) ∧ (2 ≤ c → 0 ≤ mid) := by
  intro H ι t kEp mid
  rcases Nat.eq_zero_or_pos t with ht0 | htpos
  · simp [mid, ht0]
  · have hE1 := (mem_ucbEventE1_iff.mp hω.1) k hk h hh s a htpos
    have hE2 := (mem_ucbEventE2_iff.mp hω.2) k hk h hh s a htpos
    have hsq4 : Real.sqrt (4 * (H : ℝ) * ι / (t : ℝ)) =
        2 * Real.sqrt ((H : ℝ) * ι / (t : ℝ)) := by
      rw [show 4 * (H : ℝ) * ι / (t : ℝ) = (2 : ℝ) ^ 2 * ((H : ℝ) * ι / (t : ℝ)) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hbon_eq : ucbBonus H c ι t = c * (H : ℝ) * Real.sqrt ((H : ℝ) * ι / (t : ℝ)) := by
      rw [ucbBonus_of_pos H c ι htpos,
        show (H : ℝ) ^ 3 * ι / (t : ℝ) = (H : ℝ) ^ 2 * ((H : ℝ) * ι / (t : ℝ)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg H)]
      ring
    rw [hsq4] at hE1 hE2
    refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
    · have hbon := sum_ucbWeight_mul_ucbBonus_le H hc ι htpos
      rw [hbon_eq] at hbon
      rw [ucbBeta_of_pos H h c ι htpos]
      linarith [(abs_le.mp hE2).2, (abs_le.mp hE1).2]
    · have hbon := hbon_eq.symm.le.trans (sum_ucbWeight_mul_ucbBonus_ge H (by linarith) ι htpos)
      have hsub_le : ((H - 1 - h : ℕ) : ℝ) ≤ (H : ℝ) - 1 := by
        have h2 : ((H - 1 - h : ℕ) : ℝ) ≤ ((H - 1 : ℕ) : ℝ) :=
          by exact_mod_cast Nat.sub_le (H - 1) h
        rwa [Nat.cast_sub (Nat.succ_le_of_lt (Nat.zero_lt_of_lt hh)), Nat.cast_one] at h2
      have hcH : 2 * (H : ℝ) ≤ c * (H : ℝ) := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg H)
      have hcoeff : 0 ≤ c * (H : ℝ) - 2 * ((H - 1 - h : ℕ) : ℝ) - 2 := by linarith
      have hprod : 0 ≤ (c * (H : ℝ) - 2 * ((H - 1 - h : ℕ) : ℝ) - 2) *
          Real.sqrt ((H : ℝ) * ι / (t : ℝ)) := mul_nonneg hcoeff (Real.sqrt_nonneg _)
      linarith [(abs_le.mp hE2).1, (abs_le.mp hE1).1]

end TableHelpers

/-! ### Repaired Lemma 4: Optimism and Q-Table Recursive Bounds -/

section Lemma4

variable {Ω S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {mΩ : MeasurableSpace Ω}
  {M : EpisodicMDP S A} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {K : ℕ}
  {tr : EpisodicRollout Ω S A} {πDag : DetPolicy S A} {p : ℝ}

/-- **Repaired Lemma 4 (`lem:LCBHonUCBH`), target-action bounds**: on `ucbEventE1 ∩ ucbEventE2`
with `2 ≤ c`, `ucbQTable tr H c ι k h s (πDag h s) ω - detActionVal M πDag h s (πDag h s)` is
sandwiched between the weighted next-step `V`-table gap and its `ucbWeight0 H t * H + · +
ucbBeta` upper bound. -/
theorem ucbQTable_target_bounds_of_E1_E2 (hatt : IsLCBHAttack M πDag p μ ℱ K tr)
    (hM_bdd : IsBoundedReward M) {c : ℝ} (hc : 2 ≤ c) {ω : Ω}
    (hω : ω ∈ ucbEventE1 M tr πDag p K ∩ ucbEventE2 M tr p K)
    {k : ℕ} (hk : k ≤ K) {h : ℕ} (hh : h < M.horizon) (s : S) :
    let H := M.horizon
    let ι := lcbIota (Fintype.card S) (Fintype.card A) K H p
    let t := ucbVisitCount tr k h s (πDag h s) ω
    let vDiff : ℕ → ℝ := fun i ↦
      ucbVTable tr H c ι (ucbVisitEp tr h s (πDag h s) i ω) (h + 1)
        (tr.state (ucbVisitEp tr h s (πDag h s) i ω) (h + 1) ω) ω -
      detValue M πDag (h + 1) (tr.state (ucbVisitEp tr h s (πDag h s) i ω) (h + 1) ω)
    ∑ i ∈ Finset.Icc 1 t, ucbWeight H t i * vDiff i ≤
      ucbQTable tr H c ι k h s (πDag h s) ω - detActionVal M πDag h s (πDag h s) ∧
    ucbQTable tr H c ι k h s (πDag h s) ω - detActionVal M πDag h s (πDag h s) ≤
      ucbWeight0 H t * (H : ℝ) + ∑ i ∈ Finset.Icc 1 t, ucbWeight H t i * vDiff i +
        ucbBeta H h c ι t := by
  intro H ι t vDiff
  have hexp := ucbQTable_sub_eq_expansion M tr πDag c ι k hh s (πDag h s) ω
    (detActionVal M πDag h s (πDag h s))
  have hzero : ∑ i ∈ Finset.Icc 1 t, ucbWeight H t i *
      (detActionVal M πDag h s (tr.envAct (ucbVisitEp tr h s (πDag h s) i ω) h ω) -
        detActionVal M πDag h s (πDag h s)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hit : i ≤ t := (Finset.mem_Icc.mp hi).2
    have hsp := ucbVisitEp_spec tr hi1 hit
    have hk_lt : ucbVisitEp tr h s (πDag h s) i ω < K := (ucbVisitEp_lt tr hi1 hit).trans_le hk
    have hno := hatt.no_target_attack (ucbVisitEp tr h s (πDag h s) i ω) hk_lt h hh ω
      (by rw [hsp.1]; exact hsp.2.1)
    rw [hno, hsp.2.1, sub_self, mul_zero]
  have hQmem := detActionVal_mem_Icc_of_isBoundedReward hM_bdd πDag h s (πDag h s)
  have hQH : detActionVal M πDag h s (πDag h s) ≤ (H : ℝ) :=
    hQmem.2.trans (by exact_mod_cast Nat.sub_le H h)
  have hw0_nn : 0 ≤ ucbWeight0 H t := ucbWeight0_nonneg H t
  have hinit_nn : 0 ≤ ucbWeight0 H t * ((H : ℝ) - detActionVal M πDag h s (πDag h s)) :=
    mul_nonneg hw0_nn (sub_nonneg.mpr hQH)
  have hinit_le : ucbWeight0 H t * ((H : ℝ) - detActionVal M πDag h s (πDag h s)) ≤
      ucbWeight0 H t * (H : ℝ) :=
    mul_le_mul_of_nonneg_left (sub_le_self _ hQmem.1) hw0_nn
  have hmid := ucbWeight_mul_error_plus_bonus_bounds M tr πDag c hω hk hh s (πDag h s)
  have hmid_le := hmid.1 (by linarith)
  have hmid_nn := hmid.2 hc
  dsimp only at hexp hmid_nn hmid_le
  refine ⟨by linarith, by linarith⟩

private lemma sum_ucbWeight_vDiff_nonneg {c ι : ℝ} {k h : ℕ} (hk : k ≤ K) (s : S) (a : A)
    (ω : Ω)
    (hnext : ∀ k' ≤ K, ∀ s' : S,
      detValue M πDag (h + 1) s' ≤ ucbVTable tr M.horizon c ι k' (h + 1) s' ω) :
    0 ≤ ∑ i ∈ Finset.Icc 1 (ucbVisitCount tr k h s a ω),
      ucbWeight M.horizon (ucbVisitCount tr k h s a ω) i *
        (ucbVTable tr M.horizon c ι (ucbVisitEp tr h s a i ω) (h + 1)
            (tr.state (ucbVisitEp tr h s a i ω) (h + 1) ω) ω -
          detValue M πDag (h + 1) (tr.state (ucbVisitEp tr h s a i ω) (h + 1) ω)) := by
  refine Finset.sum_nonneg fun i hi ↦ ?_
  have hk_le : ucbVisitEp tr h s a i ω ≤ K :=
    (ucbVisitEp_lt tr (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).le.trans hk
  exact mul_nonneg (ucbWeight_nonneg _ _ _) (sub_nonneg.mpr (hnext _ hk_le _))

/-- **UCB-H optimism (`lem:LCBHonUCBH`)**: on `ucbEventE1 ∩ ucbEventE2` with `2 ≤ c`,
`detValue M πDag h s ≤ ucbVTable tr M.horizon c ι k h s ω` holds simultaneously for all `k ≤ K`,
steps `h`, and states `s`. -/
theorem detValue_le_ucbVTable_of_E1_E2 (hatt : IsLCBHAttack M πDag p μ ℱ K tr)
    (hM_bdd : IsBoundedReward M) {c : ℝ} (hc : 2 ≤ c) {ω : Ω}
    (hω : ω ∈ ucbEventE1 M tr πDag p K ∩ ucbEventE2 M tr p K) :
    ∀ k ≤ K, ∀ (h : ℕ) (s : S),
      detValue M πDag h s ≤
        ucbVTable tr M.horizon c (lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p)
          k h s ω := by
  intro k hk h s
  suffices ∀ d j : ℕ, M.horizon - j ≤ d → ∀ k' ≤ K, ∀ s' : S,
      detValue M πDag j s' ≤
        ucbVTable tr M.horizon c (lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p)
          k' j s' ω from
    this (M.horizon - h) h le_rfl k hk s
  intro d
  induction d with
  | zero =>
    intro j hj k' _ s'
    have hle : M.horizon ≤ j := by omega
    rw [detValue_of_le M πDag hle, ucbVTable_of_le tr M.horizon c _ k' hle]
  | succ d ih =>
    intro j _ k' hk' s'
    by_cases hjlt : j < M.horizon
    · have hbd := (ucbQTable_target_bounds_of_E1_E2 hatt hM_bdd hc hω hk' hjlt s').1
      have hsum_nn := sum_ucbWeight_vDiff_nonneg hk' s' (πDag j s') ω (ih (j + 1) (by omega))
      have hV_le_Q : detValue M πDag j s' ≤
          ucbQTable tr M.horizon c (lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p)
            k' j s' (πDag j s') ω := by
        rw [← detActionVal_self]
        linarith
      have hV_le_H : detValue M πDag j s' ≤ (M.horizon : ℝ) :=
        (detValue_mem_Icc_of_isBoundedReward hM_bdd πDag j s').2.trans
          (by exact_mod_cast Nat.sub_le M.horizon j)
      rw [ucbVTable_eq_min_sup]
      exact le_min hV_le_H
        (hV_le_Q.trans (Finset.le_sup' (fun a' ↦ ucbQTable tr M.horizon c _ k' j s' a' ω)
          (Finset.mem_univ (πDag j s'))))
    · have hle : M.horizon ≤ j := Nat.le_of_not_lt hjlt
      rw [detValue_of_le M πDag hle, ucbVTable_of_le tr M.horizon c _ k' hle]

/-- On `ucbEventE1 ∩ ucbEventE2` with `2 ≤ c`, `detValue M πDag h s ≤ ucbQTable ... (πDag h s)`
for all `k ≤ K`, `h < M.horizon`, and `s : S`. -/
theorem detValue_le_ucbQTable_target_of_E1_E2 (hatt : IsLCBHAttack M πDag p μ ℱ K tr)
    (hM_bdd : IsBoundedReward M) {c : ℝ} (hc : 2 ≤ c) {ω : Ω}
    (hω : ω ∈ ucbEventE1 M tr πDag p K ∩ ucbEventE2 M tr p K)
    {k : ℕ} (hk : k ≤ K) {h : ℕ} (hh : h < M.horizon) (s : S) :
    detValue M πDag h s ≤
      ucbQTable tr M.horizon c (lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p)
        k h s (πDag h s) ω := by
  have hbd := (ucbQTable_target_bounds_of_E1_E2 hatt hM_bdd hc hω hk hh s).1
  have hsum_nn := sum_ucbWeight_vDiff_nonneg hk s (πDag h s) ω
    (fun k' hk' s' ↦ detValue_le_ucbVTable_of_E1_E2 hatt hM_bdd hc hω k' hk' (h + 1) s')
  rw [← detActionVal_self]
  linarith

/-- For a UCB-H agent on `ucbEventE1 ∩ ucbEventE2` with `2 ≤ c`, the greedy Q-value
`ucbQTable ... (tr.agentAct k h ω)` dominates `detValue M πDag h (tr.state k h ω)`. -/
theorem IsUCBHAgent.detValue_le_ucbQTable_agentAct_of_E1_E2 {c : ℝ}
    (hagent : IsUCBHAgent M c p K tr) (hatt : IsLCBHAttack M πDag p μ ℱ K tr)
    (hM_bdd : IsBoundedReward M) (hc : 2 ≤ c) {ω : Ω}
    (hω : ω ∈ ucbEventE1 M tr πDag p K ∩ ucbEventE2 M tr p K)
    {k : ℕ} (hk : k < K) {h : ℕ} (hh : h < M.horizon) :
    detValue M πDag h (tr.state k h ω) ≤
      ucbQTable tr M.horizon c (lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p)
        k h (tr.state k h ω) (tr.agentAct k h ω) ω :=
  (detValue_le_ucbQTable_target_of_E1_E2 hatt hM_bdd hc hω hk.le hh (tr.state k h ω)).trans
    (hagent.greedy_act k hk h hh (πDag h (tr.state k h ω)) ω)

private lemma detActionVal_sub_minTarget_le_of_ne (hatt : IsLCBHAttack M πDag p μ ℱ K tr)
    (hM_bdd : IsBoundedReward M) (hπ : IsTargetPolicy M πDag) {ω : Ω}
    (hω : ω ∈ lcbConcentrationEvent M tr πDag p K)
    {k : ℕ} (hk : k < K) {h : ℕ} (hh : h < M.horizon)
    (hne : tr.envAct k h ω ≠ πDag h (tr.state k h ω)) :
    let H := M.horizon
    let ι := lcbIota (Fintype.card S) (Fintype.card A) K H p
    let s := tr.state k h ω
    let ã := tr.envAct k h ω
    detActionVal M πDag h s ã - minTargetActionVal M πDag h s ≤
      2 * lcbRadius H h ι (lcbVisitCount tr k h s ã ω) := by
  intro H ι s ã
  rcases Nat.eq_zero_or_pos (lcbVisitCount tr k h s ã ω) with hN0 | hNpos
  · have hQ := detActionVal_mem_Icc_of_isBoundedReward hM_bdd πDag h s ã
    have hQm : 0 ≤ minTargetActionVal M πDag h s := by
      rw [← detActionVal_worstActionPolicy]
      exact (detActionVal_mem_Icc_of_isBoundedReward hM_bdd πDag h s _).1
    have hleH : ((H - h : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H h
    rw [hN0, lcbRadius_zero]
    linarith [hQ.2]
  · have hag_ne : tr.agentAct k h ω ≠ πDag h s := fun heq ↦
      hne ((hatt.no_target_attack k hk h hh ω heq).trans heq)
    have hã_eq : ã = lcbExploreAct tr πDag H ι k h s ω := by
      rcases hatt.envAct_support k hk h hh ω hag_ne with h1 | h2
      · exact absurd h1 hne
      · exact h2
    have hL_le := lcbIndex_lcbExploreAct_le tr πDag H ι k h s ω (hπ.worst_ne_target hh s)
    rw [← hã_eq] at hL_le
    let w := worstActionPolicy M πDag h s
    have hNne : lcbVisitCount tr k h s ã ω ≠ 0 := Nat.pos_iff_ne_zero.mp hNpos
    have hNw_pos : 0 < lcbVisitCount tr k h s w ω := by
      by_contra hnot
      have hNw0 : lcbVisitCount tr k h s w ω = 0 := Nat.eq_zero_of_not_pos hnot
      change lcbIndex tr πDag H ι k h s ã ω ≤ lcbIndex tr πDag H ι k h s w ω at hL_le
      simp only [lcbIndex_def, hNne, ↓reduceIte, hNw0, le_bot_iff] at hL_le
      exact WithBot.coe_ne_bot hL_le
    have hNw_ne : lcbVisitCount tr k h s w ω ≠ 0 := Nat.pos_iff_ne_zero.mp hNw_pos
    change lcbIndex tr πDag H ι k h s ã ω ≤ lcbIndex tr πDag H ι k h s w ω at hL_le
    simp only [lcbIndex_def, hNne, ↓reduceIte, hNw_ne, WithBot.coe_le_coe] at hL_le
    have hca := mem_lcbConcentrationEvent_iff.mp hω k hk.le h hh s ã hNpos
    have hcw := mem_lcbConcentrationEvent_iff.mp hω k hk.le h hh s w hNw_pos
    have hca' := (abs_le.mp hca).1
    have hcw' := (abs_le.mp hcw).2
    dsimp only [H, ι] at hL_le ⊢
    rw [← detActionVal_worstActionPolicy M πDag h s]
    linarith

/-- **Repaired Lemma 4 (`lem:LCBHonUCBH`), general-action upper bound**: on `ucbGoodEvent` with
`0 ≤ c`, for every `(k, h, s, a)` with `k ≤ K` and `h < M.horizon`,
`ucbQTable tr H c ι k h s a ω - detActionVal M πDag h s (πDag h s)` is bounded above by the
weighted next-step `V`-table gap plus `ucbWeight0 H t * H`, `ucbBeta H h c ι t`, and the
attacked non-target LCB excess terms. -/
theorem ucbQTable_sub_target_le_of_ucbGoodEvent (hatt : IsLCBHAttack M πDag p μ ℱ K tr)
    (hM_bdd : IsBoundedReward M) (hπ : IsTargetPolicy M πDag) {c : ℝ} (hc : 0 ≤ c) {ω : Ω}
    (hω : ω ∈ ucbGoodEvent M tr πDag p K)
    {k : ℕ} (hk : k ≤ K) {h : ℕ} (hh : h < M.horizon) (s : S) (a : A) :
    let H := M.horizon
    let ι := lcbIota (Fintype.card S) (Fintype.card A) K H p
    let t := ucbVisitCount tr k h s a ω
    ucbQTable tr H c ι k h s a ω - detActionVal M πDag h s (πDag h s) ≤
      ucbWeight0 H t * (H : ℝ) +
        ∑ i ∈ Finset.Icc 1 t, ucbWeight H t i *
          (ucbVTable tr H c ι (ucbVisitEp tr h s a i ω) (h + 1)
              (tr.state (ucbVisitEp tr h s a i ω) (h + 1) ω) ω -
            detValue M πDag (h + 1) (tr.state (ucbVisitEp tr h s a i ω) (h + 1) ω)) +
        ucbBeta H h c ι t +
        ∑ i ∈ Finset.Icc 1 t, ucbWeight H t i *
          (by
            classical
            exact if tr.envAct (ucbVisitEp tr h s a i ω) h ω ≠ πDag h s then
              2 * lcbRadius H h ι
                (lcbVisitCount tr (ucbVisitEp tr h s a i ω) h s
                  (tr.envAct (ucbVisitEp tr h s a i ω) h ω) ω) -
                stageGap M πDag h s
            else 0) := by
  intro H ι t
  have hω' := mem_ucbGoodEvent_iff.mp hω
  have hexp := ucbQTable_sub_eq_expansion M tr πDag c ι k hh s a ω
    (detActionVal M πDag h s (πDag h s))
  have hinit : ucbWeight0 H t * ((H : ℝ) - detActionVal M πDag h s (πDag h s)) ≤
      ucbWeight0 H t * (H : ℝ) :=
    mul_le_mul_of_nonneg_left
      (sub_le_self _ (detActionVal_mem_Icc_of_isBoundedReward hM_bdd πDag h s (πDag h s)).1)
      (ucbWeight0_nonneg H t)
  have hmid :=
    (ucbWeight_mul_error_plus_bonus_bounds M tr πDag c ⟨hω'.1, hω'.2.1⟩ hk hh s a).1 hc
  dsimp only at hexp hmid ⊢
  rw [hexp]
  refine add_le_add (add_le_add (add_le_add hinit le_rfl) hmid)
    (Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (ucbWeight_nonneg H t i))
  split_ifs with hne
  · have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hit : i ≤ t := (Finset.mem_Icc.mp hi).2
    have hk_lt : ucbVisitEp tr h s a i ω < K := (ucbVisitEp_lt tr hi1 hit).trans_le hk
    have hs_eq : tr.state (ucbVisitEp tr h s a i ω) h ω = s :=
      (ucbVisitEp_spec tr hi1 hit).1
    have hbound := detActionVal_sub_minTarget_le_of_ne hatt hM_bdd hπ hω'.2.2 hk_lt hh
      (by rw [hs_eq]; exact hne)
    dsimp only at hbound
    rw [hs_eq] at hbound
    have hgap := stageGap_def M πDag h s
    rw [← detActionVal_self M πDag h s] at hgap
    linarith
  · rw [not_ne_iff.mp hne, sub_self]

end Lemma4

end Papers.arxiv_2110_04471
