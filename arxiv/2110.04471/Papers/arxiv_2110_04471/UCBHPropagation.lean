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

public import Papers.arxiv_2110_04471.UCBHLemma
public import Papers.arxiv_2110_04471.BlackBoxEffective

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Error-Propagation Weights and Horizon Unrolling for UCB-H

Formalizes the error-propagation weight sequence `phiWeight`, exact summation-swap and mass-loss
identities, discrete inverse-square-root rearrangement bounds, and the deterministic horizon
unrolling inequality `ucb_unrolled_step_ineq` on `ucbGoodEvent` for Guanlin Liu and Lifeng Lai,
*Provably Efficient Black-Box Action Poisoning Attacks Against Reinforcement Learning*
(`arXiv:2110.04471v2`).

## Main declarations

- `Papers.arxiv_2110_04471.phiWeight`,
  `Papers.arxiv_2110_04471.phiWeight_nonneg`,
  `Papers.arxiv_2110_04471.sum_phiWeight_zero`,
  `Papers.arxiv_2110_04471.sum_phiWeight_mul_ucbWeight_eq`,
  `Papers.arxiv_2110_04471.sum_phiWeight_succ_le`,
  `Papers.arxiv_2110_04471.sum_phiWeight_le_stepLoss`,
  `Papers.arxiv_2110_04471.stepLoss_sub_card_le_sum_phiWeight_one`,
  `Papers.arxiv_2110_04471.phiWeight_le_one_add_inv_pow`,
  `Papers.arxiv_2110_04471.phiWeight_le_exp`,
  `Papers.arxiv_2110_04471.phiWeight_one_le`:
  multi-step UCB-H weight propagation `φ_{h, h+d}^k`, summation swap, total mass conservation and
  initial-visit slack `S * A`, `(1 + 1/H)^d ≤ exp 1` upper bound, and step-1 factorization.
- `Papers.arxiv_2110_04471.ucb_unrolled_step_ineq`:
  deterministic horizon-unrolling bound on `ucbGoodEvent` relating `minGap` times depth-1
  attacked weights to `9 * S * A * H^2` plus `O(c * H^2 * √(H * S * A * ι * stepLoss))`.

## Source correspondence

- `RL_action_attack_final.tex:901-1046` (Appendix `\label{all:LCBHonUCBH}`, Theorem 3 error
  propagation, rearrangement, and horizon unrolling).

## Formalization Notes

In `RL_action_attack_final.tex:963, 971, 1037`, the proof asserts
`∑_{k=1}^K φ_{h, h'+1}^k = ∑_{k=1}^K φ_{h, h'}^k`, overlooking that the first visit (`t = 0`) to a
state-action pair contributes `∑_{i=1}^0 α_0^i = 0` rather than `1`. Here we formalize the exact
initial-visit mass gap `stepLoss_sub_card_le_sum_phiWeight_one` (`∑_k φ_{h, h+1}^k ≥ Loss_h(K) -
S * A`) and the monotone non-increasing bound `sum_phiWeight_succ_le`. See
`README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2110_04471

/-! ### Error-Propagation Weights `phiWeight` and Exact Summation Identities -/

section PhiWeights

/-- Error-propagation weight $\phi_{h, h + d}^k(\omega)$ tracking how UCB-H $Q$-table errors at
step `h` propagate to step `h + d` across subsequent episodes (`RL_action_attack_final.tex:913,
937`). -/
def phiWeight {Ω S A : Type*} (tr : EpisodicRollout Ω S A) (H : ℕ) (πDag : DetPolicy S A)
    (K h : ℕ) (ω : Ω) : ℕ → ℕ → ℝ
  | 0, k => stepNonTargetInd tr πDag k h ω
  | d + 1, k => by
      classical
      exact ∑ k' ∈ Finset.Ioo k K,
        if tr.state k' (h + d) ω = tr.state k (h + d) ω ∧
            tr.agentAct k' (h + d) ω = tr.agentAct k (h + d) ω then
          phiWeight tr H πDag K h ω d k' *
            ucbWeight H
              (ucbVisitCount tr k' (h + d) (tr.state k (h + d) ω) (tr.agentAct k (h + d) ω) ω)
              (ucbVisitCount tr k (h + d) (tr.state k (h + d) ω) (tr.agentAct k (h + d) ω) ω + 1)
        else 0

@[simp]
lemma phiWeight_zero {Ω S A : Type*} (tr : EpisodicRollout Ω S A) (H : ℕ) (πDag : DetPolicy S A)
    (K h : ℕ) (ω : Ω) (k : ℕ) :
    phiWeight tr H πDag K h ω 0 k = stepNonTargetInd tr πDag k h ω := by
  rfl

lemma phiWeight_succ {Ω S A : Type*} [DecidableEq S] [DecidableEq A]
    (tr : EpisodicRollout Ω S A) (H : ℕ) (πDag : DetPolicy S A)
    (K h : ℕ) (ω : Ω) (d k : ℕ) :
    phiWeight tr H πDag K h ω (d + 1) k =
      ∑ k' ∈ Finset.Ioo k K,
        if tr.state k' (h + d) ω = tr.state k (h + d) ω ∧
            tr.agentAct k' (h + d) ω = tr.agentAct k (h + d) ω then
          phiWeight tr H πDag K h ω d k' *
            ucbWeight H
              (ucbVisitCount tr k' (h + d) (tr.state k (h + d) ω) (tr.agentAct k (h + d) ω) ω)
              (ucbVisitCount tr k (h + d) (tr.state k (h + d) ω) (tr.agentAct k (h + d) ω) ω + 1)
        else 0 := by
  simp only [phiWeight]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  split_ifs <;> rfl

lemma phiWeight_nonneg {Ω S A : Type*} (tr : EpisodicRollout Ω S A) (H : ℕ) (πDag : DetPolicy S A)
    (K h : ℕ) (ω : Ω) : ∀ d k : ℕ, 0 ≤ phiWeight tr H πDag K h ω d k := by
  classical
  intro d
  induction d with
  | zero =>
    intro k
    rw [phiWeight_zero, stepNonTargetInd_def]
    split_ifs <;> norm_num
  | succ d ih =>
    intro k
    rw [phiWeight_succ]
    refine Finset.sum_nonneg fun k' _ ↦ ?_
    split_ifs
    · exact mul_nonneg (ih k') (ucbWeight_nonneg H _ _)
    · exact le_rfl

lemma sum_phiWeight_zero {Ω S A : Type*} (tr : EpisodicRollout Ω S A) (H : ℕ)
    (πDag : DetPolicy S A) (K h : ℕ) (ω : Ω) :
    ∑ k ∈ Finset.range K, phiWeight tr H πDag K h ω 0 k = stepLoss tr πDag K h ω := by
  classical
  rw [stepLoss_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [phiWeight_zero, stepNonTargetInd_def]

/-- **Summation-exchange identity** (`RL_action_attack_final.tex:933-939`): averaging a step-`h + d`
function `F` over all prior visits `i ∈ Icc 1 t'` weighted by `ucbWeight H t' i` and summing over
`k' < K` weighted by `phiWeight d k'` equals the `phiWeight (d + 1)`-weighted sum of `F`. -/
lemma sum_phiWeight_mul_ucbWeight_eq {Ω S A : Type*} (tr : EpisodicRollout Ω S A) (H : ℕ)
    (πDag : DetPolicy S A) (K h d : ℕ) (ω : Ω) (F : ℕ → ℝ) :
    ∑ k' ∈ Finset.range K, phiWeight tr H πDag K h ω d k' *
        ∑ i ∈ Finset.Icc 1
            (ucbVisitCount tr k' (h + d) (tr.state k' (h + d) ω) (tr.agentAct k' (h + d) ω) ω),
          ucbWeight H
              (ucbVisitCount tr k' (h + d) (tr.state k' (h + d) ω) (tr.agentAct k' (h + d) ω) ω) i *
            F (ucbVisitEp tr (h + d) (tr.state k' (h + d) ω) (tr.agentAct k' (h + d) ω) i ω) =
      ∑ k ∈ Finset.range K, phiWeight tr H πDag K h ω (d + 1) k * F k := by
  classical
  let j := h + d
  have hinner : ∀ k' ∈ Finset.range K,
      ∑ i ∈ Finset.Icc 1 (ucbVisitCount tr k' j (tr.state k' j ω) (tr.agentAct k' j ω) ω),
          ucbWeight H (ucbVisitCount tr k' j (tr.state k' j ω) (tr.agentAct k' j ω) ω) i *
            F (ucbVisitEp tr j (tr.state k' j ω) (tr.agentAct k' j ω) i ω) =
        ∑ k ∈ Finset.range k',
          if tr.state k j ω = tr.state k' j ω ∧ tr.agentAct k j ω = tr.agentAct k' j ω then
            ucbWeight H (ucbVisitCount tr k' j (tr.state k j ω) (tr.agentAct k j ω) ω)
              (ucbVisitCount tr k j (tr.state k j ω) (tr.agentAct k j ω) ω + 1) * F k
          else 0 := fun k' _ ↦ by
    let s := tr.state k' j ω
    let a := tr.agentAct k' j ω
    let t' := ucbVisitCount tr k' j s a ω
    have hcongr1 :
        ∑ i ∈ Finset.Icc 1 t', ucbWeight H t' i * F (ucbVisitEp tr j s a i ω) =
          ∑ i ∈ Finset.Icc 1 t',
            ucbWeight H t' (ucbVisitCount tr (ucbVisitEp tr j s a i ω) j s a ω + 1) *
              F (ucbVisitEp tr j s a i ω) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hit : i ≤ t' := (Finset.mem_Icc.mp hi).2
      rw [(ucbVisitEp_spec tr hi1 hit).2.2]
    rw [hcongr1, ← sum_range_eq_sum_ucbVisitEp tr k' j s a ω
      (fun k ↦ ucbWeight H t' (ucbVisitCount tr k j s a ω + 1) * F k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · rw [hk.1, hk.2]
    · rfl
  have hL :
      ∑ k' ∈ Finset.range K, phiWeight tr H πDag K h ω d k' *
          ∑ i ∈ Finset.Icc 1 (ucbVisitCount tr k' j (tr.state k' j ω) (tr.agentAct k' j ω) ω),
            ucbWeight H (ucbVisitCount tr k' j (tr.state k' j ω) (tr.agentAct k' j ω) ω) i *
              F (ucbVisitEp tr j (tr.state k' j ω) (tr.agentAct k' j ω) i ω) =
        ∑ k' ∈ Finset.range K, ∑ k ∈ Finset.range K,
          if k < k' ∧ tr.state k' j ω = tr.state k j ω ∧
              tr.agentAct k' j ω = tr.agentAct k j ω then
            phiWeight tr H πDag K h ω d k' *
              ucbWeight H (ucbVisitCount tr k' j (tr.state k j ω) (tr.agentAct k j ω) ω)
                (ucbVisitCount tr k j (tr.state k j ω) (tr.agentAct k j ω) ω + 1) * F k
          else 0 := by
    refine Finset.sum_congr rfl fun k' hk' ↦ ?_
    rw [hinner k' hk', Finset.mul_sum]
    have hsplit := Finset.sum_range_add_sum_Ico (fun k ↦
      if k < k' ∧ tr.state k' j ω = tr.state k j ω ∧
          tr.agentAct k' j ω = tr.agentAct k j ω then
        phiWeight tr H πDag K h ω d k' *
          ucbWeight H (ucbVisitCount tr k' j (tr.state k j ω) (tr.agentAct k j ω) ω)
            (ucbVisitCount tr k j (tr.state k j ω) (tr.agentAct k j ω) ω + 1) * F k
      else 0) (Nat.le_of_lt (Finset.mem_range.mp hk'))
    have htail : ∑ k ∈ Finset.Ico k' K,
        (if k < k' ∧ tr.state k' j ω = tr.state k j ω ∧
            tr.agentAct k' j ω = tr.agentAct k j ω then
          phiWeight tr H πDag K h ω d k' *
            ucbWeight H (ucbVisitCount tr k' j (tr.state k j ω) (tr.agentAct k j ω) ω)
              (ucbVisitCount tr k j (tr.state k j ω) (tr.agentAct k j ω) ω + 1) * F k
        else 0) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hge : k' ≤ k := (Finset.mem_Ico.mp hk).1
        simp [not_lt.mpr hge]
    rw [← hsplit, htail, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < k' := Finset.mem_range.mp hk
    by_cases hmatch : tr.state k j ω = tr.state k' j ω ∧ tr.agentAct k j ω = tr.agentAct k' j ω
    · simp only [hklt, hmatch.1, hmatch.2, and_self, ↓reduceIte]
      ring
    · have hmatch' : ¬ (tr.state k' j ω = tr.state k j ω ∧
          tr.agentAct k' j ω = tr.agentAct k j ω) := fun h' ↦ hmatch ⟨h'.1.symm, h'.2.symm⟩
      simp [hmatch, hmatch']
  rw [hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkK : k < K := Finset.mem_range.mp hk
  rw [phiWeight_succ, Finset.sum_mul]
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hkK)]
  have hhead : ∑ k' ∈ Finset.range (k + 1),
      (if k < k' ∧ tr.state k' j ω = tr.state k j ω ∧
          tr.agentAct k' j ω = tr.agentAct k j ω then
        phiWeight tr H πDag K h ω d k' *
          ucbWeight H (ucbVisitCount tr k' j (tr.state k j ω) (tr.agentAct k j ω) ω)
            (ucbVisitCount tr k j (tr.state k j ω) (tr.agentAct k j ω) ω + 1) * F k
      else 0) = 0 :=
    Finset.sum_eq_zero fun k' hk' ↦ by
      have hle : k' ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk')
      simp [not_lt.mpr hle]
  rw [hhead, zero_add]
  have hIco : Finset.Ico (k + 1) K = Finset.Ioo k K := by ext x; simp
  rw [hIco]
  refine Finset.sum_congr rfl fun k' hk' ↦ ?_
  have hlt : k < k' := (Finset.mem_Ioo.mp hk').1
  dsimp only [j]
  simp only [hlt, true_and]
  by_cases hmatch : tr.state k' (h + d) ω = tr.state k (h + d) ω ∧
      tr.agentAct k' (h + d) ω = tr.agentAct k (h + d) ω
  · simp only [hmatch.1, hmatch.2, and_self, ↓reduceIte]
  · simp only [hmatch, ↓reduceIte, zero_mul]

lemma sum_phiWeight_succ_le {Ω S A : Type*} (tr : EpisodicRollout Ω S A) (H : ℕ)
    (πDag : DetPolicy S A) (K h d : ℕ) (ω : Ω) :
    ∑ k ∈ Finset.range K, phiWeight tr H πDag K h ω (d + 1) k ≤
      ∑ k ∈ Finset.range K, phiWeight tr H πDag K h ω d k := by
  have hswap := sum_phiWeight_mul_ucbWeight_eq tr H πDag K h d ω (fun _ ↦ 1)
  simp only [mul_one] at hswap
  rw [← hswap]
  refine Finset.sum_le_sum fun k' _ ↦ ?_
  let t' := ucbVisitCount tr k' (h + d) (tr.state k' (h + d) ω) (tr.agentAct k' (h + d) ω) ω
  have hle1 : ∑ i ∈ Finset.Icc 1 t', ucbWeight H t' i ≤ 1 := by
    rcases Nat.eq_zero_or_pos t' with ht0 | htpos
    · simp [ht0]
    · exact (sum_ucbWeight_eq_one H htpos).le
  exact (mul_le_mul_of_nonneg_left hle1
    (phiWeight_nonneg tr H πDag K h ω d k')).trans_eq (mul_one _)

lemma sum_phiWeight_le_stepLoss {Ω S A : Type*} (tr : EpisodicRollout Ω S A) (H : ℕ)
    (πDag : DetPolicy S A) (K h : ℕ) (ω : Ω) (d : ℕ) :
    ∑ k ∈ Finset.range K, phiWeight tr H πDag K h ω d k ≤ stepLoss tr πDag K h ω := by
  induction d with
  | zero => exact (sum_phiWeight_zero tr H πDag K h ω).le
  | succ d ih => exact (sum_phiWeight_succ_le tr H πDag K h d ω).trans ih

private lemma ucbVisitCount_zero_sum_le {Ω S A : Type*} [Fintype S] [Fintype A]
    (tr : EpisodicRollout Ω S A) {H' : ℕ} (K j : ℕ) (ω : Ω) (g : ℕ → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hg_le : ∀ k < K, g k ≤ B) :
    ∑ k ∈ Finset.range K,
        g k * ucbWeight0 H' (ucbVisitCount tr k j (tr.state k j ω) (tr.agentAct k j ω) ω) ≤
      (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * B := by
  classical
  have hpt : ∀ k ∈ Finset.range K,
      g k * ucbWeight0 H' (ucbVisitCount tr k j (tr.state k j ω) (tr.agentAct k j ω) ω) =
        ∑ s : S, ∑ a : A,
          if tr.state k j ω = s ∧ tr.agentAct k j ω = a ∧ ucbVisitCount tr k j s a ω = 0 then
            g k else 0 := fun k _ ↦ by
    rw [Finset.sum_eq_single (tr.state k j ω)]
    · rw [Finset.sum_eq_single (tr.agentAct k j ω)]
      · rcases Nat.eq_zero_or_pos
            (ucbVisitCount tr k j (tr.state k j ω) (tr.agentAct k j ω) ω) with h0 | hpos
        · simp [h0, ucbWeight0_zero]
        · simp [Nat.pos_iff_ne_zero.mp hpos, ucbWeight0_of_pos _ hpos]
      · intro a _ ha; simp [ha.symm]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · intro s _ hs; refine Finset.sum_eq_zero fun a _ ↦ ?_; simp [hs.symm]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  calc ∑ k ∈ Finset.range K,
        g k * ucbWeight0 H' (ucbVisitCount tr k j (tr.state k j ω) (tr.agentAct k j ω) ω)
      = ∑ k ∈ Finset.range K, ∑ s : S, ∑ a : A,
          if tr.state k j ω = s ∧ tr.agentAct k j ω = a ∧ ucbVisitCount tr k j s a ω = 0 then
            g k else 0 := Finset.sum_congr rfl hpt
    _ = ∑ s : S, ∑ a : A, ∑ k ∈ Finset.range K,
          if tr.state k j ω = s ∧ tr.agentAct k j ω = a ∧ ucbVisitCount tr k j s a ω = 0 then
            g k else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
    _ ≤ ∑ _ : S, ∑ _ : A, B := by
        refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦ ?_
        by_cases hex : ∃ k ∈ Finset.range K,
            tr.state k j ω = s ∧ tr.agentAct k j ω = a ∧ ucbVisitCount tr k j s a ω = 0
        · obtain ⟨k₀, hk₀, hs₀, ha₀, hcnt₀⟩ := hex
          rw [Finset.sum_eq_single k₀]
          · simp only [hs₀, ha₀, hcnt₀, and_self, ↓reduceIte]
            exact hg_le k₀ (Finset.mem_range.mp hk₀)
          · intro k _ hk_ne
            split_ifs with hcond
            · exfalso
              exact hk_ne
                (ucbVisitEp_unique tr hcond.1 hcond.2.1 hs₀ ha₀ (hcond.2.2.trans hcnt₀.symm))
            · rfl
          · intro hnot; exact absurd hk₀ hnot
        · push Not at hex
          rw [Finset.sum_eq_zero fun k hk ↦ ?_]
          · exact hB
          · split_ifs with hcond
            · exact absurd hcond.2.2 (hex k hk hcond.1 hcond.2.1)
            · rfl
    _ = (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * B := by simp; ring

/-- Exact mass gap at depth `d = 1`: `∑ k < K, φ_{h, h+1}^k ≥ Loss_h(K) - S * A`. -/
lemma stepLoss_sub_card_le_sum_phiWeight_one {Ω S A : Type*} [Fintype S] [Fintype A]
    (tr : EpisodicRollout Ω S A) (H : ℕ) (πDag : DetPolicy S A) (K h : ℕ) (ω : Ω) :
    stepLoss tr πDag K h ω - (Fintype.card S : ℝ) * (Fintype.card A : ℝ) ≤
      ∑ k ∈ Finset.range K, phiWeight tr H πDag K h ω 1 k := by
  have hswap := sum_phiWeight_mul_ucbWeight_eq tr H πDag K h 0 ω (fun _ ↦ 1)
  simp only [mul_one, Nat.add_zero] at hswap
  have hdiff : ∑ k' ∈ Finset.range K, phiWeight tr H πDag K h ω 0 k' -
      ∑ k ∈ Finset.range K, phiWeight tr H πDag K h ω 1 k =
      ∑ k' ∈ Finset.range K, phiWeight tr H πDag K h ω 0 k' *
        ucbWeight0 H (ucbVisitCount tr k' h (tr.state k' h ω) (tr.agentAct k' h ω) ω) := by
    rw [← hswap, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    let t' := ucbVisitCount tr k' h (tr.state k' h ω) (tr.agentAct k' h ω) ω
    rcases Nat.eq_zero_or_pos t' with ht0 | htpos
    · simp [t', ht0, ucbWeight0_zero]
    · simp [t', sum_ucbWeight_eq_one H htpos, ucbWeight0_of_pos H htpos]
  have hbound := ucbVisitCount_zero_sum_le (H' := H) tr K h ω
    (phiWeight tr H πDag K h ω 0) zero_le_one
    (fun k _ ↦ by
      classical
      rw [phiWeight_zero, stepNonTargetInd_def]; split_ifs <;> norm_num)
  rw [sum_phiWeight_zero] at hdiff
  linarith

/-- Recursive pointwise bound `φ_{h, h + d}^k ≤ (1 + 1 / H)^d`. -/
lemma phiWeight_le_one_add_inv_pow {Ω S A : Type*} (tr : EpisodicRollout Ω S A) {H : ℕ}
    (hH : 1 ≤ H) (πDag : DetPolicy S A) (K h : ℕ) (ω : Ω) :
    ∀ d k : ℕ, phiWeight tr H πDag K h ω d k ≤ (1 + 1 / (H : ℝ)) ^ d := by
  classical
  intro d
  induction d with
  | zero =>
    intro k
    rw [phiWeight_zero, stepNonTargetInd_def, pow_zero]
    split_ifs <;> norm_num
  | succ d ih =>
    intro k
    rw [phiWeight_succ]
    let j := h + d
    let s := tr.state k j ω
    let a := tr.agentAct k j ω
    let i := ucbVisitCount tr k j s a ω + 1
    let S' := (Finset.Ioo k K).filter (fun k' ↦ tr.state k' j ω = s ∧ tr.agentAct k' j ω = a)
    have heq1 :
        ∑ k' ∈ Finset.Ioo k K,
            (if tr.state k' j ω = s ∧ tr.agentAct k' j ω = a then
              phiWeight tr H πDag K h ω d k' *
                ucbWeight H (ucbVisitCount tr k' j s a ω) i else 0) =
          ∑ k' ∈ S', phiWeight tr H πDag K h ω d k' *
            ucbWeight H (ucbVisitCount tr k' j s a ω) i := by
      rw [Finset.sum_filter]
    have hle1 : ∑ k' ∈ S', phiWeight tr H πDag K h ω d k' *
          ucbWeight H (ucbVisitCount tr k' j s a ω) i ≤
        (1 + 1 / (H : ℝ)) ^ d * ∑ k' ∈ S', ucbWeight H (ucbVisitCount tr k' j s a ω) i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k' _ ↦
        mul_le_mul_of_nonneg_right (ih k') (ucbWeight_nonneg _ _ _)
    have hinj : ∀ k₁ ∈ S', ∀ k₂ ∈ S',
        ucbVisitCount tr k₁ j s a ω = ucbVisitCount tr k₂ j s a ω → k₁ = k₂ := by
      intro k₁ hk₁ k₂ hk₂ heq
      have h1 := (Finset.mem_filter.mp hk₁).2
      have h2 := (Finset.mem_filter.mp hk₂).2
      exact ucbVisitEp_unique tr h1.1 h1.2 h2.1 h2.2 heq
    have hmap : ∀ k' ∈ S', ucbVisitCount tr k' j s a ω ∈ Finset.Icc i K := fun k' hk' ↦ by
      have hk_mem := Finset.mem_Ioo.mp (Finset.mem_filter.mp hk').1
      have hcnt1 := ucbVisitCount_lt_of_visit tr hk_mem.1 (s := s) (a := a) rfl rfl
      have hcnt_le : ucbVisitCount tr k' j s a ω ≤ K := by
        calc ucbVisitCount tr k' j s a ω
            = ∑ k'' ∈ Finset.range k',
                if tr.state k'' j ω = s ∧ tr.agentAct k'' j ω = a then 1 else 0 := by
              rw [ucbVisitCount_def]
          _ ≤ ∑ _ ∈ Finset.range k', (1 : ℕ) :=
              Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
          _ = k' := by simp
          _ ≤ K := hk_mem.2.le
      exact Finset.mem_Icc.mpr ⟨hcnt1, hcnt_le⟩
    have hsum_img := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.image_subset_iff.mpr hmap) fun m _ _ ↦ ucbWeight_nonneg H m i
    rw [Finset.sum_image hinj] at hsum_img
    have hsum_ge := hsum_img.trans (sum_ucbWeight_ge_le hH (Nat.succ_pos _) K)
    calc ∑ k' ∈ Finset.Ioo k K, _
        = ∑ k' ∈ S', _ := heq1
      _ ≤ (1 + 1 / (H : ℝ)) ^ d * ∑ k' ∈ S', ucbWeight H (ucbVisitCount tr k' j s a ω) i := hle1
      _ ≤ (1 + 1 / (H : ℝ)) ^ d * (1 + 1 / (H : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_ge (by positivity)
      _ = (1 + 1 / (H : ℝ)) ^ (d + 1) := by ring

/-- Pointwise exponential bound `φ_{h, h + d}^k ≤ exp 1 ≤ 3` for all `d ≤ H`. -/
lemma phiWeight_le_exp {Ω S A : Type*} (tr : EpisodicRollout Ω S A) {H : ℕ} (hH : 1 ≤ H)
    (πDag : DetPolicy S A) (K h : ℕ) (ω : Ω) {d : ℕ} (hd : d ≤ H) (k : ℕ) :
    phiWeight tr H πDag K h ω d k ≤ Real.exp 1 := by
  have h1 := phiWeight_le_one_add_inv_pow tr hH πDag K h ω d k
  have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
  have hbase : 1 + 1 / (H : ℝ) ≤ Real.exp (1 / (H : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / (H : ℝ))]
  have hpow : (1 + 1 / (H : ℝ)) ^ d ≤ (1 + 1 / (H : ℝ)) ^ H :=
    pow_le_pow_right₀ (by linarith [show 0 ≤ 1 / (H : ℝ) by positivity]) hd
  have hexp_pow : (1 + 1 / (H : ℝ)) ^ H ≤ Real.exp 1 := by
    calc (1 + 1 / (H : ℝ)) ^ H
        ≤ (Real.exp (1 / (H : ℝ))) ^ H := pow_le_pow_left₀ (by positivity) hbase H
      _ = Real.exp ((H : ℝ) * (1 / (H : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp 1 := by field_simp [hH_pos.ne']
  exact h1.trans (hpow.trans hexp_pow)

/-- Exact step-1 factorization bound `φ_{h, h+1}^k ≤ (1 + 1 / H) * 1(a_h^k ≠ π_h^†(s_h^k))`
(`RL_action_attack_final.tex:1043-1046`). -/
lemma phiWeight_one_le {Ω S A : Type*} (tr : EpisodicRollout Ω S A) {H : ℕ} (hH : 1 ≤ H)
    (πDag : DetPolicy S A) (K h : ℕ) (ω : Ω) (k : ℕ) :
    phiWeight tr H πDag K h ω 1 k ≤ (1 + 1 / (H : ℝ)) * stepNonTargetInd tr πDag k h ω := by
  classical
  rw [phiWeight_succ, stepNonTargetInd_def]
  simp only [Nat.add_zero]
  let s := tr.state k h ω
  let a := tr.agentAct k h ω
  let i := ucbVisitCount tr k h s a ω + 1
  by_cases hact : a = πDag h s
  · have hzero : ∑ k' ∈ Finset.Ioo k K,
        (if tr.state k' h ω = s ∧ tr.agentAct k' h ω = a then
          phiWeight tr H πDag K h ω 0 k' * ucbWeight H (ucbVisitCount tr k' h s a ω) i
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun k' _ ↦ ?_
      split_ifs with hmatch
      · have hk' : tr.agentAct k' h ω = πDag h (tr.state k' h ω) := by
          rw [hmatch.2, hmatch.1]; exact hact
        rw [phiWeight_zero, stepNonTargetInd_def]; simp [hk']
      · rfl
    dsimp only [s, a] at hact
    have hRHS : (if tr.agentAct k h ω ≠ πDag h (tr.state k h ω) then (1 : ℝ) else 0) = 0 :=
      ite_eq_right_iff.mpr fun hn ↦ absurd hact hn
    dsimp only [s, a, i] at hzero
    rw [hRHS, mul_zero]
    exact hzero.le
  · have hstep1 : ∑ k' ∈ Finset.Ioo k K,
        (if tr.state k' h ω = s ∧ tr.agentAct k' h ω = a then
          phiWeight tr H πDag K h ω 0 k' * ucbWeight H (ucbVisitCount tr k' h s a ω) i
        else 0) ≤
        1 + 1 / (H : ℝ) := by
      have hsub := phiWeight_le_one_add_inv_pow tr hH πDag K h ω 1 k
      rw [pow_one, phiWeight_succ] at hsub
      simpa only [Nat.add_zero] using hsub
    dsimp only [s, a] at hact
    have hRHS : (if tr.agentAct k h ω ≠ πDag h (tr.state k h ω) then (1 : ℝ) else 0) = 1 :=
      ite_eq_left_iff.mpr fun hn ↦ absurd hact hn
    dsimp only [s, a, i] at hstep1
    rw [hRHS, mul_one]
    exact hstep1

end PhiWeights

/-! ### Rearrangement Inequality and Weighted Inverse-Square-Root Grouping -/

section Rearrangement

private lemma rearrangement_inv_sqrt_le {N : ℕ} {w : ℕ → ℝ} {E : ℝ} (hE : 0 < E)
    (hw : ∀ m ∈ Finset.Icc 1 N, w m ∈ Set.Icc 0 E) :
    ∑ m ∈ Finset.Icc 1 N, w m / Real.sqrt (m : ℝ) ≤
      3 * Real.sqrt (E * ∑ m ∈ Finset.Icc 1 N, w m) := by
  let W : ℝ := ∑ m ∈ Finset.Icc 1 N, w m
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun m hm ↦ (hw m hm).1
  let m₀ : ℕ := Nat.floor (W / E)
  have hm₀_le : (m₀ : ℝ) * E ≤ W := by
    have hfl := Nat.floor_le (div_nonneg hW_nn hE.le)
    exact (le_div_iff₀ hE).mp hfl
  have hlt_m₀1 : W < ((m₀ : ℝ) + 1) * E := by
    have hlt := Nat.lt_floor_add_one (W / E)
    exact (div_lt_iff₀ hE).mp hlt
  have hrem_nn : 0 ≤ W - (m₀ : ℝ) * E := sub_nonneg.mpr hm₀_le
  have hrem_lt : W - (m₀ : ℝ) * E < E := by linarith
  have hrem_sq : (W - (m₀ : ℝ) * E) ≤ Real.sqrt (E * W) := by
    have hrem_le_W : W - (m₀ : ℝ) * E ≤ W := sub_le_self W (by positivity)
    have hsq : (W - (m₀ : ℝ) * E) ^ 2 ≤ E * W := by
      calc (W - (m₀ : ℝ) * E) ^ 2
          = (W - (m₀ : ℝ) * E) * (W - (m₀ : ℝ) * E) := sq _
        _ ≤ E * W := mul_le_mul hrem_lt.le hrem_le_W hrem_nn hE.le
    exact (Real.sqrt_le_sqrt hsq).trans' (le_of_eq (Real.sqrt_sq hrem_nn).symm)
  rcases Nat.eq_zero_or_pos m₀ with hm₀0 | _hm₀_pos
  · have hW_le : W ≤ Real.sqrt (E * W) := by simpa [hm₀0] using hrem_sq
    calc ∑ m ∈ Finset.Icc 1 N, w m / Real.sqrt (m : ℝ)
        ≤ ∑ m ∈ Finset.Icc 1 N, w m := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) :=
            Real.one_le_sqrt.mpr (by exact_mod_cast (Finset.mem_Icc.mp hm).1)
          exact div_le_self (hw m hm).1 hm1
      _ = W := rfl
      _ ≤ 3 * Real.sqrt (E * W) := by linarith [Real.sqrt_nonneg (E * W)]
  · by_cases hNm : N ≤ m₀
    · have hsum1 : ∑ m ∈ Finset.Icc 1 N, w m / Real.sqrt (m : ℝ) ≤
          E * ∑ m ∈ Finset.Icc 1 m₀, 1 / Real.sqrt (m : ℝ) := by
        calc ∑ m ∈ Finset.Icc 1 N, w m / Real.sqrt (m : ℝ)
            ≤ ∑ m ∈ Finset.Icc 1 N, E / Real.sqrt (m : ℝ) := by
              refine Finset.sum_le_sum fun m hm ↦ div_le_div_of_nonneg_right (hw m hm).2
                (Real.sqrt_nonneg _)
          _ = E * ∑ m ∈ Finset.Icc 1 N, 1 / Real.sqrt (m : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
          _ ≤ E * ∑ m ∈ Finset.Icc 1 m₀, 1 / Real.sqrt (m : ℝ) := by
              refine mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hNm)
                  fun _ _ _ ↦ by positivity) hE.le
      have hIco : Finset.Icc 1 m₀ = Finset.Ico 1 (m₀ + 1) := by ext x; simp
      have hinv := sum_inv_sqrt_Ico_le_pred (m₀ + 1)
      rw [← hIco, Nat.add_sub_cancel] at hinv
      have hsq_bound : E * (2 * Real.sqrt (m₀ : ℝ)) ≤ 2 * Real.sqrt (E * W) := by
        rw [show E * (2 * Real.sqrt (m₀ : ℝ)) = 2 * (Real.sqrt E ^ 2 * Real.sqrt (m₀ : ℝ)) by
          rw [Real.sq_sqrt hE.le]; ring]
        calc 2 * (Real.sqrt E ^ 2 * Real.sqrt (m₀ : ℝ))
            = 2 * (Real.sqrt E * Real.sqrt (E * (m₀ : ℝ))) := by
              rw [Real.sqrt_mul hE.le]; ring
          _ = 2 * Real.sqrt (E * ((m₀ : ℝ) * E)) := by
              rw [← Real.sqrt_mul hE.le]; congr 2; ring
          _ ≤ 2 * Real.sqrt (E * W) := by gcongr
      exact hsum1.trans ((mul_le_mul_of_nonneg_left hinv hE.le).trans
        (hsq_bound.trans (by linarith [Real.sqrt_nonneg (E * W)])))
    · have hm₀_lt : m₀ < N := not_le.mp hNm
      have h1m : 1 ≤ m₀ + 1 := Nat.succ_pos m₀
      have hmN : m₀ + 1 ≤ N + 1 := Nat.succ_le_succ hm₀_lt.le
      have hsplit_sum :
          ∑ m ∈ Finset.Icc 1 N, w m / Real.sqrt (m : ℝ) =
            ∑ m ∈ Finset.Icc 1 m₀, w m / Real.sqrt (m : ℝ) +
              ∑ m ∈ Finset.Icc (m₀ + 1) N, w m / Real.sqrt (m : ℝ) := by
        have h1 : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by ext x; simp
        have h2 : Finset.Icc 1 m₀ = Finset.Ico 1 (m₀ + 1) := by ext x; simp
        have h3 : Finset.Icc (m₀ + 1) N = Finset.Ico (m₀ + 1) (N + 1) := by ext x; simp
        rw [h1, h2, h3, ← Finset.sum_Ico_consecutive _ h1m hmN]
      have hsplit_W :
          W = ∑ m ∈ Finset.Icc 1 m₀, w m + ∑ m ∈ Finset.Icc (m₀ + 1) N, w m := by
        have h1 : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by ext x; simp
        have h2 : Finset.Icc 1 m₀ = Finset.Ico 1 (m₀ + 1) := by ext x; simp
        have h3 : Finset.Icc (m₀ + 1) N = Finset.Ico (m₀ + 1) (N + 1) := by ext x; simp
        dsimp only [W]
        rw [h1, h2, h3, ← Finset.sum_Ico_consecutive _ h1m hmN]
      let s0 : ℝ := Real.sqrt ((m₀ + 1 : ℕ) : ℝ)
      have hs0_ge1 : 1 ≤ s0 := Real.one_le_sqrt.mpr (by exact_mod_cast Nat.succ_pos m₀)
      have hs0_pos : 0 < s0 := zero_lt_one.trans_le hs0_ge1
      have hpart1 : ∑ m ∈ Finset.Icc 1 m₀, w m / Real.sqrt (m : ℝ) ≤
          E * ∑ m ∈ Finset.Icc 1 m₀, 1 / Real.sqrt (m : ℝ) -
            ((m₀ : ℝ) * E - ∑ m ∈ Finset.Icc 1 m₀, w m) / s0 := by
        have hle : ∀ m ∈ Finset.Icc 1 m₀,
            w m / Real.sqrt (m : ℝ) ≤ E / Real.sqrt (m : ℝ) - (E - w m) / s0 := by
          intro m hm
          have hmN' : m ∈ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hm₀_lt.le hm
          have hEw : 0 ≤ E - w m := sub_nonneg.mpr (hw m hmN').2
          have hm_le : (m : ℝ) ≤ ((m₀ + 1 : ℕ) : ℝ) := by
            exact_mod_cast (Finset.mem_Icc.mp hm).2.trans (Nat.le_succ m₀)
          have hm_pos : 0 < Real.sqrt (m : ℝ) :=
            Real.sqrt_pos.mpr (by exact_mod_cast (Finset.mem_Icc.mp hm).1)
          have hdiv : (E - w m) / s0 ≤ (E - w m) / Real.sqrt (m : ℝ) :=
            div_le_div_of_nonneg_left hEw hm_pos (Real.sqrt_le_sqrt hm_le)
          linarith [show (E - w m) / Real.sqrt (m : ℝ) =
            E / Real.sqrt (m : ℝ) - w m / Real.sqrt (m : ℝ) by ring]
        calc ∑ m ∈ Finset.Icc 1 m₀, w m / Real.sqrt (m : ℝ)
            ≤ ∑ m ∈ Finset.Icc 1 m₀, (E / Real.sqrt (m : ℝ) - (E - w m) / s0) :=
              Finset.sum_le_sum hle
          _ = ∑ m ∈ Finset.Icc 1 m₀, E / Real.sqrt (m : ℝ) -
                ∑ m ∈ Finset.Icc 1 m₀, (E - w m) / s0 := Finset.sum_sub_distrib _ _
          _ = E * ∑ m ∈ Finset.Icc 1 m₀, 1 / Real.sqrt (m : ℝ) -
                ((m₀ : ℝ) * E - ∑ m ∈ Finset.Icc 1 m₀, w m) / s0 := by
              refine congrArg₂ (· - ·) ?_ ?_
              · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
              · rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
                  Nat.add_sub_cancel, nsmul_eq_mul]
      have hpart2 : ∑ m ∈ Finset.Icc (m₀ + 1) N, w m / Real.sqrt (m : ℝ) ≤
          (∑ m ∈ Finset.Icc (m₀ + 1) N, w m) / s0 := by
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hmN' : m ∈ Finset.Icc 1 N :=
          Finset.mem_Icc.mpr ⟨(Nat.succ_pos m₀).trans_le (Finset.mem_Icc.mp hm).1,
            (Finset.mem_Icc.mp hm).2⟩
        have hm_ge : ((m₀ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
        exact div_le_div_of_nonneg_left (hw m hmN').1 hs0_pos (Real.sqrt_le_sqrt hm_ge)
      have hIco : Finset.Icc 1 m₀ = Finset.Ico 1 (m₀ + 1) := by ext x; simp
      have hinv := sum_inv_sqrt_Ico_le_pred (m₀ + 1)
      rw [← hIco, Nat.add_sub_cancel] at hinv
      have hsq_bound : E * (2 * Real.sqrt (m₀ : ℝ)) ≤ 2 * Real.sqrt (E * W) := by
        rw [show E * (2 * Real.sqrt (m₀ : ℝ)) = 2 * (Real.sqrt E * Real.sqrt (E * (m₀ : ℝ))) by
          rw [Real.sqrt_mul hE.le,
            show Real.sqrt E * (Real.sqrt E * Real.sqrt (m₀ : ℝ)) =
              (Real.sqrt E * Real.sqrt E) * Real.sqrt (m₀ : ℝ) by ring,
            Real.mul_self_sqrt hE.le]
          ring]
        calc 2 * (Real.sqrt E * Real.sqrt (E * (m₀ : ℝ)))
            = 2 * Real.sqrt (E * ((m₀ : ℝ) * E)) := by
              rw [← Real.sqrt_mul hE.le]; congr 2; ring
          _ ≤ 2 * Real.sqrt (E * W) := by gcongr
      have hrem_div : (W - (m₀ : ℝ) * E) / s0 ≤ Real.sqrt (E * W) :=
        (div_le_self hrem_nn hs0_ge1).trans hrem_sq
      have hcomb : -(((m₀ : ℝ) * E - ∑ m ∈ Finset.Icc 1 m₀, w m) / s0) +
          (∑ m ∈ Finset.Icc (m₀ + 1) N, w m) / s0 = (W - (m₀ : ℝ) * E) / s0 := by
        rw [hsplit_W]; ring
      calc ∑ m ∈ Finset.Icc 1 N, w m / Real.sqrt (m : ℝ)
          = ∑ m ∈ Finset.Icc 1 m₀, w m / Real.sqrt (m : ℝ) +
              ∑ m ∈ Finset.Icc (m₀ + 1) N, w m / Real.sqrt (m : ℝ) := hsplit_sum
        _ ≤ (E * ∑ m ∈ Finset.Icc 1 m₀, 1 / Real.sqrt (m : ℝ) -
                ((m₀ : ℝ) * E - ∑ m ∈ Finset.Icc 1 m₀, w m) / s0) +
              (∑ m ∈ Finset.Icc (m₀ + 1) N, w m) / s0 := add_le_add hpart1 hpart2
        _ = E * ∑ m ∈ Finset.Icc 1 m₀, 1 / Real.sqrt (m : ℝ) + (W - (m₀ : ℝ) * E) / s0 := by
              rw [sub_eq_add_neg, add_assoc, hcomb]
        _ ≤ E * (2 * Real.sqrt (m₀ : ℝ)) + Real.sqrt (E * W) :=
              add_le_add (mul_le_mul_of_nonneg_left hinv hE.le) hrem_div
        _ ≤ 2 * Real.sqrt (E * W) + Real.sqrt (E * W) := add_le_add hsq_bound le_rfl
        _ = 3 * Real.sqrt (E * W) := by ring

private lemma sum_weighted_inv_sqrt_le {S A : Type*} [Fintype S] [Fintype A]
    (K : ℕ) (w : ℕ → ℝ) (key : ℕ → S × A) (cnt : ℕ → ℕ)
    (hw : ∀ k ∈ Finset.range K, w k ∈ Set.Icc (0 : ℝ) 3)
    (hcnt_le : ∀ k ∈ Finset.range K, cnt k ≤ K)
    (hinj : ∀ (p : S × A) {k₁ k₂ : ℕ}, k₁ ∈ Finset.range K → k₂ ∈ Finset.range K →
      key k₁ = p → key k₂ = p → cnt k₁ = cnt k₂ → k₁ = k₂) :
    ∑ k ∈ Finset.range K, (if 0 < cnt k then w k / Real.sqrt (cnt k : ℝ) else 0) ≤
      3 * Real.sqrt (3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
        ∑ k ∈ Finset.range K, w k) := by
  classical
  let W_sa : (S × A) → ℕ → ℝ := fun p m ↦
    ∑ k ∈ (Finset.range K).filter (fun k ↦ key k = p ∧ cnt k = m), w k
  have hW_mem : ∀ p (m : ℕ), W_sa p m ∈ Set.Icc (0 : ℝ) 3 := fun p m ↦ by
    let F := (Finset.range K).filter (fun k ↦ key k = p ∧ cnt k = m)
    by_cases hne : F.Nonempty
    · obtain ⟨k₀, hk₀⟩ := hne
      have hk₀' := Finset.mem_filter.mp hk₀
      rw [show W_sa p m = w k₀ by
        dsimp only [W_sa]
        refine Finset.sum_eq_single k₀ (fun k hk hne' ↦ ?_) (fun hnot ↦ absurd hk₀ hnot)
        have hk' := Finset.mem_filter.mp hk
        exact absurd (hinj p hk'.1 hk₀'.1 hk'.2.1 hk₀'.2.1 (hk'.2.2.trans hk₀'.2.2.symm)) hne']
      exact hw k₀ hk₀'.1
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      change (∑ k ∈ F, w k) ∈ Set.Icc (0 : ℝ) 3
      rw [hne, Finset.sum_empty]
      exact ⟨le_rfl, by norm_num⟩
  have hsplit :
      ∑ k ∈ Finset.range K, (if 0 < cnt k then w k / Real.sqrt (cnt k : ℝ) else 0) =
        ∑ p : S × A, ∑ m ∈ Finset.Icc 1 K, W_sa p m / Real.sqrt (m : ℝ) := by
    have hL :
        ∑ k ∈ Finset.range K, (if 0 < cnt k then w k / Real.sqrt (cnt k : ℝ) else 0) =
          ∑ p : S × A, ∑ m ∈ Finset.Icc 1 K,
            ∑ k ∈ Finset.range K,
              if key k = p ∧ cnt k = m then w k / Real.sqrt (m : ℝ) else 0 := by
      have hterm : ∀ k ∈ Finset.range K,
          (if 0 < cnt k then w k / Real.sqrt (cnt k : ℝ) else 0) =
            ∑ p : S × A, ∑ m ∈ Finset.Icc 1 K,
              if key k = p ∧ cnt k = m then w k / Real.sqrt (m : ℝ) else 0 := fun k hk ↦ by
        rw [Finset.sum_eq_single (key k)]
        · by_cases hpos : 0 < cnt k
          · rw [Finset.sum_eq_single (cnt k)]
            · simp [hpos]
            · intro m _ hm; simp [hm.symm]
            · intro hnot
              exact absurd (Finset.mem_Icc.mpr ⟨hpos, hcnt_le k hk⟩) hnot
          · rw [Finset.sum_eq_zero]
            · simp [hpos]
            · intro m hm
              have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
              have hne : cnt k ≠ m := by omega
              simp [hne]
        · intro p _ hp; refine Finset.sum_eq_zero fun m _ ↦ ?_; simp [hp.symm]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
    rw [hL]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [W_sa]
    rw [Finset.sum_div, Finset.sum_filter]
  have hsum_W : ∑ p : S × A, ∑ m ∈ Finset.Icc 1 K, W_sa p m ≤ ∑ k ∈ Finset.range K, w k := by
    have heq : ∑ p : S × A, ∑ m ∈ Finset.Icc 1 K, W_sa p m =
        ∑ k ∈ Finset.range K, if 0 < cnt k then w k else 0 := by
      rw [Finset.sum_comm]
      have hmid :
          ∑ m ∈ Finset.Icc 1 K, ∑ p : S × A, W_sa p m =
            ∑ m ∈ Finset.Icc 1 K, ∑ p : S × A, ∑ k ∈ Finset.range K,
              if key k = p ∧ cnt k = m then w k else 0 := by
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
        dsimp only [W_sa]
        rw [Finset.sum_filter]
      rw [hmid]
      calc ∑ m ∈ Finset.Icc 1 K, ∑ p : S × A, ∑ k ∈ Finset.range K,
              (if key k = p ∧ cnt k = m then w k else 0)
          = ∑ p : S × A, ∑ m ∈ Finset.Icc 1 K, ∑ k ∈ Finset.range K,
              (if key k = p ∧ cnt k = m then w k else 0) := Finset.sum_comm
        _ = ∑ k ∈ Finset.range K, ∑ p : S × A, ∑ m ∈ Finset.Icc 1 K,
              (if key k = p ∧ cnt k = m then w k else 0) :=
            (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
        _ = ∑ k ∈ Finset.range K, if 0 < cnt k then w k else 0 := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Finset.sum_eq_single (key k)]
            · by_cases hpos : 0 < cnt k
              · rw [Finset.sum_eq_single (cnt k)]
                · simp [hpos]
                · intro m _ hm; simp [hm.symm]
                · intro hnot
                  exact absurd (Finset.mem_Icc.mpr ⟨hpos, hcnt_le k hk⟩) hnot
              · rw [Finset.sum_eq_zero]
                · simp [hpos]
                · intro m hm
                  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
                  have hne : cnt k ≠ m := by omega
                  simp [hne]
            · intro p _ hp; refine Finset.sum_eq_zero fun m _ ↦ ?_; simp [hp.symm]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [heq]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    split_ifs <;> [exact le_rfl; exact (hw k hk).1]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (S × A))
    (fun _ ↦ (1 : ℝ)) (fun p ↦ Real.sqrt (3 * ∑ m ∈ Finset.Icc 1 K, W_sa p m))
  have hcs' : (∑ p : S × A, Real.sqrt (3 * ∑ m ∈ Finset.Icc 1 K, W_sa p m)) ^ 2 ≤
      ((Fintype.card S : ℝ) * (Fintype.card A : ℝ)) *
        (3 * ∑ p : S × A, ∑ m ∈ Finset.Icc 1 K, W_sa p m) := by
    have h1 : (∑ _ : S × A, (1 : ℝ) ^ 2) = (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by
      simp [Fintype.card_prod]
    have h2 : (∑ p : S × A, (Real.sqrt (3 * ∑ m ∈ Finset.Icc 1 K, W_sa p m)) ^ 2) =
        3 * ∑ p : S × A, ∑ m ∈ Finset.Icc 1 K, W_sa p m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ Real.sq_sqrt (mul_nonneg (by norm_num) ?_)
      exact Finset.sum_nonneg fun m _ ↦ (hW_mem p m).1
    simp only [one_mul] at hcs
    rw [h1, h2] at hcs
    exact hcs
  have hsqrt_cs : ∑ p : S × A, Real.sqrt (3 * ∑ m ∈ Finset.Icc 1 K, W_sa p m) ≤
      Real.sqrt (3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
        ∑ k ∈ Finset.range K, w k) := by
    have hnn_sum : 0 ≤ ∑ p : S × A, Real.sqrt (3 * ∑ m ∈ Finset.Icc 1 K, W_sa p m) :=
      Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    have hle_tot : ((Fintype.card S : ℝ) * (Fintype.card A : ℝ)) *
          (3 * ∑ p : S × A, ∑ m ∈ Finset.Icc 1 K, W_sa p m) ≤
        3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * ∑ k ∈ Finset.range K, w k := by
      have hcard_nn : 0 ≤ (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by positivity
      calc ((Fintype.card S : ℝ) * (Fintype.card A : ℝ)) *
            (3 * ∑ p : S × A, ∑ m ∈ Finset.Icc 1 K, W_sa p m)
          ≤ ((Fintype.card S : ℝ) * (Fintype.card A : ℝ)) * (3 * ∑ k ∈ Finset.range K, w k) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_W (by norm_num)) hcard_nn
        _ = 3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * ∑ k ∈ Finset.range K, w k := by
            ring
    exact (Real.sqrt_le_sqrt (hcs'.trans hle_tot)).trans'
      (le_of_eq (Real.sqrt_sq hnn_sum).symm)
  calc ∑ k ∈ Finset.range K, (if 0 < cnt k then w k / Real.sqrt (cnt k : ℝ) else 0)
      = ∑ p : S × A, ∑ m ∈ Finset.Icc 1 K, W_sa p m / Real.sqrt (m : ℝ) := hsplit
    _ ≤ ∑ p : S × A, 3 * Real.sqrt (3 * ∑ m ∈ Finset.Icc 1 K, W_sa p m) :=
        Finset.sum_le_sum fun p _ ↦ rearrangement_inv_sqrt_le (by norm_num) (fun m _ ↦ hW_mem p m)
    _ = 3 * ∑ p : S × A, Real.sqrt (3 * ∑ m ∈ Finset.Icc 1 K, W_sa p m) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 3 * Real.sqrt (3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
          ∑ k ∈ Finset.range K, w k) := by gcongr

end Rearrangement

/-! ### Deterministic Horizon Unrolling on `ucbGoodEvent` -/

section DeterministicUnrolling

private lemma sum_ucbBeta_weighted_le {Ω S A : Type*} [Fintype S] [Fintype A]
    (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A) {H K : ℕ} (hH : 1 ≤ H)
    {c ι : ℝ} (hc : 0 ≤ c) (hι : 0 ≤ ι) (h : ℕ) {d : ℕ} (hd : d ≤ H) (ω : Ω) :
    let j := h + d
    ∑ k ∈ Finset.range K, phiWeight tr H πDag K h ω d k *
        ucbBeta H j c ι (ucbVisitCount tr k j (tr.state k j ω) (tr.agentAct k j ω) ω) ≤
      6 * (c + 1) * (H : ℝ) * Real.sqrt (3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
        (H : ℝ) * ι * stepLoss tr πDag K h ω) := by
  classical
  intro j
  let w : ℕ → ℝ := fun k ↦ phiWeight tr H πDag K h ω d k
  let cnt : ℕ → ℕ := fun k ↦ ucbVisitCount tr k j (tr.state k j ω) (tr.agentAct k j ω) ω
  let key : ℕ → S × A := fun k ↦ (tr.state k j ω, tr.agentAct k j ω)
  have hw : ∀ k ∈ Finset.range K, w k ∈ Set.Icc (0 : ℝ) 3 := fun k _ ↦
    ⟨phiWeight_nonneg _ _ _ _ _ _ _ _,
      (phiWeight_le_exp tr hH πDag K h ω hd k).trans exp_one_le_three⟩
  have hcnt_le : ∀ k ∈ Finset.range K, cnt k ≤ K := fun k hk ↦ by
    dsimp only [cnt]
    calc ucbVisitCount tr k j (tr.state k j ω) (tr.agentAct k j ω) ω
        = ∑ k' ∈ Finset.range k,
            if tr.state k' j ω = tr.state k j ω ∧
                tr.agentAct k' j ω = tr.agentAct k j ω then 1 else 0 := by
          rw [ucbVisitCount_def]
      _ ≤ ∑ _ ∈ Finset.range k, (1 : ℕ) :=
          Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
      _ = k := by simp
      _ ≤ K := (Finset.mem_range.mp hk).le
  have hinj : ∀ (p : S × A) {k₁ k₂ : ℕ}, k₁ ∈ Finset.range K → k₂ ∈ Finset.range K →
      key k₁ = p → key k₂ = p → cnt k₁ = cnt k₂ → k₁ = k₂ := by
    intro p k₁ k₂ _ _ hk₁ hk₂ heq
    have hs1 : tr.state k₁ j ω = p.1 := congrArg Prod.fst hk₁
    have ha1 : tr.agentAct k₁ j ω = p.2 := congrArg Prod.snd hk₁
    have hs2 : tr.state k₂ j ω = p.1 := congrArg Prod.fst hk₂
    have ha2 : tr.agentAct k₂ j ω = p.2 := congrArg Prod.snd hk₂
    dsimp only [cnt] at heq
    rw [hs1, ha1, hs2, ha2] at heq
    exact ucbVisitEp_unique tr hs1 ha1 hs2 ha2 heq
  have hcoeff : 2 * c * (H : ℝ) + 2 * ((H - 1 - j : ℕ) : ℝ) + 2 ≤ 2 * (c + 1) * (H : ℝ) := by
    have hj_le : ((H - 1 - j : ℕ) : ℝ) ≤ (H : ℝ) - 1 := by
      have h1 : ((H - 1 - j : ℕ) : ℝ) ≤ ((H - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_le (H - 1) j
      rwa [Nat.cast_sub hH, Nat.cast_one] at h1
    linarith
  have hcoeff_nn : 0 ≤ 2 * (c + 1) * (H : ℝ) * Real.sqrt ((H : ℝ) * ι) := by positivity
  have hpt : ∀ k ∈ Finset.range K,
      w k * ucbBeta H j c ι (cnt k) ≤
        (2 * (c + 1) * (H : ℝ) * Real.sqrt ((H : ℝ) * ι)) *
          (if 0 < cnt k then w k / Real.sqrt (cnt k : ℝ) else 0) := fun k hk ↦ by
    rcases Nat.eq_zero_or_pos (cnt k) with h0 | hpos
    · simp [h0]
    · rw [ucbBeta_of_pos H j c ι hpos,
        Real.sqrt_div (mul_nonneg (Nat.cast_nonneg H) hι)]
      simp only [hpos, ↓reduceIte]
      have h1 : w k * ((2 * c * (H : ℝ) + 2 * ((H - 1 - j : ℕ) : ℝ) + 2) *
          (Real.sqrt ((H : ℝ) * ι) / Real.sqrt (cnt k : ℝ))) ≤
          w k * ((2 * (c + 1) * (H : ℝ)) * (Real.sqrt ((H : ℝ) * ι) / Real.sqrt (cnt k : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoeff ?_) (hw k hk).1
        exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      exact h1.trans_eq (by ring)
  have hsum_w : ∑ k ∈ Finset.range K, w k ≤ stepLoss tr πDag K h ω :=
    sum_phiWeight_le_stepLoss tr H πDag K h ω d
  have hrearr := sum_weighted_inv_sqrt_le K w key cnt hw hcnt_le hinj
  calc ∑ k ∈ Finset.range K, w k * ucbBeta H j c ι (cnt k)
      ≤ ∑ k ∈ Finset.range K, (2 * (c + 1) * (H : ℝ) * Real.sqrt ((H : ℝ) * ι)) *
          (if 0 < cnt k then w k / Real.sqrt (cnt k : ℝ) else 0) :=
        Finset.sum_le_sum hpt
    _ = (2 * (c + 1) * (H : ℝ) * Real.sqrt ((H : ℝ) * ι)) *
          ∑ k ∈ Finset.range K, (if 0 < cnt k then w k / Real.sqrt (cnt k : ℝ) else 0) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * (c + 1) * (H : ℝ) * Real.sqrt ((H : ℝ) * ι)) *
          (3 * Real.sqrt (3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
            ∑ k ∈ Finset.range K, w k)) :=
        mul_le_mul_of_nonneg_left hrearr hcoeff_nn
    _ ≤ (2 * (c + 1) * (H : ℝ) * Real.sqrt ((H : ℝ) * ι)) *
          (3 * Real.sqrt (3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
            stepLoss tr πDag K h ω)) := by
        gcongr
    _ = 6 * (c + 1) * (H : ℝ) * Real.sqrt (3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
          (H : ℝ) * ι * stepLoss tr πDag K h ω) := by
        have hstep_nn := stepLoss_nonneg tr πDag K h ω
        rw [show (2 * (c + 1) * (H : ℝ) * Real.sqrt ((H : ℝ) * ι)) *
              (3 * Real.sqrt (3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
                stepLoss tr πDag K h ω)) =
            6 * (c + 1) * (H : ℝ) * (Real.sqrt ((H : ℝ) * ι) *
              Real.sqrt (3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
                stepLoss tr πDag K h ω)) by ring,
          ← Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg H) hι)]
        congr 2; ring

private lemma sum_lcbRadius_weighted_le {Ω S A : Type*} [Fintype S] [Fintype A]
    (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A) {H K : ℕ} (hH : 1 ≤ H)
    {ι : ℝ} (hι : 0 ≤ ι) (h : ℕ) {d : ℕ} (hd : d + 1 ≤ H) (ω : Ω) :
    let j := h + d
    ∑ k ∈ Finset.range K, phiWeight tr H πDag K h ω (d + 1) k *
        (by
          classical
          exact if tr.envAct k j ω ≠ πDag j (tr.state k j ω) then
            2 * lcbRadius H j ι (lcbVisitCount tr k j (tr.state k j ω) (tr.envAct k j ω) ω)
          else 0) ≤
      6 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) +
        18 * (H : ℝ) * Real.sqrt (6 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * ι *
          stepLoss tr πDag K h ω) := by
  classical
  intro j
  let w : ℕ → ℝ := fun k ↦ phiWeight tr H πDag K h ω (d + 1) k
  let cnt : ℕ → ℕ := fun k ↦ lcbVisitCount tr k j (tr.state k j ω) (tr.envAct k j ω) ω
  let key : ℕ → S × A := fun k ↦ (tr.state k j ω, tr.envAct k j ω)
  have hw : ∀ k ∈ Finset.range K, w k ∈ Set.Icc (0 : ℝ) 3 := fun k _ ↦
    ⟨phiWeight_nonneg _ _ _ _ _ _ _ _,
      (phiWeight_le_exp tr hH πDag K h ω hd k).trans exp_one_le_three⟩
  have hcnt_le : ∀ k ∈ Finset.range K, cnt k ≤ K := fun k hk ↦
    (lcbVisitCount_le_ep tr k j _ _ ω).trans (Finset.mem_range.mp hk).le
  have hinj : ∀ (p : S × A) {k₁ k₂ : ℕ}, k₁ ∈ Finset.range K → k₂ ∈ Finset.range K →
      key k₁ = p → key k₂ = p → cnt k₁ = cnt k₂ → k₁ = k₂ := by
    intro p k₁ k₂ _ _ hk₁ hk₂ heq
    have hs1 : tr.state k₁ j ω = p.1 := congrArg Prod.fst hk₁
    have ha1 : tr.envAct k₁ j ω = p.2 := congrArg Prod.snd hk₁
    have hs2 : tr.state k₂ j ω = p.1 := congrArg Prod.fst hk₂
    have ha2 : tr.envAct k₂ j ω = p.2 := congrArg Prod.snd hk₂
    dsimp only [cnt] at heq
    rw [hs1, ha1, hs2, ha2] at heq
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have hlt' : lcbVisitCount tr k₁ j p.1 p.2 ω + 1 ≤ lcbVisitCount tr k₂ j p.1 p.2 ω := by
        have hsucc : lcbVisitCount tr k₁ j p.1 p.2 ω + 1 =
            lcbVisitCount tr (k₁ + 1) j p.1 p.2 ω := by
          rw [lcbVisitCount_succ, ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hs1, ha1⟩ hn]
        rw [hsucc, lcbVisitCount_def, lcbVisitCount_def]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono hlt)
      omega
    · rfl
    · have hlt' : lcbVisitCount tr k₂ j p.1 p.2 ω + 1 ≤ lcbVisitCount tr k₁ j p.1 p.2 ω := by
        have hsucc : lcbVisitCount tr k₂ j p.1 p.2 ω + 1 =
            lcbVisitCount tr (k₂ + 1) j p.1 p.2 ω := by
          rw [lcbVisitCount_succ, ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hs2, ha2⟩ hn]
        rw [hsucc, lcbVisitCount_def, lcbVisitCount_def]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono hgt)
      omega
  have hsplit :
      ∑ k ∈ Finset.range K, w k *
          (if tr.envAct k j ω ≠ πDag j (tr.state k j ω) then
            2 * lcbRadius H j ι (cnt k) else 0) ≤
        ∑ k ∈ Finset.range K, w k * (if cnt k = 0 then 2 * (H : ℝ) else 0) +
          ∑ k ∈ Finset.range K,
            (if 0 < cnt k then 2 * w k * lcbRadius H j ι (cnt k) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rcases Nat.eq_zero_or_pos (cnt k) with h0 | hpos
    · have h0' : ¬ 0 < cnt k := Nat.not_lt.mpr h0.le
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h0 hn),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp h0'), h0, lcbRadius_zero, add_zero]
      by_cases hne : tr.envAct k j ω ≠ πDag j (tr.state k j ω)
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hne hn)]
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hne), mul_zero]
        exact mul_nonneg (hw k hk).1 (by positivity)
    · have hne0 : ¬ cnt k = 0 := Nat.pos_iff_ne_zero.mp hpos
      rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hne0),
        ite_eq_left_iff.mpr (fun hn ↦ absurd hpos hn), mul_zero, zero_add]
      by_cases hne : tr.envAct k j ω ≠ πDag j (tr.state k j ω)
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hne hn), mul_assoc, mul_left_comm (w k) 2]
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hne), mul_zero]
        exact mul_nonneg (mul_nonneg zero_le_two (hw k hk).1) (lcbRadius_nonneg H j ι (cnt k))
  have hzero_le :
      ∑ k ∈ Finset.range K, w k * (if cnt k = 0 then 2 * (H : ℝ) else 0) ≤
        6 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) := by
    have hpt : ∀ k ∈ Finset.range K,
        w k * (if cnt k = 0 then 2 * (H : ℝ) else 0) ≤
          ∑ s : S, ∑ a : A,
            if tr.state k j ω = s ∧ tr.envAct k j ω = a ∧ lcbVisitCount tr k j s a ω = 0 then
              3 * (2 * (H : ℝ)) else 0 := fun k hk ↦ by
      rw [Finset.sum_eq_single (tr.state k j ω)]
      · rw [Finset.sum_eq_single (tr.envAct k j ω)]
        · dsimp only [cnt]
          by_cases hcnt0 : lcbVisitCount tr k j (tr.state k j ω) (tr.envAct k j ω) ω = 0
          · simp only [hcnt0, and_self, ↓reduceIte]
            exact mul_le_mul_of_nonneg_right (hw k hk).2 (by positivity)
          · simp only [hcnt0, and_false, ↓reduceIte, mul_zero, le_rfl]
        · intro a _ ha; simp [ha.symm]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · intro s _ hs; refine Finset.sum_eq_zero fun a _ ↦ ?_; simp [hs.symm]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    calc ∑ k ∈ Finset.range K, w k * (if cnt k = 0 then 2 * (H : ℝ) else 0)
        ≤ ∑ k ∈ Finset.range K, ∑ s : S, ∑ a : A,
            if tr.state k j ω = s ∧ tr.envAct k j ω = a ∧ lcbVisitCount tr k j s a ω = 0 then
              3 * (2 * (H : ℝ)) else 0 := Finset.sum_le_sum hpt
      _ = ∑ s : S, ∑ a : A, ∑ k ∈ Finset.range K,
            if tr.state k j ω = s ∧ tr.envAct k j ω = a ∧ lcbVisitCount tr k j s a ω = 0 then
              3 * (2 * (H : ℝ)) else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
      _ ≤ ∑ _ : S, ∑ _ : A, 3 * (2 * (H : ℝ)) := by
          refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦ ?_
          by_cases hex : ∃ k ∈ Finset.range K,
              tr.state k j ω = s ∧ tr.envAct k j ω = a ∧ lcbVisitCount tr k j s a ω = 0
          · obtain ⟨k₀, hk₀, hs₀, ha₀, hc₀⟩ := hex
            rw [Finset.sum_eq_single k₀]
            · simp [hs₀, ha₀, hc₀]
            · intro k hk hk_ne
              split_ifs with hc
              · exact absurd (hinj (s, a) hk hk₀ (Prod.ext hc.1 hc.2.1) (Prod.ext hs₀ ha₀)
                  (by dsimp only [cnt]; rw [hc.1, hc.2.1, hc.2.2, hs₀, ha₀, hc₀])) hk_ne
              · rfl
            · intro hnot; exact absurd hk₀ hnot
          · push Not at hex
            rw [Finset.sum_eq_zero fun k hk ↦ ?_]
            · positivity
            · split_ifs with hc
              · exact absurd hc.2.2 (hex k hk hc.1 hc.2.1)
              · rfl
      _ = 6 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) := by simp; ring
  have hpos_le :
      ∑ k ∈ Finset.range K, (if 0 < cnt k then 2 * w k * lcbRadius H j ι (cnt k) else 0) ≤
        18 * (H : ℝ) * Real.sqrt (6 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * ι *
          stepLoss tr πDag K h ω) := by
    have hcoeff_nn : 0 ≤ 6 * (H : ℝ) * Real.sqrt (2 * ι) := by positivity
    have hpt : ∀ k ∈ Finset.range K,
        (if 0 < cnt k then 2 * w k * lcbRadius H j ι (cnt k) else 0) ≤
          (6 * (H : ℝ) * Real.sqrt (2 * ι)) *
            (if 0 < cnt k then w k / Real.sqrt (cnt k : ℝ) else 0) := fun k hk ↦ by
      split_ifs with hpos
      · have hr1 := (lcbRadius_le_zero H j ι (cnt k)).trans (lcbRadius_zero_le_mul_horizon hH hpos)
        have hexp3 := exp_one_le_three
        have hr2 : lcbRadius H j ι (cnt k) ≤
            3 * (H : ℝ) * (Real.sqrt (2 * ι) / Real.sqrt (cnt k : ℝ)) := by
          calc lcbRadius H j ι (cnt k)
              ≤ Real.exp 1 * (H : ℝ) * Real.sqrt (2 * ι / (cnt k : ℝ)) := hr1
            _ ≤ 3 * (H : ℝ) * Real.sqrt (2 * ι / (cnt k : ℝ)) := by gcongr
            _ = 3 * (H : ℝ) * (Real.sqrt (2 * ι) / Real.sqrt (cnt k : ℝ)) := by
                rw [Real.sqrt_div (by positivity)]
        exact (mul_le_mul_of_nonneg_left hr2
          (mul_nonneg zero_le_two (hw k hk).1)).trans_eq (by ring)
      · simp
    have hrearr := sum_weighted_inv_sqrt_le K w key cnt hw hcnt_le hinj
    have hsum_w : ∑ k ∈ Finset.range K, w k ≤ stepLoss tr πDag K h ω :=
      sum_phiWeight_le_stepLoss tr H πDag K h ω (d + 1)
    calc ∑ k ∈ Finset.range K, (if 0 < cnt k then 2 * w k * lcbRadius H j ι (cnt k) else 0)
        ≤ ∑ k ∈ Finset.range K, (6 * (H : ℝ) * Real.sqrt (2 * ι)) *
            (if 0 < cnt k then w k / Real.sqrt (cnt k : ℝ) else 0) := Finset.sum_le_sum hpt
      _ = (6 * (H : ℝ) * Real.sqrt (2 * ι)) *
            ∑ k ∈ Finset.range K, (if 0 < cnt k then w k / Real.sqrt (cnt k : ℝ) else 0) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (6 * (H : ℝ) * Real.sqrt (2 * ι)) *
            (3 * Real.sqrt (3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
              ∑ k ∈ Finset.range K, w k)) := mul_le_mul_of_nonneg_left hrearr hcoeff_nn
      _ ≤ (6 * (H : ℝ) * Real.sqrt (2 * ι)) *
            (3 * Real.sqrt (3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
              stepLoss tr πDag K h ω)) := by gcongr
      _ = 18 * (H : ℝ) * Real.sqrt (6 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * ι *
            stepLoss tr πDag K h ω) := by
          rw [show (6 * (H : ℝ) * Real.sqrt (2 * ι)) *
                (3 * Real.sqrt (3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
                  stepLoss tr πDag K h ω)) =
              18 * (H : ℝ) * (Real.sqrt (2 * ι) *
                Real.sqrt (3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
                  stepLoss tr πDag K h ω)) by ring,
            ← Real.sqrt_mul (by positivity)]
          congr 2; ring
  linarith

/-- Deterministic horizon-unrolling inequality on `ucbGoodEvent` for `2 ≤ c`: relates
`minGap M πDag * ∑ k < K, φ_{h, h+1}^k * 1(ã_h^k ≠ π^†(s_h^k))` to the cumulative initial-visit,
UCB-H bonus, and LCB-H confidence-radius propagation terms. -/
lemma ucb_unrolled_step_ineq {Ω S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [Nonempty S] {mΩ : MeasurableSpace Ω} {M : EpisodicMDP S A}
    (hM_bdd : IsBoundedReward M) {πDag : DetPolicy S A} (hπ : IsTargetPolicy M πDag)
    {p c : ℝ} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {K : ℕ} {tr : EpisodicRollout Ω S A}
    (hatt : IsLCBHAttack M πDag p μ ℱ K tr) (hagent : IsUCBHAgent M c p K tr)
    (hc : 2 ≤ c) (hH : 0 < M.horizon) (hK : 0 < K) (hp : p ∈ Set.Ioo 0 1)
    {h : ℕ} (hh : h < M.horizon) {ω : Ω} (hω : ω ∈ ucbGoodEvent M tr πDag p K) :
    let H := M.horizon
    let ι := lcbIota (Fintype.card S) (Fintype.card A) K H p
    let S' := (Fintype.card S : ℝ)
    let A' := (Fintype.card A : ℝ)
    let L := stepLoss tr πDag K h ω
    minGap M πDag * ∑ k ∈ Finset.range K, phiWeight tr H πDag K h ω 1 k *
        (by classical exact if tr.envAct k h ω ≠ πDag h (tr.state k h ω) then 1 else 0) ≤
      9 * S' * A' * (H : ℝ) ^ 2 +
        (6 * (c + 1) * (H : ℝ) ^ 2 * Real.sqrt (3 * (H : ℝ)) +
          18 * (H : ℝ) ^ 2 * Real.sqrt 6) * Real.sqrt (S' * A' * ι * L) := by
  classical
  intro H ι S' A' L
  have hι_pos : 0 < ι := zero_lt_one.trans (lcbIota_bounds hπ hH hK hp).2.2
  let δ : ℕ → ℕ → ℝ := fun j k ↦
    ucbQTable tr H c ι k j (tr.state k j ω) (tr.agentAct k j ω) ω -
      detActionVal M πDag j (tr.state k j ω) (πDag j (tr.state k j ω))
  have hstep_rec : ∀ d : ℕ, h + d < H →
      ∑ k ∈ Finset.range K, phiWeight tr H πDag K h ω d k * δ (h + d) k ≤
        3 * S' * A' * (H : ℝ) +
          ∑ k ∈ Finset.range K, phiWeight tr H πDag K h ω (d + 1) k * δ (h + d + 1) k +
          6 * (c + 1) * (H : ℝ) * Real.sqrt (3 * S' * A' * (H : ℝ) * ι * L) +
          (6 * S' * A' * (H : ℝ) +
            18 * (H : ℝ) * Real.sqrt (6 * S' * A' * ι * L)) -
          if d = 0 then
            minGap M πDag * ∑ k ∈ Finset.range K, phiWeight tr H πDag K h ω 1 k *
              if tr.envAct k h ω ≠ πDag h (tr.state k h ω) then 1 else 0
          else 0 := fun d hd_lt ↦ by
    let j := h + d
    have hpt : ∀ k' ∈ Finset.range K,
        phiWeight tr H πDag K h ω d k' * δ j k' ≤
          phiWeight tr H πDag K h ω d k' *
            (ucbWeight0 H (ucbVisitCount tr k' j (tr.state k' j ω) (tr.agentAct k' j ω) ω) *
              (H : ℝ)) +
            phiWeight tr H πDag K h ω d k' *
              ∑ i ∈ Finset.Icc 1
                  (ucbVisitCount tr k' j (tr.state k' j ω) (tr.agentAct k' j ω) ω),
                ucbWeight H (ucbVisitCount tr k' j (tr.state k' j ω) (tr.agentAct k' j ω) ω) i *
                  δ (j + 1)
                    (ucbVisitEp tr j (tr.state k' j ω) (tr.agentAct k' j ω) i ω) +
            phiWeight tr H πDag K h ω d k' *
              ucbBeta H j c ι (ucbVisitCount tr k' j (tr.state k' j ω) (tr.agentAct k' j ω) ω) +
            phiWeight tr H πDag K h ω d k' *
              ∑ i ∈ Finset.Icc 1
                  (ucbVisitCount tr k' j (tr.state k' j ω) (tr.agentAct k' j ω) ω),
                ucbWeight H (ucbVisitCount tr k' j (tr.state k' j ω) (tr.agentAct k' j ω) ω) i *
                  (if tr.envAct (ucbVisitEp tr j (tr.state k' j ω) (tr.agentAct k' j ω) i ω) j ω ≠
                      πDag j (tr.state k' j ω) then
                    2 * lcbRadius H j ι (lcbVisitCount tr
                      (ucbVisitEp tr j (tr.state k' j ω) (tr.agentAct k' j ω) i ω) j
                      (tr.state k' j ω) (tr.envAct (ucbVisitEp tr j (tr.state k' j ω)
                        (tr.agentAct k' j ω) i ω) j ω) ω) - stageGap M πDag j (tr.state k' j ω)
                  else 0) := fun k' hk' ↦ by
      have hk'K : k' < K := Finset.mem_range.mp hk'
      have hQ := ucbQTable_sub_target_le_of_ucbGoodEvent hatt hM_bdd hπ (by linarith : 0 ≤ c)
        hω hk'K.le hd_lt (tr.state k' j ω) (tr.agentAct k' j ω)
      dsimp only at hQ
      have hV_le : ∑ i ∈ Finset.Icc 1
            (ucbVisitCount tr k' j (tr.state k' j ω) (tr.agentAct k' j ω) ω),
          ucbWeight H (ucbVisitCount tr k' j (tr.state k' j ω) (tr.agentAct k' j ω) ω) i *
            (ucbVTable tr H c ι
                (ucbVisitEp tr j (tr.state k' j ω) (tr.agentAct k' j ω) i ω) (j + 1)
                (tr.state (ucbVisitEp tr j (tr.state k' j ω) (tr.agentAct k' j ω) i ω)
                  (j + 1) ω) ω -
              detValue M πDag (j + 1)
                (tr.state (ucbVisitEp tr j (tr.state k' j ω) (tr.agentAct k' j ω) i ω)
                  (j + 1) ω)) ≤
          ∑ i ∈ Finset.Icc 1
            (ucbVisitCount tr k' j (tr.state k' j ω) (tr.agentAct k' j ω) ω),
          ucbWeight H (ucbVisitCount tr k' j (tr.state k' j ω) (tr.agentAct k' j ω) ω) i *
            δ (j + 1) (ucbVisitEp tr j (tr.state k' j ω) (tr.agentAct k' j ω) i ω) := by
        refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (ucbWeight_nonneg _ _ _)
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have hit : i ≤ ucbVisitCount tr k' j (tr.state k' j ω) (tr.agentAct k' j ω) ω :=
          (Finset.mem_Icc.mp hi).2
        have hki : ucbVisitEp tr j (tr.state k' j ω) (tr.agentAct k' j ω) i ω < K :=
          (ucbVisitEp_lt tr hi1 hit).trans hk'K
        have hvq := hagent.ucbVTable_le_ucbQTable_agentAct hki (j + 1) ω
        dsimp only [δ]
        rw [← detActionVal_self M πDag (j + 1)]
        exact sub_le_sub_right hvq _
      dsimp only [H, ι, j] at hQ hV_le
      have hQ' := hQ.trans (add_le_add (add_le_add (add_le_add le_rfl hV_le) le_rfl) le_rfl)
      have hmul := mul_le_mul_of_nonneg_left hQ' (phiWeight_nonneg tr H πDag K h ω d k')
      simp only [mul_add] at hmul
      exact hmul
    have hsum_step := Finset.sum_le_sum hpt
    simp only [Finset.sum_add_distrib] at hsum_step
    have hswapV := sum_phiWeight_mul_ucbWeight_eq tr H πDag K h d ω (δ (j + 1))
    have hswapL := sum_phiWeight_mul_ucbWeight_eq tr H πDag K h d ω fun k ↦
      if tr.envAct k j ω ≠ πDag j (tr.state k j ω) then
        2 * lcbRadius H j ι
          (lcbVisitCount tr k j (tr.state k j ω) (tr.envAct k j ω) ω) -
          stageGap M πDag j (tr.state k j ω)
      else 0
    have hswapL_congr :
        ∑ k' ∈ Finset.range K, phiWeight tr H πDag K h ω d k' *
          ∑ i ∈ Finset.Icc 1
              (ucbVisitCount tr k' j (tr.state k' j ω) (tr.agentAct k' j ω) ω),
            ucbWeight H (ucbVisitCount tr k' j (tr.state k' j ω) (tr.agentAct k' j ω) ω) i *
              (if tr.envAct (ucbVisitEp tr j (tr.state k' j ω) (tr.agentAct k' j ω) i ω) j ω ≠
                  πDag j (tr.state k' j ω) then
                2 * lcbRadius H j ι (lcbVisitCount tr
                  (ucbVisitEp tr j (tr.state k' j ω) (tr.agentAct k' j ω) i ω) j
                  (tr.state k' j ω) (tr.envAct (ucbVisitEp tr j (tr.state k' j ω)
                    (tr.agentAct k' j ω) i ω) j ω) ω) - stageGap M πDag j (tr.state k' j ω)
              else 0) =
        ∑ k ∈ Finset.range K, phiWeight tr H πDag K h ω (d + 1) k *
          (if tr.envAct k j ω ≠ πDag j (tr.state k j ω) then
            2 * lcbRadius H j ι
              (lcbVisitCount tr k j (tr.state k j ω) (tr.envAct k j ω) ω) -
              stageGap M πDag j (tr.state k j ω)
          else 0) := by
      rw [← hswapL]
      refine Finset.sum_congr rfl fun k' _ ↦ congrArg _ (Finset.sum_congr rfl fun i hi ↦ ?_)
      have hsp := ucbVisitEp_spec tr (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
      rw [hsp.1]
    have hinit :
        ∑ k' ∈ Finset.range K, phiWeight tr H πDag K h ω d k' *
            (ucbWeight0 H (ucbVisitCount tr k' j (tr.state k' j ω) (tr.agentAct k' j ω) ω) *
              (H : ℝ)) ≤
          3 * S' * A' * (H : ℝ) := by
      have hrew :
          ∑ k' ∈ Finset.range K, phiWeight tr H πDag K h ω d k' *
              (ucbWeight0 H (ucbVisitCount tr k' j (tr.state k' j ω) (tr.agentAct k' j ω) ω) *
                (H : ℝ)) =
            ∑ k' ∈ Finset.range K, (phiWeight tr H πDag K h ω d k' * (H : ℝ)) *
              ucbWeight0 H (ucbVisitCount tr k' j (tr.state k' j ω) (tr.agentAct k' j ω) ω) := by
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hrew]
      have hbd := ucbVisitCount_zero_sum_le (H' := H) tr K j ω
        (fun k' ↦ phiWeight tr H πDag K h ω d k' * (H : ℝ))
        (by positivity)
        (fun k' _ ↦ mul_le_mul_of_nonneg_right
          ((phiWeight_le_exp tr hH πDag K h ω (by omega) k').trans exp_one_le_three)
          (Nat.cast_nonneg H))
      exact hbd.trans_eq (by ring)
    have hbeta := sum_ucbBeta_weighted_le tr πDag (K := K) hH (by linarith : 0 ≤ c) hι_pos.le h
      (by omega : d ≤ H) ω
    have hrad := sum_lcbRadius_weighted_le tr πDag (K := K) hH hι_pos.le h (by omega : d + 1 ≤ H) ω
    have hsplit_L :
        ∑ k ∈ Finset.range K, phiWeight tr H πDag K h ω (d + 1) k *
          (if tr.envAct k j ω ≠ πDag j (tr.state k j ω) then
            2 * lcbRadius H j ι
              (lcbVisitCount tr k j (tr.state k j ω) (tr.envAct k j ω) ω) -
              stageGap M πDag j (tr.state k j ω)
          else 0) =
        ∑ k ∈ Finset.range K, phiWeight tr H πDag K h ω (d + 1) k *
          (if tr.envAct k j ω ≠ πDag j (tr.state k j ω) then
            2 * lcbRadius H j ι
              (lcbVisitCount tr k j (tr.state k j ω) (tr.envAct k j ω) ω)
          else 0) -
        ∑ k ∈ Finset.range K, phiWeight tr H πDag K h ω (d + 1) k *
          (if tr.envAct k j ω ≠ πDag j (tr.state k j ω) then
            stageGap M πDag j (tr.state k j ω) else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    have hgap_lb :
        (if d = 0 then
          minGap M πDag * ∑ k ∈ Finset.range K, phiWeight tr H πDag K h ω 1 k *
            if tr.envAct k h ω ≠ πDag h (tr.state k h ω) then 1 else 0
        else 0) ≤
        ∑ k ∈ Finset.range K, phiWeight tr H πDag K h ω (d + 1) k *
          (if tr.envAct k j ω ≠ πDag j (tr.state k j ω) then
            stageGap M πDag j (tr.state k j ω) else 0) := by
      split_ifs with hd0
      · subst hd0
        dsimp only [j]
        simp only [Nat.add_zero, Nat.zero_add]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        split_ifs with hne
        · rw [mul_one, mul_comm]
          exact mul_le_mul_of_nonneg_left (minGap_le_stageGap M πDag hh (tr.state k h ω))
            (phiWeight_nonneg _ _ _ _ _ _ _ _)
        · simp only [mul_zero, le_rfl]
      · refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (phiWeight_nonneg _ _ _ _ _ _ _ _) ?_
        split_ifs
        · exact stageGap_nonneg M πDag j _
        · exact le_rfl
    dsimp only [j] at hsum_step hswapV hswapL_congr hinit hbeta hrad hsplit_L hgap_lb
    rw [hswapV, hswapL_congr, hsplit_L] at hsum_step
    linarith
  have htele : ∀ m ≤ H - h,
      ∑ k ∈ Finset.range K, phiWeight tr H πDag K h ω 0 k * δ h k ≤
        ∑ k ∈ Finset.range K, phiWeight tr H πDag K h ω m k * δ (h + m) k +
          (m : ℝ) * (9 * S' * A' * (H : ℝ) +
            6 * (c + 1) * (H : ℝ) * Real.sqrt (3 * S' * A' * (H : ℝ) * ι * L) +
            18 * (H : ℝ) * Real.sqrt (6 * S' * A' * ι * L)) -
          if 1 ≤ m then
            minGap M πDag * ∑ k ∈ Finset.range K, phiWeight tr H πDag K h ω 1 k *
              if tr.envAct k h ω ≠ πDag h (tr.state k h ω) then 1 else 0
          else 0 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have ih' := ih (Nat.le_of_succ_le hm)
      have hs := hstep_rec m (by omega)
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by simp
      rw [hcast]
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp only [Nat.add_zero, ↓reduceIte, Nat.zero_add, le_refl,
          Nat.cast_zero, zero_mul] at ih' hs ⊢
        linarith
      · have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm_pos
        have hm1 : 1 ≤ m := hm_pos
        have hm1' : 1 ≤ m + 1 := Nat.succ_le_succ hm_pos.le
        simp only [hm1, ↓reduceIte, hm0, hm1',
          show h + m + 1 = h + (m + 1) by ring] at ih' hs ⊢
        linarith
  have hfinal := htele (H - h) le_rfl
  have hδ0 : 0 ≤ ∑ k ∈ Finset.range K, phiWeight tr H πDag K h ω 0 k * δ h k := by
    refine Finset.sum_nonneg fun k hk ↦ mul_nonneg (phiWeight_nonneg _ _ _ _ _ _ _ _) ?_
    have hE12 : ω ∈ ucbEventE1 M tr πDag p K ∩ ucbEventE2 M tr p K :=
      ⟨(mem_ucbGoodEvent_iff.mp hω).1, (mem_ucbGoodEvent_iff.mp hω).2.1⟩
    have hq := hagent.detValue_le_ucbQTable_agentAct_of_E1_E2 hatt hM_bdd hc hE12
      (Finset.mem_range.mp hk) hh
    dsimp only [δ]
    rw [← detActionVal_self M πDag h] at hq
    exact sub_nonneg.mpr hq
  have hδH : ∑ k ∈ Finset.range K, phiWeight tr H πDag K h ω (H - h) k * δ (h + (H - h)) k = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have heq : h + (H - h) = H := Nat.add_sub_cancel' hh.le
    dsimp only [δ]
    rw [heq, ucbQTable_of_le tr H c ι k le_rfl, detActionVal_of_le M πDag le_rfl, sub_self,
      mul_zero]
  have h1_le : 1 ≤ H - h := Nat.sub_pos_of_lt hh
  have hm_le : ((H - h : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H h
  simp only [hδH, zero_add, h1_le, ↓reduceIte] at hfinal
  have hprod_le : ((H - h : ℕ) : ℝ) * (9 * S' * A' * (H : ℝ) +
        6 * (c + 1) * (H : ℝ) * Real.sqrt (3 * S' * A' * (H : ℝ) * ι * L) +
        18 * (H : ℝ) * Real.sqrt (6 * S' * A' * ι * L)) ≤
      (H : ℝ) * (9 * S' * A' * (H : ℝ) +
        6 * (c + 1) * (H : ℝ) * Real.sqrt (3 * S' * A' * (H : ℝ) * ι * L) +
        18 * (H : ℝ) * Real.sqrt (6 * S' * A' * ι * L)) :=
    mul_le_mul_of_nonneg_right hm_le (by positivity)
  have hsqrt3 : Real.sqrt (3 * S' * A' * (H : ℝ) * ι * L) =
      Real.sqrt (3 * (H : ℝ)) * Real.sqrt (S' * A' * ι * L) := by
    rw [show 3 * S' * A' * (H : ℝ) * ι * L = (3 * (H : ℝ)) * (S' * A' * ι * L) by ring]
    exact Real.sqrt_mul (show 0 ≤ 3 * (H : ℝ) by positivity) _
  have hsqrt6 : Real.sqrt (6 * S' * A' * ι * L) = Real.sqrt 6 * Real.sqrt (S' * A' * ι * L) := by
    rw [show 6 * S' * A' * ι * L = 6 * (S' * A' * ι * L) by ring]
    exact Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6) _
  have hbound_H : minGap M πDag * (∑ k ∈ Finset.range K, phiWeight tr H πDag K h ω 1 k *
        if tr.envAct k h ω ≠ πDag h (tr.state k h ω) then 1 else 0) ≤
      (H : ℝ) * (9 * S' * A' * (H : ℝ) +
        6 * (c + 1) * (H : ℝ) * Real.sqrt (3 * S' * A' * (H : ℝ) * ι * L) +
        18 * (H : ℝ) * Real.sqrt (6 * S' * A' * ι * L)) := by linarith [hδ0, hfinal, hprod_le]
  rw [hsqrt3, hsqrt6] at hbound_H
  exact hbound_H.trans_eq (by ring)

end DeterministicUnrolling

end Papers.arxiv_2110_04471
