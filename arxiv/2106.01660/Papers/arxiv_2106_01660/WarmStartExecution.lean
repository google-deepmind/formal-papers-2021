module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tor Lattimore, Botao Hao, "Bandit Phase
   Retrieval", arXiv:2106.01660 (v2), https://arxiv.org/abs/2106.01660. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01660.Defs
public import Papers.arxiv_2106_01660.ExploreThenCommit
public import Papers.arxiv_2106_01660.LeastSquares
public import Papers.arxiv_2106_01660.SphericalMoments
public import Papers.arxiv_2106_01660.WarmStart
public import Papers.arxiv_2106_01660.WarmStartSubspace
public import Papers.arxiv_2106_01660.WarmStartLoop

/-!
# Bandit Phase Retrieval: Causal Warm-Start Execution and Synchronization

This module formalizes the causal online warm-start state machine, adaptive Stage-1 policy
`warmBasePolicy`, Borel measurability invariants, prefix-agreement invariance, and synchronization
theorems linking causal online execution with the environment stopping time `warmStoppingTime` and
output action `warmOutputAction` from Section 5 (``) of *Bandit Phase Retrieval*
(`arXiv:2106.01660v2`) under standard Lean axioms.

## Main declarations

- `warmCausalHasHalted`, `warmCausalStopRound`, `warmCausalOutput`, `warmCausalPhaseAction`:
  causal online queries and stage action selector depending solely on observed past rewards and
  the primary vector seed $\zeta.1$.
- `warmBasePolicy`, `isActionSeedOnlyPolicy_warmBasePolicy`: standalone causal warm-start policy.
- `warmCausalHasHalted_of_agree_lt`, `warmCausalHasHalted_rewardPrefix_warmBasePolicy_iff`,
  `warmCausal_prefix_sync`: prefix-locality and synchronization theorems for any adaptive policy
  matching `warmCausalPhaseAction` prior to warm-start halting.

## Source correspondence

- `rank-1.tex`, Section 5 (``, lines 456–480).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2106_01660

/-! ### 1. Private Causal State Machine and Measurability Infrastructure -/

private def histRewardAt {t_avail : ℕ} (hist : Fin t_avail → ℝ) (t : ℕ) : ℝ :=
  if h : t < t_avail then hist ⟨t, h⟩ else 0

@[fun_prop] private lemma measurable_histRewardAt {t_avail : ℕ} (t : ℕ) :
    Measurable (fun hist : Fin t_avail → ℝ ↦ histRewardAt hist t) := by
  unfold histRewardAt
  split_ifs with h
  · exact measurable_pi_apply (⟨t, h⟩ : Fin t_avail)
  · exact measurable_const

private noncomputable def warmHistBlockAvg (r : ℝ) (d n k t_start : ℕ) {t_avail : ℕ}
    (hist : Fin t_avail → ℝ) (b : Fin 3) : ℝ :=
  let m := warmStageSubBlockLen r d n k
  (1 / (m : ℝ)) * ∑ i : Fin m, histRewardAt hist (t_start + b.val * m + i.val)

@[fun_prop] private lemma measurable_warmHistBlockAvg (r : ℝ) (d n k t_start t_avail : ℕ) :
    Measurable (fun hist : Fin t_avail → ℝ ↦ warmHistBlockAvg r d n k t_start hist) :=
  Measurable.of_eval fun _ ↦
    measurable_const.mul (Finset.measurable_sum _ fun _ _ ↦ measurable_histRewardAt _)

private lemma warmHistBlockAvg_eq_of_agree {r : ℝ} {d n k t_start t₁ t₂ : ℕ}
    {hist₁ : Fin t₁ → ℝ} {hist₂ : Fin t₂ → ℝ}
    (hfit₁ : t_start + warmStageBatchLen r d n k ≤ t₁)
    (hfit₂ : t_start + warmStageBatchLen r d n k ≤ t₂)
    (hagree : ∀ i (hi₁ : i < t₁) (hi₂ : i < t₂),
      i < t_start + warmStageBatchLen r d n k → hist₁ ⟨i, hi₁⟩ = hist₂ ⟨i, hi₂⟩) :
    (k = 0 → warmHistBlockAvg r d n 0 t_start hist₁ 0 = warmHistBlockAvg r d n 0 t_start hist₂ 0) ∧
    (0 < k → warmHistBlockAvg r d n k t_start hist₁ = warmHistBlockAvg r d n k t_start hist₂) := by
  refine ⟨fun hk0 ↦ ?_, fun hk_pos ↦ funext fun b ↦ ?_⟩
  · subst hk0
    unfold warmHistBlockAvg
    dsimp only
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hB0 : warmStageBatchLen r d n 0 = warmStageSubBlockLen r d n 0 := by
      simp [warmStageBatchLen_def]
    have hi_lt : t_start + 0 * warmStageSubBlockLen r d n 0 + i.val <
        t_start + warmStageBatchLen r d n 0 := by
      rw [hB0]; omega
    have hi₁ : t_start + 0 * warmStageSubBlockLen r d n 0 + i.val < t₁ :=
      lt_of_lt_of_le hi_lt hfit₁
    have hi₂ : t_start + 0 * warmStageSubBlockLen r d n 0 + i.val < t₂ :=
      lt_of_lt_of_le hi_lt hfit₂
    simp only [histRewardAt, Fin.val_zero, hi₁, hi₂, ↓reduceDIte]
    exact hagree _ hi₁ hi₂ hi_lt
  · unfold warmHistBlockAvg
    dsimp only
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hBk : warmStageBatchLen r d n k = 3 * warmStageSubBlockLen r d n k := by
      simp [warmStageBatchLen_def, hk_pos.ne']
    have hbm : b.val * warmStageSubBlockLen r d n k + warmStageSubBlockLen r d n k ≤
        3 * warmStageSubBlockLen r d n k := by
      rw [← add_one_mul]
      exact Nat.mul_le_mul_right _ b.isLt
    have hi_isLt : i.val < warmStageSubBlockLen r d n k := i.isLt
    have hi_lt : t_start + b.val * warmStageSubBlockLen r d n k + i.val <
        t_start + warmStageBatchLen r d n k := by
      rw [hBk]; omega
    have hi₁ : t_start + b.val * warmStageSubBlockLen r d n k + i.val < t₁ :=
      lt_of_lt_of_le hi_lt hfit₁
    have hi₂ : t_start + b.val * warmStageSubBlockLen r d n k + i.val < t₂ :=
      lt_of_lt_of_le hi_lt hfit₂
    simp only [histRewardAt, hi₁, hi₂, ↓reduceDIte]
    exact hagree _ hi₁ hi₂ hi_lt

private noncomputable def warmCausalStep (r : ℝ) (d n t_avail : ℕ)
    (ζ₁ : Fin n → EuclideanSpace ℝ (Fin d)) (hist : Fin t_avail → ℝ)
    (p : (ℕ × List (EuclideanSpace ℝ (Fin d)) × Bool) × ℕ) :
    (ℕ × List (EuclideanSpace ℝ (Fin d)) × Bool) × ℕ := by
  classical
  let st := p.1
  let trial := p.2
  exact if isWarmPreHalted r d n st then ((st.1, st.2.1, true), trial)
  else if st.1 + warmStageBatchLen r d n st.2.1.length ≤ t_avail then
    let z := safeSeedAt ζ₁ trial
    (warmObsStep r d n st z (warmHistBlockAvg r d n st.2.1.length st.1 hist), trial + 1)
  else (st, trial)

private noncomputable def warmCausalExec (r : ℝ) (d n : ℕ)
    (ζ₁ : Fin n → EuclideanSpace ℝ (Fin d)) (t_avail : ℕ) (hist : Fin t_avail → ℝ) :
    ℕ → (ℕ × List (EuclideanSpace ℝ (Fin d)) × Bool) × ℕ
  | 0 => ((0, [], decide (r ≤ 0 ∨ d = 0 ∨ n = 0)), 0)
  | l + 1 => warmCausalStep r d n t_avail ζ₁ hist (warmCausalExec r d n ζ₁ t_avail hist l)

private noncomputable def warmStageAction (r : ℝ) (d n : ℕ)
    (st : ℕ × List (EuclideanSpace ℝ (Fin d)) × Bool)
    (z : EuclideanSpace ℝ (Fin d)) (offset : ℕ) : EuclideanSpace ℝ (Fin d) :=
  let v := warmSampleDir st.2.1 z
  let u := warmListNormalizedVec st.2.1
  let m := warmStageSubBlockLen r d n st.2.1.length
  if hfit : offset < warmStageBatchLen r d n st.2.1.length then
    if hk : st.2.1.length = 0 then v else warmBatchDesign m u v ⟨offset, by
      simp only [warmStageBatchLen_def, hk, ↓reduceIte] at hfit
      exact hfit⟩
  else 0

private lemma warmStageAction_eq_of_lt {r : ℝ} {d n : ℕ}
    (st : ℕ × List (EuclideanSpace ℝ (Fin d)) × Bool)
    (z : EuclideanSpace ℝ (Fin d)) {offset : ℕ}
    (hfit : offset < warmStageBatchLen r d n st.2.1.length) :
    warmStageAction r d n st z offset =
      if hk : st.2.1.length = 0 then warmSampleDir st.2.1 z
      else warmBatchDesign 1 (warmListNormalizedVec st.2.1) (warmSampleDir st.2.1 z)
        ⟨offset / warmStageSubBlockLen r d n st.2.1.length, by
          simp only [warmStageBatchLen_def, hk, ↓reduceIte] at hfit
          exact Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hfit)⟩ := by
  unfold warmStageAction
  dsimp only
  simp only [hfit, ↓reduceDIte]
  by_cases hk : st.2.1.length = 0
  · simp [hk]
  · simp only [hk, ↓reduceDIte, warmBatchDesign_def, mul_one]
    have hm_pos : 0 < warmStageSubBlockLen r d n st.2.1.length := by
      by_contra h0
      have hm0 : warmStageSubBlockLen r d n st.2.1.length = 0 := by omega
      simp only [warmStageBatchLen_def, hk, ↓reduceIte, hm0, mul_zero] at hfit
      omega
    by_cases h1 : offset < warmStageSubBlockLen r d n st.2.1.length
    · have hd0 : offset / warmStageSubBlockLen r d n st.2.1.length = 0 := Nat.div_eq_of_lt h1
      rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim)]
    · have h1' : 1 ≤ offset / warmStageSubBlockLen r d n st.2.1.length :=
        Nat.div_pos (not_lt.mp h1) hm_pos
      by_cases h2 : offset < 2 * warmStageSubBlockLen r d n st.2.1.length
      · have hd1 : offset / warmStageSubBlockLen r d n st.2.1.length = 1 := by
          apply Nat.le_antisymm
          · exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega))
          · exact h1'
        rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h h2).elim),
          ite_eq_right_iff.mpr (fun h ↦ by omega),
          ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim)]
      · have hd2 : ¬ offset / warmStageSubBlockLen r d n st.2.1.length < 2 := by
          intro hlt
          have hdiv_le : offset / warmStageSubBlockLen r d n st.2.1.length ≤ 1 := by omega
          have : offset < 2 * warmStageSubBlockLen r d n st.2.1.length := by
            calc offset < offset / warmStageSubBlockLen r d n st.2.1.length *
                  warmStageSubBlockLen r d n st.2.1.length +
                  warmStageSubBlockLen r d n st.2.1.length := Nat.lt_div_mul_add hm_pos
              _ = (offset / warmStageSubBlockLen r d n st.2.1.length + 1) *
                  warmStageSubBlockLen r d n st.2.1.length := by ring
              _ ≤ 2 * warmStageSubBlockLen r d n st.2.1.length :=
                Nat.mul_le_mul_right _ (by omega)
          exact h2 this
        rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ by omega),
          ite_eq_right_iff.mpr (fun h ↦ (hd2 h).elim)]

private lemma warmStageAction_mem_euclideanBall {r : ℝ} {d n : ℕ}
    {st : ℕ × List (EuclideanSpace ℝ (Fin d)) × Bool}
    (horth : IsWarmOrthoList (warmEffTau r d) st.2.1) (z : EuclideanSpace ℝ (Fin d)) (offset : ℕ) :
    warmStageAction r d n st z offset ∈ euclideanBall d 1 := by
  unfold warmStageAction
  dsimp only
  split_ifs with hfit hk
  · exact warmSampleDir_mem_euclideanBall st.2.1 z
  · exact warmBatchDesign_mem_euclideanBall _ (warmListNormalizedVec_mem_euclideanBall st.2.1)
      (warmSampleDir_mem_euclideanBall st.2.1 z)
      (horth.inner_warmListNormalizedVec_warmSampleDir z) _
  · exact zero_mem_euclideanBall zero_le_one

private lemma warmCausalStep_ortho {r : ℝ} {d n t_avail : ℕ}
    (ζ₁ : Fin n → EuclideanSpace ℝ (Fin d)) (hist : Fin t_avail → ℝ)
    {p : (ℕ × List (EuclideanSpace ℝ (Fin d)) × Bool) × ℕ}
    (horth : IsWarmOrthoList (warmEffTau r d) p.1.2.1) :
    IsWarmOrthoList (warmEffTau r d) (warmCausalStep r d n t_avail ζ₁ hist p).1.2.1 := by
  classical
  unfold warmCausalStep
  dsimp only
  split_ifs
  · exact horth
  · exact warmObsStep_ortho horth _ _
  · exact horth

private lemma isWarmOrthoList_warmCausalExec (r : ℝ) {d n : ℕ}
    (ζ₁ : Fin n → EuclideanSpace ℝ (Fin d)) (t_avail : ℕ) (hist : Fin t_avail → ℝ) (l : ℕ) :
    IsWarmOrthoList (warmEffTau r d) (warmCausalExec r d n ζ₁ t_avail hist l).1.2.1 := by
  induction l with
  | zero => simp [warmCausalExec, isWarmOrthoList_iff]
  | succ l ih => exact warmCausalStep_ortho ζ₁ hist ih

private lemma warmCausalExec_round_le {r : ℝ} {d n : ℕ}
    (ζ₁ : Fin n → EuclideanSpace ℝ (Fin d)) (t_avail : ℕ) (hist : Fin t_avail → ℝ) (l : ℕ) :
    (warmCausalExec r d n ζ₁ t_avail hist l).1.1 ≤ t_avail := by
  induction l with
  | zero => simp [warmCausalExec]
  | succ l ih =>
    classical
    unfold warmCausalExec warmCausalStep
    dsimp only
    split_ifs with hpre hfit
    · exact ih
    · exact (warmObsStep_round_le_max _ _ _).trans (max_le ih hfit)
    · exact ih

private lemma warmCausalExec_round_le_n {r : ℝ} {d n : ℕ}
    (ζ₁ : Fin n → EuclideanSpace ℝ (Fin d)) (t_avail : ℕ) (hist : Fin t_avail → ℝ) (l : ℕ) :
    (warmCausalExec r d n ζ₁ t_avail hist l).1.1 ≤ n := by
  induction l with
  | zero => simp [warmCausalExec]
  | succ l ih =>
    classical
    unfold warmCausalExec warmCausalStep
    dsimp only
    split_ifs with hpre hfit
    · exact ih
    · exact warmObsStep_round_le ih _ _
    · exact ih

private lemma warmCausalExec_mono {r : ℝ} {d n t_avail : ℕ}
    (ζ₁ : Fin n → EuclideanSpace ℝ (Fin d)) (hist : Fin t_avail → ℝ) {l m : ℕ} (hlm : l ≤ m) :
    (warmCausalExec r d n ζ₁ t_avail hist l).1.1 ≤
      (warmCausalExec r d n ζ₁ t_avail hist m).1.1 ∧
    ((warmCausalExec r d n ζ₁ t_avail hist l).1.2.2 = true →
      (warmCausalExec r d n ζ₁ t_avail hist m).1.2.2 = true) := by
  induction m, hlm using Nat.le_induction with
  | base => exact ⟨le_rfl, id⟩
  | succ m _ ih =>
    classical
    dsimp only [warmCausalExec, warmCausalStep]
    split_ifs with hpre hfit
    · exact ⟨ih.1, fun _ ↦ rfl⟩
    · have hm := warmObsStep_mono (r := r) (d := d) (n := n)
        (warmCausalExec r d n ζ₁ t_avail hist m).1
        (safeSeedAt ζ₁ (warmCausalExec r d n ζ₁ t_avail hist m).2)
        (warmHistBlockAvg r d n (warmCausalExec r d n ζ₁ t_avail hist m).1.2.1.length
          (warmCausalExec r d n ζ₁ t_avail hist m).1.1 hist)
      exact ⟨ih.1.trans hm.1, fun h ↦ hm.2.2.1 (ih.2 h)⟩
    · exact ih

private lemma warmCausalExec_halted_persist {r : ℝ} {d n t_avail : ℕ}
    (ζ₁ : Fin n → EuclideanSpace ℝ (Fin d)) (hist : Fin t_avail → ℝ) {l : ℕ}
    (h : (warmCausalExec r d n ζ₁ t_avail hist l).1.2.2 = true) :
    ∀ m ≥ l, warmCausalExec r d n ζ₁ t_avail hist m = warmCausalExec r d n ζ₁ t_avail hist l := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m _ ih =>
    classical
    dsimp only [warmCausalExec]
    rw [ih]
    unfold warmCausalStep
    dsimp only
    have hpre : isWarmPreHalted r d n (warmCausalExec r d n ζ₁ t_avail hist l).1 :=
      (isWarmPreHalted_iff r d n _).mpr (Or.inl h)
    rw [ite_eq_left_iff.mpr fun hn ↦ (hn hpre).elim]
    cases h_eq : warmCausalExec r d n ζ₁ t_avail hist l with
    | mk st tr =>
      rcases st with ⟨rd, E, hlt⟩
      simp only [h_eq] at h
      simp [h]

private lemma warmCausalExec_freeze_of_not_fit {r : ℝ} {d n t_avail : ℕ}
    (ζ₁ : Fin n → EuclideanSpace ℝ (Fin d)) (hist : Fin t_avail → ℝ) {l : ℕ}
    (hpre : ¬ isWarmPreHalted r d n (warmCausalExec r d n ζ₁ t_avail hist l).1)
    (hnfit : ¬ ((warmCausalExec r d n ζ₁ t_avail hist l).1.1 +
      warmStageBatchLen r d n (warmCausalExec r d n ζ₁ t_avail hist l).1.2.1.length ≤ t_avail)) :
    ∀ m ≥ l, warmCausalExec r d n ζ₁ t_avail hist m = warmCausalExec r d n ζ₁ t_avail hist l := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m _ ih =>
    classical
    dsimp only [warmCausalExec]
    rw [ih]
    unfold warmCausalStep
    dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ (hpre h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hnfit h).elim]

private lemma isMeasurableWarmLoop_warmCausalExec {Ω : Type*} [MeasurableSpace Ω]
    (r : ℝ) {d n t_avail : ℕ} {ζ₁ : Ω → Fin n → EuclideanSpace ℝ (Fin d)} (hζ : Measurable ζ₁)
    {hist : Ω → Fin t_avail → ℝ} (hhist : Measurable hist) (l : ℕ) :
    IsMeasurableWarmLoop (fun ω ↦ (warmCausalExec r d n (ζ₁ ω) t_avail (hist ω) l).1) ∧
      Measurable (fun ω ↦ (warmCausalExec r d n (ζ₁ ω) t_avail (hist ω) l).2) := by
  classical
  induction l with
  | zero =>
    exact ⟨isMeasurableWarmLoop_const_nil 0 (decide (r ≤ 0 ∨ d = 0 ∨ n = 0)), measurable_const⟩
  | succ l ih =>
    rcases ih with ⟨hst, htr⟩
    let st := fun ω ↦ (warmCausalExec r d n (ζ₁ ω) t_avail (hist ω) l).1
    let tr := fun ω ↦ (warmCausalExec r d n (ζ₁ ω) t_avail (hist ω) l).2
    let S_pre : Set Ω := {ω | isWarmPreHalted r d n (st ω)}
    have hS_pre : MeasurableSet S_pre := hst.measurableSet_preHalted r n
    let B := fun ω ↦ warmStageBatchLen r d n (st ω).2.1.length
    have hB : Measurable B := (measurable_of_countable (warmStageBatchLen r d n)).comp hst.2.1
    let S_fit : Set Ω := {ω | (st ω).1 + B ω ≤ t_avail}
    have hS_fit : MeasurableSet S_fit :=
      measurableSet_le ((measurable_of_countable (fun p : ℕ × ℕ ↦ p.1 + p.2)).comp
        (hst.1.prodMk hB)) measurable_const
    let z := fun ω ↦ safeSeedAt (ζ₁ ω) (tr ω)
    have hz : Measurable z := measurable_safeSeedAt hζ htr
    let X_avg := fun ω ↦ warmHistBlockAvg r d n (st ω).2.1.length (st ω).1 (hist ω)
    have hX : Measurable X_avg :=
      measurable_of_nat_index hst.2.1 fun k ↦
        measurable_of_nat_index hst.1 fun t₀ ↦
          (measurable_warmHistBlockAvg r d n k t₀ t_avail).comp hhist
    have h_st_step := hst.obsStep r n hz hX
    have h_st_eq : (fun ω ↦ (warmCausalExec r d n (ζ₁ ω) t_avail (hist ω) (l + 1)).1) =
        fun ω ↦ if ω ∈ S_pre then ((st ω).1, (st ω).2.1, true)
          else if ω ∈ S_fit then warmObsStep r d n (st ω) (z ω) (X_avg ω) else st ω := by
      funext ω
      dsimp only [warmCausalExec, warmCausalStep, S_pre, S_fit, B, st, tr, z, X_avg]
      simp only [Set.mem_ofPred_eq]
      split_ifs <;> rfl
    have h_tr_eq : (fun ω ↦ (warmCausalExec r d n (ζ₁ ω) t_avail (hist ω) (l + 1)).2) =
        fun ω ↦ if ω ∈ S_pre then tr ω else if ω ∈ S_fit then tr ω + 1 else tr ω := by
      funext ω
      dsimp only [warmCausalExec, warmCausalStep, S_pre, S_fit, B, st, tr, z, X_avg]
      simp only [Set.mem_ofPred_eq]
      split_ifs <;> rfl
    refine ⟨?_, ?_⟩
    · rw [h_st_eq]
      exact hst.set_halted_true.ite hS_pre (h_st_step.ite hS_fit hst)
    · rw [h_tr_eq]
      exact Measurable.ite hS_pre htr
        (Measurable.ite hS_fit ((measurable_of_countable (· + 1)).comp htr) htr)

/-! ### 2. Public Causal Queries, Online Policy, and Locality Lemmas -/

/-- Boolean causal predicate indicating whether the warm-start phase has halted using only
observed reward history up to round `t_avail` and the primary seed $\zeta.1$. -/
noncomputable def warmCausalHasHalted (r : ℝ) {d n : ℕ}
    (ζ₁ : Fin n → EuclideanSpace ℝ (Fin d)) (t_avail : ℕ) (hist : Fin t_avail → ℝ) : Bool :=
  (warmCausalExec r d n ζ₁ t_avail hist t_avail).1.2.2

private lemma warmCausalHasHalted_def (r : ℝ) {d n : ℕ} (ζ₁ : Fin n → EuclideanSpace ℝ (Fin d))
    (t_avail : ℕ) (hist : Fin t_avail → ℝ) :
    warmCausalHasHalted r ζ₁ t_avail hist =
      (warmCausalExec r d n ζ₁ t_avail hist t_avail).1.2.2 := rfl

/-- Causal stopping-round query returning the round at which the warm-start phase halted
(at most `t_avail` and at most `n`). -/
noncomputable def warmCausalStopRound (r : ℝ) {d n : ℕ}
    (ζ₁ : Fin n → EuclideanSpace ℝ (Fin d)) (t_avail : ℕ) (hist : Fin t_avail → ℝ) : ℕ :=
  (warmCausalExec r d n ζ₁ t_avail hist t_avail).1.1

private lemma warmCausalStopRound_def (r : ℝ) {d n : ℕ} (ζ₁ : Fin n → EuclideanSpace ℝ (Fin d))
    (t_avail : ℕ) (hist : Fin t_avail → ℝ) :
    warmCausalStopRound r ζ₁ t_avail hist =
      (warmCausalExec r d n ζ₁ t_avail hist t_avail).1.1 := rfl

/-- Causal output action $\widehat{A}_w \in \mathbb{S}^{d-1}_1$ (for $d > 0$) constructed solely
from observed rewards up to `t_avail` and the primary seed $\zeta.1$. -/
noncomputable def warmCausalOutput (r : ℝ) {d n : ℕ}
    (ζ₁ : Fin n → EuclideanSpace ℝ (Fin d)) (t_avail : ℕ) (hist : Fin t_avail → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  let E := (warmCausalExec r d n ζ₁ t_avail hist t_avail).1.2.1
  if hd : 0 < d then if E.sum ≠ 0 then warmListNormalizedVec E else stdBasisVec d ⟨0, hd⟩ else 0

private lemma warmCausalOutput_def (r : ℝ) {d n : ℕ} (ζ₁ : Fin n → EuclideanSpace ℝ (Fin d))
    (t_avail : ℕ) (hist : Fin t_avail → ℝ) :
    warmCausalOutput r ζ₁ t_avail hist =
      let E := (warmCausalExec r d n ζ₁ t_avail hist t_avail).1.2.1
      if hd : 0 < d then if E.sum ≠ 0 then warmListNormalizedVec E else stdBasisVec d ⟨0, hd⟩
      else 0 := rfl

/-- Causal action played by the warm-start procedure at round $t \in \mathrm{Fin}\, n$ while active
(or $0$ once halted). -/
noncomputable def warmCausalPhaseAction (r : ℝ) {d n : ℕ} (t : Fin n)
    (ζ₁ : Fin n → EuclideanSpace ℝ (Fin d)) (hist : Fin t.val → ℝ) : EuclideanSpace ℝ (Fin d) :=
  let p := warmCausalExec r d n ζ₁ t.val hist t.val
  if p.1.2.2 then 0
  else
    let z := safeSeedAt ζ₁ p.2
    warmStageAction r d n p.1 z (t.val - p.1.1)

private lemma warmCausalPhaseAction_def (r : ℝ) {d n : ℕ} (t : Fin n)
    (ζ₁ : Fin n → EuclideanSpace ℝ (Fin d)) (hist : Fin t.val → ℝ) :
    warmCausalPhaseAction r t ζ₁ hist =
      let p := warmCausalExec r d n ζ₁ t.val hist t.val
      if p.1.2.2 then 0 else warmStageAction r d n p.1 (safeSeedAt ζ₁ p.2) (t.val - p.1.1) := rfl

/-- `warmCausalStopRound` never exceeds `t_avail`. -/
lemma warmCausalStopRound_le (r : ℝ) {d n : ℕ}
    (ζ₁ : Fin n → EuclideanSpace ℝ (Fin d)) (t_avail : ℕ) (hist : Fin t_avail → ℝ) :
    warmCausalStopRound r ζ₁ t_avail hist ≤ t_avail :=
  warmCausalExec_round_le ζ₁ t_avail hist t_avail

/-- `warmCausalStopRound` never exceeds `n`. -/
lemma warmCausalStopRound_le_n (r : ℝ) {d n : ℕ}
    (ζ₁ : Fin n → EuclideanSpace ℝ (Fin d)) (t_avail : ℕ) (hist : Fin t_avail → ℝ) :
    warmCausalStopRound r ζ₁ t_avail hist ≤ n :=
  warmCausalExec_round_le_n ζ₁ t_avail hist t_avail

/-- For $d > 0$, `warmCausalOutput` always lies on the unit sphere $\mathbb{S}^{d-1}_1$. -/
lemma warmCausalOutput_mem_euclideanSphere (r : ℝ) {d n : ℕ} (hd : 0 < d)
    (ζ₁ : Fin n → EuclideanSpace ℝ (Fin d)) (t_avail : ℕ) (hist : Fin t_avail → ℝ) :
    warmCausalOutput r ζ₁ t_avail hist ∈ euclideanSphere d 1 := by
  unfold warmCausalOutput
  simp only [hd, ↓reduceDIte]
  split_ifs with hsum
  · exact sphereProj_mem_euclideanSphere_of_ne_zero zero_le_one hsum
  · exact stdBasisVec_mem_euclideanSphere d ⟨0, hd⟩

/-- For $d > 0$, `warmCausalOutput` always belongs to the unit ball $\mathbb{B}^d_1$. -/
lemma warmCausalOutput_mem_euclideanBall (r : ℝ) {d n : ℕ} (hd : 0 < d)
    (ζ₁ : Fin n → EuclideanSpace ℝ (Fin d)) (t_avail : ℕ) (hist : Fin t_avail → ℝ) :
    warmCausalOutput r ζ₁ t_avail hist ∈ euclideanBall d 1 :=
  euclideanSphere_subset_euclideanBall d 1
    (warmCausalOutput_mem_euclideanSphere r hd ζ₁ t_avail hist)

/-- `warmCausalPhaseAction` always belongs to the unit ball $\mathbb{B}^d_1$. -/
lemma warmCausalPhaseAction_mem_euclideanBall (r : ℝ) {d n : ℕ} (t : Fin n)
    (ζ₁ : Fin n → EuclideanSpace ℝ (Fin d)) (hist : Fin t.val → ℝ) :
    warmCausalPhaseAction r t ζ₁ hist ∈ euclideanBall d 1 := by
  unfold warmCausalPhaseAction
  dsimp only
  split_ifs
  · exact zero_mem_euclideanBall zero_le_one
  · exact warmStageAction_mem_euclideanBall
      (isWarmOrthoList_warmCausalExec r ζ₁ t.val hist t.val) _ _

/-- Joint Borel measurability of `warmCausalHasHalted`. -/
@[fun_prop] lemma measurable_warmCausalHasHalted (r : ℝ) (d n t_avail : ℕ) :
    Measurable (fun p : PolicySeed d n × (Fin t_avail → ℝ) ↦
      warmCausalHasHalted r p.1.1 t_avail p.2) :=
  let hζ : Measurable (fun p : PolicySeed d n × (Fin t_avail → ℝ) ↦ p.1.1) :=
    measurable_fst.comp measurable_fst
  (isMeasurableWarmLoop_warmCausalExec r (d := d) (n := n) (t_avail := t_avail)
    hζ measurable_snd t_avail).1.2.2.1

/-- Joint Borel measurability of `warmCausalStopRound`. -/
@[fun_prop] lemma measurable_warmCausalStopRound (r : ℝ) (d n t_avail : ℕ) :
    Measurable (fun p : PolicySeed d n × (Fin t_avail → ℝ) ↦
      warmCausalStopRound r p.1.1 t_avail p.2) :=
  let hζ : Measurable (fun p : PolicySeed d n × (Fin t_avail → ℝ) ↦ p.1.1) :=
    measurable_fst.comp measurable_fst
  (isMeasurableWarmLoop_warmCausalExec r (d := d) (n := n) (t_avail := t_avail)
    hζ measurable_snd t_avail).1.1

/-- Joint Borel measurability of `warmCausalOutput`. -/
@[fun_prop] lemma measurable_warmCausalOutput (r : ℝ) (d n t_avail : ℕ) :
    Measurable (fun p : PolicySeed d n × (Fin t_avail → ℝ) ↦
      warmCausalOutput r p.1.1 t_avail p.2) := by
  classical
  have hζ : Measurable (fun p : PolicySeed d n × (Fin t_avail → ℝ) ↦ p.1.1) :=
    measurable_fst.comp measurable_fst
  by_cases hd : 0 < d
  · have hst := (isMeasurableWarmLoop_warmCausalExec r (d := d) (n := n) (t_avail := t_avail)
      hζ measurable_snd t_avail).1
    have h_eq : (fun p : PolicySeed d n × (Fin t_avail → ℝ) ↦
          warmCausalOutput r p.1.1 t_avail p.2) = fun p ↦
        if (warmCausalExec r d n p.1.1 t_avail p.2 t_avail).1.2.1.sum ≠ 0 then
          warmListNormalizedVec (warmCausalExec r d n p.1.1 t_avail p.2 t_avail).1.2.1
        else stdBasisVec d ⟨0, hd⟩ := by
      funext p; simp [warmCausalOutput, hd]
    rw [h_eq]
    exact Measurable.ite (hst.2.2.2.1 (MeasurableSet.singleton 0)).compl
      ((measurable_sphereProj d 1).comp hst.2.2.2.1) measurable_const
  · have h_eq : (fun p : PolicySeed d n × (Fin t_avail → ℝ) ↦
        warmCausalOutput r p.1.1 t_avail p.2) = fun _ ↦ 0 := by
      funext p; simp [warmCausalOutput, hd]
    rw [h_eq]
    exact measurable_const

/-- Joint Borel measurability of `warmCausalPhaseAction`. -/
@[fun_prop] lemma measurable_warmCausalPhaseAction (r : ℝ) {d n : ℕ} (t : Fin n) :
    Measurable (fun p : PolicySeed d n × (Fin t.val → ℝ) ↦
      warmCausalPhaseAction r t p.1.1 p.2) := by
  classical
  have hζ : Measurable (fun p : PolicySeed d n × (Fin t.val → ℝ) ↦ p.1.1) :=
    measurable_fst.comp measurable_fst
  have hExec := isMeasurableWarmLoop_warmCausalExec r (d := d) (n := n) (t_avail := t.val)
    hζ measurable_snd t.val
  rcases hExec with ⟨hst, htr⟩
  let st := fun p : PolicySeed d n × (Fin t.val → ℝ) ↦
    (warmCausalExec r d n p.1.1 t.val p.2 t.val).1
  let tr := fun p : PolicySeed d n × (Fin t.val → ℝ) ↦
    (warmCausalExec r d n p.1.1 t.val p.2 t.val).2
  let z := fun p : PolicySeed d n × (Fin t.val → ℝ) ↦ safeSeedAt p.1.1 (tr p)
  have hz : Measurable z := measurable_safeSeedAt hζ htr
  let v := fun p ↦ warmSampleDir (st p).2.1 (z p)
  have hv : Measurable v := (measurable_sphereProj d 1).comp (hst.2.2.2.2.2 z hz)
  let u := fun p ↦ warmListNormalizedVec (st p).2.1
  have hu : Measurable u := (measurable_sphereProj d 1).comp hst.2.2.2.1
  let F : ℕ → ℕ → (PolicySeed d n × (Fin t.val → ℝ)) → EuclideanSpace ℝ (Fin d) :=
    fun k t₀ p ↦
      if t.val - t₀ < warmStageBatchLen r d n k then
        if k = 0 then v p
        else if t.val - t₀ < warmStageSubBlockLen r d n k then warmPlusAction (u p) (v p)
        else if t.val - t₀ < 2 * warmStageSubBlockLen r d n k then warmMinusAction (u p) (v p)
        else v p
      else 0
  have hF : ∀ k t₀, Measurable (F k t₀) := fun k t₀ ↦ by
    simp only [F, warmPlusAction_def, warmMinusAction_def]
    split_ifs
    · exact hv
    · exact (hu.add hv).const_smul (1 / Real.sqrt 2)
    · exact (hu.sub hv).const_smul (1 / Real.sqrt 2)
    · exact hv
    · exact measurable_const
  have hstage_eq : (fun p ↦ warmStageAction r d n (st p) (z p) (t.val - (st p).1)) =
      fun p ↦ F (st p).2.1.length (st p).1 p := by
    funext p
    dsimp only [warmStageAction, F, u, v]
    by_cases hfit : t.val - (st p).1 < warmStageBatchLen r d n (st p).2.1.length
    · simp only [hfit, ↓reduceDIte, ↓reduceIte]
      by_cases hk : (st p).2.1.length = 0
      · simp [hk]
      · simp [hk, warmBatchDesign_def]
    · simp only [hfit, ↓reduceDIte, ↓reduceIte]
  have hstage : Measurable (fun p ↦ warmStageAction r d n (st p) (z p) (t.val - (st p).1)) := by
    rw [hstage_eq]
    exact measurable_of_nat_index hst.2.1 fun k ↦ measurable_of_nat_index hst.1 fun t₀ ↦ hF k t₀
  have h_eq : (fun p : PolicySeed d n × (Fin t.val → ℝ) ↦
        warmCausalPhaseAction r t p.1.1 p.2) = fun p ↦
      if (st p).2.2 = true then 0
      else warmStageAction r d n (st p) (z p) (t.val - (st p).1) := by
    funext p
    simp [warmCausalPhaseAction, st, tr, z]
  rw [h_eq]
  exact Measurable.ite (hst.2.2.1 (MeasurableSet.singleton true)) measurable_const hstage

private lemma warmCausalExec_eq_of_halted_agree {r : ℝ} {d n t₁ t₂ : ℕ} (ht₁ : t₁ ≤ n)
    (ht₂ : t₁ ≤ t₂) (ζ₁ : Fin n → EuclideanSpace ℝ (Fin d))
    {hist₁ : Fin t₁ → ℝ} {hist₂ : Fin t₂ → ℝ}
    (hagree : ∀ i (hi₁ : i < t₁) (hi₂ : i < t₂),
      i < warmCausalStopRound r ζ₁ t₁ hist₁ → hist₁ ⟨i, hi₁⟩ = hist₂ ⟨i, hi₂⟩)
    (hhalted : warmCausalHasHalted r ζ₁ t₁ hist₁ = true) :
    ∀ l ≤ t₁, warmCausalExec r d n ζ₁ t₂ hist₂ l = warmCausalExec r d n ζ₁ t₁ hist₁ l := by
  intro l hl_le
  induction l with
  | zero => rfl
  | succ l ih =>
    have hprev := ih (Nat.le_of_succ_le hl_le)
    classical
    dsimp only [warmCausalExec]
    rw [hprev]
    let p := warmCausalExec r d n ζ₁ t₁ hist₁ l
    by_cases hpre : isWarmPreHalted r d n p.1
    · dsimp only [p] at hpre
      unfold warmCausalStep; dsimp only; simp only [hpre, ↓reduceIte]
    · by_cases hfit : p.1.1 + warmStageBatchLen r d n p.1.2.1.length ≤ t₁
      · dsimp only [p] at hpre hfit
        have hfit2 : (warmCausalExec r d n ζ₁ t₁ hist₁ l).1.1 +
            warmStageBatchLen r d n (warmCausalExec r d n ζ₁ t₁ hist₁ l).1.2.1.length ≤ t₂ :=
          hfit.trans ht₂
        have hfit_n : (warmCausalExec r d n ζ₁ t₁ hist₁ l).1.1 +
            warmStageBatchLen r d n (warmCausalExec r d n ζ₁ t₁ hist₁ l).1.2.1.length ≤ n :=
          hfit.trans ht₁
        have hstep1 : (warmCausalExec r d n ζ₁ t₁ hist₁ (l + 1)).1.1 =
            (warmCausalExec r d n ζ₁ t₁ hist₁ l).1.1 +
              warmStageBatchLen r d n (warmCausalExec r d n ζ₁ t₁ hist₁ l).1.2.1.length := by
          dsimp only [warmCausalExec, warmCausalStep]
          simp only [hpre, hfit, ↓reduceIte]
          exact warmObsStep_of_fit_round hpre hfit_n _ _
        have hbound : (warmCausalExec r d n ζ₁ t₁ hist₁ l).1.1 +
            warmStageBatchLen r d n (warmCausalExec r d n ζ₁ t₁ hist₁ l).1.2.1.length ≤
            warmCausalStopRound r ζ₁ t₁ hist₁ := by
          rw [warmCausalStopRound_def, ← hstep1]
          exact (warmCausalExec_mono ζ₁ hist₁ hl_le).1
        unfold warmCausalStep
        dsimp only
        simp only [hpre, hfit2, hfit, ↓reduceIte]
        congr 1
        refine warmObsStep_congr_blockAvg r d n (warmCausalExec r d n ζ₁ t₁ hist₁ l).1 _ ?_ ?_
        · intro hk0
          rw [hk0]
          exact ((warmHistBlockAvg_eq_of_agree hfit hfit2 (fun i hi1 hi2 hilt ↦
            hagree i hi1 hi2 (lt_of_lt_of_le hilt hbound))).1 hk0).symm
        · intro hkpos
          exact ((warmHistBlockAvg_eq_of_agree hfit hfit2 (fun i hi1 hi2 hilt ↦
            hagree i hi1 hi2 (lt_of_lt_of_le hilt hbound))).2 hkpos).symm
      · exfalso
        have hfreeze := warmCausalExec_freeze_of_not_fit ζ₁ hist₁ hpre hfit t₁ (by omega)
        have hnot_halt : p.1.2.2 = false := by
          by_contra h
          exact hpre ((isWarmPreHalted_iff r d n p.1).mpr
            (Or.inl (by cases hp : p.1.2.2 <;> simp_all)))
        have hhalt' : p.1.2.2 = true := by
          rw [warmCausalHasHalted_def] at hhalted
          rwa [hfreeze] at hhalted
        exact Bool.false_ne_true (hnot_halt.symm.trans hhalt')

/-- Persistence and prefix-agreement invariance once `warmCausalHasHalted` becomes `true`. -/
lemma warmCausalHasHalted_of_agree_lt {r : ℝ} {d n t₁ t₂ : ℕ} (ht₁ : t₁ ≤ n) (ht₂ : t₁ ≤ t₂)
    (ζ₁ : Fin n → EuclideanSpace ℝ (Fin d)) {hist₁ : Fin t₁ → ℝ} {hist₂ : Fin t₂ → ℝ}
    (hagree : ∀ i (hi₁ : i < t₁) (hi₂ : i < t₂),
      i < warmCausalStopRound r ζ₁ t₁ hist₁ → hist₁ ⟨i, hi₁⟩ = hist₂ ⟨i, hi₂⟩)
    (hhalted : warmCausalHasHalted r ζ₁ t₁ hist₁ = true) :
    warmCausalHasHalted r ζ₁ t₂ hist₂ = true ∧
      warmCausalStopRound r ζ₁ t₂ hist₂ = warmCausalStopRound r ζ₁ t₁ hist₁ ∧
      warmCausalOutput r ζ₁ t₂ hist₂ = warmCausalOutput r ζ₁ t₁ hist₁ := by
  have heq := warmCausalExec_eq_of_halted_agree ht₁ ht₂ ζ₁ hagree hhalted t₁ le_rfl
  have hpers : warmCausalExec r d n ζ₁ t₂ hist₂ t₂ =
      warmCausalExec r d n ζ₁ t₂ hist₂ t₁ := by
    refine warmCausalExec_halted_persist ζ₁ hist₂ ?_ t₂ ht₂
    rw [heq, ← warmCausalHasHalted_def]
    exact hhalted
  have hfull : warmCausalExec r d n ζ₁ t₂ hist₂ t₂ = warmCausalExec r d n ζ₁ t₁ hist₁ t₁ :=
    hpers.trans heq
  refine ⟨?_, ?_, ?_⟩
  · rw [warmCausalHasHalted_def, hfull]; exact hhalted
  · rw [warmCausalStopRound_def, warmCausalStopRound_def, hfull]
  · rw [warmCausalOutput_def, warmCausalOutput_def, hfull]

/-- Standalone causal warm-start policy (for $d, n, r$), using only observed rewards and $\zeta.1$
and recommending its final warm-start direction $\widehat{A}_w$. -/
@[expose] noncomputable def warmBasePolicy (r : ℝ) (d n : ℕ) : Policy d n where
  act ζ t hist := warmCausalPhaseAction r t ζ.1 hist
  act_mem ζ t hist := warmCausalPhaseAction_mem_euclideanBall r t ζ.1 hist
  act_measurable t := measurable_warmCausalPhaseAction r t
  recommend ζ rewards :=
    if hd : 0 < d then warmCausalOutput r ζ.1 n rewards
    else 0
  recommend_mem ζ rewards := by
    split_ifs with hd
    · exact warmCausalOutput_mem_euclideanBall r hd ζ.1 n rewards
    · exact zero_mem_euclideanBall zero_le_one
  recommend_measurable := by
    classical
    by_cases hd : 0 < d
    · have h_eq : (fun p : PolicySeed d n × (Fin n → ℝ) ↦
          if hd' : 0 < d then warmCausalOutput r p.1.1 n p.2 else 0) =
          fun p ↦ warmCausalOutput r p.1.1 n p.2 := by funext p; simp [hd]
      rw [h_eq]
      exact measurable_warmCausalOutput r d n n
    · have h_eq : (fun p : PolicySeed d n × (Fin n → ℝ) ↦
          if hd' : 0 < d then warmCausalOutput r p.1.1 n p.2 else 0) = fun _ ↦ 0 := by
        funext p; simp [hd]
      rw [h_eq]
      exact measurable_const

/-- Action evaluation lemma for `warmBasePolicy`. -/
@[simp] lemma warmBasePolicy_act (r : ℝ) (d n : ℕ) (ζ : PolicySeed d n) (t : Fin n)
    (hist : Fin t.val → ℝ) :
    (warmBasePolicy r d n).act ζ t hist = warmCausalPhaseAction r t ζ.1 hist := rfl

/-- `warmBasePolicy` uses only the primary vector seed $\zeta.1$. -/
lemma isActionSeedOnlyPolicy_warmBasePolicy (r : ℝ) (d n : ℕ) :
    IsActionSeedOnlyPolicy (warmBasePolicy r d n) := by
  intro _ _ _ _ _; rfl

/-! ### 3. Synchronization Between Causal Online Execution and Environment Stopping Time -/

private lemma warmCausalExec_succ_sync {r : ℝ} {d n : ℕ} (hr : 0 < r) (hd : 0 < d) (hn : 0 < n)
    (θ_star : EuclideanSpace ℝ (Fin d)) (ω : PolicySeed d n × (Fin n → ℝ))
    {l t_avail : ℕ} (ht : t_avail ≤ n)
    (hprev : warmCausalExec r d n ω.1.1 t_avail
        (rewardPrefix (warmBasePolicy r d n) θ_star ω.1 ω.2 t_avail ht) l =
      (warmEnvStateAt r θ_star ω l, l))
    (hnot : (warmEnvStateAt r θ_star ω l).2.2 = false)
    (hfit : (warmEnvStateAt r θ_star ω l).1 +
      warmStageBatchLen r d n (warmEnvStateAt r θ_star ω l).2.1.length ≤ t_avail)
    (hact : ∀ s : Fin n,
      (warmEnvStateAt r θ_star ω l).1 ≤ s.val →
      s.val < (warmEnvStateAt r θ_star ω l).1 +
        warmStageBatchLen r d n (warmEnvStateAt r θ_star ω l).2.1.length →
      playedAction (warmBasePolicy r d n) θ_star s ω =
        warmStageAction r d n (warmEnvStateAt r θ_star ω l) (safeSeedAt ω.1.1 l)
          (s.val - (warmEnvStateAt r θ_star ω l).1)) :
    warmCausalExec r d n ω.1.1 t_avail
        (rewardPrefix (warmBasePolicy r d n) θ_star ω.1 ω.2 t_avail ht) (l + 1) =
      (warmEnvStateAt r θ_star ω (l + 1), l + 1) := by
  classical
  let st := warmEnvStateAt r θ_star ω l
  have hnot_l := warmEnvStateAt_not_halted hn θ_star ω l hnot
  have hpre_l : ¬ isWarmPreHalted r d n st := by
    rw [isWarmPreHalted_iff]; push Not
    dsimp only [st] at hnot_l ⊢
    exact ⟨by simp [hnot], hr, hd.ne', hnot_l.2.2.2.1, hnot_l.2.2.2.2.1, hnot_l.2.2.2.2.2⟩
  dsimp only [warmCausalExec]
  rw [hprev]
  unfold warmCausalStep
  dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ (hpre_l h).elim,
    ite_eq_left_iff.mpr fun h ↦ (h hfit).elim]
  congr 1
  rw [warmEnvStateAt_succ]
  refine warmObsStep_congr_blockAvg r d n st _ ?_ ?_
  · intro hk0
    dsimp only [st] at hk0 hfit hact ⊢
    rw [warmEnvBlockAvg_def]
    simp only [hk0, ↓reduceIte]
    unfold warmHistBlockAvg
    dsimp only
    rw [warmExtractBlockAvg_def]
    simp only [Fin.val_zero]
    have hm_pos : 0 < warmStageSubBlockLen r d n 0 := warmStageSubBlockLen_pos hr hd hn 0
    have hB0 : warmStageBatchLen r d n 0 = warmStageSubBlockLen r d n 0 := by
      simp [warmStageBatchLen_def]
    have h_term : ∀ i : Fin (warmStageSubBlockLen r d n 0),
        histRewardAt (rewardPrefix (warmBasePolicy r d n) θ_star ω.1 ω.2 t_avail ht)
          ((warmEnvStateAt r θ_star ω l).1 + 0 * warmStageSubBlockLen r d n 0 + i.val) =
        ⟪warmSampleDir (warmEnvStateAt r θ_star ω l).2.1 (safeSeedAt ω.1.1 l), θ_star⟫_ℝ ^ 2 +
          rewardAt ω.2
            ((warmEnvStateAt r θ_star ω l).1 + 0 * warmStageSubBlockLen r d n 0 + i.val) :=
      fun i ↦ by
        have hi_lt : (warmEnvStateAt r θ_star ω l).1 + i.val <
            (warmEnvStateAt r θ_star ω l).1 +
              warmStageBatchLen r d n (warmEnvStateAt r θ_star ω l).2.1.length := by
          rw [hk0, hB0]; exact Nat.add_lt_add_left i.isLt _
        have hi_ta : (warmEnvStateAt r θ_star ω l).1 + i.val < t_avail := lt_of_lt_of_le hi_lt hfit
        have hi_n : (warmEnvStateAt r θ_star ω l).1 + i.val < n := lt_of_lt_of_le hi_ta ht
        simp only [zero_mul, add_zero]
        rw [histRewardAt, rewardAt_def]
        simp only [hi_ta, hi_n, ↓reduceDIte]
        rw [rewardPrefix_eq_observedReward, observedReward_def]
        have hact_s := hact ⟨_, hi_n⟩ (Nat.le_add_right _ _) hi_lt
        rw [hact_s, warmStageAction_eq_of_lt _ _
          (by rw [hk0]; exact Nat.add_sub_cancel_left _ _ ▸ i.isLt)]
        simp [hk0]
    rw [Finset.sum_congr rfl fun i _ ↦ h_term i, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm_ne : (warmStageSubBlockLen r d n 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    field_simp [hm_ne]
  · intro hkpos
    funext b
    unfold warmHistBlockAvg
    dsimp only [st] at hkpos hfit hact ⊢
    rw [warmEnvBlockAvg_def]
    simp only [hkpos.ne', ↓reduceIte, warmExtractBlockAvg_def]
    let m := warmStageSubBlockLen r d n (warmEnvStateAt r θ_star ω l).2.1.length
    have hm_pos : 0 < m :=
      warmStageSubBlockLen_pos hr hd hn (warmEnvStateAt r θ_star ω l).2.1.length
    have hBk : warmStageBatchLen r d n (warmEnvStateAt r θ_star ω l).2.1.length = 3 * m := by
      simp [warmStageBatchLen_def, hkpos.ne', m]
    have hbm : b.val * m + m ≤ 3 * m := by
      rw [← add_one_mul]; exact Nat.mul_le_mul_right m b.isLt
    have h_term : ∀ i : Fin m,
        histRewardAt (rewardPrefix (warmBasePolicy r d n) θ_star ω.1 ω.2 t_avail ht)
          ((warmEnvStateAt r θ_star ω l).1 + b.val * m + i.val) =
        ⟪warmBatchDesign 1 (warmListNormalizedVec (warmEnvStateAt r θ_star ω l).2.1)
          (warmSampleDir (warmEnvStateAt r θ_star ω l).2.1 (safeSeedAt ω.1.1 l)) b,
          θ_star⟫_ℝ ^ 2 +
          rewardAt ω.2 ((warmEnvStateAt r θ_star ω l).1 + b.val * m + i.val) := fun i ↦ by
      have hi_isLt : i.val < m := i.isLt
      have hi_lt : (warmEnvStateAt r θ_star ω l).1 + b.val * m + i.val <
          (warmEnvStateAt r θ_star ω l).1 +
            warmStageBatchLen r d n (warmEnvStateAt r θ_star ω l).2.1.length := by
        rw [hBk]; omega
      have hi_ta : (warmEnvStateAt r θ_star ω l).1 + b.val * m + i.val < t_avail :=
        lt_of_lt_of_le hi_lt hfit
      have hi_n : (warmEnvStateAt r θ_star ω l).1 + b.val * m + i.val < n :=
        lt_of_lt_of_le hi_ta ht
      rw [histRewardAt, rewardAt_def]
      simp only [hi_ta, hi_n, ↓reduceDIte]
      rw [rewardPrefix_eq_observedReward, observedReward_def]
      have hact_s := hact ⟨_, hi_n⟩ (by dsimp only; omega) hi_lt
      rw [hact_s, warmStageAction_eq_of_lt _ _ (by
        dsimp only
        rw [show (warmEnvStateAt r θ_star ω l).1 + b.val * m + i.val -
          (warmEnvStateAt r θ_star ω l).1 = b.val * m + i.val by omega, hBk]
        omega)]
      simp only [hkpos.ne', ↓reduceDIte]
      have hdiv : ((warmEnvStateAt r θ_star ω l).1 + b.val * m + i.val -
          (warmEnvStateAt r θ_star ω l).1) / m = b.val := by
        rw [show (warmEnvStateAt r θ_star ω l).1 + b.val * m + i.val -
          (warmEnvStateAt r θ_star ω l).1 = i.val + b.val * m by omega,
          Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt i.isLt, zero_add]
      have hfin_eq : (⟨((warmEnvStateAt r θ_star ω l).1 + b.val * m + i.val -
          (warmEnvStateAt r θ_star ω l).1) /
          warmStageSubBlockLen r d n (warmEnvStateAt r θ_star ω l).2.1.length,
            Nat.div_lt_of_lt_mul (Nat.mul_comm 3 m ▸
              (show (warmEnvStateAt r θ_star ω l).1 + b.val * m + i.val -
                (warmEnvStateAt r θ_star ω l).1 < 3 * m by
                rw [hBk] at hi_lt; omega))⟩ : Fin 3) = b := Fin.ext hdiv
      rw [hfin_eq]
    rw [Finset.sum_congr rfl fun i _ ↦ h_term i, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm_ne :
        (warmStageSubBlockLen r d n (warmEnvStateAt r θ_star ω l).2.1.length : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hm_pos.ne'
    dsimp only [m]
    field_simp [hm_ne]

private lemma warm_base_sync_aux {r : ℝ} {d n : ℕ} (hr : 0 < r) (hd : 0 < d) (hn : 0 < n)
    (θ_star : EuclideanSpace ℝ (Fin d)) (ω : PolicySeed d n × (Fin n → ℝ)) :
    ∀ l : ℕ,
      (∀ s : Fin n, s.val < (warmEnvStateAt r θ_star ω l).1 →
        warmCausalHasHalted r ω.1.1 s.val
          (rewardPrefix (warmBasePolicy r d n) θ_star ω.1 ω.2 s.val s.isLt.le) = false) ∧
      ((warmEnvStateAt r θ_star ω l).2.2 = false →
        (∀ t_avail (ht : t_avail ≤ n),
          (warmEnvStateAt r θ_star ω l).1 ≤ t_avail →
          warmCausalExec r d n ω.1.1 t_avail
            (rewardPrefix (warmBasePolicy r d n) θ_star ω.1 ω.2 t_avail ht) l =
            (warmEnvStateAt r θ_star ω l, l)) ∧
        (∀ s : Fin n, (warmEnvStateAt r θ_star ω l).1 ≤ s.val →
          s.val < (warmEnvStateAt r θ_star ω l).1 +
            warmStageBatchLen r d n (warmEnvStateAt r θ_star ω l).2.1.length →
          warmCausalHasHalted r ω.1.1 s.val
            (rewardPrefix (warmBasePolicy r d n) θ_star ω.1 ω.2 s.val s.isLt.le) = false ∧
          playedAction (warmBasePolicy r d n) θ_star s ω =
            warmStageAction r d n (warmEnvStateAt r θ_star ω l) (safeSeedAt ω.1.1 l)
              (s.val - (warmEnvStateAt r θ_star ω l).1))) := by
  intro l
  induction l with
  | zero =>
    refine ⟨fun s hs ↦ by rw [warmEnvStateAt_zero] at hs; simp at hs, fun _ ↦ ?_⟩
    have hex0 : ∀ (t_avail : ℕ) (ht : t_avail ≤ n),
        warmCausalExec r d n ω.1.1 t_avail
          (rewardPrefix (warmBasePolicy r d n) θ_star ω.1 ω.2 t_avail ht) 0 =
          (warmEnvStateAt r θ_star ω 0, 0) := fun _ _ ↦ rfl
    have hstep0 : ∀ (s : Fin n),
        s.val < (warmEnvStateAt r θ_star ω 0).1 +
          warmStageBatchLen r d n (warmEnvStateAt r θ_star ω 0).2.1.length →
        warmCausalHasHalted r ω.1.1 s.val
          (rewardPrefix (warmBasePolicy r d n) θ_star ω.1 ω.2 s.val s.isLt.le) = false ∧
        playedAction (warmBasePolicy r d n) θ_star s ω =
          warmStageAction r d n (warmEnvStateAt r θ_star ω 0) (safeSeedAt ω.1.1 0)
            (s.val - (warmEnvStateAt r θ_star ω 0).1) := fun s hs ↦ by
      have hpre0 : ¬ isWarmPreHalted r d n (warmEnvStateAt r θ_star ω 0) := by
        rw [isWarmPreHalted_iff, warmEnvStateAt_zero]
        dsimp only
        simp only [decide_eq_true_eq, List.length_nil, warmListNormSqSum_nil]
        push Not
        exact ⟨⟨hr, hd.ne', hn.ne'⟩, hr, hd.ne', hn, hd, by positivity⟩
      have hfreeze := warmCausalExec_freeze_of_not_fit ω.1.1
        (rewardPrefix (warmBasePolicy r d n) θ_star ω.1 ω.2 s.val s.isLt.le) (l := 0)
        (by rw [hex0]; exact hpre0) (by rw [hex0]; dsimp only; omega) s.val (Nat.zero_le _)
      rw [hex0] at hfreeze
      refine ⟨?_, ?_⟩
      · unfold warmCausalHasHalted; rw [hfreeze]
        rw [warmEnvStateAt_zero]; simp [hr.not_ge, hd.ne', hn.ne']
      · rw [playedAction_def, warmBasePolicy_act, warmCausalPhaseAction_def, hfreeze]
        have hfalse : (warmEnvStateAt r θ_star ω 0).2.2 = false := by
          rw [warmEnvStateAt_zero]; simp [hr.not_ge, hd.ne', hn.ne']
        simp [hfalse]
    exact ⟨fun t_avail ht _ ↦ hex0 t_avail ht, fun s _ hs ↦ hstep0 s hs⟩
  | succ l ih =>
    let st := warmEnvStateAt r θ_star ω l
    let st' := warmEnvStateAt r θ_star ω (l + 1)
    by_cases hhalt_l : st.2.2 = true
    · have hst'_eq : st' = st :=
        warmEnvStateAt_halted_persist r θ_star ω hhalt_l (l + 1) (by omega)
      refine ⟨fun s hs ↦ ih.1 s (by dsimp only [st, st'] at hst'_eq; rwa [← hst'_eq]),
        fun hhalt' ↦ ?_⟩
      exfalso
      dsimp only [st, st'] at hst'_eq hhalt'
      rw [hst'_eq] at hhalt'
      exact Bool.false_ne_true (hhalt'.symm.trans hhalt_l)
    · have hf_l : st.2.2 = false := Bool.eq_false_iff.mpr hhalt_l
      have hih := ih.2 hf_l
      have hnot_l := warmEnvStateAt_not_halted hn θ_star ω l hf_l
      have hsync_step : ∀ (t_avail : ℕ) (ht : t_avail ≤ n),
          st.1 + warmStageBatchLen r d n st.2.1.length ≤ t_avail →
          warmCausalExec r d n ω.1.1 t_avail
            (rewardPrefix (warmBasePolicy r d n) θ_star ω.1 ω.2 t_avail ht) (l + 1) =
            (st', l + 1) := fun t_avail ht hfit ↦
        warmCausalExec_succ_sync hr hd hn θ_star ω ht
          (hih.1 t_avail ht (by dsimp only [st] at hfit ⊢; omega))
          hf_l hfit (fun s h1 h2 ↦ (hih.2 s h1 h2).2)
      refine ⟨fun s hs ↦ ?_, fun hhalt' ↦ ?_⟩
      · have hst_eq : st = warmEnvStateAt r θ_star ω l := rfl
        by_cases hs_old : s.val < st.1
        · exact ih.1 s (hst_eq ▸ hs_old)
        · have hs_fit : s.val < st.1 + warmStageBatchLen r d n st.2.1.length := by
            have hstep_m := (warmEnvStateAt_succ_mono r θ_star ω l).2.2.2
            dsimp only [st] at hf_l hnot_l
            simp only [hf_l, hnot_l.2.2.2.2.1, and_self, ↓reduceIte] at hstep_m
            dsimp only [st, st'] at hstep_m hs hs_old ⊢
            omega
          exact (hih.2 s (not_lt.mp (hst_eq ▸ hs_old)) (hst_eq ▸ hs_fit)).1
      · have hnot' := warmEnvStateAt_not_halted hn θ_star ω (l + 1) hhalt'
        have hsync' : ∀ (t_avail : ℕ) (ht : t_avail ≤ n), st'.1 ≤ t_avail →
            warmCausalExec r d n ω.1.1 t_avail
              (rewardPrefix (warmBasePolicy r d n) θ_star ω.1 ω.2 t_avail ht) (l + 1) =
              (st', l + 1) := fun t_avail ht hta ↦ by
          apply hsync_step t_avail ht
          have hround_eq : st'.1 = st.1 + warmStageBatchLen r d n st.2.1.length := by
            have hpre_l : ¬ isWarmPreHalted r d n st := by
              rw [isWarmPreHalted_iff]; push Not
              dsimp only [st] at hf_l hnot_l ⊢
              exact ⟨by simp [hf_l], hr, hd.ne', hnot_l.2.2.2.1, hnot_l.2.2.2.2.1,
                hnot_l.2.2.2.2.2⟩
            by_cases hover : n < st.1 + warmStageBatchLen r d n st.2.1.length
            · exfalso
              have hlt : st'.1 = n := by
                dsimp only [st']; rw [warmEnvStateAt_succ, warmObsStep_of_over hpre_l hover]
              dsimp only [st'] at hlt hnot'
              omega
            · dsimp only [st']
              rw [warmEnvStateAt_succ]
              exact warmObsStep_of_fit_round hpre_l (not_lt.mp hover) _ _
          linarith
        refine ⟨hsync', fun s hs_lo hs_hi ↦ ?_⟩
        have hpre' : ¬ isWarmPreHalted r d n st' := by
          rw [isWarmPreHalted_iff]; push Not
          dsimp only [st'] at hhalt' hnot' ⊢
          exact ⟨by simp [hhalt'], hr, hd.ne', hnot'.2.2.2.1, hnot'.2.2.2.2.1, hnot'.2.2.2.2.2⟩
        have hprev' := hsync' s.val s.isLt.le hs_lo
        have hfreeze := warmCausalExec_freeze_of_not_fit ω.1.1
          (rewardPrefix (warmBasePolicy r d n) θ_star ω.1 ω.2 s.val s.isLt.le)
          (l := l + 1) (by rw [hprev']; exact hpre')
          (by rw [hprev']; dsimp only [st'] at hs_lo ⊢; omega) s.val (hnot'.2.2.1.trans hs_lo)
        rw [hprev'] at hfreeze
        refine ⟨?_, ?_⟩
        · rw [warmCausalHasHalted_def, hfreeze]; exact hhalt'
        · rw [playedAction_def, warmBasePolicy_act, warmCausalPhaseAction_def, hfreeze]
          dsimp only [st'] at hhalt' ⊢
          simp [hhalt']

/-- Exact equivalence between causal halting by round $t \in \mathrm{Fin}\, n$ and
`warmStoppingTime r d n θ_star ω ≤ t.val` when $r > 0, d > 0, n > 0$. -/
theorem warmCausalHasHalted_rewardPrefix_warmBasePolicy_iff {r : ℝ} {d n : ℕ}
    (hr : 0 < r) (hd : 0 < d) (hn : 0 < n) (θ_star : EuclideanSpace ℝ (Fin d))
    (ω : PolicySeed d n × (Fin n → ℝ)) (t : Fin n) :
    (warmCausalHasHalted r ω.1.1 t.val
      (rewardPrefix (warmBasePolicy r d n) θ_star ω.1 ω.2 t.val t.isLt.le) = true ↔
      warmStoppingTime r d n θ_star ω ≤ t.val) ∧
    (warmStoppingTime r d n θ_star ω ≤ t.val →
      warmCausalStopRound r ω.1.1 t.val
        (rewardPrefix (warmBasePolicy r d n) θ_star ω.1 ω.2 t.val t.isLt.le) =
        warmStoppingTime r d n θ_star ω ∧
      warmCausalOutput r ω.1.1 t.val
        (rewardPrefix (warmBasePolicy r d n) θ_star ω.1 ω.2 t.val t.isLt.le) =
        warmOutputAction r d n θ_star ω) := by
  have hsync := warm_base_sync_aux hr hd hn θ_star ω
  have hhalt_n : (warmEnvStateAt r θ_star ω n).2.2 = true :=
    warmEnvStateAt_halted_at_n hn θ_star ω
  let P : ℕ → Prop := fun l ↦ (warmEnvStateAt r θ_star ω l).2.2 = true
  have hex : ∃ l, P l := ⟨n, hhalt_n⟩
  classical
  let l₀ := Nat.find hex
  have hl₀_spec : P l₀ := Nat.find_spec hex
  have hl₀_pos : 0 < l₀ := by
    by_contra h0
    have hl0 : l₀ = 0 := by omega
    rw [hl0] at hl₀_spec
    dsimp only [P] at hl₀_spec
    rw [warmEnvStateAt_zero] at hl₀_spec
    simp [hr.not_ge, hd.ne', hn.ne'] at hl₀_spec
  let l := l₀ - 1
  have hl_succ : l + 1 = l₀ := Nat.sub_add_cancel hl₀_pos
  have hl_not : (warmEnvStateAt r θ_star ω l).2.2 = false := by
    have hlt : ¬ P l := Nat.find_min hex (by omega)
    exact Bool.eq_false_iff.mpr hlt
  have hl_le_n : l₀ ≤ n := Nat.find_min' hex hhalt_n
  have hst_n_eq : warmEnvStateAt r θ_star ω n = warmEnvStateAt r θ_star ω l₀ :=
    warmEnvStateAt_halted_persist r θ_star ω hl₀_spec n hl_le_n
  have hT_eq : warmStoppingTime r d n θ_star ω = (warmEnvStateAt r θ_star ω l₀).1 := by
    rw [warmStoppingTime_def, hst_n_eq]
  have hout_eq : warmOutputAction r d n θ_star ω =
      (let E := (warmEnvStateAt r θ_star ω l₀).2.1
      if hd' : 0 < d then if E.sum ≠ 0 then warmListNormalizedVec E else stdBasisVec d ⟨0, hd'⟩
      else 0) := by
    rw [warmOutputAction_def, hst_n_eq]
  let st := warmEnvStateAt r θ_star ω l
  let B := warmStageBatchLen r d n st.2.1.length
  by_cases hover : n < st.1 + B
  · have hT_n : warmStoppingTime r d n θ_star ω = n := by
      have hpre : ¬ isWarmPreHalted r d n st := by
        have hn_l := warmEnvStateAt_not_halted hn θ_star ω l hl_not
        rw [isWarmPreHalted_iff]; push Not
        dsimp only [st] at hl_not hn_l ⊢
        exact ⟨by simp [hl_not], hr, hd.ne', hn_l.2.2.2.1, hn_l.2.2.2.2.1, hn_l.2.2.2.2.2⟩
      rw [hT_eq, ← hl_succ, warmEnvStateAt_succ, warmObsStep_of_over hpre hover]
    have ht_false : warmCausalHasHalted r ω.1.1 t.val
        (rewardPrefix (warmBasePolicy r d n) θ_star ω.1 ω.2 t.val t.isLt.le) = false := by
      by_cases ht_old : t.val < st.1
      · exact (hsync l).1 t ht_old
      · exact ((hsync l).2 hl_not).2 t (not_lt.mp ht_old) (lt_trans t.isLt hover) |>.1
    refine ⟨⟨fun h ↦ by simp [ht_false] at h, fun h ↦ by omega⟩, fun h ↦ by omega⟩
  · have hT_fit : st.1 + B ≤ n := not_lt.mp hover
    have hpre : ¬ isWarmPreHalted r d n st := by
      have hn_l := warmEnvStateAt_not_halted hn θ_star ω l hl_not
      rw [isWarmPreHalted_iff]; push Not
      dsimp only [st] at hl_not hn_l ⊢
      exact ⟨by simp [hl_not], hr, hd.ne', hn_l.2.2.2.1, hn_l.2.2.2.2.1, hn_l.2.2.2.2.2⟩
    have hT_val : warmStoppingTime r d n θ_star ω = st.1 + B := by
      rw [hT_eq, ← hl_succ, warmEnvStateAt_succ]
      exact warmObsStep_of_fit_round hpre hT_fit _ _
    have h_of_ge : warmStoppingTime r d n θ_star ω ≤ t.val →
        warmCausalExec r d n ω.1.1 t.val
          (rewardPrefix (warmBasePolicy r d n) θ_star ω.1 ω.2 t.val t.isLt.le) t.val =
          (warmEnvStateAt r θ_star ω l₀, l₀) := fun hge ↦ by
      have hfit_t : st.1 + B ≤ t.val := by rwa [← hT_val]
      have hih_l := ((hsync l).2 hl_not).1 t.val t.isLt.le
        (by dsimp only [st, B] at hfit_t ⊢; omega)
      have hstep : warmCausalExec r d n ω.1.1 t.val
          (rewardPrefix (warmBasePolicy r d n) θ_star ω.1 ω.2 t.val t.isLt.le) l₀ =
          (warmEnvStateAt r θ_star ω l₀, l₀) := by
        rw [← hl_succ]
        exact warmCausalExec_succ_sync hr hd hn θ_star ω t.isLt.le hih_l hl_not hfit_t
          (fun s h1 h2 ↦ (((hsync l).2 hl_not).2 s h1 h2).2)
      have hn_l := warmEnvStateAt_not_halted hn θ_star ω l hl_not
      have hl₀_le_t : l₀ ≤ t.val := by
        have h1 : 1 ≤ B := warmStageBatchLen_pos hr hd hn st.2.1.length
        dsimp only [st, B] at hfit_t h1
        omega
      exact (warmCausalExec_halted_persist ω.1.1 _ (by rw [hstep]; exact hl₀_spec)
        t.val hl₀_le_t).trans hstep
    refine ⟨⟨fun htrue ↦ ?_, fun hge ↦ ?_⟩, fun hge ↦ ?_⟩
    · by_contra hlt
      push Not at hlt
      have ht_false : warmCausalHasHalted r ω.1.1 t.val
          (rewardPrefix (warmBasePolicy r d n) θ_star ω.1 ω.2 t.val t.isLt.le) = false := by
        by_cases ht_old : t.val < st.1
        · exact (hsync l).1 t ht_old
        · refine ((hsync l).2 hl_not).2 t (not_lt.mp ht_old) ?_ |>.1
          dsimp only [st, B] at hT_val ⊢
          omega
      simp [ht_false] at htrue
    · rw [warmCausalHasHalted_def, h_of_ge hge]; exact hl₀_spec
    · refine ⟨?_, ?_⟩
      · rw [warmCausalStopRound_def, h_of_ge hge, ← hT_eq]
      · rw [warmCausalOutput_def, h_of_ge hge, ← hout_eq]

/-- Prefix synchronization for any policy $\pi$ that plays `warmCausalPhaseAction` whenever
`warmCausalHasHalted` is `false`. -/
theorem warmCausal_prefix_sync {r : ℝ} {d n : ℕ} (hr : 0 < r) (hd : 0 < d) (hn : 0 < n)
    (π : Policy d n)
    (hπ : ∀ (ζ : PolicySeed d n) (t : Fin n) (hist : Fin t.val → ℝ),
      warmCausalHasHalted r ζ.1 t.val hist = false →
      π.act ζ t hist = warmCausalPhaseAction r t ζ.1 hist)
    (θ_star : EuclideanSpace ℝ (Fin d)) (ω : PolicySeed d n × (Fin n → ℝ)) :
    (∀ (k : ℕ) (hk : k ≤ n), k ≤ warmStoppingTime r d n θ_star ω →
      rewardPrefix π θ_star ω.1 ω.2 k hk =
        rewardPrefix (warmBasePolicy r d n) θ_star ω.1 ω.2 k hk) ∧
    (∀ t : Fin n, t.val < warmStoppingTime r d n θ_star ω →
      warmCausalHasHalted r ω.1.1 t.val
        (rewardPrefix π θ_star ω.1 ω.2 t.val t.isLt.le) = false ∧
      playedAction π θ_star t ω = playedAction (warmBasePolicy r d n) θ_star t ω) ∧
    (∀ t : Fin n, warmStoppingTime r d n θ_star ω ≤ t.val →
      warmCausalHasHalted r ω.1.1 t.val
        (rewardPrefix π θ_star ω.1 ω.2 t.val t.isLt.le) = true ∧
      warmCausalStopRound r ω.1.1 t.val
        (rewardPrefix π θ_star ω.1 ω.2 t.val t.isLt.le) = warmStoppingTime r d n θ_star ω ∧
      warmCausalOutput r ω.1.1 t.val
        (rewardPrefix π θ_star ω.1 ω.2 t.val t.isLt.le) = warmOutputAction r d n θ_star ω) := by
  have hprefix : ∀ k : ℕ, ∀ (hk : k ≤ n), k ≤ warmStoppingTime r d n θ_star ω →
      rewardPrefix π θ_star ω.1 ω.2 k hk =
        rewardPrefix (warmBasePolicy r d n) θ_star ω.1 ω.2 k hk := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk hle
      funext i
      have hi_n : i.val < n := lt_of_lt_of_le i.isLt hk
      have hi_T : i.val < warmStoppingTime r d n θ_star ω := lt_of_lt_of_le i.isLt hle
      let s : Fin n := ⟨i.val, hi_n⟩
      have hs_prev : rewardPrefix π θ_star ω.1 ω.2 s.val s.isLt.le =
          rewardPrefix (warmBasePolicy r d n) θ_star ω.1 ω.2 s.val s.isLt.le :=
        ih i.val i.isLt s.isLt.le hi_T.le
      have hnot_halt_base : warmCausalHasHalted r ω.1.1 s.val
          (rewardPrefix (warmBasePolicy r d n) θ_star ω.1 ω.2 s.val s.isLt.le) = false := by
        have hiff := (warmCausalHasHalted_rewardPrefix_warmBasePolicy_iff hr hd hn θ_star ω s).1
        exact Bool.eq_false_iff.mpr fun htrue ↦ (not_le_of_gt hi_T) (hiff.mp htrue)
      have hact_eq :
          playedAction π θ_star s ω = playedAction (warmBasePolicy r d n) θ_star s ω := by
        rw [playedAction_def, playedAction_def, hs_prev, warmBasePolicy_act]
        exact hπ ω.1 s _ hnot_halt_base
      rw [rewardPrefix_eq_observedReward, rewardPrefix_eq_observedReward,
        observedReward_def, observedReward_def, hact_eq]
  have hlt_all : ∀ t : Fin n, t.val < warmStoppingTime r d n θ_star ω →
      warmCausalHasHalted r ω.1.1 t.val
        (rewardPrefix π θ_star ω.1 ω.2 t.val t.isLt.le) = false ∧
      playedAction π θ_star t ω = playedAction (warmBasePolicy r d n) θ_star t ω := fun t ht ↦ by
    have hpre := hprefix t.val t.isLt.le ht.le
    have hnot_halt_base : warmCausalHasHalted r ω.1.1 t.val
        (rewardPrefix (warmBasePolicy r d n) θ_star ω.1 ω.2 t.val t.isLt.le) = false := by
      have hiff := (warmCausalHasHalted_rewardPrefix_warmBasePolicy_iff hr hd hn θ_star ω t).1
      exact Bool.eq_false_iff.mpr fun htrue ↦ (not_le_of_gt ht) (hiff.mp htrue)
    refine ⟨by rwa [hpre], ?_⟩
    rw [playedAction_def, playedAction_def, hpre, warmBasePolicy_act]
    exact hπ ω.1 t _ hnot_halt_base
  refine ⟨hprefix, hlt_all, fun t hle ↦ ?_⟩
  let t₀ : Fin n := ⟨warmStoppingTime r d n θ_star ω, lt_of_le_of_lt hle t.isLt⟩
  have hbase := warmCausalHasHalted_rewardPrefix_warmBasePolicy_iff hr hd hn θ_star ω t₀
  have hbase_halt : warmCausalHasHalted r ω.1.1 t₀.val
      (rewardPrefix (warmBasePolicy r d n) θ_star ω.1 ω.2 t₀.val t₀.isLt.le) = true :=
    hbase.1.mpr le_rfl
  have hbase_stop := (hbase.2 le_rfl).1
  have hbase_out := (hbase.2 le_rfl).2
  have hagree : ∀ i (hi₁ : i < t₀.val) (hi₂ : i < t.val),
      i < warmCausalStopRound r ω.1.1 t₀.val
        (rewardPrefix (warmBasePolicy r d n) θ_star ω.1 ω.2 t₀.val t₀.isLt.le) →
      rewardPrefix (warmBasePolicy r d n) θ_star ω.1 ω.2 t₀.val t₀.isLt.le ⟨i, hi₁⟩ =
        rewardPrefix π θ_star ω.1 ω.2 t.val t.isLt.le ⟨i, hi₂⟩ := fun i hi₁ hi₂ hilt ↦ by
    rw [hbase_stop] at hilt
    rw [rewardPrefix_eq_observedReward, rewardPrefix_eq_observedReward,
      observedReward_def, observedReward_def]
    have hact_i := (hlt_all ⟨i, lt_trans hi₂ t.isLt⟩ hilt).2
    simp only [hact_i]
  have hpers := warmCausalHasHalted_of_agree_lt t₀.isLt.le hle ω.1.1 hagree hbase_halt
  refine ⟨hpers.1, hpers.2.1.trans hbase_stop, hpers.2.2.trans hbase_out⟩

end Papers.arxiv_2106_01660
