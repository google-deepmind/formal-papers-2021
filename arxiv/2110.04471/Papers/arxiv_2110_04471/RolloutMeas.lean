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

public import Papers.arxiv_2110_04471.Algorithms

/-!
# Step-Filtration Indexing and Algorithm Measurability Bridges

Develops step-filtration index inequalities, finite-fiber measurability helpers, and measurability
and integrability properties for rollout coordinates, LCB-H statistics, and UCB-H tables in Guanlin
Liu and Lifeng Lai, *Provably Efficient Black-Box Action Poisoning Attacks Against Reinforcement
Learning* (`arXiv:2110.04471v2`).

## Main declarations

- `Papers.arxiv_2110_04471.epStartIdx_eq_stateIdx_zero`,
  `Papers.arxiv_2110_04471.stateIdx_le_agentIdx`,
  `Papers.arxiv_2110_04471.agentIdx_le_actIdx`,
  `Papers.arxiv_2110_04471.actIdx_le_nextIdx`,
  `Papers.arxiv_2110_04471.nextIdx_eq_stateIdx_succ`,
  `Papers.arxiv_2110_04471.nextIdx_le_epStartIdx_of_lt`:
  step and episode filtration index inequalities.
- `Papers.arxiv_2110_04471.IsPoisonedExecution.reward_integrable`,
  `Papers.arxiv_2110_04471.IsPoisonedExecution.stronglyMeasurable_lcbQHat`,
  `Papers.arxiv_2110_04471.IsPoisonedExecution.measurableSet_lcbExploreAct_eq`,
  `Papers.arxiv_2110_04471.IsPoisonedExecution.stronglyMeasurable_ucbQTable`,
  `Papers.arxiv_2110_04471.IsPoisonedExecution.stronglyMeasurable_ucbVTable`,
  `Papers.arxiv_2110_04471.IsPoisonedExecution.stronglyMeasurable_lcbEpisodeMDP`:
  measurability and integrability of rollout coordinates, LCB-H indices, and UCB-H tables.

## Source correspondence

- `RL_action_attack_final.tex:170-198, 276-363, 730-787`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2110_04471

/-! ### Step-Filtration Index Inequalities and Finite-Fiber Measurability Helpers -/

section IndexArithmetic

/-- At step `0` of episode `k`, `stateIdx` coincides with `epStartIdx`. -/
lemma epStartIdx_eq_stateIdx_zero (H k : ℕ) : epStartIdx H k = stateIdx H k 0 := by
  simp [epStartIdx_def, stateIdx_def]

/-- `stateIdx` precedes `agentIdx` within the same step `(k, h)`. -/
lemma stateIdx_le_agentIdx (H k h : ℕ) : stateIdx H k h ≤ agentIdx H k h := by
  simp [stateIdx_def, agentIdx_def]

/-- `agentIdx` precedes `actIdx` within the same step `(k, h)`. -/
lemma agentIdx_le_actIdx (H k h : ℕ) : agentIdx H k h ≤ actIdx H k h := by
  simp [agentIdx_def, actIdx_def]

/-- `actIdx` precedes `nextIdx` within the same step `(k, h)`. -/
lemma actIdx_le_nextIdx (H k h : ℕ) : actIdx H k h ≤ nextIdx H k h := by
  simp [actIdx_def, nextIdx_def]

/-- `nextIdx` at step `h` equals `stateIdx` at step `h + 1`. -/
lemma nextIdx_eq_stateIdx_succ (H k h : ℕ) : nextIdx H k h = stateIdx H k (h + 1) := by
  simp only [nextIdx_def, stateIdx_def]; ring

/-- `stateIdx` is monotone in the step index `h`. -/
lemma stateIdx_le_stateIdx_of_le {H k h₁ h₂ : ℕ} (hh : h₁ ≤ h₂) :
    stateIdx H k h₁ ≤ stateIdx H k h₂ := by
  simp only [stateIdx_def]; gcongr

/-- `epStartIdx H k` precedes `stateIdx H k h`. -/
lemma epStartIdx_le_stateIdx (H k h : ℕ) : epStartIdx H k ≤ stateIdx H k h := by
  simp [epStartIdx_def, stateIdx_def]

/-- `epStartIdx H k` precedes `agentIdx H k h`. -/
lemma epStartIdx_le_agentIdx (H k h : ℕ) : epStartIdx H k ≤ agentIdx H k h :=
  (epStartIdx_le_stateIdx H k h).trans (stateIdx_le_agentIdx H k h)

/-- `epStartIdx H k` precedes `actIdx H k h`. -/
lemma epStartIdx_le_actIdx (H k h : ℕ) : epStartIdx H k ≤ actIdx H k h :=
  (epStartIdx_le_agentIdx H k h).trans (agentIdx_le_actIdx H k h)

/-- Any step `h < H` in episode `k` finishes by `epStartIdx H (k + 1)`. -/
lemma nextIdx_le_epStartIdx_succ (H k : ℕ) {h : ℕ} (hh : h < H) :
    nextIdx H k h ≤ epStartIdx H (k + 1) := by
  simp only [nextIdx_def, epStartIdx_def]
  have h1 : k * H + h + 1 ≤ (k + 1) * H := by
    rw [add_mul, one_mul]
    omega
  omega

/-- Every index of an earlier episode `k' < k` at step `h < H` precedes `epStartIdx H k`. -/
lemma nextIdx_le_epStartIdx_of_lt {H k' k h : ℕ} (hk : k' < k) (hh : h < H) :
    nextIdx H k' h ≤ epStartIdx H k := by
  refine (nextIdx_le_epStartIdx_succ H k' hh).trans ?_
  simp only [epStartIdx_def]
  have hk1 : k' + 1 ≤ k := hk
  gcongr

end IndexArithmetic

section FiniteMeasurability

/-- Any real function factoring through a finite-valued function with measurable fibers is
strongly measurable. -/
lemma stronglyMeasurable_comp_of_finite {Ω α : Type*} [Finite α] {m : MeasurableSpace Ω}
    {f : Ω → α} (hf : ∀ x : α, MeasurableSet[m] {ω | f ω = x}) (g : α → ℝ) :
    StronglyMeasurable[m] (fun ω ↦ g (f ω)) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hsum : (fun ω ↦ g (f ω)) =
      ∑ x : α, {ω | f ω = x}.indicator (fun _ ↦ g x) := by
    ext ω
    simp only [Finset.sum_apply, Set.indicator_apply, Set.mem_ofPred_eq]
    rw [Finset.sum_eq_single (f ω)]
    · simp
    · intro x _ hx
      simp [hx.symm]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hsum]
  exact Finset.stronglyMeasurable_sum _ fun x _ ↦ stronglyMeasurable_const.indicator (hf x)

/-- Any real function factoring through two finite-valued functions with measurable fibers is
strongly measurable. -/
lemma stronglyMeasurable_comp₂_of_finite {Ω α β : Type*} [Finite α] [Finite β]
    {m : MeasurableSpace Ω} {f : Ω → α} {f' : Ω → β}
    (hf : ∀ x : α, MeasurableSet[m] {ω | f ω = x})
    (hf' : ∀ y : β, MeasurableSet[m] {ω | f' ω = y})
    (g : α → β → ℝ) :
    StronglyMeasurable[m] (fun ω ↦ g (f ω) (f' ω)) := by
  have hpair : ∀ p : α × β, MeasurableSet[m] {ω | (f ω, f' ω) = p} := by
    rintro ⟨x, y⟩
    have heq : {ω | (f ω, f' ω) = (x, y)} = {ω | f ω = x} ∩ {ω | f' ω = y} := by
      ext ω; simp [Prod.ext_iff]
    rw [heq]
    exact (hf x).inter (hf' y)
  exact stronglyMeasurable_comp_of_finite hpair (fun p ↦ g p.1 p.2)

/-- For a finite-valued function with measurable fibers, the preimage of any predicate is
measurable. -/
lemma measurableSet_pred_comp_of_finite {Ω α : Type*} [Finite α] {m : MeasurableSpace Ω}
    {f : Ω → α} (hf : ∀ x : α, MeasurableSet[m] {ω | f ω = x}) (P : α → Prop) :
    MeasurableSet[m] {ω | P (f ω)} := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have heq : {ω | P (f ω)} = ⋃ x ∈ (Finset.univ.filter P : Finset α), {ω | f ω = x} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, exists_prop]
    exact ⟨fun h ↦ ⟨f ω, h, rfl⟩, fun ⟨x, hx, heq⟩ ↦ heq ▸ hx⟩
  rw [heq]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun x _ ↦ hf x

private lemma measurableSet_natIndicator_sum {Ω : Type*} {m : MeasurableSpace Ω} (k : ℕ)
    (E : ℕ → Set Ω) (hE : ∀ j < k, MeasurableSet[m] (E j)) (t : ℕ) :
    MeasurableSet[m]
      {ω | (∑ j ∈ Finset.range k, by classical exact if ω ∈ E j then (1 : ℕ) else 0) = t} := by
  classical
  induction k generalizing t with
  | zero =>
    by_cases ht : 0 = t
    · subst ht; simp
    · simp [ht]
  | succ k ih =>
    have hE' : ∀ j < k, MeasurableSet[m] (E j) := fun j hj ↦ hE j (Nat.lt_succ_of_lt hj)
    have hk := hE k (Nat.lt_succ_self k)
    cases t with
    | zero =>
      have heq : {ω | (∑ j ∈ Finset.range (k + 1), if ω ∈ E j then (1 : ℕ) else 0) = 0} =
          {ω | (∑ j ∈ Finset.range k, if ω ∈ E j then (1 : ℕ) else 0) = 0} ∩ (E k)ᶜ := by
        ext ω
        simp only [Finset.sum_range_succ, Set.mem_ofPred_eq, Set.mem_inter_iff,
          Set.mem_compl_iff]
        by_cases h : ω ∈ E k <;> simp [h]
      rw [heq]
      exact (ih hE' 0).inter hk.compl
    | succ t =>
      have heq : {ω | (∑ j ∈ Finset.range (k + 1), if ω ∈ E j then (1 : ℕ) else 0) = t + 1} =
          ({ω | (∑ j ∈ Finset.range k, if ω ∈ E j then (1 : ℕ) else 0) = t} ∩ E k) ∪
          ({ω | (∑ j ∈ Finset.range k, if ω ∈ E j then (1 : ℕ) else 0) = t + 1} ∩ (E k)ᶜ) := by
        ext ω
        simp only [Finset.sum_range_succ, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff,
          Set.mem_compl_iff]
        by_cases h : ω ∈ E k <;> simp [h]
      rw [heq]
      exact ((ih hE' t).inter hk).union ((ih hE' (t + 1)).inter hk.compl)

end FiniteMeasurability

/-! ### Rollout, LCB-H, and UCB-H Measurability and Integrability -/

namespace IsPoisonedExecution

section Measurability

variable {Ω S A : Type*} [Fintype S] [Fintype A] {mΩ : MeasurableSpace Ω}
  {M : EpisodicMDP S A} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {K : ℕ}
  {tr : EpisodicRollout Ω S A}

/-- State $s_h^k$ has `ℱ (stateIdx M.horizon k h)`-measurable fibers for every $h \le H$ when
$0 < H$. -/
lemma state_meas_all (hM : IsPoisonedExecution M μ ℱ K tr) (hH : 0 < M.horizon)
    {k : ℕ} (hk : k < K) {h : ℕ} (hh : h ≤ M.horizon) (s : S) :
    MeasurableSet[ℱ (stateIdx M.horizon k h)] {ω | tr.state k h ω = s} := by
  by_cases hlt : h < M.horizon
  · exact hM.state_meas k hk h hlt s
  · have heq : h = M.horizon := by omega
    subst heq
    have hidx : nextIdx M.horizon k (M.horizon - 1) = stateIdx M.horizon k M.horizon := by
      rw [nextIdx_eq_stateIdx_succ, show M.horizon - 1 + 1 = M.horizon by omega]
    have hpred : M.horizon - 1 + 1 = M.horizon := by omega
    have hm := hM.nextState_meas k hk (M.horizon - 1) (by omega) s
    rw [hpred] at hm
    rwa [hidx] at hm

/-- For any earlier episode $k' < k$, the state $s_h^{k'}$ ($h \le H$) is measurable at the
start of episode $k$. -/
lemma state_meas_epStartIdx (hM : IsPoisonedExecution M μ ℱ K tr) (hH : 0 < M.horizon)
    {k' k : ℕ} (hk' : k' < k) (hk : k ≤ K) {h : ℕ} (hh : h ≤ M.horizon) (s : S) :
    MeasurableSet[ℱ (epStartIdx M.horizon k)] {ω | tr.state k' h ω = s} := by
  have hm := hM.state_meas_all hH (hk'.trans_le hk) hh s
  refine ℱ.mono ?_ _ hm
  have hle : stateIdx M.horizon k' h ≤ nextIdx M.horizon k' (M.horizon - 1) := by
    rw [nextIdx_eq_stateIdx_succ, show M.horizon - 1 + 1 = M.horizon by omega]
    exact stateIdx_le_stateIdx_of_le hh
  exact hle.trans (nextIdx_le_epStartIdx_of_lt hk' (by omega))

/-- For any earlier episode $k' < k$, the agent action $a_h^{k'}$ ($h < H$) is measurable at the
start of episode $k$. -/
lemma agentAct_meas_epStartIdx (hM : IsPoisonedExecution M μ ℱ K tr)
    {k' k : ℕ} (hk' : k' < k) (hk : k ≤ K) {h : ℕ} (hh : h < M.horizon) (a : A) :
    MeasurableSet[ℱ (epStartIdx M.horizon k)] {ω | tr.agentAct k' h ω = a} := by
  have hm := hM.agentAct_meas k' (hk'.trans_le hk) h hh a
  exact ℱ.mono ((agentIdx_le_actIdx M.horizon k' h).trans
    ((actIdx_le_nextIdx M.horizon k' h).trans (nextIdx_le_epStartIdx_of_lt hk' hh))) _ hm

/-- For any earlier episode $k' < k$, the post-attack action $\widetilde{a}_h^{k'}$ ($h < H$) is
measurable at the start of episode $k$. -/
lemma envAct_meas_epStartIdx (hM : IsPoisonedExecution M μ ℱ K tr)
    {k' k : ℕ} (hk' : k' < k) (hk : k ≤ K) {h : ℕ} (hh : h < M.horizon) (a : A) :
    MeasurableSet[ℱ (epStartIdx M.horizon k)] {ω | tr.envAct k' h ω = a} := by
  have hm := hM.envAct_meas k' (hk'.trans_le hk) h hh a
  exact ℱ.mono ((actIdx_le_nextIdx M.horizon k' h).trans
    (nextIdx_le_epStartIdx_of_lt hk' hh)) _ hm

/-- For any earlier episode $k' < k$, the realized reward $r_h^{k'}$ ($h < H$) is strongly
measurable at the start of episode $k$. -/
lemma reward_stronglyMeasurable_epStartIdx (hM : IsPoisonedExecution M μ ℱ K tr)
    {k' k : ℕ} (hk' : k' < k) (hk : k ≤ K) {h : ℕ} (hh : h < M.horizon) :
    StronglyMeasurable[ℱ (epStartIdx M.horizon k)] (tr.reward k' h) :=
  (hM.reward_meas k' (hk'.trans_le hk) h hh).mono
    (ℱ.mono (nextIdx_le_epStartIdx_of_lt hk' hh))

/-- Realized step rewards are integrable on probability spaces. -/
lemma reward_integrable [IsProbabilityMeasure μ] (hM : IsPoisonedExecution M μ ℱ K tr)
    {k : ℕ} (hk : k < K) {h : ℕ} (hh : h < M.horizon) :
    Integrable (tr.reward k h) μ := by
  refine Integrable.of_bound
    ((hM.reward_meas k hk h hh).mono (ℱ.le _)).aestronglyMeasurable 1 ?_
  filter_upwards [hM.reward_mem_Icc k hk h hh] with ω hω
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hω.1], hω.2⟩

/-- For `k' < k` and `h < M.horizon`, the step weight `lcbStepWeight` at episode `k'` is strongly
measurable at `ℱ (epStartIdx M.horizon k)`. -/
lemma stronglyMeasurable_lcbStepWeight_epStartIdx (hM : IsPoisonedExecution M μ ℱ K tr)
    (πDag : DetPolicy S A) {k' k : ℕ} (hk' : k' < k) (hk : k ≤ K) {h : ℕ} (hh : h < M.horizon) :
    StronglyMeasurable[ℱ (epStartIdx M.horizon k)]
      (fun ω ↦ lcbStepWeight πDag M.horizon h
        (tr.state k' h ω) (tr.agentAct k' h ω) (tr.envAct k' h ω)) := by
  have hs := fun s ↦ hM.state_meas_epStartIdx (Nat.zero_lt_of_lt hh) hk' hk hh.le s
  have ha := fun a ↦ hM.agentAct_meas_epStartIdx hk' hk hh a
  have hã := fun a ↦ hM.envAct_meas_epStartIdx hk' hk hh a
  have hp : ∀ p : S × A × A,
      MeasurableSet[ℱ (epStartIdx M.horizon k)]
        {ω | (tr.state k' h ω, tr.agentAct k' h ω, tr.envAct k' h ω) = p} := by
    rintro ⟨s, a, ã⟩
    have heq : {ω | (tr.state k' h ω, tr.agentAct k' h ω, tr.envAct k' h ω) = (s, a, ã)} =
        {ω | tr.state k' h ω = s} ∩ ({ω | tr.agentAct k' h ω = a} ∩
          {ω | tr.envAct k' h ω = ã}) := by
      ext ω; simp [Prod.ext_iff]
    rw [heq]
    exact (hs s).inter ((ha a).inter (hã ã))
  exact stronglyMeasurable_comp_of_finite hp
    (fun p ↦ lcbStepWeight πDag M.horizon h p.1 p.2.1 p.2.2)

/-- For `k' < k`, the importance-sampling ratio `lcbISRatio` at episode `k'` is strongly
measurable at `ℱ (epStartIdx M.horizon k)`. -/
lemma stronglyMeasurable_lcbISRatio_epStartIdx (hM : IsPoisonedExecution M μ ℱ K tr)
    (πDag : DetPolicy S A) {k' k : ℕ} (hk' : k' < k) (hk : k ≤ K) (h : ℕ) :
    StronglyMeasurable[ℱ (epStartIdx M.horizon k)]
      (fun ω ↦ lcbISRatio tr πDag M.horizon k' h ω) := by
  have heq : (fun ω ↦ lcbISRatio tr πDag M.horizon k' h ω) =
      ∏ h' ∈ Finset.Ico h M.horizon, fun ω ↦
        lcbStepWeight πDag M.horizon h' (tr.state k' h' ω) (tr.agentAct k' h' ω)
          (tr.envAct k' h' ω) := by
    ext ω; simp [lcbISRatio_def]
  rw [heq]
  exact Finset.stronglyMeasurable_prod _ fun h' hh' ↦
    hM.stronglyMeasurable_lcbStepWeight_epStartIdx πDag hk' hk (Finset.mem_Ico.mp hh').2

/-- For `k' < k`, the cumulative tail reward `lcbCumReward` at episode `k'` is strongly
measurable at `ℱ (epStartIdx M.horizon k)`. -/
lemma stronglyMeasurable_lcbCumReward_epStartIdx (hM : IsPoisonedExecution M μ ℱ K tr)
    {k' k : ℕ} (hk' : k' < k) (hk : k ≤ K) (h : ℕ) :
    StronglyMeasurable[ℱ (epStartIdx M.horizon k)]
      (fun ω ↦ lcbCumReward tr M.horizon k' h ω) := by
  have heq : (fun ω ↦ lcbCumReward tr M.horizon k' h ω) =
      ∑ h' ∈ Finset.Ico h M.horizon, tr.reward k' h' := by
    ext ω; simp [lcbCumReward_def]
  rw [heq]
  exact Finset.stronglyMeasurable_sum _ fun h' hh' ↦
    hM.reward_stronglyMeasurable_epStartIdx hk' hk (Finset.mem_Ico.mp hh').2

/-- For `k' < k` and `h < M.horizon`, the sample return `lcbSampleReturn` at episode `k'` is
strongly measurable at `ℱ (epStartIdx M.horizon k)`. -/
lemma stronglyMeasurable_lcbSampleReturn_epStartIdx (hM : IsPoisonedExecution M μ ℱ K tr)
    (πDag : DetPolicy S A) {k' k : ℕ} (hk' : k' < k) (hk : k ≤ K) {h : ℕ} (hh : h < M.horizon) :
    StronglyMeasurable[ℱ (epStartIdx M.horizon k)]
      (fun ω ↦ lcbSampleReturn tr πDag M.horizon k' h ω) := by
  have heq : (fun ω ↦ lcbSampleReturn tr πDag M.horizon k' h ω) =
      fun ω ↦ tr.reward k' h ω +
        lcbCumReward tr M.horizon k' (h + 1) ω *
          lcbISRatio tr πDag M.horizon k' (h + 1) ω := by
    ext ω; exact lcbSampleReturn_def tr πDag M.horizon k' h ω
  rw [heq]
  exact (hM.reward_stronglyMeasurable_epStartIdx hk' hk hh).add
    ((hM.stronglyMeasurable_lcbCumReward_epStartIdx hk' hk (h + 1)).mul
      (hM.stronglyMeasurable_lcbISRatio_epStartIdx πDag hk' hk (h + 1)))

omit [Fintype S] [Fintype A] in
private lemma lcbVisitCount_le (tr : EpisodicRollout Ω S A) (k h : ℕ) (s : S) (a : A) (ω : Ω) :
    lcbVisitCount tr k h s a ω ≤ k := by
  classical
  rw [lcbVisitCount_def]
  calc ∑ k' ∈ Finset.range k,
        (if tr.state k' h ω = s ∧ tr.envAct k' h ω = a then (1 : ℕ) else 0)
      ≤ ∑ _ ∈ Finset.range k, (1 : ℕ) :=
        Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
    _ = k := by simp

omit [Fintype S] [Fintype A] in
private lemma ucbVisitCount_le (tr : EpisodicRollout Ω S A) (k h : ℕ) (s : S) (a : A) (ω : Ω) :
    ucbVisitCount tr k h s a ω ≤ k := by
  classical
  rw [ucbVisitCount_def]
  calc ∑ k' ∈ Finset.range k,
        (if tr.state k' h ω = s ∧ tr.agentAct k' h ω = a then (1 : ℕ) else 0)
      ≤ ∑ _ ∈ Finset.range k, (1 : ℕ) :=
        Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
    _ = k := by simp

/-- Level sets of `lcbVisitCount tr k h s a` are measurable at `ℱ (epStartIdx M.horizon k)`. -/
lemma measurableSet_lcbVisitCount_eq (hM : IsPoisonedExecution M μ ℱ K tr)
    {k : ℕ} (hk : k ≤ K) {h : ℕ} (hh : h < M.horizon) (s : S) (a : A) (t : ℕ) :
    MeasurableSet[ℱ (epStartIdx M.horizon k)] {ω | lcbVisitCount tr k h s a ω = t} := by
  classical
  have hH : 0 < M.horizon := Nat.zero_lt_of_lt hh
  let E : ℕ → Set Ω := fun k' ↦ {ω' | tr.state k' h ω' = s} ∩ {ω' | tr.envAct k' h ω' = a}
  have hsum : ∀ ω, lcbVisitCount tr k h s a ω =
      ∑ k' ∈ Finset.range k, @ite ℕ (ω ∈ E k') (Classical.propDecidable _) 1 0 := by
    intro ω
    rw [lcbVisitCount_def]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    by_cases h1 : tr.state k' h ω = s <;> by_cases h2 : tr.envAct k' h ω = a <;>
      simp [E, h1, h2]
  have heq : {ω | lcbVisitCount tr k h s a ω = t} =
      {ω | (∑ k' ∈ Finset.range k, @ite ℕ (ω ∈ E k') (Classical.propDecidable _) 1 0) = t} := by
    ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hsum ω]
  rw [heq]
  refine measurableSet_natIndicator_sum k E (fun k' hk' ↦ ?_) t
  exact (hM.state_meas_epStartIdx hH hk' hk hh.le s).inter
    (hM.envAct_meas_epStartIdx hk' hk hh a)

/-- The LCB-H $Q$-estimator `lcbQHat tr πDag M.horizon k h s a` is strongly measurable at
`ℱ (epStartIdx M.horizon k)`. -/
lemma stronglyMeasurable_lcbQHat (hM : IsPoisonedExecution M μ ℱ K tr) (πDag : DetPolicy S A)
    {k : ℕ} (hk : k ≤ K) {h : ℕ} (hh : h < M.horizon) (s : S) (a : A) :
    StronglyMeasurable[ℱ (epStartIdx M.horizon k)]
      (fun ω ↦ lcbQHat tr πDag M.horizon k h s a ω) := by
  classical
  have hH : 0 < M.horizon := Nat.zero_lt_of_lt hh
  let S_num : Ω → ℝ := fun ω ↦ ∑ k' ∈ Finset.range k,
    ({ω' | tr.state k' h ω' = s} ∩ {ω' | tr.envAct k' h ω' = a}).indicator
      (fun ω' ↦ lcbSampleReturn tr πDag M.horizon k' h ω') ω
  have hS_meas : StronglyMeasurable[ℱ (epStartIdx M.horizon k)] S_num := by
    refine Finset.stronglyMeasurable_fun_sum _ fun k' hk' ↦ ?_
    have hk'k : k' < k := Finset.mem_range.mp hk'
    have hE := (hM.state_meas_epStartIdx hH hk'k hk hh.le s).inter
      (hM.envAct_meas_epStartIdx hk'k hk hh a)
    exact (hM.stronglyMeasurable_lcbSampleReturn_epStartIdx πDag hk'k hk hh).indicator hE
  have heq : (fun ω ↦ lcbQHat tr πDag M.horizon k h s a ω) =
      ∑ t ∈ Finset.Icc 1 k, {ω | lcbVisitCount tr k h s a ω = t}.indicator
        (fun ω ↦ S_num ω * (t : ℝ)⁻¹) := by
    ext ω
    have hle : lcbVisitCount tr k h s a ω ≤ k := lcbVisitCount_le tr k h s a ω
    have hnum : (∑ k' ∈ Finset.range k,
        if tr.state k' h ω = s ∧ tr.envAct k' h ω = a then
          lcbSampleReturn tr πDag M.horizon k' h ω
        else 0) = S_num ω := by
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      simp [Set.indicator_apply, Set.mem_inter_iff]
    rw [lcbQHat_def, hnum, div_eq_mul_inv]
    simp only [Finset.sum_apply, Set.indicator_apply, Set.mem_ofPred_eq]
    by_cases h0 : lcbVisitCount tr k h s a ω = 0
    · simp only [h0, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      simp [show ¬ (0 = t) by omega]
    · have hmem : lcbVisitCount tr k h s a ω ∈ Finset.Icc 1 k :=
        Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero h0, hle⟩
      simp only [h0, ↓reduceIte]
      symm
      rw [Finset.sum_eq_single (lcbVisitCount tr k h s a ω)]
      · simp
      · intro t _ hne
        simp [hne.symm]
      · intro hnot
        exact absurd hmem hnot
  rw [heq]
  exact Finset.stronglyMeasurable_sum _ fun t _ ↦
    (hS_meas.mul_const (t : ℝ)⁻¹).indicator (hM.measurableSet_lcbVisitCount_eq hk hh s a t)

/-- The exploratory LCB-H action `lcbExploreAct` has `ℱ (epStartIdx M.horizon k)`-measurable
fibers. -/
lemma measurableSet_lcbExploreAct_eq (hM : IsPoisonedExecution M μ ℱ K tr)
    (πDag : DetPolicy S A) (ι : ℝ) {k : ℕ} (hk : k ≤ K) {h : ℕ} (hh : h < M.horizon)
    (s : S) (a : A) :
    MeasurableSet[ℱ (epStartIdx M.horizon k)]
      {ω | lcbExploreAct tr πDag M.horizon ι k h s ω = a} := by
  let m := ℱ (epStartIdx M.horizon k)
  refine _root_.Papers.arxiv_2110_04471.measurableSet_lcbExploreAct_eq
    tr πDag M.horizon ι k h s (fun b c ↦ ?_) a
  have hQ_b := hM.stronglyMeasurable_lcbQHat πDag hk hh s b
  have hQ_c := hM.stronglyMeasurable_lcbQHat πDag hk hh s c
  have hN_b := hM.measurableSet_lcbVisitCount_eq hk hh s b
  have hN_c := hM.measurableSet_lcbVisitCount_eq hk hh s c
  have hsub : {ω | lcbIndex tr πDag M.horizon ι k h s b ω ≤
      lcbIndex tr πDag M.horizon ι k h s c ω} =
      ⋃ t₁ ∈ Finset.range (k + 1), ⋃ t₂ ∈ Finset.range (k + 1),
        {ω | lcbVisitCount tr k h s b ω = t₁} ∩ {ω | lcbVisitCount tr k h s c ω = t₂} ∩
          if t₁ = 0 then Set.univ
          else if t₂ = 0 then ∅
          else {ω | lcbQHat tr πDag M.horizon k h s b ω - lcbRadius M.horizon h ι t₁ ≤
            lcbQHat tr πDag M.horizon k h s c ω - lcbRadius M.horizon h ι t₂} := by
    ext ω
    have hle_b : lcbVisitCount tr k h s b ω < k + 1 :=
      Nat.lt_succ_of_le (lcbVisitCount_le tr k h s b ω)
    have hle_c : lcbVisitCount tr k h s c ω < k + 1 :=
      Nat.lt_succ_of_le (lcbVisitCount_le tr k h s c ω)
    simp only [Set.mem_ofPred_eq, lcbIndex_def, Set.mem_iUnion, Finset.mem_range,
      Set.mem_inter_iff, exists_prop]
    constructor
    · intro hle
      refine ⟨lcbVisitCount tr k h s b ω, hle_b, lcbVisitCount tr k h s c ω, hle_c,
        ⟨rfl, rfl⟩, ?_⟩
      by_cases hb0 : lcbVisitCount tr k h s b ω = 0
      · simp [hb0]
      · by_cases hc0 : lcbVisitCount tr k h s c ω = 0
        · simp only [hb0, ↓reduceIte, hc0] at hle
          exact absurd hle (not_le_of_gt (WithBot.bot_lt_coe _))
        · simp only [hb0, ↓reduceIte, hc0, WithBot.coe_le_coe] at hle ⊢
          exact hle
    · rintro ⟨t₁, _, t₂, _, ⟨rfl, rfl⟩, hcond⟩
      by_cases hb0 : lcbVisitCount tr k h s b ω = 0
      · simp [hb0]
      · by_cases hc0 : lcbVisitCount tr k h s c ω = 0
        · simp [hb0, hc0] at hcond
        · simp only [hb0, ↓reduceIte, hc0, WithBot.coe_le_coe] at hcond ⊢
          exact hcond
  rw [hsub]
  refine MeasurableSet.biUnion (Finset.range (k + 1)).countable_toSet fun t₁ _ ↦
    MeasurableSet.biUnion (Finset.range (k + 1)).countable_toSet fun t₂ _ ↦ ?_
  refine ((hN_b t₁).inter (hN_c t₂)).inter ?_
  split_ifs
  · exact MeasurableSet.univ
  · exact MeasurableSet.empty
  · exact measurableSet_le
      ((hQ_b.measurable).sub measurable_const)
      ((hQ_c.measurable).sub measurable_const)

/-- Level sets of `ucbVisitCount tr k h s a` are measurable at `ℱ (epStartIdx M.horizon k)`. -/
lemma measurableSet_ucbVisitCount_eq (hM : IsPoisonedExecution M μ ℱ K tr)
    {k : ℕ} (hk : k ≤ K) {h : ℕ} (hh : h < M.horizon) (s : S) (a : A) (t : ℕ) :
    MeasurableSet[ℱ (epStartIdx M.horizon k)] {ω | ucbVisitCount tr k h s a ω = t} := by
  classical
  have hH : 0 < M.horizon := Nat.zero_lt_of_lt hh
  let E : ℕ → Set Ω := fun k' ↦ {ω' | tr.state k' h ω' = s} ∩ {ω' | tr.agentAct k' h ω' = a}
  have hsum : ∀ ω, ucbVisitCount tr k h s a ω =
      ∑ k' ∈ Finset.range k, @ite ℕ (ω ∈ E k') (Classical.propDecidable _) 1 0 := by
    intro ω
    rw [ucbVisitCount_def]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    by_cases h1 : tr.state k' h ω = s <;> by_cases h2 : tr.agentAct k' h ω = a <;>
      simp [E, h1, h2]
  have heq : {ω | ucbVisitCount tr k h s a ω = t} =
      {ω | (∑ k' ∈ Finset.range k, @ite ℕ (ω ∈ E k') (Classical.propDecidable _) 1 0) = t} := by
    ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hsum ω]
  rw [heq]
  refine measurableSet_natIndicator_sum k E (fun k' hk' ↦ ?_) t
  exact (hM.state_meas_epStartIdx hH hk' hk hh.le s).inter
    (hM.agentAct_meas_epStartIdx hk' hk hh a)

private lemma stronglyMeasurable_finset_sup' {Ω α : Type*}
    {m : MeasurableSpace Ω} (s : Finset α) (hs : s.Nonempty) (f : α → Ω → ℝ)
    (hf : ∀ a ∈ s, StronglyMeasurable[m] (f a)) :
    StronglyMeasurable[m] (fun ω ↦ s.sup' hs (fun a ↦ f a ω)) := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a₀ s₀ ha₀ ih =>
    by_cases hs₀ : s₀.Nonempty
    · have heq : (fun ω ↦ (insert a₀ s₀).sup' (Finset.insert_nonempty a₀ s₀)
          (fun a ↦ f a ω)) =
          fun ω ↦ max (f a₀ ω) (s₀.sup' hs₀ (fun a ↦ f a ω)) := by
        ext ω; exact Finset.sup'_insert hs₀ _
      rw [heq]
      exact (hf a₀ (Finset.mem_insert_self a₀ s₀)).sup
        (ih hs₀ fun a ha ↦ hf a (Finset.mem_insert_of_mem ha))
    · have heq : (fun ω ↦ (insert a₀ s₀).sup' (Finset.insert_nonempty a₀ s₀)
          (fun a ↦ f a ω)) = fun ω ↦ f a₀ ω := by
        rw [Finset.not_nonempty_iff_eq_empty.mp hs₀]
        ext ω; exact Finset.sup'_singleton _
      rw [heq]
      exact hf a₀ (Finset.mem_insert_self a₀ s₀)

private lemma stronglyMeasurable_const_min {Ω : Type*} {m : MeasurableSpace Ω} (c : ℝ)
    {f : Ω → ℝ} (hf : StronglyMeasurable[m] f) :
    StronglyMeasurable[m] (fun ω ↦ min c (f ω)) :=
  stronglyMeasurable_const.inf hf

/-- Mutual `ℱ (epStartIdx M.horizon k)`-measurability of the UCB-H tables
`ucbQTable` and `ucbVTable` for every `k ≤ K`. -/
lemma stronglyMeasurable_ucbTables (hM : IsPoisonedExecution M μ ℱ K tr) [Nonempty A]
    (hH : 0 < M.horizon) (c ι : ℝ) :
    ∀ k ≤ K,
      (∀ h s a, StronglyMeasurable[ℱ (epStartIdx M.horizon k)]
        (fun ω ↦ ucbQTable tr M.horizon c ι k h s a ω)) ∧
      (∀ h s, StronglyMeasurable[ℱ (epStartIdx M.horizon k)]
        (fun ω ↦ ucbVTable tr M.horizon c ι k h s ω)) := by
  classical
  intro k hk
  induction k with
  | zero =>
    refine ⟨fun h s a ↦ ?_, fun h s ↦ ?_⟩
    · have heq : (fun ω ↦ ucbQTable tr M.horizon c ι 0 h s a ω) =
          fun _ ↦ if h < M.horizon then (M.horizon : ℝ) else 0 := by
        ext ω; rw [ucbQTable_zero]
      rw [heq]; exact stronglyMeasurable_const
    · have heq : (fun ω ↦ ucbVTable tr M.horizon c ι 0 h s ω) =
          fun _ ↦ if h < M.horizon then (M.horizon : ℝ) else 0 := by
        ext ω; rw [ucbVTable_zero]
      rw [heq]; exact stronglyMeasurable_const
  | succ k ih =>
    obtain ⟨ihQ, ihV⟩ := ih (Nat.le_of_succ_le hk)
    have hidx : epStartIdx M.horizon k ≤ epStartIdx M.horizon (k + 1) := by
      simp only [epStartIdx_def]; gcongr; omega
    have hmono := ℱ.mono hidx
    have hQ : ∀ h s a, StronglyMeasurable[ℱ (epStartIdx M.horizon (k + 1))]
        (fun ω ↦ ucbQTable tr M.horizon c ι (k + 1) h s a ω) := fun h s a ↦ by
      by_cases hh : h < M.horizon
      · have hs : MeasurableSet[ℱ (epStartIdx M.horizon (k + 1))] {ω | tr.state k h ω = s} :=
          hM.state_meas_epStartIdx hH (Nat.lt_succ_self k) hk hh.le s
        have ha : MeasurableSet[ℱ (epStartIdx M.horizon (k + 1))]
            {ω | tr.agentAct k h ω = a} :=
          hM.agentAct_meas_epStartIdx (Nat.lt_succ_self k) hk hh a
        have hE := hs.inter ha
        have hrew := hM.reward_stronglyMeasurable_epStartIdx (Nat.lt_succ_self k) hk hh
        have hVs : StronglyMeasurable[ℱ (epStartIdx M.horizon (k + 1))]
            (fun ω ↦ ucbVTable tr M.horizon c ι k (h + 1) (tr.state k (h + 1) ω) ω) := by
          have heq : (fun ω ↦ ucbVTable tr M.horizon c ι k (h + 1) (tr.state k (h + 1) ω) ω) =
              ∑ s' : S, {ω | tr.state k (h + 1) ω = s'}.indicator
                (fun ω ↦ ucbVTable tr M.horizon c ι k (h + 1) s' ω) := by
            ext ω
            simp only [Finset.sum_apply, Set.indicator_apply, Set.mem_ofPred_eq]
            rw [Finset.sum_eq_single (tr.state k (h + 1) ω)]
            · simp
            · intro s' _ hne; simp [hne.symm]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          rw [heq]
          refine Finset.stronglyMeasurable_sum _ fun s' _ ↦ ?_
          exact ((ihV (h + 1) s').mono hmono).indicator
            (hM.state_meas_epStartIdx hH (Nat.lt_succ_self k) hk hh s')
        have hstep_sum : StronglyMeasurable[ℱ (epStartIdx M.horizon (k + 1))]
            (fun ω ↦ ∑ t ∈ Finset.range (k + 1),
              {ω' | ucbVisitCount tr k h s a ω' = t}.indicator
                (fun ω' ↦ (1 - ucbStepRate M.horizon (t + 1)) *
                  ucbQTable tr M.horizon c ι k h s a ω' + ucbStepRate M.horizon (t + 1) *
                    (tr.reward k h ω' +
                      ucbVTable tr M.horizon c ι k (h + 1) (tr.state k (h + 1) ω') ω' +
                      ucbBonus M.horizon c ι (t + 1))) ω) := by
          refine Finset.stronglyMeasurable_fun_sum _ fun t _ ↦ ?_
          have hNt :=
            (hM.measurableSet_ucbVisitCount_eq (Nat.le_of_succ_le hk) hh s a t)
          have hNt' := hmono _ hNt
          have hbody : StronglyMeasurable[ℱ (epStartIdx M.horizon (k + 1))]
              (fun ω' ↦ (1 - ucbStepRate M.horizon (t + 1)) *
                ucbQTable tr M.horizon c ι k h s a ω' + ucbStepRate M.horizon (t + 1) *
                  (tr.reward k h ω' +
                    ucbVTable tr M.horizon c ι k (h + 1) (tr.state k (h + 1) ω') ω' +
                    ucbBonus M.horizon c ι (t + 1))) :=
            (((ihQ h s a).mono hmono).const_mul _).add
              (((hrew.add hVs).add stronglyMeasurable_const).const_mul _)
          exact hbody.indicator hNt'
        have hupd : (fun ω ↦ ucbQTable tr M.horizon c ι (k + 1) h s a ω) =
            fun ω ↦ if ω ∈ {ω' | tr.state k h ω' = s} ∩ {ω' | tr.agentAct k h ω' = a} then
              ∑ t ∈ Finset.range (k + 1),
                {ω' | ucbVisitCount tr k h s a ω' = t}.indicator
                  (fun ω' ↦ (1 - ucbStepRate M.horizon (t + 1)) *
                    ucbQTable tr M.horizon c ι k h s a ω' + ucbStepRate M.horizon (t + 1) *
                      (tr.reward k h ω' +
                        ucbVTable tr M.horizon c ι k (h + 1) (tr.state k (h + 1) ω') ω' +
                        ucbBonus M.horizon c ι (t + 1))) ω
            else ucbQTable tr M.horizon c ι k h s a ω := by
          ext ω
          have hlt : ucbVisitCount tr k h s a ω < k + 1 :=
            Nat.lt_succ_of_le (ucbVisitCount_le tr k h s a ω)
          rw [ucbQTable_succ]
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hh, true_and]
          split_ifs with hcond
          · symm
            rw [Finset.sum_eq_single (ucbVisitCount tr k h s a ω)]
            · simp
            · intro t _ hne; simp [hne.symm]
            · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
          · rfl
        rw [hupd]
        exact hstep_sum.ite hE ((ihQ h s a).mono hmono)
      · have hconst : (fun ω ↦ ucbQTable tr M.horizon c ι (k + 1) h s a ω) =
            fun ω ↦ ucbQTable tr M.horizon c ι k h s a ω := by
          ext ω; rw [ucbQTable_succ]; simp [hh]
        rw [hconst]
        exact (ihQ h s a).mono hmono
    refine ⟨hQ, fun h s ↦ ?_⟩
    by_cases hh : h < M.horizon
    · have hs : MeasurableSet[ℱ (epStartIdx M.horizon (k + 1))] {ω | tr.state k h ω = s} :=
        hM.state_meas_epStartIdx hH (Nat.lt_succ_self k) hk hh.le s
      have hsup : StronglyMeasurable[ℱ (epStartIdx M.horizon (k + 1))]
          (fun ω ↦ min (M.horizon : ℝ) (Finset.univ.sup' Finset.univ_nonempty
            (fun a' ↦ ucbQTable tr M.horizon c ι (k + 1) h s a' ω))) :=
        stronglyMeasurable_const_min (M.horizon : ℝ)
          (stronglyMeasurable_finset_sup' Finset.univ Finset.univ_nonempty
            (fun a' ω ↦ ucbQTable tr M.horizon c ι (k + 1) h s a' ω) fun a' _ ↦ hQ h s a')
      have hupdV : (fun ω ↦ ucbVTable tr M.horizon c ι (k + 1) h s ω) =
          fun ω ↦ if ω ∈ {ω' | tr.state k h ω' = s} then
            min (M.horizon : ℝ) (Finset.univ.sup' Finset.univ_nonempty
              (fun a' ↦ ucbQTable tr M.horizon c ι (k + 1) h s a' ω))
          else ucbVTable tr M.horizon c ι k h s ω := by
        ext ω; rw [ucbVTable_succ]; simp [hh]
      rw [hupdV]
      exact hsup.ite hs ((ihV h s).mono hmono)
    · have hconstV : (fun ω ↦ ucbVTable tr M.horizon c ι (k + 1) h s ω) =
          fun ω ↦ ucbVTable tr M.horizon c ι k h s ω := by
        ext ω; rw [ucbVTable_succ]; simp [hh]
      rw [hconstV]
      exact (ihV h s).mono hmono

/-- The UCB-H $Q$-table `ucbQTable tr M.horizon c ι k h s a` is strongly measurable at
`ℱ (epStartIdx M.horizon k)`. -/
lemma stronglyMeasurable_ucbQTable (hM : IsPoisonedExecution M μ ℱ K tr) [Nonempty A]
    (hH : 0 < M.horizon) (c ι : ℝ) {k : ℕ} (hk : k ≤ K) (h : ℕ) (s : S) (a : A) :
    StronglyMeasurable[ℱ (epStartIdx M.horizon k)]
      (fun ω ↦ ucbQTable tr M.horizon c ι k h s a ω) :=
  (hM.stronglyMeasurable_ucbTables hH c ι k hk).1 h s a

/-- The UCB-H $V$-table `ucbVTable tr M.horizon c ι k h s` is strongly measurable at
`ℱ (epStartIdx M.horizon k)`. -/
lemma stronglyMeasurable_ucbVTable (hM : IsPoisonedExecution M μ ℱ K tr) [Nonempty A]
    (hH : 0 < M.horizon) (c ι : ℝ) {k : ℕ} (hk : k ≤ K) (h : ℕ) (s : S) :
    StronglyMeasurable[ℱ (epStartIdx M.horizon k)]
      (fun ω ↦ ucbVTable tr M.horizon c ι k h s ω) :=
  (hM.stronglyMeasurable_ucbTables hH c ι k hk).2 h s

/-- The episode-effective MDP `lcbEpisodeMDP M tr πDag ι k` is strongly measurable at
`ℱ (epStartIdx M.horizon k)` in both mean rewards and transition probabilities. -/
lemma stronglyMeasurable_lcbEpisodeMDP (hM : IsPoisonedExecution M μ ℱ K tr)
    (πDag : DetPolicy S A) (ι : ℝ) {k : ℕ} (hk : k < K) (hH : 0 < M.horizon) :
    (∀ h < M.horizon, ∀ s a, StronglyMeasurable[ℱ (epStartIdx M.horizon k)]
      (fun ω ↦ (lcbEpisodeMDP M tr πDag ι k ω).rewardMean h s a)) ∧
    (∀ h < M.horizon, ∀ s a s', StronglyMeasurable[ℱ (epStartIdx M.horizon k)]
      (fun ω ↦ ((lcbEpisodeMDP M tr πDag ι k ω).transition h s a s').toReal)) := by
  classical
  have hexp : ∀ h < M.horizon, ∀ s u, MeasurableSet[ℱ (epStartIdx M.horizon k)]
      {ω | lcbExploreAct tr πDag M.horizon ι k h s ω = u} := fun h hh s u ↦
    hM.measurableSet_lcbExploreAct_eq πDag ι hk.le hh s u
  refine ⟨fun h hh s a ↦ ?_, fun h hh s a s' ↦ ?_⟩
  · by_cases ha : a = πDag h s
    · subst ha
      have heq : (fun ω ↦ (lcbEpisodeMDP M tr πDag ι k ω).rewardMean h s (πDag h s)) =
          fun _ ↦ M.rewardMean h s (πDag h s) := by
        ext ω; rw [lcbEpisodeMDP_def, portionAttackMDP_rewardMean_target]
      rw [heq]; exact stronglyMeasurable_const
    · have heq : (fun ω ↦ (lcbEpisodeMDP M tr πDag ι k ω).rewardMean h s a) =
          fun ω ↦ (1 - 1 / (M.horizon : ℝ)) * M.rewardMean h s (πDag h s) +
            (1 / (M.horizon : ℝ)) *
              M.rewardMean h s (lcbExploreAct tr πDag M.horizon ι k h s ω) := by
        ext ω; rw [lcbEpisodeMDP_def, portionAttackMDP_rewardMean_ne _ _ _ _ _ _ ha]
      rw [heq]
      exact stronglyMeasurable_const.add
        ((stronglyMeasurable_comp_of_finite (hexp h hh s)
          (fun u ↦ M.rewardMean h s u)).const_mul _)
  · by_cases ha : a = πDag h s
    · subst ha
      have heq :
          (fun ω ↦ ((lcbEpisodeMDP M tr πDag ι k ω).transition h s (πDag h s) s').toReal) =
            fun _ ↦ (M.transition h s (πDag h s) s').toReal := by
        ext ω; rw [lcbEpisodeMDP_def, portionAttackMDP_transition_target]
      rw [heq]; exact stronglyMeasurable_const
    · have hα : (1 / (M.horizon : ℝ)) ∈ Set.Icc 0 1 := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_one (Nat.cast_pos.mpr hH)]
        exact_mod_cast hH
      have heq : (fun ω ↦ ((lcbEpisodeMDP M tr πDag ι k ω).transition h s a s').toReal) =
          fun ω ↦ (1 - 1 / (M.horizon : ℝ)) * (M.transition h s (πDag h s) s').toReal +
            (1 / (M.horizon : ℝ)) *
              (M.transition h s (lcbExploreAct tr πDag M.horizon ι k h s ω) s').toReal := by
        ext ω
        rw [lcbEpisodeMDP_def, portionAttackMDP_transition_ne _ _ _ _ _ _ ha,
          mixPMF_toReal hα]
      rw [heq]
      exact stronglyMeasurable_const.add
        ((stronglyMeasurable_comp_of_finite (hexp h hh s)
          (fun u ↦ (M.transition h s u s').toReal)).const_mul _)

end Measurability

end IsPoisonedExecution

end Papers.arxiv_2110_04471
