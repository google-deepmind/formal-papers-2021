module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vojtech Dvorak, Ohad Klein, "Probability
   Mass of Rademacher Sums Beyond One Standard Deviation", arXiv:2104.10005v4,
   https://arxiv.org/abs/2104.10005, DOI: https://doi.org/10.1137/21m1428212. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10005.Basic

import Mathlib.Tactic

/-!
# Stopped Random Walks, Hitting Probabilities, Block Involutions, and Variance Partitioning

This module develops the stopped Rademacher walk process `W(S; x)`, its optimal-ordering final
value `r(S; x)` and success probability `p(S; x)`, the martingale/orthogonality hitting-probability
lower bounds, the prefix sign-flip involution, multi-block independence and conditional
anti-concentration, and greedy disjoint subset variance partitioning for `arXiv:2104.10005v4`
under standard Lean axioms:

- **Stopped Rademacher walk and optimal ordering**: `stoppedWalkStep`, `stoppedWalk`,
  `stoppedWalkFinal`, `stoppingTime`, `stoppedRemainder`, `stoppedSuccessProbPerm`, `optimalPerm`,
  `stoppedProcessW`, `stoppedFinalR`, and `stoppedSuccessProb`.
- **Hitting-probability lower bounds**: `lemma_hittingprob`, `lemma_hittingprob_gap`, and their
  finite-subset block specializations `lemma_hittingprob_block` and `lemma_hittingprob_gap_block`.
- **Stopped-block sign-flip involution and multi-block packaging**: `flipStoppedPrefix`,
  `blockEquiv`, `blockWeights`, `blockOrderEquiv`, `blockStoppedR`, `blockStoppedRem`,
  `blockSuccessEvent`, `cubeProb_iInter_disjoint_blocks`, `cubeProb_blockSuccess_pattern`, and
  `cubeProb_inter_le_of_disjoint_blocks`.
- **Greedy subset partitioning**: `exists_disjoint_subsets_sum_mem_Icc`.

## Source correspondence

- `editedarxivjune.tex`:
  - Section 3.2 (Lemma 3.4, Eqs. (3)–(7)):
    `stoppedWalk`, `stoppedWalkFinal`, `stoppingTime`, `stoppedRemainder`, `optimalPerm`,
    `stoppedProcessW`, `stoppedFinalR`, `stoppedSuccessProb`, `lemma_hittingprob`,
    `lemma_hittingprob_gap`, `flipStoppedPrefix`, `blockStoppedR`, `blockStoppedRem`,
    `blockSuccessEvent`, `cubeProb_iInter_disjoint_blocks`, `cubeProb_blockSuccess_pattern`,
    `cubeProb_inter_le_of_disjoint_blocks`, `exists_disjoint_subsets_sum_mem_Icc`.
-/

public section

namespace Papers.arxiv_2104_10005

open MeasureTheory ProbabilityTheory CommunicationComplexity
open scoped Finset

/-! ### Stopped Rademacher Walk and Optimal Ordering -/

/-- One step of the stopped Rademacher walk at threshold `x`: freeze once `|w| ≥ x`. -/
noncomputable def stoppedWalkStep (x d : ℝ) (b : Bool) (w : ℝ) : ℝ :=
  if x ≤ |w| then w else w + d * boolSign b

/-- Unapplied definitional equality for `stoppedWalkStep`. -/
theorem stoppedWalkStep_def (x d : ℝ) (b : Bool) :
    stoppedWalkStep x d b = fun w ↦ if x ≤ |w| then w else w + d * boolSign b := by exact rfl

/-- Evaluation formula for `stoppedWalkStep`. -/
@[simp, grind =]
theorem stoppedWalkStep_apply (x d : ℝ) (b : Bool) (w : ℝ) :
    stoppedWalkStep x d b w = if x ≤ |w| then w else w + d * boolSign b := by exact rfl

/-- Stopped Rademacher walk `W_j` along a fixed ordering `b : Fin k → ℝ` at threshold `x`. -/
noncomputable def stoppedWalk {k : ℕ} (b : Fin k → ℝ) (x : ℝ) : ℕ → (Fin k → Bool) → ℝ
  | 0, _ => 0
  | j + 1, ω =>
      if h : j < k then
        stoppedWalkStep x (b ⟨j, h⟩) (ω ⟨j, h⟩) (stoppedWalk b x j ω)
      else
        stoppedWalk b x j ω

/-- Initial value `stoppedWalk b x 0 ω = 0`. -/
@[simp, grind =]
theorem stoppedWalk_zero {k : ℕ} (b : Fin k → ℝ) (x : ℝ) (ω : Fin k → Bool) :
    stoppedWalk b x 0 ω = 0 := by exact rfl

/-- One-step recursion for `stoppedWalk` when `j < k`. -/
theorem stoppedWalk_succ_of_lt {k : ℕ} (b : Fin k → ℝ) (x : ℝ) {j : ℕ} (hj : j < k)
    (ω : Fin k → Bool) :
    stoppedWalk b x (j + 1) ω =
      stoppedWalkStep x (b ⟨j, hj⟩) (ω ⟨j, hj⟩) (stoppedWalk b x j ω) := by
  simp [stoppedWalk, hj]

/-- Stationarity of `stoppedWalk` for step indices `k ≤ j`. -/
theorem stoppedWalk_succ_of_ge {k : ℕ} (b : Fin k → ℝ) (x : ℝ) {j : ℕ} (hj : k ≤ j)
    (ω : Fin k → Bool) :
    stoppedWalk b x (j + 1) ω = stoppedWalk b x j ω := by
  have hnot : ¬ j < k := not_lt.mpr hj
  simp [stoppedWalk, hnot]

/-- Final value `W_k` of the stopped walk along a fixed ordering `b : Fin k → ℝ`. -/
noncomputable def stoppedWalkFinal {k : ℕ} (b : Fin k → ℝ) (x : ℝ) (ω : Fin k → Bool) : ℝ :=
  stoppedWalk b x k ω

/-- Unapplied definitional equality for `stoppedWalkFinal`. -/
theorem stoppedWalkFinal_def {k : ℕ} (b : Fin k → ℝ) (x : ℝ) :
    stoppedWalkFinal b x = stoppedWalk b x k := by exact rfl

/-- Evaluation formula for `stoppedWalkFinal`. -/
@[simp, grind =]
theorem stoppedWalkFinal_apply {k : ℕ} (b : Fin k → ℝ) (x : ℝ) (ω : Fin k → Bool) :
    stoppedWalkFinal b x ω = stoppedWalk b x k ω := by exact rfl

/-- Once `|stoppedWalk b x i ω| ≥ x`, the walk remains constant at all `j ≥ i`. -/
theorem stoppedWalk_eq_of_ge {k : ℕ} (b : Fin k → ℝ) (x : ℝ) (ω : Fin k → Bool)
    {i j : ℕ} (hij : i ≤ j) (hge : x ≤ |stoppedWalk b x i ω|) :
    stoppedWalk b x j ω = stoppedWalk b x i ω := by
  induction hij with
  | refl => rfl
  | @step m _ ih =>
    by_cases hm : m < k
    · rw [stoppedWalk_succ_of_lt b x hm, stoppedWalkStep_apply, ih,
        ite_eq_left_iff.mpr fun h ↦ (h hge).elim]
    · rw [stoppedWalk_succ_of_ge b x (not_lt.mp hm), ih]

private theorem stoppedWalk_congr_prefix {k : ℕ} (b : Fin k → ℝ) (x : ℝ)
    (ω₁ ω₂ : Fin k → Bool) : ∀ j : ℕ, (∀ i : Fin k, i.1 < j → ω₁ i = ω₂ i) →
    stoppedWalk b x j ω₁ = stoppedWalk b x j ω₂
  | 0, _ => rfl
  | j + 1, hpre => by
      have ih := stoppedWalk_congr_prefix b x ω₁ ω₂ j fun i hi ↦ hpre i (by omega)
      by_cases hj : j < k
      · rw [stoppedWalk_succ_of_lt b x hj, stoppedWalk_succ_of_lt b x hj, ih,
          hpre ⟨j, hj⟩ (Nat.lt_succ_self j)]
      · rw [stoppedWalk_succ_of_ge b x (not_lt.mp hj),
          stoppedWalk_succ_of_ge b x (not_lt.mp hj), ih]

/-- First hitting time `T ≤ k` of `{w | x ≤ |w|}` for `stoppedWalk b x`, or `k` if unhit. -/
noncomputable def stoppingTime {k : ℕ} (b : Fin k → ℝ) (x : ℝ) (ω : Fin k → Bool) : ℕ :=
  by
    classical
    exact ((Finset.range (k + 1)).filter fun j ↦ j = k ∨ x ≤ |stoppedWalk b x j ω|).min'
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self k), Or.inl rfl⟩⟩

private theorem stoppingTime_mem {k : ℕ} (b : Fin k → ℝ) (x : ℝ) (ω : Fin k → Bool) :
    stoppingTime b x ω < k + 1 ∧
      (stoppingTime b x ω = k ∨ x ≤ |stoppedWalk b x (stoppingTime b x ω) ω|) := by
  classical
  have hmem := Finset.min'_mem
    ((Finset.range (k + 1)).filter fun j ↦ j = k ∨ x ≤ |stoppedWalk b x j ω|)
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self k), Or.inl rfl⟩⟩
  change stoppingTime b x ω ∈ _ at hmem
  rw [Finset.mem_filter, Finset.mem_range] at hmem
  exact hmem

/-- `stoppingTime b x ω` is bounded above by `k`. -/
theorem stoppingTime_le {k : ℕ} (b : Fin k → ℝ) (x : ℝ) (ω : Fin k → Bool) :
    stoppingTime b x ω ≤ k :=
  Nat.lt_succ_iff.mp (stoppingTime_mem b x ω).1

/-- Either `stoppingTime b x ω = k` or the walk has reached magnitude at least `x` at
`stoppingTime b x ω`. -/
theorem stoppingTime_eq_or_ge {k : ℕ} (b : Fin k → ℝ) (x : ℝ) (ω : Fin k → Bool) :
    stoppingTime b x ω = k ∨ x ≤ |stoppedWalk b x (stoppingTime b x ω) ω| :=
  (stoppingTime_mem b x ω).2

/-- Minimality of `stoppingTime`: if `|stoppedWalk b x j ω| ≥ x` for `j ≤ k`, then
`stoppingTime b x ω ≤ j`. -/
theorem stoppingTime_le_of_ge {k : ℕ} (b : Fin k → ℝ) (x : ℝ) (ω : Fin k → Bool)
    {j : ℕ} (hj : j ≤ k) (hge : x ≤ |stoppedWalk b x j ω|) :
    stoppingTime b x ω ≤ j := by
  classical
  exact Finset.min'_le _ j (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), Or.inr hge⟩)

/-- Strictly before `stoppingTime b x ω`, the walk has magnitude strictly less than `x`. -/
theorem abs_stoppedWalk_lt_of_lt {k : ℕ} (b : Fin k → ℝ) (x : ℝ) (ω : Fin k → Bool)
    {j : ℕ} (hj : j < stoppingTime b x ω) :
    |stoppedWalk b x j ω| < x := by
  by_contra hge; push Not at hge
  have hle := stoppingTime_le_of_ge b x ω (le_trans hj.le (stoppingTime_le b x ω)) hge
  omega

/-- The final stopped value equals the walk evaluated at `stoppingTime b x ω`. -/
theorem stoppedWalkFinal_eq_at_stoppingTime {k : ℕ} (b : Fin k → ℝ) (x : ℝ)
    (ω : Fin k → Bool) :
    stoppedWalkFinal b x ω = stoppedWalk b x (stoppingTime b x ω) ω := by
  rcases stoppingTime_eq_or_ge b x ω with h | h
  · rw [stoppedWalkFinal_apply, h]
  · rw [stoppedWalkFinal_apply]
    exact stoppedWalk_eq_of_ge b x ω (stoppingTime_le b x ω) h

/-- Whenever `stoppingTime b x ω < k`, the stopped walk succeeds (`|stoppedWalkFinal b x ω| ≥ x`).
-/
theorem ge_of_stoppingTime_lt {k : ℕ} (b : Fin k → ℝ) (x : ℝ) (ω : Fin k → Bool)
    (h : stoppingTime b x ω < k) :
    x ≤ |stoppedWalkFinal b x ω| := by
  rw [stoppedWalkFinal_eq_at_stoppingTime]
  rcases stoppingTime_eq_or_ge b x ω with heq | hge
  · omega
  · exact hge

/-- For positive threshold `x > 0`, any successful trajectory satisfies `1 ≤ stoppingTime b x ω`. -/
theorem one_le_stoppingTime_of_pos {k : ℕ} (b : Fin k → ℝ) {x : ℝ} (hx : 0 < x)
    (ω : Fin k → Bool) (h : x ≤ |stoppedWalkFinal b x ω|) :
    1 ≤ stoppingTime b x ω := by
  by_contra h0
  have hzero : stoppingTime b x ω = 0 := by omega
  rw [stoppedWalkFinal_eq_at_stoppingTime, hzero, stoppedWalk_zero, abs_zero] at h
  linarith

/-- Overshoot bound: if `0 < x` and all step sizes satisfy `|b i| ≤ M`, then on every successful
trajectory `|stoppedWalkFinal b x ω| ≤ x + M`. -/
theorem abs_stoppedWalkFinal_le_add_of_le {k : ℕ} {b : Fin k → ℝ} {x M : ℝ} (hx : 0 < x)
    (hb : ∀ i, |b i| ≤ M) (ω : Fin k → Bool) (h : x ≤ |stoppedWalkFinal b x ω|) :
    |stoppedWalkFinal b x ω| ≤ x + M := by
  set T := stoppingTime b x ω
  have h1 : 1 ≤ T := one_le_stoppingTime_of_pos b hx ω h
  have hTk : T ≤ k := stoppingTime_le b x ω
  have hprev_lt : |stoppedWalk b x (T - 1) ω| < x := abs_stoppedWalk_lt_of_lt b x ω (by omega)
  have hstep : stoppedWalk b x T ω =
      stoppedWalk b x (T - 1) ω + b ⟨T - 1, by omega⟩ * boolSign (ω ⟨T - 1, by omega⟩) := by
    conv_lhs => rw [show T = (T - 1) + 1 by omega]
    rw [stoppedWalk_succ_of_lt b x (by omega), stoppedWalkStep_apply,
      ite_eq_right_iff.mpr fun hge ↦ (not_le_of_gt hprev_lt hge).elim]
  rw [stoppedWalkFinal_eq_at_stoppingTime, hstep]
  calc
    |stoppedWalk b x (T - 1) ω + b ⟨T - 1, by omega⟩ * boolSign (ω ⟨T - 1, by omega⟩)|
        ≤ |stoppedWalk b x (T - 1) ω| +
            |b ⟨T - 1, by omega⟩ * boolSign (ω ⟨T - 1, by omega⟩)| := abs_add_le _ _
    _ = |stoppedWalk b x (T - 1) ω| + |b ⟨T - 1, by omega⟩| := by
        rw [abs_mul, abs_boolSign, mul_one]
    _ ≤ x + M := add_le_add hprev_lt.le (hb _)

/-- Up to `stoppingTime b x ω`, `stoppedWalk b x j ω` coincides with the unstopped prefix partial
sum `∑_{i < j} b i * boolSign (ω i)`. -/
theorem stoppedWalk_eq_sum_lt {k : ℕ} (b : Fin k → ℝ) (x : ℝ) (ω : Fin k → Bool) :
    ∀ {j : ℕ}, j ≤ stoppingTime b x ω →
      stoppedWalk b x j ω = ∑ i : Fin k with i.1 < j, b i * boolSign (ω i)
  | 0, _ => by simp
  | j + 1, hj => by
      have hj_lt_T : j < stoppingTime b x ω := by omega
      have hj_lt_k : j < k := lt_of_lt_of_le hj_lt_T (stoppingTime_le b x ω)
      have hlt : |stoppedWalk b x j ω| < x := abs_stoppedWalk_lt_of_lt b x ω hj_lt_T
      rw [stoppedWalk_succ_of_lt b x hj_lt_k, stoppedWalkStep_apply,
        ite_eq_right_iff.mpr fun hge ↦ (not_le_of_gt hlt hge).elim,
        stoppedWalk_eq_sum_lt b x ω hj_lt_T.le]
      have hfilt : (Finset.univ.filter fun i : Fin k ↦ i.1 < j + 1) =
          insert ⟨j, hj_lt_k⟩ (Finset.univ.filter fun i : Fin k ↦ i.1 < j) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hfilt, Finset.sum_insert (by simp)]; ring

/-- Prefix partial-sum representation of `stoppedWalkFinal b x ω` up to `stoppingTime b x ω`. -/
theorem stoppedWalkFinal_eq_sum_lt {k : ℕ} (b : Fin k → ℝ) (x : ℝ) (ω : Fin k → Bool) :
    stoppedWalkFinal b x ω =
      ∑ i : Fin k with i.1 < stoppingTime b x ω, b i * boolSign (ω i) := by
  rw [stoppedWalkFinal_eq_at_stoppingTime, stoppedWalk_eq_sum_lt b x ω le_rfl]

/-- Post-stopping remainder `∑_{i ≥ T} b i * boolSign (ω i)` after `stoppingTime b x ω`. -/
noncomputable def stoppedRemainder {k : ℕ} (b : Fin k → ℝ) (x : ℝ) (ω : Fin k → Bool) : ℝ :=
  ∑ i : Fin k with stoppingTime b x ω ≤ i.1, b i * boolSign (ω i)

/-- Unapplied definitional equality for `stoppedRemainder`. -/
theorem stoppedRemainder_def {k : ℕ} (b : Fin k → ℝ) (x : ℝ) :
    stoppedRemainder b x =
      fun ω ↦ ∑ i : Fin k with stoppingTime b x ω ≤ i.1, b i * boolSign (ω i) := by exact rfl

/-- Evaluation formula for `stoppedRemainder`. -/
@[simp, grind =]
theorem stoppedRemainder_apply {k : ℕ} (b : Fin k → ℝ) (x : ℝ) (ω : Fin k → Bool) :
    stoppedRemainder b x ω =
      ∑ i : Fin k with stoppingTime b x ω ≤ i.1, b i * boolSign (ω i) := by exact rfl

/-- Exact decomposition `stoppedWalkFinal b x ω + stoppedRemainder b x ω = cubeRademacherSum b ω`.
-/
theorem stoppedWalkFinal_add_stoppedRemainder {k : ℕ} (b : Fin k → ℝ) (x : ℝ)
    (ω : Fin k → Bool) :
    stoppedWalkFinal b x ω + stoppedRemainder b x ω = cubeRademacherSum b ω := by
  rw [stoppedWalkFinal_eq_sum_lt, stoppedRemainder_apply, cubeRademacherSum_apply]
  have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k))
    (fun i : Fin k ↦ i.1 < stoppingTime b x ω) (fun i ↦ b i * boolSign (ω i))
  simpa only [not_lt] using h

private theorem stoppingTime_eq_of_prefix_eq {k : ℕ} (b : Fin k → ℝ) (x : ℝ)
    (ω₁ ω₂ : Fin k → Bool)
    (hpre : ∀ i : Fin k, i.1 < stoppingTime b x ω₁ → ω₁ i = ω₂ i) :
    stoppingTime b x ω₂ = stoppingTime b x ω₁ := by
  set T := stoppingTime b x ω₁
  have hwalk : ∀ j ≤ T, stoppedWalk b x j ω₂ = stoppedWalk b x j ω₁ := fun j hj ↦
    (stoppedWalk_congr_prefix b x ω₁ ω₂ j fun i hi ↦ hpre i (lt_of_lt_of_le hi hj)).symm
  apply le_antisymm
  · rcases stoppingTime_eq_or_ge b x ω₁ with hT | hT
    · exact (stoppingTime_le b x ω₂).trans_eq hT.symm
    · exact stoppingTime_le_of_ge b x ω₂ (stoppingTime_le b x ω₁) (by rw [hwalk T le_rfl]; exact hT)
  · by_contra hlt; push Not at hlt
    have hlt2 : |stoppedWalk b x (stoppingTime b x ω₂) ω₂| < x := by
      rw [hwalk _ hlt.le]; exact abs_stoppedWalk_lt_of_lt b x ω₁ hlt
    rcases stoppingTime_eq_or_ge b x ω₂ with heq | hge
    · have := stoppingTime_le b x ω₁; omega
    · linarith

/-- Success probability of `stoppedWalk (b ∘ σ) x` along a permutation `σ : Equiv.Perm (Fin k)`. -/
noncomputable def stoppedSuccessProbPerm {k : ℕ} (b : Fin k → ℝ) (x : ℝ)
    (σ : Equiv.Perm (Fin k)) : ℝ :=
  cubeProb {ω : Fin k → Bool | x ≤ |stoppedWalkFinal (b ∘ σ) x ω|}

/-- Unapplied definitional equality for `stoppedSuccessProbPerm`. -/
theorem stoppedSuccessProbPerm_def {k : ℕ} (b : Fin k → ℝ) (x : ℝ) :
    stoppedSuccessProbPerm b x =
      fun σ : Equiv.Perm (Fin k) ↦
        cubeProb {ω : Fin k → Bool | x ≤ |stoppedWalkFinal (b ∘ σ) x ω|} := by exact rfl

/-- Evaluation formula for `stoppedSuccessProbPerm`. -/
@[simp, grind =]
theorem stoppedSuccessProbPerm_apply {k : ℕ} (b : Fin k → ℝ) (x : ℝ)
    (σ : Equiv.Perm (Fin k)) :
    stoppedSuccessProbPerm b x σ =
      cubeProb {ω : Fin k → Bool | x ≤ |stoppedWalkFinal (b ∘ σ) x ω|} := by exact rfl

/-- Permutation `σ` of `Fin k` maximizing the stopped-walk success probability. -/
noncomputable def optimalPerm {k : ℕ} (b : Fin k → ℝ) (x : ℝ) : Equiv.Perm (Fin k) :=
  ((Finset.univ : Finset (Equiv.Perm (Fin k))).exists_max_image
    (stoppedSuccessProbPerm b x) Finset.univ_nonempty).choose

/-- Optimality of `optimalPerm`: its success probability dominates that of every permutation `σ`. -/
theorem stoppedSuccessProbPerm_le_optimalPerm {k : ℕ} (b : Fin k → ℝ) (x : ℝ)
    (σ : Equiv.Perm (Fin k)) :
    stoppedSuccessProbPerm b x σ ≤ stoppedSuccessProbPerm b x (optimalPerm b x) :=
  ((Finset.univ : Finset (Equiv.Perm (Fin k))).exists_max_image
    (stoppedSuccessProbPerm b x) Finset.univ_nonempty).choose_spec.2 σ (Finset.mem_univ σ)

/-- The optimal stopped walk process `W(b; x)` along `optimalPerm b x`. -/
noncomputable def stoppedProcessW {k : ℕ} (b : Fin k → ℝ) (x : ℝ) (j : ℕ)
    (ω : Fin k → Bool) : ℝ :=
  stoppedWalk (b ∘ optimalPerm b x) x j ω

/-- Unapplied definitional equality for `stoppedProcessW`. -/
theorem stoppedProcessW_def {k : ℕ} (b : Fin k → ℝ) (x : ℝ) (j : ℕ) :
    stoppedProcessW b x j = stoppedWalk (b ∘ optimalPerm b x) x j := by exact rfl

/-- Evaluation formula for `stoppedProcessW`. -/
@[simp, grind =]
theorem stoppedProcessW_apply {k : ℕ} (b : Fin k → ℝ) (x : ℝ) (j : ℕ) (ω : Fin k → Bool) :
    stoppedProcessW b x j ω = stoppedWalk (b ∘ optimalPerm b x) x j ω := by exact rfl

/-- Final value `r(b; x)` of the optimal stopped walk `W(b; x)`. -/
noncomputable def stoppedFinalR {k : ℕ} (b : Fin k → ℝ) (x : ℝ) (ω : Fin k → Bool) : ℝ :=
  stoppedWalkFinal (b ∘ optimalPerm b x) x ω

/-- Unapplied definitional equality for `stoppedFinalR`. -/
theorem stoppedFinalR_def {k : ℕ} (b : Fin k → ℝ) (x : ℝ) :
    stoppedFinalR b x = stoppedWalkFinal (b ∘ optimalPerm b x) x := by exact rfl

/-- Evaluation formula for `stoppedFinalR`. -/
@[simp, grind =]
theorem stoppedFinalR_apply {k : ℕ} (b : Fin k → ℝ) (x : ℝ) (ω : Fin k → Bool) :
    stoppedFinalR b x ω = stoppedWalkFinal (b ∘ optimalPerm b x) x ω := by exact rfl

/-- Success probability `p(b; x) = Pr[|r(b; x)| ≥ x]` of `W(b; x)`. -/
noncomputable def stoppedSuccessProb {k : ℕ} (b : Fin k → ℝ) (x : ℝ) : ℝ :=
  cubeProb {ω : Fin k → Bool | x ≤ |stoppedFinalR b x ω|}

/-- Unapplied definitional equality for `stoppedSuccessProb`. -/
theorem stoppedSuccessProb_def {k : ℕ} (b : Fin k → ℝ) :
    stoppedSuccessProb b = fun x ↦ cubeProb {ω : Fin k → Bool | x ≤ |stoppedFinalR b x ω|} := by
  exact rfl

/-- Evaluation formula for `stoppedSuccessProb`. -/
@[simp, grind =]
theorem stoppedSuccessProb_apply {k : ℕ} (b : Fin k → ℝ) (x : ℝ) :
    stoppedSuccessProb b x = cubeProb {ω : Fin k → Bool | x ≤ |stoppedFinalR b x ω|} := by
  exact rfl

/-- `stoppedSuccessProb b x` dominates the success probability along any fixed permutation `σ`. -/
theorem stoppedSuccessProbPerm_le_stoppedSuccessProb {k : ℕ} (b : Fin k → ℝ) (x : ℝ)
    (σ : Equiv.Perm (Fin k)) :
    stoppedSuccessProbPerm b x σ ≤ stoppedSuccessProb b x := by
  have h := stoppedSuccessProbPerm_le_optimalPerm b x σ
  simpa only [stoppedSuccessProbPerm_apply, stoppedSuccessProb_apply, stoppedFinalR_apply] using h

/-- `stoppedSuccessProb b x` is at most `1`. -/
theorem stoppedSuccessProb_le_one {k : ℕ} (b : Fin k → ℝ) (x : ℝ) :
    stoppedSuccessProb b x ≤ 1 := by
  rw [stoppedSuccessProb_apply]
  exact cubeProb_le_one _

/-- `stoppedSuccessProb b x` is nonnegative. -/
theorem stoppedSuccessProb_nonneg {k : ℕ} (b : Fin k → ℝ) (x : ℝ) :
    0 ≤ stoppedSuccessProb b x := by
  rw [stoppedSuccessProb_apply]
  exact cubeProb_nonneg _

/-- If some coordinate satisfies `|b i| ≥ x` for `x > 0`, then `stoppedSuccessProb b x = 1`. -/
theorem stoppedSuccessProb_eq_one_of_exists_ge {k : ℕ} {b : Fin k → ℝ} {x : ℝ} (hx : 0 < x)
    (hex : ∃ i, x ≤ |b i|) :
    stoppedSuccessProb b x = 1 := by
  rcases hex with ⟨i₀, hi₀⟩
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) i₀.2
  let σ : Equiv.Perm (Fin k) := Equiv.swap ⟨0, hk⟩ i₀
  have h1 : stoppedSuccessProbPerm b x σ = 1 := by
    have huniv : {ω : Fin k → Bool | x ≤ |stoppedWalkFinal (b ∘ σ) x ω|} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hw1 : |stoppedWalk (b ∘ σ) x 1 ω| ≥ x := by
        rw [stoppedWalk_succ_of_lt _ _ hk, stoppedWalk_zero, stoppedWalkStep_apply, abs_zero,
          ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hx h).elim, zero_add, Function.comp_apply,
          Equiv.swap_apply_left, abs_mul, abs_boolSign, mul_one]
        exact hi₀
      rw [stoppedWalkFinal_apply, stoppedWalk_eq_of_ge (b ∘ σ) x ω hk hw1]
      exact hw1
    rw [stoppedSuccessProbPerm_apply, huniv, cubeProb_univ]
  exact le_antisymm (stoppedSuccessProb_le_one b x)
    (h1 ▸ stoppedSuccessProbPerm_le_stoppedSuccessProb b x σ)

/-! ### Martingale Orthogonality and Hitting-Probability Lower Bounds -/

private theorem stoppedWalk_prob_ge_of_le_bound {k : ℕ} {b : Fin k → ℝ} {α M c : ℝ}
    (hα : 0 < α) (hb : ∀ i, |b i| ≤ M) (hsum : c * α ^ 2 ≤ ∑ i, b i ^ 2) :
    (c - 1) * α ^ 2 ≤
      cubeProb {ω | α ≤ |stoppedWalkFinal b α ω|} * (c * α ^ 2 + M ^ 2 + 2 * α * M) := by
  set p := cubeProb {ω | α ≤ |stoppedWalkFinal b α ω|}
  let A := stoppedWalkFinal b α
  let B := stoppedRemainder b α
  have hint_AB : ∫ ω, A ω * B ω ∂uniformBoolCubeMeasure (Fin k) = 0 := by
    rw [integral_uniformBoolCubeMeasure, smul_eq_mul]
    have hexp : ∑ ω : Fin k → Bool, A ω * B ω =
        ∑ m : Fin k, ∑ ω : Fin k → Bool,
          (if stoppingTime b α ω ≤ m.1 then A ω * (b m * boolSign (ω m)) else 0) := by
      simp_rw [B, stoppedRemainder_apply, Finset.mul_sum, Finset.sum_filter]
      rw [Finset.sum_comm]
    have hm0 : ∀ m : Fin k, (∑ ω : Fin k → Bool,
        if stoppingTime b α ω ≤ m.1 then A ω * (b m * boolSign (ω m)) else 0) = 0 := by
      intro m
      let φ : (Fin k → Bool) ≃ (Fin k → Bool) :=
        { toFun := fun ω ↦ Function.update ω m (!ω m)
          invFun := fun ω ↦ Function.update ω m (!ω m)
          left_inv := fun ω ↦ by ext j; by_cases hj : j = m <;> simp [hj]
          right_inv := fun ω ↦ by ext j; by_cases hj : j = m <;> simp [hj] }
      have hφ := Equiv.sum_comp φ fun ω ↦
        if stoppingTime b α ω ≤ m.1 then A ω * (b m * boolSign (ω m)) else 0
      have hterm : ∀ ω : Fin k → Bool,
          (if stoppingTime b α (φ ω) ≤ m.1 then A (φ ω) * (b m * boolSign (φ ω m)) else 0) =
            -(if stoppingTime b α ω ≤ m.1 then A ω * (b m * boolSign (ω m)) else 0) := by
        intro ω
        by_cases hle : stoppingTime b α ω ≤ m.1
        · have hpre : ∀ i : Fin k, i.1 < stoppingTime b α ω → ω i = φ ω i := fun i hi ↦ by
            have hne : i ≠ m := fun h ↦ by subst h; omega
            simp [φ, hne]
          have hT : stoppingTime b α (φ ω) = stoppingTime b α ω :=
            stoppingTime_eq_of_prefix_eq b α ω (φ ω) hpre
          have hA : A (φ ω) = A ω := by
            simp only [A, stoppedWalkFinal_eq_sum_lt, hT]
            exact Finset.sum_congr rfl fun i hi ↦ by
              rw [← hpre i (Finset.mem_filter.mp hi).2]
          have hsign : boolSign (φ ω m) = -boolSign (ω m) := by simp [φ]
          simp only [hT, hle, ↓reduceIte, hA, hsign]; ring
        · have hnot : ¬ stoppingTime b α (φ ω) ≤ m.1 := by
            intro hle'
            have hpre' : ∀ i : Fin k, i.1 < stoppingTime b α (φ ω) → φ ω i = ω i := fun i hi ↦ by
              have hne : i ≠ m := fun h ↦ by subst h; omega
              simp [φ, hne]
            have hT' := stoppingTime_eq_of_prefix_eq b α (φ ω) ω hpre'
            omega
          simp [hle, hnot]
      simp only [hterm, Finset.sum_neg_distrib] at hφ; linarith
    change ((2 : ℝ) ^ Fintype.card (Fin k))⁻¹ * ∑ ω, A ω * B ω = 0
    rw [hexp, Finset.sum_congr rfl fun m _ ↦ hm0 m, Finset.sum_const_zero, mul_zero]
  have hint_B2 : ∫ ω, (B ω) ^ 2 ∂uniformBoolCubeMeasure (Fin k) ≤ p * ∑ i, b i ^ 2 := by
    rw [integral_uniformBoolCubeMeasure, smul_eq_mul]
    have hexp : ∀ ω : Fin k → Bool, (B ω) ^ 2 =
        ∑ m₁ : Fin k, ∑ m₂ : Fin k,
          if stoppingTime b α ω ≤ m₁.1 ∧ stoppingTime b α ω ≤ m₂.1 then
            b m₁ * b m₂ * (boolSign (ω m₁) * boolSign (ω m₂))
          else 0 := fun ω ↦ by
      simp only [B, stoppedRemainder_apply, sq, Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
      by_cases h₁ : stoppingTime b α ω ≤ m₁.1 <;> by_cases h₂ : stoppingTime b α ω ≤ m₂.1 <;>
        simp [h₁, h₂]; ring
    have hoff : ∀ m₁ m₂ : Fin k, m₁ ≠ m₂ →
        (∑ ω : Fin k → Bool,
          if stoppingTime b α ω ≤ m₁.1 ∧ stoppingTime b α ω ≤ m₂.1 then
            b m₁ * b m₂ * (boolSign (ω m₁) * boolSign (ω m₂))
          else 0) = 0 := by
      intro m₁ m₂ hne
      let mMax : Fin k := max m₁ m₂
      let φ : (Fin k → Bool) ≃ (Fin k → Bool) :=
        { toFun := fun ω ↦ Function.update ω mMax (!ω mMax)
          invFun := fun ω ↦ Function.update ω mMax (!ω mMax)
          left_inv := fun ω ↦ by ext j; by_cases hj : j = mMax <;> simp [hj]
          right_inv := fun ω ↦ by ext j; by_cases hj : j = mMax <;> simp [hj] }
      have hφ := Equiv.sum_comp φ fun ω ↦
        if stoppingTime b α ω ≤ m₁.1 ∧ stoppingTime b α ω ≤ m₂.1 then
          b m₁ * b m₂ * (boolSign (ω m₁) * boolSign (ω m₂))
        else 0
      have hterm : ∀ ω : Fin k → Bool,
          (if stoppingTime b α (φ ω) ≤ m₁.1 ∧ stoppingTime b α (φ ω) ≤ m₂.1 then
            b m₁ * b m₂ * (boolSign (φ ω m₁) * boolSign (φ ω m₂))
          else 0) =
          -(if stoppingTime b α ω ≤ m₁.1 ∧ stoppingTime b α ω ≤ m₂.1 then
            b m₁ * b m₂ * (boolSign (ω m₁) * boolSign (ω m₂))
          else 0) := by
        intro ω
        have hT_inv : ∀ u : Fin k → Bool,
            stoppingTime b α u ≤ m₁.1 ∧ stoppingTime b α u ≤ m₂.1 →
              stoppingTime b α (φ u) = stoppingTime b α u := by
          intro u ⟨hu₁, hu₂⟩
          refine stoppingTime_eq_of_prefix_eq b α u (φ u) fun j hj ↦ ?_
          have him : j ≠ mMax := by
            intro heq
            have hjmax : j.1 = mMax.1 := congrArg Fin.val heq
            by_cases hle12 : m₁ ≤ m₂
            · have hm : mMax.1 = m₂.1 := congrArg Fin.val (max_eq_right hle12)
              omega
            · have hm : mMax.1 = m₁.1 := congrArg Fin.val (max_eq_left (le_of_not_ge hle12))
              omega
          simp [φ, him]
        by_cases hle : stoppingTime b α ω ≤ m₁.1 ∧ stoppingTime b α ω ≤ m₂.1
        · have hT := hT_inv ω hle
          have hsign : boolSign (φ ω m₁) * boolSign (φ ω m₂) =
              -(boolSign (ω m₁) * boolSign (ω m₂)) := by
            rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
            · have hm₂ : mMax = m₂ := max_eq_right hlt.le
              have hm₁ : m₁ ≠ mMax := by rw [hm₂]; exact hlt.ne
              have h₁ : φ ω m₁ = ω m₁ := Function.update_of_ne hm₁ (!ω mMax) ω
              have h₂ : φ ω m₂ = !ω m₂ := by
                change Function.update ω mMax (!ω mMax) m₂ = !ω m₂
                rw [hm₂, Function.update_self]
              rw [h₁, h₂, boolSign_not]; ring
            · exact (hne rfl).elim
            · have hm₁ : mMax = m₁ := max_eq_left hgt.le
              have hm₂ : m₂ ≠ mMax := by rw [hm₁]; exact hgt.ne
              have h₁ : φ ω m₁ = !ω m₁ := by
                change Function.update ω mMax (!ω mMax) m₁ = !ω m₁
                rw [hm₁, Function.update_self]
              have h₂ : φ ω m₂ = ω m₂ := Function.update_of_ne hm₂ (!ω mMax) ω
              rw [h₁, h₂, boolSign_not]; ring
          simp only [hT, hle, and_self, ↓reduceIte, hsign]; ring
        · have hnot : ¬(stoppingTime b α (φ ω) ≤ m₁.1 ∧ stoppingTime b α (φ ω) ≤ m₂.1) := by
            intro hle'
            have hT' := hT_inv (φ ω) hle'
            have hinv : φ (φ ω) = ω := φ.left_inv ω
            rw [hinv] at hT'
            exact hle ⟨by omega, by omega⟩
          simp [hle, hnot]
      simp only [hterm, Finset.sum_neg_distrib] at hφ; linarith
    change ((2 : ℝ) ^ Fintype.card (Fin k))⁻¹ * ∑ ω, (B ω) ^ 2 ≤ p * ∑ i, b i ^ 2
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hrow : ∀ m₁ ∈ (Finset.univ : Finset (Fin k)),
        (∑ ω : Fin k → Bool, ∑ m₂ : Fin k,
          if stoppingTime b α ω ≤ m₁.1 ∧ stoppingTime b α ω ≤ m₂.1 then
            b m₁ * b m₂ * (boolSign (ω m₁) * boolSign (ω m₂))
          else 0) =
        b m₁ ^ 2 * ∑ ω : Fin k → Bool,
          {ω : Fin k → Bool | stoppingTime b α ω ≤ m₁.1}.indicator 1 ω := by
      intro m₁ _; rw [Finset.sum_comm]
      have hcol : ∀ m₂ ∈ (Finset.univ : Finset (Fin k)),
          (∑ ω : Fin k → Bool,
            if stoppingTime b α ω ≤ m₁.1 ∧ stoppingTime b α ω ≤ m₂.1 then
              b m₁ * b m₂ * (boolSign (ω m₁) * boolSign (ω m₂))
            else 0) =
          if m₁ = m₂ then
            b m₁ ^ 2 * ∑ ω : Fin k → Bool,
              {ω : Fin k → Bool | stoppingTime b α ω ≤ m₁.1}.indicator 1 ω
          else 0 := by
        intro m₂ _
        by_cases hm : m₁ = m₂
        · subst hm; simp only [↓reduceIte, and_self, boolSign_mul_self, mul_one, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          by_cases hle : stoppingTime b α ω ≤ m₁.1 <;> simp [Set.indicator, hle, sq]
        · simp [hm, hoff m₁ m₂ hm]
      rw [Finset.sum_congr rfl hcol]; simp
    rw [Finset.sum_congr rfl hrow, Finset.mul_sum]
    have hterm_le : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        ((2 : ℝ) ^ Fintype.card (Fin k))⁻¹ *
          (b i ^ 2 * ∑ ω : Fin k → Bool,
            {ω : Fin k → Bool | stoppingTime b α ω ≤ i.1}.indicator 1 ω) ≤
          p * b i ^ 2 := by
      intro i _
      have heq_prob : ((2 : ℝ) ^ Fintype.card (Fin k))⁻¹ *
          (b i ^ 2 * ∑ ω : Fin k → Bool,
            {ω : Fin k → Bool | stoppingTime b α ω ≤ i.1}.indicator 1 ω) =
          cubeProb {ω | stoppingTime b α ω ≤ i.1} * b i ^ 2 := by
        rw [cubeProb_eq_sum_indicator]; ring
      rw [heq_prob]
      refine mul_le_mul_of_nonneg_right (cubeProb_mono fun ω hω ↦ ?_) (sq_nonneg _)
      exact ge_of_stoppingTime_lt b α ω (lt_of_le_of_lt hω i.2)
    calc
      ∑ i : Fin k, ((2 : ℝ) ^ Fintype.card (Fin k))⁻¹ *
          (b i ^ 2 * ∑ ω, {ω | stoppingTime b α ω ≤ i.1}.indicator 1 ω)
          ≤ ∑ i : Fin k, p * b i ^ 2 := Finset.sum_le_sum hterm_le
      _ = p * ∑ i : Fin k, b i ^ 2 := (Finset.mul_sum _ _ _).symm
  have hint_sum : ∑ i, b i ^ 2 =
      ∫ ω, (A ω) ^ 2 ∂uniformBoolCubeMeasure (Fin k) +
        ∫ ω, (B ω) ^ 2 ∂uniformBoolCubeMeasure (Fin k) := by
    rw [← integral_sq_cubeRademacherSum b]
    have hpt : (fun ω ↦ (cubeRademacherSum b ω) ^ 2) =
        fun ω ↦ ((A ω) ^ 2 + (B ω) ^ 2) + 2 * (A ω * B ω) := by
      ext ω; rw [← stoppedWalkFinal_add_stoppedRemainder b α ω]; ring
    rw [hpt, integral_add (Integrable.of_finite) (Integrable.of_finite),
      integral_add (Integrable.of_finite) (Integrable.of_finite),
      integral_const_mul, hint_AB, mul_zero, add_zero]
  have hint_A2_le : ∫ ω, (A ω) ^ 2 ∂uniformBoolCubeMeasure (Fin k) ≤
      (1 - p) * α ^ 2 + p * (α + M) ^ 2 := by
    let E : Set (Fin k → Bool) := {ω | α ≤ |A ω|}
    have hpt : ∀ ω : Fin k → Bool, (A ω) ^ 2 ≤
        α ^ 2 + ((α + M) ^ 2 - α ^ 2) * E.indicator 1 ω := by
      intro ω
      by_cases hE : ω ∈ E
      · rw [Set.indicator_of_mem hE, Pi.one_apply, mul_one]
        have habs : |A ω| ≤ α + M := abs_stoppedWalkFinal_le_add_of_le hα hb ω hE
        have hsq : |A ω| ^ 2 ≤ (α + M) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
        rw [sq_abs] at hsq; linarith
      · rw [Set.indicator_of_notMem hE, mul_zero, add_zero]
        have hlt : |A ω| < α := not_le.mp hE
        have hsq : |A ω| ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
        rwa [sq_abs] at hsq
    calc
      ∫ ω, (A ω) ^ 2 ∂uniformBoolCubeMeasure (Fin k)
          ≤ ∫ ω, (α ^ 2 + ((α + M) ^ 2 - α ^ 2) * E.indicator 1 ω)
              ∂uniformBoolCubeMeasure (Fin k) :=
          integral_mono (Integrable.of_finite) (Integrable.of_finite) hpt
      _ = α ^ 2 + ((α + M) ^ 2 - α ^ 2) * p := by
          rw [integral_add (integrable_const _) (Integrable.of_finite), integral_const,
            probReal_univ, one_smul, integral_const_mul, integral_indicator_eq_cubeProb]
      _ = (1 - p) * α ^ 2 + p * (α + M) ^ 2 := by ring
  have hp_le1 : p ≤ 1 := cubeProb_le_one _
  have hlow : (1 - p) * (c * α ^ 2) ≤ ∫ ω, (A ω) ^ 2 ∂uniformBoolCubeMeasure (Fin k) :=
    (mul_le_mul_of_nonneg_left hsum (by linarith)).trans (by linarith)
  have hcomb : (1 - p) * (c * α ^ 2) ≤ (1 - p) * α ^ 2 + p * (α + M) ^ 2 :=
    le_trans hlow hint_A2_le
  have hid : p * (c * α ^ 2 + M ^ 2 + 2 * α * M) - (c - 1) * α ^ 2 =
      ((1 - p) * α ^ 2 + p * (α + M) ^ 2) - (1 - p) * (c * α ^ 2) := by ring
  linarith

/-- Hitting-probability lower bound: if `b i > 0` for all `i`, `c > 1`, `α > 0`, and
`∑ i, b i ^ 2 ≥ c * α ^ 2`, then `stoppedSuccessProb b α ≥ (c - 1) / (c + 3)`. -/
theorem lemma_hittingprob {k : ℕ} {b : Fin k → ℝ} {c α : ℝ}
    (hb : ∀ i, 0 < b i) (hc : 1 < c) (hα : 0 < α) (hsum : c * α ^ 2 ≤ ∑ i, b i ^ 2) :
    (c - 1) / (c + 3) ≤ stoppedSuccessProb b α := by
  by_cases hex : ∃ i, α ≤ b i
  · rcases hex with ⟨i₀, hi₀⟩
    rw [stoppedSuccessProb_eq_one_of_exists_ge hα ⟨i₀, hi₀.trans (le_abs_self _)⟩,
      div_le_one (by linarith)]
    linarith
  · push Not at hex
    have hle : ∀ i, |b i| ≤ α := fun i ↦ by rw [abs_of_pos (hb i)]; exact (hex i).le
    have hmain := stoppedWalk_prob_ge_of_le_bound hα hle hsum
    have hp_id : cubeProb {ω | α ≤ |stoppedWalkFinal b α ω|} ≤ stoppedSuccessProb b α := by
      have h := stoppedSuccessProbPerm_le_stoppedSuccessProb b α 1
      rwa [stoppedSuccessProbPerm_apply, Equiv.Perm.coe_one, Function.comp_id] at h
    have hrew : c * α ^ 2 + α ^ 2 + 2 * α * α = (c + 3) * α ^ 2 := by ring
    rw [hrew] at hmain
    have h1 : (c - 1) * α ^ 2 ≤ stoppedSuccessProb b α * ((c + 3) * α ^ 2) :=
      hmain.trans (mul_le_mul_of_nonneg_right hp_id (by positivity))
    rw [div_le_iff₀ (by linarith : 0 < c + 3)]
    have hfac : (c - 1) * α ^ 2 ≤ (stoppedSuccessProb b α * (c + 3)) * α ^ 2 := by linarith
    exact le_of_mul_le_mul_right hfac (sq_pos_of_pos hα)

/-- Refined hitting-probability lower bound under the step-size gap condition
`b i ∈ (0, η α] ∪ [α, ∞)` with `η ∈ (0, 1)`: if `c > 1`, `α > 0`, and
`∑ i, b i ^ 2 ≥ c * α ^ 2`, then `stoppedSuccessProb b α ≥ (c - 1) / (c + η ^ 2 + 2 * η)`. -/
theorem lemma_hittingprob_gap {k : ℕ} {b : Fin k → ℝ} {c α η : ℝ}
    (hc : 1 < c) (hα : 0 < α) (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    (hgap : ∀ i, b i ∈ Set.Ioc 0 (η * α) ∪ Set.Ici α)
    (hsum : c * α ^ 2 ≤ ∑ i, b i ^ 2) :
    (c - 1) / (c + η ^ 2 + 2 * η) ≤ stoppedSuccessProb b α := by
  rcases hη with ⟨hη0, _hη1⟩
  have hden : 0 < c + η ^ 2 + 2 * η := by positivity
  by_cases hex : ∃ i, α ≤ |b i|
  · rw [stoppedSuccessProb_eq_one_of_exists_ge hα hex, div_le_one hden]
    nlinarith [sq_nonneg η, _hη1]
  · push Not at hex
    have hle : ∀ i, |b i| ≤ η * α := fun i ↦ by
      rcases hgap i with ⟨hb0, hleη⟩ | hgeα
      · rwa [abs_of_pos hb0]
      · exact False.elim (not_le_of_gt ((le_abs_self (b i)).trans_lt (hex i)) hgeα)
    have hmain := stoppedWalk_prob_ge_of_le_bound hα hle hsum
    have hp_id : cubeProb {ω | α ≤ |stoppedWalkFinal b α ω|} ≤ stoppedSuccessProb b α := by
      have h := stoppedSuccessProbPerm_le_stoppedSuccessProb b α 1
      rwa [stoppedSuccessProbPerm_apply, Equiv.Perm.coe_one, Function.comp_id] at h
    have hrew : c * α ^ 2 + (η * α) ^ 2 + 2 * α * (η * α) =
        (c + η ^ 2 + 2 * η) * α ^ 2 := by ring
    rw [hrew] at hmain
    have h1 : (c - 1) * α ^ 2 ≤ stoppedSuccessProb b α * ((c + η ^ 2 + 2 * η) * α ^ 2) :=
      hmain.trans (mul_le_mul_of_nonneg_right hp_id (by positivity))
    rw [div_le_iff₀ hden]
    have hfac : (c - 1) * α ^ 2 ≤ (stoppedSuccessProb b α * (c + η ^ 2 + 2 * η)) * α ^ 2 := by
      linarith
    exact le_of_mul_le_mul_right hfac (sq_pos_of_pos hα)

/-! ### Stopped-Block Sign-Flip Involution and Multi-Block Packaging -/

private noncomputable def flipStoppedPrefixFun {k : ℕ} (b : Fin k → ℝ) (α : ℝ)
    (ω : Fin k → Bool) : Fin k → Bool :=
  fun j ↦ if j.1 < stoppingTime b α ω then !ω j else ω j

private theorem stoppedWalk_flipStoppedPrefixFun {k : ℕ} (b : Fin k → ℝ) (α : ℝ)
    (ω : Fin k → Bool) :
    ∀ {m : ℕ}, m ≤ stoppingTime b α ω →
      stoppedWalk b α m (flipStoppedPrefixFun b α ω) = -stoppedWalk b α m ω
  | 0, _ => by simp
  | m + 1, hm => by
      have hm_lt_T : m < stoppingTime b α ω := by omega
      have hm_lt_k : m < k := lt_of_lt_of_le hm_lt_T (stoppingTime_le b α ω)
      have ih := stoppedWalk_flipStoppedPrefixFun b α ω hm_lt_T.le
      have hlt : |stoppedWalk b α m ω| < α := abs_stoppedWalk_lt_of_lt b α ω hm_lt_T
      have hlt' : |stoppedWalk b α m (flipStoppedPrefixFun b α ω)| < α := by
        rwa [ih, abs_neg]
      rw [stoppedWalk_succ_of_lt b α hm_lt_k, stoppedWalk_succ_of_lt b α hm_lt_k,
        stoppedWalkStep_apply, stoppedWalkStep_apply,
        ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hlt' h).elim,
        ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hlt h).elim, ih]
      have hflip : flipStoppedPrefixFun b α ω ⟨m, hm_lt_k⟩ = !ω ⟨m, hm_lt_k⟩ := by
        simp [flipStoppedPrefixFun, hm_lt_T]
      rw [hflip, boolSign_not]; ring

private theorem stoppingTime_flipStoppedPrefixFun {k : ℕ} (b : Fin k → ℝ) (α : ℝ)
    (ω : Fin k → Bool) :
    stoppingTime b α (flipStoppedPrefixFun b α ω) = stoppingTime b α ω := by
  apply le_antisymm
  · rcases stoppingTime_eq_or_ge b α ω with hT | hT
    · exact (stoppingTime_le b α _).trans_eq hT.symm
    · exact stoppingTime_le_of_ge b α _ (stoppingTime_le b α ω)
        (by rw [stoppedWalk_flipStoppedPrefixFun b α ω le_rfl, abs_neg]; exact hT)
  · by_contra hlt; push Not at hlt
    have hlt2 : |stoppedWalk b α (stoppingTime b α (flipStoppedPrefixFun b α ω))
        (flipStoppedPrefixFun b α ω)| < α := by
      rw [stoppedWalk_flipStoppedPrefixFun b α ω hlt.le, abs_neg]
      exact abs_stoppedWalk_lt_of_lt b α ω hlt
    rcases stoppingTime_eq_or_ge b α (flipStoppedPrefixFun b α ω) with heq | hge
    · have := stoppingTime_le b α ω; omega
    · linarith

/-- Sign-flip involution on `Fin k → Bool` negating the coordinates `j < stoppingTime b α ω`. -/
noncomputable def flipStoppedPrefix {k : ℕ} (b : Fin k → ℝ) (α : ℝ) :
    (Fin k → Bool) ≃ (Fin k → Bool) where
  toFun := flipStoppedPrefixFun b α
  invFun := flipStoppedPrefixFun b α
  left_inv ω := by
    ext j
    change (if j.1 < stoppingTime b α (flipStoppedPrefixFun b α ω) then
      !(flipStoppedPrefixFun b α ω j) else flipStoppedPrefixFun b α ω j) = ω j
    rw [stoppingTime_flipStoppedPrefixFun]
    dsimp [flipStoppedPrefixFun]; split_ifs <;> simp
  right_inv ω := by
    ext j
    change (if j.1 < stoppingTime b α (flipStoppedPrefixFun b α ω) then
      !(flipStoppedPrefixFun b α ω j) else flipStoppedPrefixFun b α ω j) = ω j
    rw [stoppingTime_flipStoppedPrefixFun]
    dsimp [flipStoppedPrefixFun]; split_ifs <;> simp

/-- `flipStoppedPrefix` is self-inverse as an equivalence. -/
@[simp]
theorem flipStoppedPrefix_symm {k : ℕ} (b : Fin k → ℝ) (α : ℝ) :
    (flipStoppedPrefix b α).symm = flipStoppedPrefix b α := by exact rfl

/-- Coordinate evaluation of `flipStoppedPrefix`. -/
@[simp, grind =]
theorem flipStoppedPrefix_apply {k : ℕ} (b : Fin k → ℝ) (α : ℝ) (ω : Fin k → Bool) (j : Fin k) :
    flipStoppedPrefix b α ω j = if j.1 < stoppingTime b α ω then !ω j else ω j := by exact rfl

/-- `flipStoppedPrefix` is an involution. -/
@[simp]
theorem flipStoppedPrefix_involutive {k : ℕ} (b : Fin k → ℝ) (α : ℝ) (ω : Fin k → Bool) :
    flipStoppedPrefix b α (flipStoppedPrefix b α ω) = ω :=
  (flipStoppedPrefix b α).left_inv ω

/-- `flipStoppedPrefix` preserves `uniformBoolCubeMeasure (Fin k)`. -/
theorem measurePreserving_flipStoppedPrefix {k : ℕ} (b : Fin k → ℝ) (α : ℝ) :
    MeasurePreserving (flipStoppedPrefix b α)
      (uniformBoolCubeMeasure (Fin k)) (uniformBoolCubeMeasure (Fin k)) :=
  measurePreserving_uniformBoolCubeMeasure_equiv (flipStoppedPrefix b α)

/-- `stoppingTime` is invariant under `flipStoppedPrefix`. -/
@[simp]
theorem stoppingTime_flipStoppedPrefix {k : ℕ} (b : Fin k → ℝ) (α : ℝ) (ω : Fin k → Bool) :
    stoppingTime b α (flipStoppedPrefix b α ω) = stoppingTime b α ω :=
  stoppingTime_flipStoppedPrefixFun b α ω

/-- `flipStoppedPrefix` negates `stoppedWalkFinal`. -/
theorem stoppedWalkFinal_flipStoppedPrefix {k : ℕ} (b : Fin k → ℝ) (α : ℝ)
    (ω : Fin k → Bool) :
    stoppedWalkFinal b α (flipStoppedPrefix b α ω) = -stoppedWalkFinal b α ω := by
  rw [stoppedWalkFinal_eq_at_stoppingTime, stoppedWalkFinal_eq_at_stoppingTime,
    stoppingTime_flipStoppedPrefix]
  exact stoppedWalk_flipStoppedPrefixFun b α ω le_rfl

/-- `|stoppedWalkFinal|` is invariant under `flipStoppedPrefix`. -/
theorem abs_stoppedWalkFinal_flipStoppedPrefix {k : ℕ} (b : Fin k → ℝ) (α : ℝ)
    (ω : Fin k → Bool) :
    |stoppedWalkFinal b α (flipStoppedPrefix b α ω)| = |stoppedWalkFinal b α ω| := by
  rw [stoppedWalkFinal_flipStoppedPrefix, abs_neg]

/-- `stoppedRemainder` is invariant under `flipStoppedPrefix`. -/
theorem stoppedRemainder_flipStoppedPrefix {k : ℕ} (b : Fin k → ℝ) (α : ℝ)
    (ω : Fin k → Bool) :
    stoppedRemainder b α (flipStoppedPrefix b α ω) = stoppedRemainder b α ω := by
  simp only [stoppedRemainder_apply, stoppingTime_flipStoppedPrefix]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hnot : ¬ j.1 < stoppingTime b α ω := not_lt.mpr (Finset.mem_filter.mp hj).2
  rw [flipStoppedPrefix_apply, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]

/-- Canonical equivalence `Fin s.card ≃ s` for any finite subset `s : Finset ι`. -/
noncomputable def blockEquiv {ι : Type*} (s : Finset ι) : Fin s.card ≃ s :=
  (finCongr (Fintype.card_coe s).symm).trans (Fintype.equivFin s).symm

/-- Weight vector of a block `s : Finset ι` in canonical `Fin s.card` coordinates. -/
noncomputable def blockWeights {ι : Type*} (a : ι → ℝ) (s : Finset ι) :
    Fin s.card → ℝ :=
  fun j ↦ a (blockEquiv s j)

/-- Unapplied definitional equality for `blockWeights`. -/
theorem blockWeights_def {ι : Type*} (a : ι → ℝ) (s : Finset ι) :
    blockWeights a s = fun j ↦ a (blockEquiv s j) := by exact rfl

/-- Coordinate evaluation of `blockWeights`. -/
@[simp, grind =]
theorem blockWeights_apply {ι : Type*} (a : ι → ℝ) (s : Finset ι)
    (j : Fin s.card) :
    blockWeights a s j = a (blockEquiv s j) := by exact rfl

/-- Sum of squares of `blockWeights a s` equals `∑ i ∈ s, a i ^ 2`. -/
theorem sum_sq_blockWeights {ι : Type*} (a : ι → ℝ) (s : Finset ι) :
    ∑ j : Fin s.card, (blockWeights a s j) ^ 2 = ∑ i ∈ s, a i ^ 2 := by
  have h : ∑ j : Fin s.card, (blockWeights a s j) ^ 2 = ∑ x : s, (a x) ^ 2 :=
    Equiv.sum_comp (blockEquiv s) fun x : s ↦ (a x) ^ 2
  rw [h]; simpa using Finset.sum_attach s fun i ↦ a i ^ 2

/-- Ordering equivalence `Fin s.card ≃ s` combining `optimalPerm` and `blockEquiv`. -/
noncomputable def blockOrderEquiv {ι : Type*} (a : ι → ℝ) (s : Finset ι)
    (α : ℝ) : Fin s.card ≃ s :=
  (optimalPerm (blockWeights a s) α).trans (blockEquiv s)

/-- Definitional equality for `blockOrderEquiv`. -/
theorem blockOrderEquiv_def {ι : Type*} (a : ι → ℝ) (s : Finset ι) (α : ℝ) :
    blockOrderEquiv a s α = (optimalPerm (blockWeights a s) α).trans (blockEquiv s) := by exact rfl

/-- Coordinate evaluation of `blockOrderEquiv`. -/
@[simp, grind =]
theorem blockOrderEquiv_apply {ι : Type*} (a : ι → ℝ) (s : Finset ι) (α : ℝ)
    (j : Fin s.card) :
    blockOrderEquiv a s α j = blockEquiv s (optimalPerm (blockWeights a s) α j) := by exact rfl

/-- Optimal stopped-walk value `r(s; α)` of block `s : Finset ι` evaluated on `ω : ι → Bool`. -/
noncomputable def blockStoppedR {ι : Type*} (a : ι → ℝ) (s : Finset ι)
    (α : ℝ) (ω : ι → Bool) : ℝ :=
  stoppedWalkFinal (blockWeights a s ∘ optimalPerm (blockWeights a s) α) α
    (fun j ↦ ω (blockOrderEquiv a s α j))

/-- Unapplied definitional equality for `blockStoppedR`. -/
theorem blockStoppedR_def {ι : Type*} (a : ι → ℝ) (s : Finset ι) (α : ℝ) :
    blockStoppedR a s α =
      fun ω ↦ stoppedWalkFinal (blockWeights a s ∘ optimalPerm (blockWeights a s) α) α
        (fun j ↦ ω (blockOrderEquiv a s α j)) := by exact rfl

/-- Evaluation formula for `blockStoppedR`. -/
@[simp, grind =]
theorem blockStoppedR_apply {ι : Type*} (a : ι → ℝ) (s : Finset ι) (α : ℝ)
    (ω : ι → Bool) :
    blockStoppedR a s α ω =
      stoppedWalkFinal (blockWeights a s ∘ optimalPerm (blockWeights a s) α) α
        (fun j ↦ ω (blockOrderEquiv a s α j)) := by exact rfl

/-- Post-stopping remainder on block `s : Finset ι` evaluated on `ω : ι → Bool`. -/
noncomputable def blockStoppedRem {ι : Type*} (a : ι → ℝ) (s : Finset ι)
    (α : ℝ) (ω : ι → Bool) : ℝ :=
  stoppedRemainder (blockWeights a s ∘ optimalPerm (blockWeights a s) α) α
    (fun j ↦ ω (blockOrderEquiv a s α j))

/-- Unapplied definitional equality for `blockStoppedRem`. -/
theorem blockStoppedRem_def {ι : Type*} (a : ι → ℝ) (s : Finset ι) (α : ℝ) :
    blockStoppedRem a s α =
      fun ω ↦ stoppedRemainder (blockWeights a s ∘ optimalPerm (blockWeights a s) α) α
        (fun j ↦ ω (blockOrderEquiv a s α j)) := by exact rfl

/-- Evaluation formula for `blockStoppedRem`. -/
@[simp, grind =]
theorem blockStoppedRem_apply {ι : Type*} (a : ι → ℝ) (s : Finset ι) (α : ℝ)
    (ω : ι → Bool) :
    blockStoppedRem a s α ω =
      stoppedRemainder (blockWeights a s ∘ optimalPerm (blockWeights a s) α) α
        (fun j ↦ ω (blockOrderEquiv a s α j)) := by exact rfl

/-- Success event `{ω | α ≤ |blockStoppedR a s α ω|}` of block `s` at threshold `α`. -/
def blockSuccessEvent {ι : Type*} (a : ι → ℝ) (s : Finset ι) (α : ℝ) :
    Set (ι → Bool) :=
  {ω | α ≤ |blockStoppedR a s α ω|}

/-- Definitional equality for `blockSuccessEvent`. -/
theorem blockSuccessEvent_def {ι : Type*} (a : ι → ℝ) (s : Finset ι) (α : ℝ) :
    blockSuccessEvent a s α = {ω | α ≤ |blockStoppedR a s α ω|} := by exact rfl

/-- Membership characterization for `blockSuccessEvent`. -/
@[simp, grind =]
theorem mem_blockSuccessEvent {ι : Type*} {a : ι → ℝ} {s : Finset ι} {α : ℝ}
    {ω : ι → Bool} :
    ω ∈ blockSuccessEvent a s α ↔ α ≤ |blockStoppedR a s α ω| := Iff.rfl

/-- Exact block sum decomposition `blockStoppedR + blockStoppedRem = ∑ i ∈ s, a i * boolSign (ω i)`.
-/
theorem blockStoppedR_add_rem {ι : Type*} (a : ι → ℝ) (s : Finset ι) (α : ℝ)
    (ω : ι → Bool) :
    blockStoppedR a s α ω + blockStoppedRem a s α ω =
      ∑ i ∈ s, a i * boolSign (ω i) := by
  have h := stoppedWalkFinal_add_stoppedRemainder
    (blockWeights a s ∘ optimalPerm (blockWeights a s) α) α (fun j ↦ ω (blockOrderEquiv a s α j))
  calc
    blockStoppedR a s α ω + blockStoppedRem a s α ω
        = cubeRademacherSum (blockWeights a s ∘ optimalPerm (blockWeights a s) α)
            (fun j ↦ ω (blockOrderEquiv a s α j)) := h
    _ = ∑ j : Fin s.card, a (blockOrderEquiv a s α j) * boolSign (ω (blockOrderEquiv a s α j)) := by
        rw [cubeRademacherSum_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ rfl
    _ = ∑ x : s, a x * boolSign (ω x) :=
        Equiv.sum_comp (blockOrderEquiv a s α) fun x : s ↦ a x * boolSign (ω x)
    _ = ∑ i ∈ s, a i * boolSign (ω i) := by
        simpa using Finset.sum_attach s fun i ↦ a i * boolSign (ω i)

/-- Overshoot bound on `blockStoppedR`: if `0 < α` and `|a i| ≤ M` for all `i ∈ s`, then
`|blockStoppedR a s α ω| ≤ α + M` whenever `α ≤ |blockStoppedR a s α ω|`. -/
theorem abs_blockStoppedR_le_add_of_le {ι : Type*} {a : ι → ℝ} {s : Finset ι}
    {α M : ℝ} (hα : 0 < α) (ha : ∀ i ∈ s, |a i| ≤ M) (ω : ι → Bool)
    (h : α ≤ |blockStoppedR a s α ω|) :
    |blockStoppedR a s α ω| ≤ α + M := by
  refine abs_stoppedWalkFinal_le_add_of_le hα (fun j ↦ ?_) _ h
  exact ha _ (blockOrderEquiv a s α j).2

/-- The hypercube probability of `blockSuccessEvent a s α` equals
`stoppedSuccessProb (blockWeights a s) α`. -/
theorem cubeProb_blockSuccessEvent {ι : Type*} [Fintype ι] (a : ι → ℝ) (s : Finset ι) (α : ℝ) :
    cubeProb (blockSuccessEvent a s α) = stoppedSuccessProb (blockWeights a s) α := by
  let eOrd : Fin s.card ≃ s := blockOrderEquiv a s α
  let Φ : (Fin s.card → Bool) ≃ (s → Bool) := Equiv.arrowCongr eOrd (Equiv.refl Bool)
  have hcard : Fintype.card (Fin s.card) = Fintype.card s := by simp
  rw [stoppedSuccessProb_apply, ← cubeProb_preimage_equiv hcard.symm Φ.symm,
    ← cubeProb_restrict_finset s]
  rfl

/-- Block specialization of `lemma_hittingprob` on `s : Finset ι`. -/
theorem lemma_hittingprob_block {ι : Type*} [Fintype ι] {a : ι → ℝ} {s : Finset ι} {c α : ℝ}
    (ha : ∀ i ∈ s, 0 < a i) (hc : 1 < c) (hα : 0 < α) (hsum : c * α ^ 2 ≤ ∑ i ∈ s, a i ^ 2) :
    (c - 1) / (c + 3) ≤ cubeProb (blockSuccessEvent a s α) := by
  rw [cubeProb_blockSuccessEvent]
  refine lemma_hittingprob (fun j ↦ ha _ (blockEquiv s j).2) hc hα ?_
  rwa [sum_sq_blockWeights]

/-- Block specialization of `lemma_hittingprob_gap` on `s : Finset ι`. -/
theorem lemma_hittingprob_gap_block {ι : Type*} [Fintype ι] {a : ι → ℝ} {s : Finset ι}
    {c α η : ℝ} (hc : 1 < c) (hα : 0 < α) (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    (hgap : ∀ i ∈ s, a i ∈ Set.Ioc 0 (η * α) ∪ Set.Ici α)
    (hsum : c * α ^ 2 ≤ ∑ i ∈ s, a i ^ 2) :
    (c - 1) / (c + η ^ 2 + 2 * η) ≤ cubeProb (blockSuccessEvent a s α) := by
  rw [cubeProb_blockSuccessEvent]
  refine lemma_hittingprob_gap hc hα hη (fun j ↦ hgap _ (blockEquiv s j).2) ?_
  rwa [sum_sq_blockWeights]

private noncomputable def disjointBlocksCubeEquiv {ι κ : Type*} [Fintype κ]
    [DecidableEq ι] {S : κ → Finset ι}
    (hdisj : Pairwise fun r₁ r₂ ↦ Disjoint (S r₁) (S r₂)) :
    (ι → Bool) ≃
      (∀ r : κ, S r → Bool) × ({i : ι // i ∉ Finset.univ.biUnion S} → Bool) := by
  let U : Finset ι := Finset.univ.biUnion S
  have hmemU : ∀ r : κ, ∀ x : S r, (x : ι) ∈ U := fun r x ↦
    Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, x.2⟩
  let eSigma : (Σ r : κ, S r) ≃ U :=
    Equiv.ofBijective (fun p ↦ ⟨p.2.1, hmemU p.1 p.2⟩) ⟨fun p₁ p₂ heq ↦ by
      rcases p₁ with ⟨r₁, i₁, hi₁⟩; rcases p₂ with ⟨r₂, i₂, hi₂⟩
      have hi : i₁ = i₂ := congrArg Subtype.val heq
      subst hi
      have hr : r₁ = r₂ := by
        by_contra hne; exact Finset.disjoint_left.mp (hdisj hne) hi₁ hi₂
      subst hr; rfl, fun ⟨i, hi⟩ ↦ by
      rcases Finset.mem_biUnion.mp hi with ⟨r, _, hir⟩
      exact ⟨⟨r, ⟨i, hir⟩⟩, rfl⟩⟩
  let eU : (U → Bool) ≃ (∀ r : κ, S r → Bool) :=
    (Equiv.arrowCongr eSigma.symm (Equiv.refl Bool)).trans (Equiv.piCurry fun _ _ ↦ Bool)
  exact (Equiv.piEquivPiSubtypeProd (fun i ↦ i ∈ U) (fun _ ↦ Bool)).trans
    (Equiv.prodCongr eU (Equiv.refl _))

/-- Product-measure formula for arbitrary block-local events on pairwise disjoint blocks. -/
theorem cubeProb_iInter_disjoint_blocks {ι κ : Type*} [Fintype ι] [Fintype κ]
    {S : κ → Finset ι} (hdisj : Pairwise fun r₁ r₂ ↦ Disjoint (S r₁) (S r₂))
    (E : ∀ r : κ, Set (S r → Bool)) :
    cubeProb {ω : ι → Bool | ∀ r : κ, (fun x : S r ↦ ω x) ∈ E r} =
      ∏ r : κ, cubeProb (E r) := by
  classical
  let eAll := disjointBlocksCubeEquiv hdisj
  have hsum_ind : ∑ ω : ι → Bool,
      {ω : ι → Bool | ∀ r : κ, (fun x : S r ↦ ω x) ∈ E r}.indicator 1 ω =
      ((2 : ℝ) ^ Fintype.card {i : ι // i ∉ Finset.univ.biUnion S}) *
        ∏ r : κ, ∑ u : S r → Bool, (E r).indicator (1 : (S r → Bool) → ℝ) u := by
    rw [← Equiv.sum_comp eAll.symm, Fintype.sum_prod_type_right]
    have hconst : ∀ v : {i : ι // i ∉ Finset.univ.biUnion S} → Bool,
        (∑ u : ∀ r : κ, S r → Bool,
          {ω : ι → Bool | ∀ r : κ, (fun x : S r ↦ ω x) ∈ E r}.indicator 1 (eAll.symm (u, v))) =
        ∏ r : κ, ∑ u : S r → Bool, (E r).indicator (1 : (S r → Bool) → ℝ) u := by
      intro v
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hproj : ∀ r : κ, (fun x : S r ↦ eAll.symm (u, v) x) = u r := fun r ↦ by
        ext ⟨i, hi⟩
        have h1 : (eAll (eAll.symm (u, v))).1 = u := congrArg Prod.fst (eAll.right_inv (u, v))
        exact congrFun (congrFun h1 r) ⟨i, hi⟩
      by_cases hall : ∀ r : κ, u r ∈ E r
      · have hmem : eAll.symm (u, v) ∈ {ω : ι → Bool | ∀ r : κ, (fun x : S r ↦ ω x) ∈ E r} := by
          intro r; rw [hproj r]; exact hall r
        rw [Set.indicator_of_mem hmem, Pi.one_apply,
          Finset.prod_eq_one fun r _ ↦ by rw [Set.indicator_of_mem (hall r)]; rfl]
      · push Not at hall; rcases hall with ⟨r₀, hr₀⟩
        have hnot : eAll.symm (u, v) ∉ {ω : ι → Bool | ∀ r : κ, (fun x : S r ↦ ω x) ∈ E r} := by
          intro hmem; exact hr₀ (hproj r₀ ▸ hmem r₀)
        rw [Set.indicator_of_notMem hnot,
          Finset.prod_eq_zero (Finset.mem_univ r₀) (by rw [Set.indicator_of_notMem hr₀])]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [cubeProb_eq_sum_indicator, hsum_ind]
  have hcard_split : Fintype.card ι =
      (∑ r : κ, (S r).card) + Fintype.card {i : ι // i ∉ Finset.univ.biUnion S} := by
    have h1 : Fintype.card ι =
        Fintype.card (Finset.univ.biUnion S) +
          Fintype.card {i : ι // i ∉ Finset.univ.biUnion S} := by
      simpa using (Fintype.card_congr
        (Equiv.sumCompl (fun i : ι ↦ i ∈ Finset.univ.biUnion S))).symm
    have hpd : ((Finset.univ : Finset κ) : Set κ).PairwiseDisjoint S :=
      fun r₁ _ r₂ _ hne ↦ hdisj hne
    rw [h1, Fintype.card_coe, Finset.card_biUnion hpd]
  have hprod_prob : ∏ r : κ, cubeProb (E r) =
      ((2 : ℝ) ^ (∑ r : κ, (S r).card))⁻¹ *
        ∏ r : κ, ∑ u : S r → Bool, (E r).indicator (1 : (S r → Bool) → ℝ) u := by
    simp_rw [cubeProb_eq_sum_indicator, Fintype.card_coe]
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod_prob, hcard_split, pow_add, mul_inv_rev]
  have hne : (2 : ℝ) ^ Fintype.card {i : ι // i ∉ Finset.univ.biUnion S} ≠ 0 := by positivity
  field_simp [hne]

/-- Exact probability of a prescribed success/failure pattern `g : κ → Bool` across pairwise
disjoint stopped blocks `S r`. -/
theorem cubeProb_blockSuccess_pattern {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) {S : κ → Finset ι} (hdisj : Pairwise fun r₁ r₂ ↦ Disjoint (S r₁) (S r₂))
    (α : κ → ℝ) (g : κ → Bool) :
    cubeProb {ω : ι → Bool |
      ∀ r : κ, (if g r then ω ∈ blockSuccessEvent a (S r) (α r)
        else ω ∉ blockSuccessEvent a (S r) (α r))} =
      ∏ r : κ, (if g r then stoppedSuccessProb (blockWeights a (S r)) (α r)
        else 1 - stoppedSuccessProb (blockWeights a (S r)) (α r)) := by
  let E (r : κ) : Set (S r → Bool) :=
    if g r then
      {u | α r ≤ |stoppedWalkFinal (blockWeights a (S r) ∘ optimalPerm (blockWeights a (S r)) (α r))
        (α r) (fun j ↦ u (blockOrderEquiv a (S r) (α r) j))|}
    else
      {u | α r ≤ |stoppedWalkFinal (blockWeights a (S r) ∘ optimalPerm (blockWeights a (S r)) (α r))
        (α r) (fun j ↦ u (blockOrderEquiv a (S r) (α r) j))|}ᶜ
  have hset : {ω : ι → Bool |
      ∀ r : κ, (if g r then ω ∈ blockSuccessEvent a (S r) (α r)
        else ω ∉ blockSuccessEvent a (S r) (α r))} =
      {ω : ι → Bool | ∀ r : κ, (fun x : S r ↦ ω x) ∈ E r} := by
    ext ω; simp only [Set.mem_ofPred_eq]; refine forall_congr' fun r ↦ ?_
    by_cases hg : g r <;> simp [E, hg, mem_blockSuccessEvent, blockStoppedR_apply]
  rw [hset, cubeProb_iInter_disjoint_blocks hdisj E]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  have hsucc : cubeProb {u : S r → Bool |
      α r ≤ |stoppedWalkFinal (blockWeights a (S r) ∘ optimalPerm (blockWeights a (S r)) (α r))
        (α r) (fun j ↦ u (blockOrderEquiv a (S r) (α r) j))|} =
      stoppedSuccessProb (blockWeights a (S r)) (α r) := by
    rw [← cubeProb_restrict_finset (S r)]
    exact cubeProb_blockSuccessEvent a (S r) (α r)
  by_cases hg : g r
  · simp only [E, hg, ↓reduceIte]; rw [← hsucc]
  · simp only [E, hg, ↓reduceIte, Bool.false_eq_true]; rw [← hsucc, ← cubeProb_compl]

private noncomputable def blockSignAction {ι κ : Type*} [Fintype κ]
    [DecidableEq ι] (a : ι → ℝ) {S : κ → Finset ι}
    (hdisj : Pairwise fun r₁ r₂ ↦ Disjoint (S r₁) (S r₂)) (α : κ → ℝ)
    (z : κ ⊕ {i : ι // i ∉ Finset.univ.biUnion S} → Bool) :
    (ι → Bool) ≃ (ι → Bool) :=
  let U : Finset ι := Finset.univ.biUnion S
  let eAll := disjointBlocksCubeEquiv hdisj
  let actBlock (r : κ) : (S r → Bool) ≃ (S r → Bool) :=
    if z (Sum.inl r) then
      let eOrd := blockOrderEquiv a (S r) (α r)
      let Φ : (Fin (S r).card → Bool) ≃ (S r → Bool) := Equiv.arrowCongr eOrd (Equiv.refl Bool)
      Φ.symm.trans ((flipStoppedPrefix
        (blockWeights a (S r) ∘ optimalPerm (blockWeights a (S r)) (α r)) (α r)).trans Φ)
    else Equiv.refl _
  let actOut : ({i : ι // i ∉ U} → Bool) ≃ ({i : ι // i ∉ U} → Bool) :=
    { toFun := fun v i ↦ if z (Sum.inr i) then !v i else v i
      invFun := fun v i ↦ if z (Sum.inr i) then !v i else v i
      left_inv := fun v ↦ by ext i; by_cases hz : z (Sum.inr i) <;> simp [hz]
      right_inv := fun v ↦ by ext i; by_cases hz : z (Sum.inr i) <;> simp [hz] }
  eAll.trans ((Equiv.prodCongr (Equiv.piCongrRight actBlock) actOut).trans eAll.symm)

private theorem blockSignAction_proj {ι κ : Type*} [Fintype κ]
    [DecidableEq ι] (a : ι → ℝ) {S : κ → Finset ι}
    (hdisj : Pairwise fun r₁ r₂ ↦ Disjoint (S r₁) (S r₂)) (α : κ → ℝ)
    (z : κ ⊕ {i : ι // i ∉ Finset.univ.biUnion S} → Bool) (ω : ι → Bool) (r : κ) :
    (fun x : S r ↦ blockSignAction a hdisj α z ω x) =
      if z (Sum.inl r) then
        let Φ : (Fin (S r).card → Bool) ≃ (S r → Bool) :=
          Equiv.arrowCongr (blockOrderEquiv a (S r) (α r)) (Equiv.refl Bool)
        Φ (flipStoppedPrefix
          (blockWeights a (S r) ∘ optimalPerm (blockWeights a (S r)) (α r)) (α r)
          (Φ.symm (fun x : S r ↦ ω x)))
      else fun x : S r ↦ ω x := by
  let eAll := disjointBlocksCubeEquiv hdisj
  let actB : (r' : κ) → (S r' → Bool) ≃ (S r' → Bool) := fun r' ↦
    if z (Sum.inl r') then
      let Φ := Equiv.arrowCongr (blockOrderEquiv a (S r') (α r')) (Equiv.refl Bool)
      Φ.symm.trans ((flipStoppedPrefix
        (blockWeights a (S r') ∘ optimalPerm (blockWeights a (S r')) (α r')) (α r')).trans Φ)
    else Equiv.refl _
  let actO : ({i : ι // i ∉ Finset.univ.biUnion S} → Bool) ≃
      ({i : ι // i ∉ Finset.univ.biUnion S} → Bool) :=
    { toFun := fun v i ↦ if z (Sum.inr i) then !v i else v i
      invFun := fun v i ↦ if z (Sum.inr i) then !v i else v i
      left_inv := fun v ↦ by ext i; by_cases hz : z (Sum.inr i) <;> simp [hz]
      right_inv := fun v ↦ by ext i; by_cases hz : z (Sum.inr i) <;> simp [hz] }
  have h1 : (eAll (blockSignAction a hdisj α z ω)).1 =
      (Equiv.piCongrRight actB) (eAll ω).1 := by
    change (eAll (eAll.symm ((Equiv.piCongrRight actB) (eAll ω).1, actO (eAll ω).2))).1 = _
    rw [eAll.apply_symm_apply]
  have heAll_fst (v : ι → Bool) (x : S r) : (eAll v).1 r x = v x.1 := rfl
  have heAll_fun (v : ι → Bool) : (eAll v).1 r = fun x : S r ↦ v x.1 := by
    ext x; exact heAll_fst v x
  ext ⟨i, hi⟩
  have hr := congrFun (congrFun h1 r) ⟨i, hi⟩
  rw [Equiv.piCongrRight_apply, Pi.map_apply, heAll_fst, heAll_fun] at hr
  by_cases hz : z (Sum.inl r)
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hz).elim]
    simpa only [actB, hz, ↓reduceIte, Equiv.trans_apply] using hr
  · rw [ite_eq_right_iff.mpr fun h ↦ (hz h).elim]
    simpa only [actB, hz, Bool.false_eq_true, ↓reduceIte, Equiv.refl_apply] using hr

private theorem blockSignAction_out {ι κ : Type*} [Fintype κ]
    [DecidableEq ι] (a : ι → ℝ) {S : κ → Finset ι}
    (hdisj : Pairwise fun r₁ r₂ ↦ Disjoint (S r₁) (S r₂)) (α : κ → ℝ)
    (z : κ ⊕ {i : ι // i ∉ Finset.univ.biUnion S} → Bool) (ω : ι → Bool)
    (i : {i : ι // i ∉ Finset.univ.biUnion S}) :
    blockSignAction a hdisj α z ω i.1 = if z (Sum.inr i) then !ω i.1 else ω i.1 := by
  let eAll := disjointBlocksCubeEquiv hdisj
  let actB : (r' : κ) → (S r' → Bool) ≃ (S r' → Bool) := fun r' ↦
    if z (Sum.inl r') then
      let Φ := Equiv.arrowCongr (blockOrderEquiv a (S r') (α r')) (Equiv.refl Bool)
      Φ.symm.trans ((flipStoppedPrefix
        (blockWeights a (S r') ∘ optimalPerm (blockWeights a (S r')) (α r')) (α r')).trans Φ)
    else Equiv.refl _
  let actO : ({i : ι // i ∉ Finset.univ.biUnion S} → Bool) ≃
      ({i : ι // i ∉ Finset.univ.biUnion S} → Bool) :=
    { toFun := fun v j ↦ if z (Sum.inr j) then !v j else v j
      invFun := fun v j ↦ if z (Sum.inr j) then !v j else v j
      left_inv := fun v ↦ by ext j; by_cases hz : z (Sum.inr j) <;> simp [hz]
      right_inv := fun v ↦ by ext j; by_cases hz : z (Sum.inr j) <;> simp [hz] }
  have h2 : (eAll (blockSignAction a hdisj α z ω)).2 = actO (eAll ω).2 := by
    change (eAll (eAll.symm ((Equiv.piCongrRight actB) (eAll ω).1, actO (eAll ω).2))).2 = _
    rw [eAll.apply_symm_apply]
  have heAll_snd (v : ι → Bool) : (eAll v).2 i = v i.1 := rfl
  have hi2 := congrFun h2 i
  rw [heAll_snd] at hi2
  exact hi2

/-- Conditional sign-randomization anti-concentration theorem for pairwise disjoint stopped
blocks: if an event `E` depends only on `|blockStoppedR a (S r) (α r) ω|` and
`blockStoppedRem a (S r) (α r) ω`, and on every `ω ∈ E` the effective Rademacher weights formed by
`(blockStoppedR a (S r) (α r) ω)_{r : κ}` and the outside coordinates `{i // i ∉ ⋃ r, S r}` assign
probability `≤ q` to `K` shifted by the block remainders, then
`cubeProb (E ∩ {ω | cubeRademacherSum a ω ∈ K}) ≤ q * cubeProb E`. -/
theorem cubeProb_inter_le_of_disjoint_blocks {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (a : ι → ℝ) {S : κ → Finset ι}
    (hdisj : Pairwise fun r₁ r₂ ↦ Disjoint (S r₁) (S r₂)) (α : κ → ℝ)
    (P : (κ → ℝ) → (κ → ℝ) → Prop) (K : Set ℝ) (q : ℝ)
    (hq : ∀ ω : ι → Bool,
      P (fun r ↦ |blockStoppedR a (S r) (α r) ω|) (fun r ↦ blockStoppedRem a (S r) (α r) ω) →
        cubeProb {z : κ ⊕ {i : ι // i ∉ Finset.univ.biUnion S} → Bool |
          cubeRademacherSum
            (Sum.elim (fun r ↦ blockStoppedR a (S r) (α r) ω) (fun i ↦ a i.1)) z +
              ∑ r : κ, blockStoppedRem a (S r) (α r) ω ∈ K} ≤ q) :
    cubeProb ({ω : ι → Bool |
        P (fun r ↦ |blockStoppedR a (S r) (α r) ω|) (fun r ↦ blockStoppedRem a (S r) (α r) ω)} ∩
      {ω : ι → Bool | cubeRademacherSum a ω ∈ K}) ≤
      q * cubeProb {ω : ι → Bool |
        P (fun r ↦ |blockStoppedR a (S r) (α r) ω|) (fun r ↦ blockStoppedRem a (S r) (α r) ω)} := by
  classical
  let U : Finset ι := Finset.univ.biUnion S
  let E : Set (ι → Bool) := {ω |
    P (fun r ↦ |blockStoppedR a (S r) (α r) ω|) (fun r ↦ blockStoppedRem a (S r) (α r) ω)}
  let F : Set (ι → Bool) := {ω | cubeRademacherSum a ω ∈ K}
  let act := blockSignAction a hdisj α
  have hheq_arg (ω : ι → Bool) (r : κ) :
      (fun j ↦ (Equiv.arrowCongr (blockOrderEquiv a (S r) (α r)) (Equiv.refl Bool))
        (flipStoppedPrefix
          (blockWeights a (S r) ∘ optimalPerm (blockWeights a (S r)) (α r)) (α r)
          ((Equiv.arrowCongr (blockOrderEquiv a (S r) (α r)) (Equiv.refl Bool)).symm
            (fun x : S r ↦ ω x))) (blockOrderEquiv a (S r) (α r) j)) =
        flipStoppedPrefix
          (blockWeights a (S r) ∘ optimalPerm (blockWeights a (S r)) (α r)) (α r)
          (fun j ↦ ω (blockOrderEquiv a (S r) (α r) j)) := by
    ext j
    rw [Equiv.arrowCongr_apply, Function.comp_apply, Function.comp_apply, Equiv.refl_apply,
      Equiv.symm_apply_apply]
    rfl
  have hact_R : ∀ (z : κ ⊕ {i : ι // i ∉ U} → Bool) (ω : ι → Bool) (r : κ),
      blockStoppedR a (S r) (α r) (act z ω) =
        blockStoppedR a (S r) (α r) ω * boolSign (z (Sum.inl r)) := by
    intro z ω r
    have hproj := blockSignAction_proj a hdisj α z ω r
    have hcomp : (fun j ↦ act z ω (blockOrderEquiv a (S r) (α r) j)) =
        fun j ↦ (fun x : S r ↦ act z ω x) (blockOrderEquiv a (S r) (α r) j) := rfl
    by_cases hz : z (Sum.inl r)
    · rw [blockStoppedR_apply, blockStoppedR_apply, hcomp, hproj,
        ite_eq_left_iff.mpr fun h ↦ (h hz).elim, hheq_arg ω r,
        stoppedWalkFinal_flipStoppedPrefix]
      have htrue : z (Sum.inl r) = true := by simpa using hz
      rw [htrue, boolSign_true, mul_neg, mul_one]
    · rw [blockStoppedR_apply, blockStoppedR_apply, hcomp, hproj,
        ite_eq_right_iff.mpr fun h ↦ (hz h).elim]
      have hfalse : z (Sum.inl r) = false := Bool.eq_false_iff.mpr hz
      rw [hfalse, boolSign_false, mul_one]
  have hact_Rem : ∀ (z : κ ⊕ {i : ι // i ∉ U} → Bool) (ω : ι → Bool) (r : κ),
      blockStoppedRem a (S r) (α r) (act z ω) = blockStoppedRem a (S r) (α r) ω := by
    intro z ω r
    have hproj := blockSignAction_proj a hdisj α z ω r
    have hcomp : (fun j ↦ act z ω (blockOrderEquiv a (S r) (α r) j)) =
        fun j ↦ (fun x : S r ↦ act z ω x) (blockOrderEquiv a (S r) (α r) j) := rfl
    by_cases hz : z (Sum.inl r)
    · rw [blockStoppedRem_apply, blockStoppedRem_apply, hcomp, hproj,
        ite_eq_left_iff.mpr fun h ↦ (h hz).elim, hheq_arg ω r,
        stoppedRemainder_flipStoppedPrefix]
    · rw [blockStoppedRem_apply, blockStoppedRem_apply, hcomp, hproj,
        ite_eq_right_iff.mpr fun h ↦ (hz h).elim]
  have hact_out : ∀ (z : κ ⊕ {i : ι // i ∉ U} → Bool) (ω : ι → Bool) (i : {i : ι // i ∉ U}),
      boolSign (act z ω i.1) = boolSign (ω i.1) * boolSign (z (Sum.inr i)) := by
    intro z ω i
    rw [show act z ω i.1 = _ from blockSignAction_out a hdisj α z ω i]
    cases z (Sum.inr i) <;> simp
  have hact_E : ∀ (z : κ ⊕ {i : ι // i ∉ U} → Bool) (ω : ι → Bool), act z ω ∈ E ↔ ω ∈ E := by
    intro z ω
    have habs : (fun r ↦ |blockStoppedR a (S r) (α r) (act z ω)|) =
        fun r ↦ |blockStoppedR a (S r) (α r) ω| := by
      ext r; rw [hact_R, abs_mul, abs_boolSign, mul_one]
    have hrem : (fun r ↦ blockStoppedRem a (S r) (α r) (act z ω)) =
        fun r ↦ blockStoppedRem a (S r) (α r) ω := by ext r; exact hact_Rem z ω r
    simp only [E, Set.mem_ofPred_eq, habs, hrem]
  have hsum_split : ∀ u : ι → Bool,
      cubeRademacherSum a u =
        (∑ r : κ, (blockStoppedR a (S r) (α r) u + blockStoppedRem a (S r) (α r) u)) +
          ∑ i : {i : ι // i ∉ U}, a i.1 * boolSign (u i.1) := by
    intro u
    simp_rw [blockStoppedR_add_rem]
    have hpd : ((Finset.univ : Finset κ) : Set κ).PairwiseDisjoint S :=
      fun r₁ _ r₂ _ hne ↦ hdisj hne
    rw [← Finset.sum_biUnion hpd, cubeRademacherSum_apply,
      ← Equiv.sum_comp (Equiv.sumCompl (fun i : ι ↦ i ∈ U)) (fun i ↦ a i * boolSign (u i)),
      Fintype.sum_sum_type]
    congr 1
    have hinl : ∑ x : U, a ((Equiv.sumCompl (fun i : ι ↦ i ∈ U)) (Sum.inl x)) *
        boolSign (u ((Equiv.sumCompl (fun i : ι ↦ i ∈ U)) (Sum.inl x))) =
        ∑ x : U, a x.1 * boolSign (u x.1) :=
      Finset.sum_congr rfl fun x _ ↦ by simp [Equiv.sumCompl]
    rw [hinl, Finset.univ_eq_attach]
    exact Finset.sum_attach U fun i ↦ a i * boolSign (u i)
  have hinv : ∀ z : κ ⊕ {i : ι // i ∉ U} → Bool,
      cubeProb (E ∩ F) = cubeProb ((act z) ⁻¹' (E ∩ F)) :=
    fun z ↦ (cubeProb_preimage_perm (act z) (E ∩ F)).symm
  let Z := κ ⊕ {i : ι // i ∉ U} → Bool
  have havg : cubeProb (E ∩ F) =
      ((2 : ℝ) ^ Fintype.card (κ ⊕ {i : ι // i ∉ U}))⁻¹ *
        ∑ z : κ ⊕ {i : ι // i ∉ U} → Bool, cubeProb ((act z) ⁻¹' (E ∩ F)) := by
    simp_rw [← hinv, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hne : (2 : ℝ) ^ Fintype.card (κ ⊕ {i : ι // i ∉ U}) ≠ 0 := by positivity
    field_simp [hne]
  rw [havg]
  have hprob_z : ∀ z : Z, cubeProb ((act z) ⁻¹' (E ∩ F)) =
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ x : ι → Bool, ((act z) ⁻¹' (E ∩ F)).indicator (1 : (ι → Bool) → ℝ) x :=
    fun z ↦ cubeProb_eq_sum_indicator ((act z) ⁻¹' (E ∩ F))
  simp_rw [hprob_z]
  have hω_bound : ∀ ω ∈ (Finset.univ : Finset (ι → Bool)),
      ((2 : ℝ) ^ Fintype.card (κ ⊕ {i : ι // i ∉ U}))⁻¹ *
        (∑ z : Z, ((act z) ⁻¹' (E ∩ F)).indicator (1 : (ι → Bool) → ℝ) ω) ≤
      q * E.indicator (1 : (ι → Bool) → ℝ) ω := by
    intro ω _
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
      let eZFun : Z → Z := fun z s ↦ match s with
        | Sum.inl r => z (Sum.inl r)
        | Sum.inr i => Bool.xor (ω i.1) (z (Sum.inr i))
      have heZ_inv : Function.LeftInverse eZFun eZFun := fun z ↦ by
        ext s; rcases s with r | i
        · rfl
        · change Bool.xor (ω i.1) (Bool.xor (ω i.1) (z (Sum.inr i))) = z (Sum.inr i)
          cases ω i.1 <;> cases z (Sum.inr i) <;> rfl
      let eZ : Z ≃ Z := ⟨eZFun, eZFun, heZ_inv, heZ_inv⟩
      rw [← Equiv.sum_comp eZ]
      let Kz : Set Z := {z : Z | cubeRademacherSum
        (Sum.elim (fun r ↦ blockStoppedR a (S r) (α r) ω) (fun i ↦ a i.1)) z +
          ∑ r : κ, blockStoppedRem a (S r) (α r) ω ∈ K}
      have hmem_eq : ∀ z : Z,
          ((act (eZ z)) ⁻¹' (E ∩ F)).indicator (1 : (ι → Bool) → ℝ) ω =
            Kz.indicator (1 : Z → ℝ) z := by
        intro z
        have hsum_z : cubeRademacherSum a (act (eZ z) ω) =
            cubeRademacherSum
              (Sum.elim (fun r ↦ blockStoppedR a (S r) (α r) ω) (fun i ↦ a i.1)) z +
                ∑ r : κ, blockStoppedRem a (S r) (α r) ω := by
          rw [hsum_split (act (eZ z) ω)]
          simp_rw [hact_R, hact_Rem, hact_out]
          have hxor : ∀ i : {i : ι // i ∉ U},
              boolSign (ω i.1) * boolSign (eZ z (Sum.inr i)) = boolSign (z (Sum.inr i)) := by
            intro i
            change boolSign (ω i.1) * boolSign (Bool.xor (ω i.1) (z (Sum.inr i))) =
              boolSign (z (Sum.inr i))
            cases ω i.1 <;> cases z (Sum.inr i) <;> simp
          have hinl_z : ∀ r : κ, eZ z (Sum.inl r) = z (Sum.inl r) := fun _ ↦ rfl
          simp_rw [hxor, hinl_z]
          rw [cubeRademacherSum_apply, Fintype.sum_sum_type, Finset.sum_add_distrib]
          simp only [Sum.elim_inl, Sum.elim_inr]; ring
        have hiff : ω ∈ (act (eZ z)) ⁻¹' (E ∩ F) ↔ z ∈ Kz := by
          simp only [Set.mem_preimage, Set.mem_inter_iff, hact_E, hω, true_and, F, Kz,
            Set.mem_ofPred_eq, hsum_z]
        by_cases hm : z ∈ Kz
        · rw [Set.indicator_of_mem (hiff.mpr hm), Set.indicator_of_mem hm]
          rfl
        · rw [Set.indicator_of_notMem (fun h ↦ hm (hiff.mp h)), Set.indicator_of_notMem hm]
      simp_rw [hmem_eq]
      rw [← cubeProb_eq_sum_indicator]
      exact hq ω hω
    · rw [Set.indicator_of_notMem hω, mul_zero]
      have h0 : ∀ z : Z, ((act z) ⁻¹' (E ∩ F)).indicator (1 : (ι → Bool) → ℝ) ω = 0 := fun z ↦
        Set.indicator_of_notMem
          (fun (h : ω ∈ (act z) ⁻¹' (E ∩ F)) ↦ hω ((hact_E z ω).mp h.1)) 1
      simp_rw [h0]
      simp
  have hswap : ((2 : ℝ) ^ Fintype.card (κ ⊕ {i : ι // i ∉ U}))⁻¹ *
      ∑ z : Z, ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ x : ι → Bool, ((act z) ⁻¹' (E ∩ F)).indicator 1 x =
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ x : ι → Bool, ((2 : ℝ) ^ Fintype.card (κ ⊕ {i : ι // i ∉ U}))⁻¹ *
          ∑ z : Z, ((act z) ⁻¹' (E ∩ F)).indicator 1 x := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring
  change ((2 : ℝ) ^ Fintype.card (κ ⊕ {i : ι // i ∉ U}))⁻¹ *
      ∑ z : Z, ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ x : ι → Bool, ((act z) ⁻¹' (E ∩ F)).indicator 1 x ≤
      q * cubeProb E
  calc
    ((2 : ℝ) ^ Fintype.card (κ ⊕ {i : ι // i ∉ U}))⁻¹ *
        ∑ z : Z, ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
          ∑ x : ι → Bool, ((act z) ⁻¹' (E ∩ F)).indicator 1 x
        = ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
            ∑ x : ι → Bool, ((2 : ℝ) ^ Fintype.card (κ ⊕ {i : ι // i ∉ U}))⁻¹ *
              ∑ z : Z, ((act z) ⁻¹' (E ∩ F)).indicator 1 x := hswap
    _ ≤ ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ x : ι → Bool, q * E.indicator 1 x :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hω_bound) (by positivity)
    _ = q * cubeProb E := by rw [← Finset.mul_sum, cubeProb_eq_sum_indicator]; ring

/-! ### Greedy Variance Subset Partitioning -/

/-- Greedy subset partitioning lemma: if `w i ∈ [0, U]` on `s : Finset ι`, `L j ≥ 0`, and
`∑ j : Fin m, (L j + U) ≤ ∑ i ∈ s, w i`, then there exist pairwise disjoint subsets
`T : Fin m → Finset ι` of `s` with `∑ i ∈ T j, w i ∈ [L j, L j + U]` for every `j`. -/
theorem exists_disjoint_subsets_sum_mem_Icc {ι : Type*} {s : Finset ι} {w : ι → ℝ} {U : ℝ}
    (hU : 0 ≤ U) (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ U) :
    ∀ {m : ℕ} (L : Fin m → ℝ), (∀ j, 0 ≤ L j) →
      ∑ j : Fin m, (L j + U) ≤ ∑ i ∈ s, w i →
      ∃ T : Fin m → Finset ι,
        Pairwise (fun j₁ j₂ ↦ Disjoint (T j₁) (T j₂)) ∧
        ∀ j : Fin m, T j ⊆ s ∧ L j ≤ ∑ i ∈ T j, w i ∧ ∑ i ∈ T j, w i ≤ L j + U
  | 0, _, _, _ => ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
  | m + 1, L, hL, hsum => by
      classical
      have hL0_le_s : L 0 ≤ ∑ i ∈ s, w i := by
        have hpos : ∀ j : Fin m, 0 ≤ L j.succ + U := fun j ↦ add_nonneg (hL j.succ) hU
        have hsum_split := Fin.sum_univ_succ fun j : Fin (m + 1) ↦ L j + U
        have hrest : 0 ≤ ∑ j : Fin m, (L j.succ + U) := Finset.sum_nonneg fun j _ ↦ hpos j
        linarith
      let cand : Finset (Finset ι) := s.powerset.filter fun t ↦ L 0 ≤ ∑ i ∈ t, w i
      have hcand_ne : cand.Nonempty :=
        ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hL0_le_s⟩⟩
      rcases cand.exists_min_image Finset.card hcand_ne with ⟨t₀, ht₀_mem, ht₀_min⟩
      have ht₀_sub : t₀ ⊆ s := Finset.mem_powerset.mp (Finset.mem_filter.mp ht₀_mem).1
      have ht₀_ge : L 0 ≤ ∑ i ∈ t₀, w i := (Finset.mem_filter.mp ht₀_mem).2
      have ht₀_le : ∑ i ∈ t₀, w i ≤ L 0 + U := by
        by_cases hempty : t₀ = ∅
        · subst hempty; simp only [Finset.sum_empty]; linarith [hL 0]
        · rcases Finset.nonempty_iff_ne_empty.mpr hempty with ⟨x, hx⟩
          have herase_not : t₀.erase x ∉ cand := fun hmem ↦ by
            have hlt : (t₀.erase x).card < t₀.card := Finset.card_erase_lt_of_mem hx
            exact not_le_of_gt hlt (ht₀_min _ hmem)
          have herase_lt : ∑ i ∈ t₀.erase x, w i < L 0 := by
            by_contra hge; push Not at hge
            exact herase_not (Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr ((Finset.erase_subset x t₀).trans ht₀_sub), hge⟩)
          rw [← Finset.add_sum_erase t₀ w hx]
          linarith [(hw x (ht₀_sub hx)).2]
      let s' : Finset ι := s \ t₀
      have hs'_sum : ∑ j : Fin m, (L j.succ + U) ≤ ∑ i ∈ s', w i := by
        have hsplit : ∑ i ∈ s', w i + ∑ i ∈ t₀, w i = ∑ i ∈ s, w i :=
          Finset.sum_sdiff ht₀_sub
        have hsum_succ := Fin.sum_univ_succ fun j : Fin (m + 1) ↦ L j + U
        linarith
      have hw' : ∀ i ∈ s', 0 ≤ w i ∧ w i ≤ U := fun i hi ↦ hw i (Finset.mem_sdiff.mp hi).1
      rcases exists_disjoint_subsets_sum_mem_Icc (s := s') hU hw'
          (fun j ↦ L j.succ) (fun j ↦ hL j.succ) hs'_sum with ⟨T', hdisj', hT'⟩
      refine ⟨Fin.cons t₀ T', ?_, ?_⟩
      · intro j₁ j₂
        refine Fin.cases ?_ (fun i₁ ↦ ?_) j₁
        · refine Fin.cases ?_ (fun i₂ ↦ ?_) j₂
          · intro hne; exact (hne rfl).elim
          · intro _; simp only [Fin.cons_zero, Fin.cons_succ]
            exact Disjoint.mono_right (hT' i₂).1 disjoint_sdiff_self_right
        · refine Fin.cases ?_ (fun i₂ ↦ ?_) j₂
          · intro _; simp only [Fin.cons_zero, Fin.cons_succ]
            exact (Disjoint.mono_right (hT' i₁).1 disjoint_sdiff_self_right).symm
          · intro hne; simp only [Fin.cons_succ]
            exact hdisj' fun h ↦ hne (congrArg Fin.succ h)
      · intro j; refine Fin.cases ?_ (fun i ↦ ?_) j
        · simp only [Fin.cons_zero]
          exact ⟨ht₀_sub, ht₀_ge, ht₀_le⟩
        · simp only [Fin.cons_succ]
          exact ⟨(hT' i).1.trans Finset.sdiff_subset, (hT' i).2.1, (hT' i).2.2⟩

end Papers.arxiv_2104_10005
