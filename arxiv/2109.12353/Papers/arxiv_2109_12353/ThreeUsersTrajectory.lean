module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avijit Mandal, Rajarshi Bhattacharjee,
   Abhishek Sinha, "Optimizing Age-of-Information in Adversarial Environments with Channel State
   Information", arXiv:2109.12353 (v2), https://arxiv.org/abs/2109.12353. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_12353.ThreeUsersSubIntervals
import Mathlib.Tactic

/-!
# Three-User Trajectory Analysis and Appendix Structural Lemmas

This module proves the Appendix structural and trajectory-dominance lemmas together with the
repaired trajectory **Proposition 2** for `N = 3` users in arXiv:2109.12353v2:

- **Appendix Structural & Dominance Lemmas** (`maxUser_ne_consecutive`,
  `case2_no_subinterval_transition`, `appendix_case3_maxUser_cost_ma_le_opt`): consecutive
  intervals cannot share the same Max-age user, Case 2 unserved transitions eliminate internal
  sub-intervals ($K_i = 0$), and Case 3 initial dominance yields trajectory cost dominance.
- **Repaired Trajectory Proposition 2**
  (`prop2_threeUser_trajectory_competitive_ratio_le_eight_thirds`): on any
  `ThreeUserIntervalExecution` (covering both Case 1 $K_i \ge 1$ and Case 2/3 $K_i = 0$), the
  potential $\Psi_i = \frac{3}{2} d_1(i)^2 + \frac{5}{2} r_i^2$ yields
  $\eta^{\textsf{MA-CSIT}} \le \frac{8}{3}$.
-/

namespace Papers.arxiv_2109_12353

open scoped BigOperators

public section

private lemma age_add_le {N : ℕ} (σ : ChannelEnv N) (π : Schedule N)
    (initAge : Fin N → ℕ) (t₀ d : ℕ) (u : Fin N) :
    age σ π initAge (t₀ + d) u ≤ age σ π initAge t₀ u + d := by
  induction d with
  | zero => simp
  | succ k ih => rw [← Nat.add_assoc, age_succ]; split_ifs <;> omega

private lemma age_add_of_bad_interval {N : ℕ} {σ : ChannelEnv N} (π : Schedule N)
    (initAge : Fin N → ℕ) {a b : ℕ} (hab : a ≤ b) (u : Fin N)
    (hbad : ∀ s : ℕ, a + 1 ≤ s → s ≤ b → σ s u = ChannelState.bad) :
    age σ π initAge b u = age σ π initAge a u + (b - a) := by
  conv_lhs => rw [show b = a + (b - a) by omega]
  exact age_add_of_bad_range π initAge a (b - a) u fun s hs1 hs2 =>
    hbad (a + s) (by omega) (by omega)

private lemma age_add_of_unserved_end {N : ℕ} {σ : ChannelEnv N} {π : Schedule N}
    (initAge : Fin N → ℕ) {sLast b : ℕ} (hs1 : 1 ≤ sLast) (hsb : sLast ≤ b) (u : Fin N)
    (hSvd : IsServed σ π sLast u)
    (hMid : ∀ s : ℕ, sLast < s → s ≤ b - 1 → ¬ IsServed σ π s u)
    (hEnd : sLast < b → ¬ IsServed σ π b u) :
    age σ π initAge b u = 1 + (b - sLast) := by
  have hstep := age_add_of_unserved initAge sLast (b - sLast) u fun s h1 h2 => by
    by_cases hlast : sLast + s = b
    · rw [hlast]; exact hEnd (by omega)
    · exact hMid (sLast + s) (by omega) (by omega)
  rw [show sLast + (b - sLast) = b by omega, age_eq_one_of_isServed initAge hs1 hSvd] at hstep
  exact hstep

private lemma opt_age_ge_after_bad_run {N : ℕ} {σ : ChannelEnv N} (πOpt : Schedule N)
    (initAge : Fin N → ℕ) {sLast b : ℕ} (hs1 : 1 ≤ sLast) (hsb : sLast < b) (u : Fin N)
    (hBadMid : ∀ s : ℕ, sLast < s → s ≤ b - 1 → σ s u = ChannelState.bad)
    (hNotEnd : ¬ IsServed σ πOpt b u) :
    b - sLast + 1 ≤ age σ πOpt initAge b u := by
  have hstep := age_add_of_unserved initAge sLast (b - sLast) u (π := πOpt) fun s h1 h2 => by
    by_cases hlast : sLast + s = b
    · rw [hlast]; exact hNotEnd
    · exact not_isServed_of_bad (hBadMid (sLast + s) (by omega) (by omega))
  rw [show sLast + (b - sLast) = b by omega] at hstep
  have := one_le_age σ πOpt initAge hs1 u
  omega

private lemma bad_of_not_isServed_other_bad {σ : ChannelEnv 3} {πMA : Schedule 3}
    {initAge : Fin 3 → ℕ} (hMA : IsMACSITSchedule σ πMA initAge)
    {u₁ u₂ u₃ : Fin 3} (h₁₂ : u₁ ≠ u₂) (h₁₃ : u₁ ≠ u₃) (h₂₃ : u₂ ≠ u₃)
    {s : ℕ} (hs : 1 ≤ s) (hb1 : σ s u₁ = ChannelState.bad)
    (hb2 : σ s u₂ = ChannelState.bad) (hns : ¬ IsServed σ πMA s u₃) :
    σ s u₃ = ChannelState.bad := by
  cases hst : σ s u₃
  · rfl
  · exfalso
    apply hns
    refine isMACSIT_isServed_of_unique_good hMA hs hst fun v hvu => ?_
    rcases fin_three_eq_or_eq_or_eq h₁₂ h₁₃ h₂₃ v with rfl | rfl | rfl
    · exact hb1
    · exact hb2
    · exact False.elim (hvu rfl)

private lemma exec_intv_length_eq_sum {M : ℕ} {σ : ChannelEnv 3} {πMA : Schedule 3}
    {initAge : Fin 3 → ℕ} (exec : ThreeUserIntervalExecution M σ πMA initAge)
    {i : ℕ} (hi : i < M) :
    (exec.intv i).length = ∑ j ∈ Finset.range (exec.K i + 1), (exec.sub i j).length := by
  simpa [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one] using
    exec.slot_partition i hi (fun _ => 1)

private lemma exec_sub_tStart_eq {M : ℕ} {σ : ChannelEnv 3} {πMA : Schedule 3}
    {initAge : Fin 3 → ℕ} (exec : ThreeUserIntervalExecution M σ πMA initAge)
    {i : ℕ} (hi : i < M) :
    ∀ j < exec.K i + 1,
      (exec.sub i j).tStart =
        (exec.intv i).tStart + ∑ m ∈ Finset.range j, (exec.sub i m).length := by
  intro j hj
  induction j with
  | zero => simp [exec.sub_zero_tStart i hi]
  | succ j ih =>
    rw [exec.sub_adjacent i hi j (by omega), ih (by omega), Finset.sum_range_succ, Nat.add_assoc]

private lemma exec_sub_last_end_eq {M : ℕ} {σ : ChannelEnv 3} {πMA : Schedule 3}
    {initAge : Fin 3 → ℕ} (exec : ThreeUserIntervalExecution M σ πMA initAge)
    {i : ℕ} (hi : i < M) :
    (exec.sub i (exec.K i)).tStart + (exec.sub i (exec.K i)).length =
      (exec.intv i).tStart + (exec.intv i).length := by
  rw [exec_sub_tStart_eq exec hi (exec.K i) (by omega), Nat.add_assoc,
    ← Finset.sum_range_succ, ← exec_intv_length_eq_sum exec hi]

private lemma exec_sub_range_subset {M : ℕ} {σ : ChannelEnv 3} {πMA : Schedule 3}
    {initAge : Fin 3 → ℕ} (exec : ThreeUserIntervalExecution M σ πMA initAge)
    {i j : ℕ} (hi : i < M) (hj : j < exec.K i + 1) :
    (exec.intv i).tStart ≤ (exec.sub i j).tStart ∧
      (exec.sub i j).tStart + (exec.sub i j).length ≤
        (exec.intv i).tStart + (exec.intv i).length := by
  rw [exec_sub_tStart_eq exec hi j hj, exec_intv_length_eq_sum exec hi]
  refine ⟨Nat.le_add_right _ _, ?_⟩
  rw [Nat.add_assoc, ← Finset.sum_range_succ]
  exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))) _

private lemma exec_sub_two_lengths_le {M : ℕ} {σ : ChannelEnv 3} {πMA : Schedule 3}
    {initAge : Fin 3 → ℕ} (exec : ThreeUserIntervalExecution M σ πMA initAge)
    {i : ℕ} (hi : i < M) (hK : 1 ≤ exec.K i) :
    (exec.sub i (exec.K i - 1)).length + (exec.sub i (exec.K i)).length ≤
      (exec.intv i).length := by
  rw [exec_intv_length_eq_sum exec hi, Finset.sum_range_succ]
  have := Finset.single_le_sum (f := fun j => (exec.sub i j).length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : exec.K i - 1 < exec.K i))
  omega

/-! ## Appendix Structural Lemmas and Case 3 Trajectory Dominance -/

/-- Appendix Case 2, First Bullet:
The same user cannot be the strict Max-age user in two consecutive intervals $i - 1$ and $i$:
because interval $i$ begins precisely when `MA-CSIT` serves the Max-age user $u_{\max}^{i-1}$ of
interval $i - 1$, at the first slot $t_{\mathrm{start}}^i$ of interval $i$ user
$u_{\max}^{i-1}$'s age under `MA-CSIT` drops to $1$, whereas the Max-age user $u_{\max}^i$ of
interval $i$ was not served at slot $t_{\mathrm{start}}^i$ and therefore has age strictly
greater than $1$. -/
theorem maxUser_ne_consecutive {N : ℕ} {σ : ChannelEnv N} {πMA : Schedule N}
    {initAge : Fin N → ℕ}
    (intvPrev intvCurr : MACSITInterval N σ πMA initAge)
    (hServedPrevAtCurrStart : IsServed σ πMA intvCurr.tStart intvPrev.maxUser) :
    intvCurr.maxUser ≠ intvPrev.maxUser := by
  intro hEq
  rw [← hEq] at hServedPrevAtCurrStart
  exact intvCurr.not_served_first hServedPrevAtCurrStart

/-- Appendix Case 2 sub-interval elimination:
In a `ThreeUserIntervalExecution`, if the next interval's Max-age user `(exec.intv (i + 1)).maxUser`
is not served during interval $i$ (e.g., it was last served strictly before `(exec.intv i).tStart`
and remains `Bad` throughout interval $i$), then interval $i$ has no internal sub-interval
transitions (`exec.K i = 0`). -/
theorem case2_no_subinterval_transition {M : ℕ} {σ : ChannelEnv 3} {πMA : Schedule 3}
    {initAge : Fin 3 → ℕ} (exec : ThreeUserIntervalExecution M σ πMA initAge)
    {i : ℕ} (hi : i + 1 < M)
    (hUnserved : ∀ s : ℕ, (exec.intv i).tStart ≤ s →
      s ≤ (exec.intv i).tStart + (exec.intv i).length - 1 →
      ¬ IsServed σ πMA s (exec.intv (i + 1)).maxUser) :
    exec.K i = 0 := by
  by_contra hK
  have hK1 : 1 ≤ exec.K i := Nat.pos_of_ne_zero hK
  have hSwap := exec.sub_role_swap i (by omega) (exec.K i - 1) (by omega)
  rw [show exec.K i - 1 + 1 = exec.K i by omega] at hSwap
  have hSvd := exec.thirdMaxUser_served_first i (by omega) (exec.K i - 1) (by omega)
  rw [← hSwap, ← (exec.intv_role_handoff i hi).1] at hSvd
  have hRng := exec_sub_range_subset exec (by omega : i < M)
    (by omega : exec.K i - 1 < exec.K i + 1)
  have hLen1 := (exec.sub i (exec.K i - 1)).one_le_length
  exact hUnserved _ hRng.1 (by omega) hSvd

/-- Appendix Case 3 trajectory cost dominance theorem on `MACSITInterval`:
Whenever $h_{u_{\max}^i}^{i,1} \le o_{u_{\max}^i}^{i,1}$ at the beginning of interval $i$,
**Lemma 1** implies $h_{u_{\max}^i}^{i,t} \le o_{u_{\max}^i}^{i,t}$ at every slot
$t \in \{1, \dots, I_i\}$ of interval $i$, so the total AoI cost of $u_{\max}^i$ over interval $i$
under `MA-CSIT` is at most that under `OPT`. -/
theorem appendix_case3_maxUser_cost_ma_le_opt {N : ℕ} {σ : ChannelEnv N} {πMA : Schedule N}
    {initAge : Fin N → ℕ} (intv : MACSITInterval N σ πMA initAge) (πOpt : Schedule N)
    (hInitLe : intervalAgeMA intv intv.maxUser 1 ≤ intervalAgeOPT intv πOpt intv.maxUser 1) :
    intervalUserCost σ πMA initAge intv.tStart intv.length intv.maxUser ≤
      intervalUserCost σ πOpt initAge intv.tStart intv.length intv.maxUser := by
  rw [intervalUserCost_def, intervalUserCost_def]
  refine Finset.sum_le_sum fun t ht => ?_
  rw [Finset.mem_Icc] at ht
  have hMA := intervalAgeMA_maxUser_eq intv ht.1 ht.2
  have hOPT := intervalAgeOPT_maxUser_eq intv πOpt ht.1 ht.2
  rw [intervalAgeMA_def] at hMA; rw [intervalAgeOPT_def] at hOPT; omega

/-! ## Repaired `ThreeUserIntervalExecution` Trajectory Proposition 2 -/

private lemma exec_intervalCostReal_decomp {M : ℕ} {σ : ChannelEnv 3} {πMA : Schedule 3}
    {initAge : Fin 3 → ℕ} (exec : ThreeUserIntervalExecution M σ πMA initAge)
    (π : Schedule 3) {i : ℕ} (hi : i < M) :
    intervalCostReal σ π initAge (exec.intv i).tStart (exec.intv i).length =
      (intervalUserCost σ π initAge (exec.intv i).tStart (exec.intv i).length
        (exec.intv i).maxUser : ℝ) +
      ∑ j ∈ Finset.range (exec.K i + 1),
        ((intervalUserCost σ π initAge (exec.sub i j).tStart (exec.sub i j).length
            (exec.sub i j).secondMaxUser : ℝ) +
          (intervalUserCost σ π initAge (exec.sub i j).tStart (exec.sub i j).length
            (exec.sub i j).thirdMaxUser : ℝ)) := by
  have hTotalPart := exec.slot_partition i hi (fun s => ∑ u : Fin 3, age σ π initAge s u)
  have hMaxPart := exec.slot_partition i hi (fun s => age σ π initAge s (exec.intv i).maxUser)
  rw [intervalCostReal_def, intervalCost_def, hTotalPart]
  push_cast
  have hCongr :
      ∑ j ∈ Finset.range (exec.K i + 1),
          (∑ t ∈ Finset.Icc 1 (exec.sub i j).length,
            ∑ u : Fin 3, (age σ π initAge ((exec.sub i j).tStart + t - 1) u : ℝ)) =
        ∑ j ∈ Finset.range (exec.K i + 1),
          ((intervalUserCost σ π initAge (exec.sub i j).tStart (exec.sub i j).length
              (exec.intv i).maxUser : ℝ) +
            ((intervalUserCost σ π initAge (exec.sub i j).tStart (exec.sub i j).length
                (exec.sub i j).secondMaxUser : ℝ) +
              (intervalUserCost σ π initAge (exec.sub i j).tStart (exec.sub i j).length
                (exec.sub i j).thirdMaxUser : ℝ))) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hmaxEq := exec.sub_maxUser_eq i hi j (Finset.mem_range.mp hj)
    simp only [intervalUserCost_def]; push_cast
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← hmaxEq, sum_fin_three_triple _ (exec.sub i j).max_ne_second
      (exec.sub i j).max_ne_third (exec.sub i j).second_ne_third]; ring
  rw [hCongr, Finset.sum_add_distrib]
  congr 1; simp only [intervalUserCost_def]; rw [hMaxPart]; push_cast; rfl

private def execSSub {M : ℕ} {σ : ChannelEnv 3} {πMA : Schedule 3} {initAge : Fin 3 → ℕ}
    (exec : ThreeUserIntervalExecution M σ πMA initAge) (i j : ℕ) : ℕ :=
  if h : i < M ∧ j < exec.K i + 1 then
    lastServedIn σ πMA (exec.sub i j).one_le_length
      (exec.thirdMaxUser_served_first i h.1 j h.2)
  else 0

private lemma execSSub_eq {M : ℕ} {σ : ChannelEnv 3} {πMA : Schedule 3} {initAge : Fin 3 → ℕ}
    (exec : ThreeUserIntervalExecution M σ πMA initAge)
    {i j : ℕ} (hi : i < M) (hj : j < exec.K i + 1) :
    execSSub exec i j =
      lastServedIn σ πMA (exec.sub i j).one_le_length
        (exec.thirdMaxUser_served_first i hi j hj) := by simp [execSSub, hi, hj]

private lemma execSSub_ge {M : ℕ} {σ : ChannelEnv 3} {πMA : Schedule 3} {initAge : Fin 3 → ℕ}
    (exec : ThreeUserIntervalExecution M σ πMA initAge)
    {i j : ℕ} (hi : i < M) (hj : j < exec.K i + 1) :
    (exec.sub i j).tStart ≤ execSSub exec i j := by
  rw [execSSub_eq exec hi hj]; exact lastServedIn_ge _ _

private lemma execSSub_le {M : ℕ} {σ : ChannelEnv 3} {πMA : Schedule 3} {initAge : Fin 3 → ℕ}
    (exec : ThreeUserIntervalExecution M σ πMA initAge)
    {i j : ℕ} (hi : i < M) (hj : j < exec.K i + 1) :
    execSSub exec i j ≤ (exec.sub i j).tStart + (exec.sub i j).length - 1 := by
  rw [execSSub_eq exec hi hj]; exact lastServedIn_le _ _

private lemma execSSub_isServed {M : ℕ} {σ : ChannelEnv 3} {πMA : Schedule 3}
    {initAge : Fin 3 → ℕ} (exec : ThreeUserIntervalExecution M σ πMA initAge)
    {i j : ℕ} (hi : i < M) (hj : j < exec.K i + 1) :
    IsServed σ πMA (execSSub exec i j) (exec.sub i j).thirdMaxUser := by
  rw [execSSub_eq exec hi hj]; exact isServed_lastServedIn _ _

private lemma execSSub_not_after {M : ℕ} {σ : ChannelEnv 3} {πMA : Schedule 3}
    {initAge : Fin 3 → ℕ} (exec : ThreeUserIntervalExecution M σ πMA initAge)
    {i j : ℕ} (hi : i < M) (hj : j < exec.K i + 1) {s : ℕ}
    (hs1 : execSSub exec i j < s) (hs2 : s ≤ (exec.sub i j).tStart + (exec.sub i j).length - 1) :
    ¬ IsServed σ πMA s (exec.sub i j).thirdMaxUser := by
  rw [execSSub_eq exec hi hj] at hs1; exact not_isServed_after_lastServedIn _ _ hs1 hs2

private lemma execSSub_third_bad_tail {M : ℕ} {σ : ChannelEnv 3} {πMA : Schedule 3}
    {initAge : Fin 3 → ℕ} (exec : ThreeUserIntervalExecution M σ πMA initAge)
    {i j : ℕ} (hi : i < M) (hj : j < exec.K i + 1) :
    let rTail := (exec.sub i j).tStart + (exec.sub i j).length - execSSub exec i j
    ∀ t : ℕ, (exec.sub i j).length - rTail + 2 ≤ t → t ≤ (exec.sub i j).length →
      σ ((exec.sub i j).tStart + t - 1) (exec.sub i j).thirdMaxUser = ChannelState.bad := by
  intro rTail t ht1 ht2
  have := execSSub_ge exec hi hj; have := execSSub_le exec hi hj
  have := (exec.sub i j).one_le_length; have := (exec.sub i j).one_le_tStart
  exact bad_of_not_isServed_other_bad exec.isMACSIT (exec.sub i j).max_ne_second
    (exec.sub i j).max_ne_third (exec.sub i j).second_ne_third (by omega)
    ((exec.sub i j).maxUser_bad t (by omega) ht2)
    ((exec.sub i j).secondMaxUser_bad t (by omega) ht2)
    (execSSub_not_after exec hi hj (by omega) (by omega))

private def execR {M : ℕ} {σ : ChannelEnv 3} {πMA : Schedule 3} {initAge : Fin 3 → ℕ}
    (exec : ThreeUserIntervalExecution M σ πMA initAge) (i : ℕ) : ℕ :=
  if i = 0 then 0
  else if i < M then (exec.intv i).tStart - execSSub exec (i - 1) (exec.K (i - 1))
  else 0

private def execD1 {M : ℕ} {σ : ChannelEnv 3} {πMA : Schedule 3} {initAge : Fin 3 → ℕ}
    (exec : ThreeUserIntervalExecution M σ πMA initAge) (πOpt : Schedule 3) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    if i + 1 < M then
      if exec.K i = 0 then
        if IsServed σ πOpt (exec.intv (i + 1)).tStart (exec.intv (i + 1)).maxUser then
          execR exec i + (exec.intv i).length
        else execR exec i
      else
        ((exec.sub i (exec.K i)).tStart - execSSub exec i (exec.K i - 1)) +
          (exec.sub i (exec.K i)).length
    else 0

private lemma exec_sub_lsub_properties {M : ℕ} {σ : ChannelEnv 3} {πMA : Schedule 3}
    {initAge : Fin 3 → ℕ} (exec : ThreeUserIntervalExecution M σ πMA initAge)
    (πOpt : Schedule 3) {i j : ℕ} (hi : i < M) (hj : j < exec.K i) :
    let lNext := (exec.sub i (j + 1)).tStart - execSSub exec i j
    lNext ≤ (exec.sub i j).length ∧
      (age σ πMA initAge (exec.sub i (j + 1)).tStart (exec.sub i (j + 1)).secondMaxUser : ℝ) -
        (age σ πOpt initAge (exec.sub i (j + 1)).tStart (exec.sub i (j + 1)).secondMaxUser : ℝ) ≤
          (lNext : ℝ) ∧
      (∀ t : ℕ, (exec.sub i j).length - lNext + 2 ≤ t → t ≤ (exec.sub i j).length →
        σ ((exec.sub i j).tStart + t - 1) (exec.sub i j).thirdMaxUser = ChannelState.bad) := by
  intro lNext
  have hadj := exec.sub_adjacent i hi j hj
  have hge := execSSub_ge exec hi (j := j) (by omega)
  have hle := execSSub_le exec hi (j := j) (by omega)
  have hlNextLe : lNext ≤ (exec.sub i j).length := by dsimp [lNext]; rw [hadj]; omega
  refine ⟨hlNextLe, ?_, ?_⟩
  · have hEq := exec.sub_role_swap i hi j hj
    rw [hEq]
    have hnsEnd : ¬ IsServed σ πMA (exec.sub i (j + 1)).tStart (exec.sub i j).thirdMaxUser := by
      intro hs
      have heq := isServed_unique hs (exec.thirdMaxUser_served_first i hi (j + 1) (by omega))
      rw [← hEq] at heq; exact (exec.sub i (j + 1)).second_ne_third heq
    have hAge := age_add_of_unserved_end initAge (by have := (exec.sub i j).one_le_tStart; omega)
      (by dsimp [lNext] at hlNextLe; rw [hadj]; omega)
      (exec.sub i j).thirdMaxUser (execSSub_isServed exec hi (j := j) (by omega))
      (fun s hs1 hs2 => execSSub_not_after exec hi (j := j) (by omega) hs1
        (by rw [hadj] at hs2; omega))
      (fun _ => hnsEnd)
    have hOpt1 : (1 : ℝ) ≤
        (age σ πOpt initAge (exec.sub i (j + 1)).tStart (exec.sub i j).thirdMaxUser : ℝ) := by
      exact_mod_cast one_le_age σ πOpt initAge (exec.sub i (j + 1)).one_le_tStart _
    have hMA : (age σ πMA initAge (exec.sub i (j + 1)).tStart
        (exec.sub i j).thirdMaxUser : ℝ) = 1 + (lNext : ℝ) := by exact_mod_cast hAge
    linarith
  · rw [show lNext = (exec.sub i j).tStart + (exec.sub i j).length - execSSub exec i j by
      dsimp [lNext]; rw [hadj]]
    exact execSSub_third_bad_tail exec hi (j := j) (by omega)

private lemma exec_u2_invariants {M : ℕ} {σ : ChannelEnv 3} {πMA : Schedule 3}
    {initAge : Fin 3 → ℕ} (exec : ThreeUserIntervalExecution M σ πMA initAge)
    (πOpt : Schedule 3) {i : ℕ} (hi : i < M) :
    age σ πMA initAge (exec.intv i).tStart (exec.sub i 0).secondMaxUser = 1 + execR exec i ∧
      (¬ IsServed σ πOpt (exec.intv i).tStart (exec.sub i 0).secondMaxUser →
        execR exec i + 1 ≤
          age σ πOpt initAge (exec.intv i).tStart (exec.sub i 0).secondMaxUser) ∧
      (IsServed σ πOpt (exec.intv i).tStart (exec.sub i 0).secondMaxUser →
        execR exec i + 1 ≤ age σ πOpt initAge (exec.intv i).tStart (exec.intv i).maxUser) := by
  cases i with
  | zero =>
    refine ⟨?_, fun _ => ?_, fun _ => ?_⟩
    · simp only [execR, ↓reduceIte, add_zero]
      rw [← exec.sub_zero_tStart 0 hi]; exact exec.first_secondMaxUser_age_one
    · simpa [execR] using one_le_age σ πOpt initAge (exec.intv 0).one_le_tStart _
    · simpa [execR] using one_le_age σ πOpt initAge (exec.intv 0).one_le_tStart _
  | succ i =>
    have hiPrev : i < M := by omega
    have hHandoff := exec.intv_role_handoff i hi
    have hAdj := exec.intv_adjacent i hi
    have hEnd := exec_sub_last_end_eq exec hiPrev
    have hLastGe := execSSub_ge exec hiPrev (j := exec.K i) (by omega)
    have hLastLe := execSSub_le exec hiPrev (j := exec.K i) (by omega)
    have hLastLen := (exec.sub i (exec.K i)).one_le_length
    have hs1 : 1 ≤ execSSub exec i (exec.K i) := by
      have := (exec.sub i (exec.K i)).one_le_tStart; omega
    have hlt : execSSub exec i (exec.K i) < (exec.intv (i + 1)).tStart := by omega
    have hRdef : execR exec (i + 1) =
        (exec.intv (i + 1)).tStart - execSSub exec i (exec.K i) := by simp [execR, hi]
    have hU2_not_end :
        ¬ IsServed σ πMA (exec.intv (i + 1)).tStart (exec.sub i (exec.K i)).thirdMaxUser := by
      intro hs
      have hs3 := exec.thirdMaxUser_served_first (i + 1) hi 0 (by omega)
      rw [exec.sub_zero_tStart (i + 1) hi] at hs3
      have heq := isServed_unique hs hs3
      rw [← hHandoff.2.1] at heq; exact (exec.sub (i + 1) 0).second_ne_third heq
    have hSubBad : ∀ s : ℕ, execSSub exec i (exec.K i) < s →
        s ≤ (exec.intv (i + 1)).tStart - 1 →
        σ s (exec.sub i (exec.K i)).maxUser = ChannelState.bad ∧
          σ s (exec.sub i (exec.K i)).secondMaxUser = ChannelState.bad := by
      intro s hs1' hs2'
      let t := s + 1 - (exec.sub i (exec.K i)).tStart
      have hb1 := (exec.sub i (exec.K i)).maxUser_bad t (by omega) (by omega)
      have hb2 := (exec.sub i (exec.K i)).secondMaxUser_bad t (by omega) (by omega)
      have hidx : (exec.sub i (exec.K i)).tStart + t - 1 = s := by dsimp [t]; omega
      rw [hidx] at hb1 hb2; exact ⟨hb1, hb2⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hHandoff.2.1, hRdef]
      exact age_add_of_unserved_end initAge hs1 (by omega) _
        (execSSub_isServed exec hiPrev (j := exec.K i) (by omega))
        (fun s h1 _ => execSSub_not_after exec hiPrev (j := exec.K i) (by omega) h1 (by omega))
        (fun _ => hU2_not_end)
    · intro hns
      rw [hHandoff.2.1] at hns ⊢; rw [hRdef]
      exact opt_age_ge_after_bad_run πOpt initAge hs1 hlt _
        (fun s h1 h2 => bad_of_not_isServed_other_bad exec.isMACSIT
          (exec.sub i (exec.K i)).max_ne_second (exec.sub i (exec.K i)).max_ne_third
          (exec.sub i (exec.K i)).second_ne_third (by omega)
          (hSubBad s h1 h2).1 (hSubBad s h1 h2).2
          (execSSub_not_after exec hiPrev (j := exec.K i) (by omega) h1 (by omega))) hns
    · intro hs2
      have hns1 : ¬ IsServed σ πOpt (exec.intv (i + 1)).tStart (exec.intv (i + 1)).maxUser := by
        intro hs1'
        have heq := isServed_unique hs1' hs2
        rw [← exec.sub_maxUser_eq (i + 1) hi 0 (by omega)] at heq
        exact (exec.sub (i + 1) 0).max_ne_second heq
      rw [hRdef, hHandoff.1]
      exact opt_age_ge_after_bad_run πOpt initAge hs1 hlt _
        (fun s hs1' hs2' => (hSubBad s hs1' hs2').2) (by rwa [← hHandoff.1])

private lemma exec_d1_bound {M : ℕ} {σ : ChannelEnv 3} {πMA : Schedule 3}
    {initAge : Fin 3 → ℕ} (exec : ThreeUserIntervalExecution M σ πMA initAge)
    (πOpt : Schedule 3) {i : ℕ} (hi : i < M) :
    (age σ πMA initAge (exec.intv i).tStart (exec.intv i).maxUser : ℝ) -
      (age σ πOpt initAge (exec.intv i).tStart (exec.intv i).maxUser : ℝ) ≤
        (execD1 exec πOpt i : ℝ) := by
  cases i with
  | zero =>
    have h1 := exec.first_maxUser_age_one
    rw [intervalAgeMA_one] at h1
    have hOpt1 : (1 : ℝ) ≤
        (age σ πOpt initAge (exec.intv 0).tStart (exec.intv 0).maxUser : ℝ) := by
      exact_mod_cast one_le_age σ πOpt initAge (exec.intv 0).one_le_tStart _
    simp only [execD1, Nat.cast_zero]; rw [h1]; push_cast; linarith
  | succ i =>
    have hiPrev : i < M := by omega
    have hU1Eq := (exec.intv_role_handoff i hi).1
    have hAdj := exec.intv_adjacent i hi
    have hSubStartNext := exec.sub_zero_tStart (i + 1) hi
    have hD1eq : execD1 exec πOpt (i + 1) =
        if exec.K i = 0 then
          if IsServed σ πOpt (exec.intv (i + 1)).tStart (exec.intv (i + 1)).maxUser then
            execR exec i + (exec.intv i).length
          else execR exec i
        else
          ((exec.sub i (exec.K i)).tStart - execSSub exec i (exec.K i - 1)) +
            (exec.sub i (exec.K i)).length := by simp [execD1, hi]
    rw [hD1eq]
    by_cases hK0 : exec.K i = 0
    · have hSubStart := exec.sub_zero_tStart i hiPrev
      have hU1_eq_0 : (exec.intv (i + 1)).maxUser = (exec.sub i 0).secondMaxUser := by
        rw [hU1Eq, hK0]
      have hSubLen : (exec.sub i 0).length = (exec.intv i).length := by
        have hsum := exec_intv_length_eq_sum exec hiPrev; rw [hK0] at hsum; simpa using hsum.symm
      have hU2_bad_mid : ∀ s : ℕ, 1 ≤ s → s < (exec.intv i).length →
          σ ((exec.intv i).tStart + s) (exec.sub i 0).secondMaxUser = ChannelState.bad := by
        intro s hs1 hs2
        have hb := (exec.sub i 0).secondMaxUser_bad (s + 1) (by omega) (by omega)
        rwa [hSubStart, show (exec.intv i).tStart + (s + 1) - 1 =
          (exec.intv i).tStart + s by omega] at hb
      have hU1AgeMA :
          age σ πMA initAge (exec.intv (i + 1)).tStart (exec.intv (i + 1)).maxUser =
            1 + execR exec i + (exec.intv i).length := by
        have hstep := age_add_of_unserved initAge (exec.intv i).tStart (exec.intv i).length
          (exec.sub i 0).secondMaxUser fun s hs1 hs2 => by
            by_cases hlast : (exec.intv i).tStart + s = (exec.intv (i + 1)).tStart
            · rw [hlast]; intro hs
              have hs3 := exec.thirdMaxUser_served_first (i + 1) hi 0 (by omega)
              rw [hSubStartNext] at hs3
              have heq := isServed_unique hs hs3
              rw [← hU1_eq_0, ← exec.sub_maxUser_eq (i + 1) hi 0 (by omega)] at heq
              exact (exec.sub (i + 1) 0).max_ne_third heq
            · exact not_isServed_of_bad (hU2_bad_mid s hs1 (by omega))
        rw [← hAdj] at hstep; rw [hU1_eq_0, hstep, (exec_u2_invariants exec πOpt hiPrev).1]
      by_cases hOptSvd : IsServed σ πOpt (exec.intv (i + 1)).tStart (exec.intv (i + 1)).maxUser
      · simp only [hK0, ↓reduceIte, hOptSvd]
        have hOpt1 := age_eq_one_of_isServed initAge (exec.intv (i + 1)).one_le_tStart hOptSvd
        rw [hU1AgeMA, hOpt1]; push_cast; linarith
      · simp only [hK0, ↓reduceIte, hOptSvd]
        have hU1AgeOPT :
            age σ πOpt initAge (exec.intv (i + 1)).tStart (exec.intv (i + 1)).maxUser =
              age σ πOpt initAge (exec.intv i).tStart (exec.sub i 0).secondMaxUser +
                (exec.intv i).length := by
          have hstep := age_add_of_unserved initAge (exec.intv i).tStart (exec.intv i).length
            (exec.sub i 0).secondMaxUser fun s hs1 hs2 => by
              by_cases hlast : (exec.intv i).tStart + s = (exec.intv (i + 1)).tStart
              · rw [hlast, ← hU1_eq_0]; exact hOptSvd
              · exact not_isServed_of_bad (hU2_bad_mid s hs1 (by omega))
          rw [← hAdj] at hstep; rw [hU1_eq_0, hstep]
        have h2 : (1 : ℝ) ≤
            (age σ πOpt initAge (exec.intv i).tStart (exec.sub i 0).secondMaxUser : ℝ) := by
          exact_mod_cast one_le_age σ πOpt initAge (exec.intv i).one_le_tStart _
        rw [hU1AgeMA, hU1AgeOPT]; push_cast; linarith
    · simp only [hK0, ↓reduceIte]
      have hK1 : 1 ≤ exec.K i := Nat.pos_of_ne_zero hK0
      have hPrevGe := execSSub_ge exec hiPrev (j := exec.K i - 1) (by omega)
      have hPrevLe := execSSub_le exec hiPrev (j := exec.K i - 1) (by omega)
      have hPrevAdj := exec.sub_adjacent i hiPrev (exec.K i - 1) (by omega)
      rw [show exec.K i - 1 + 1 = exec.K i by omega] at hPrevAdj
      have hSwap := exec.sub_role_swap i hiPrev (exec.K i - 1) (by omega)
      rw [show exec.K i - 1 + 1 = exec.K i by omega] at hSwap
      have hUserEq : (exec.intv (i + 1)).maxUser = (exec.sub i (exec.K i - 1)).thirdMaxUser :=
        hU1Eq.trans hSwap
      have hEnd := exec_sub_last_end_eq exec hiPrev
      let a := (exec.sub i (exec.K i)).tStart - execSSub exec i (exec.K i - 1)
      let b := (exec.sub i (exec.K i)).length
      have hTot : execSSub exec i (exec.K i - 1) + (a + b) = (exec.intv (i + 1)).tStart := by
        dsimp [a, b]; omega
      have hunserved : ∀ s : ℕ, 1 ≤ s → s ≤ a + b →
          ¬ IsServed σ πMA (execSSub exec i (exec.K i - 1) + s) (exec.intv (i + 1)).maxUser := by
        intro s hs1 hs2
        by_cases hsA : execSSub exec i (exec.K i - 1) + s < (exec.sub i (exec.K i)).tStart
        · rw [hUserEq]
          exact execSSub_not_after exec hiPrev (j := exec.K i - 1) (by omega)
            (by omega) (by rw [hPrevAdj] at hsA; omega)
        · by_cases hsEq : execSSub exec i (exec.K i - 1) + s = (exec.sub i (exec.K i)).tStart
          · rw [hsEq]; intro hs
            have heq := isServed_unique hs
              (exec.thirdMaxUser_served_first i hiPrev (exec.K i) (by omega))
            rw [hU1Eq] at heq; exact (exec.sub i (exec.K i)).second_ne_third heq
          · by_cases hsEnd : execSSub exec i (exec.K i - 1) + s = (exec.intv (i + 1)).tStart
            · rw [hsEnd]; intro hs
              have hs3 := exec.thirdMaxUser_served_first (i + 1) hi 0 (by omega)
              rw [hSubStartNext] at hs3
              have heq := isServed_unique hs hs3
              rw [← exec.sub_maxUser_eq (i + 1) hi 0 (by omega)] at heq
              exact (exec.sub (i + 1) 0).max_ne_third heq
            · apply not_isServed_of_bad; rw [hU1Eq]
              let t := execSSub exec i (exec.K i - 1) + s + 1 - (exec.sub i (exec.K i)).tStart
              have hb := (exec.sub i (exec.K i)).secondMaxUser_bad t (by omega)
                (by dsimp [a, b, t] at hs2 ⊢; omega)
              have hidx : (exec.sub i (exec.K i)).tStart + t - 1 =
                  execSSub exec i (exec.K i - 1) + s := by dsimp [t]; omega
              rwa [hidx] at hb
      have hstep := age_add_of_unserved initAge (execSSub exec i (exec.K i - 1)) (a + b)
        (exec.intv (i + 1)).maxUser hunserved
      have hAge1 := age_eq_one_of_isServed initAge
        (by have := (exec.sub i (exec.K i - 1)).one_le_tStart; omega)
        (execSSub_isServed exec hiPrev (j := exec.K i - 1) (by omega))
      rw [← hUserEq] at hAge1; rw [hTot, hAge1] at hstep
      have hOpt1 : (1 : ℝ) ≤
          (age σ πOpt initAge (exec.intv (i + 1)).tStart (exec.intv (i + 1)).maxUser : ℝ) := by
        exact_mod_cast one_le_age σ πOpt initAge (exec.intv (i + 1)).one_le_tStart _
      have hMA : (age σ πMA initAge (exec.intv (i + 1)).tStart (exec.intv (i + 1)).maxUser : ℝ) =
          1 + ((a + b : ℕ) : ℝ) := by exact_mod_cast hstep
      change _ ≤ ((a + b : ℕ) : ℝ)
      linarith

private lemma exec_potential_step {M : ℕ} {σ : ChannelEnv 3} {πMA : Schedule 3}
    {initAge : Fin 3 → ℕ} (exec : ThreeUserIntervalExecution M σ πMA initAge)
    (πOpt : Schedule 3) {i : ℕ} (hi : i < M) :
    3 * intervalCostReal σ πMA initAge (exec.intv i).tStart (exec.intv i).length +
        3 / 2 * (execD1 exec πOpt (i + 1) : ℝ) ^ 2 +
        5 / 2 * (execR exec (i + 1) : ℝ) ^ 2 ≤
      8 * intervalCostReal σ πOpt initAge (exec.intv i).tStart (exec.intv i).length +
        3 / 2 * (execD1 exec πOpt i : ℝ) ^ 2 + 5 / 2 * (execR exec i : ℝ) ^ 2 := by
  let subCost (π : Schedule 3) (j : ℕ) : ℝ :=
    (intervalUserCost σ π initAge (exec.sub i j).tStart (exec.sub i j).length
        (exec.sub i j).secondMaxUser : ℝ) +
      (intervalUserCost σ π initAge (exec.sub i j).tStart (exec.sub i j).length
        (exec.sub i j).thirdMaxUser : ℝ)
  have hDecomp (π : Schedule 3) :
      intervalCostReal σ π initAge (exec.intv i).tStart (exec.intv i).length =
        (intervalUserCost σ π initAge (exec.intv i).tStart (exec.intv i).length
          (exec.intv i).maxUser : ℝ) + ∑ j ∈ Finset.range (exec.K i + 1), subCost π j :=
    exec_intervalCostReal_decomp exec π hi
  have hd1 := exec_d1_bound exec πOpt hi
  have hInv := exec_u2_invariants exec πOpt hi
  have hMaxDiff :
      (intervalUserCost σ πMA initAge (exec.intv i).tStart (exec.intv i).length
          (exec.intv i).maxUser : ℝ) ≤
        (intervalUserCost σ πOpt initAge (exec.intv i).tStart (exec.intv i).length
          (exec.intv i).maxUser : ℝ) +
          (execD1 exec πOpt i : ℝ) * ((exec.intv i).length : ℝ) := by
    have hsum := sum_max_age_diff_eq (exec.intv i) πOpt
    have hd1' : (intervalAgeMA (exec.intv i) (exec.intv i).maxUser 1 : ℝ) -
        (intervalAgeOPT (exec.intv i) πOpt (exec.intv i).maxUser 1 : ℝ) ≤
          (execD1 exec πOpt i : ℝ) := by simpa [intervalAgeMA_one, intervalAgeOPT_one] using hd1
    have hmul := mul_le_mul_of_nonneg_right hd1' (Nat.cast_nonneg (exec.intv i).length)
    simp only [intervalAgeMA_def, intervalAgeOPT_def] at hsum hmul
    rw [Finset.sum_sub_distrib] at hsum
    simp only [intervalUserCost_def]; push_cast; linarith
  have h18 := eq18_opt_maxUser_quadratic_ge (exec.intv i) πOpt
  have hU1Quad : ((exec.intv i).length : ℝ) ^ 2 ≤
      5 / 2 * ((exec.intv i).length : ℝ) ^ 2 -
        3 * (execD1 exec πOpt i : ℝ) * ((exec.intv i).length : ℝ) +
        3 / 2 * (execD1 exec πOpt i : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (((exec.intv i).length : ℝ) - (execD1 exec πOpt i : ℝ))]
  let lsub : ℕ → ℕ := fun j =>
    if j = 0 then execR exec i else (exec.sub i j).tStart - execSSub exec i (j - 1)
  have hlsubBound : ∀ j < exec.K i + 1,
      (age σ πMA initAge (exec.sub i j).tStart (exec.sub i j).secondMaxUser : ℝ) -
        (age σ πOpt initAge (exec.sub i j).tStart (exec.sub i j).secondMaxUser : ℝ) ≤
          (lsub j : ℝ) := by
    intro j hj
    cases j with
    | zero =>
      rw [exec.sub_zero_tStart i hi, hInv.1]
      have hOpt1 : (1 : ℝ) ≤
          (age σ πOpt initAge (exec.intv i).tStart (exec.sub i 0).secondMaxUser : ℝ) := by
        exact_mod_cast one_le_age σ πOpt initAge (exec.intv i).one_le_tStart _
      simp only [lsub, ↓reduceIte]; push_cast; linarith
    | succ j => simpa [lsub] using (exec_sub_lsub_properties exec πOpt hi (by omega)).2.1
  have hSubUpper : ∀ j < exec.K i + 1,
      subCost πMA j ≤ subCost πOpt j + (lsub j : ℝ) * ((exec.sub i j).length : ℝ) :=
    fun j hj => subInterval_second_third_userCost_le exec.isMACSIT (exec.sub i j) πOpt
      (exec.thirdMaxUser_served_first i hi j hj) (hlsubBound j hj)
  have hNonfinalSum :
      3 * (∑ j ∈ Finset.range (exec.K i), subCost πMA j) + 5 / 2 * (lsub (exec.K i) : ℝ) ^ 2 ≤
        8 * (∑ j ∈ Finset.range (exec.K i), subCost πOpt j) + 5 / 2 * (execR exec i : ℝ) ^ 2 := by
    have htele := Finset.sum_range_sub (fun j => 5 / 2 * (lsub j : ℝ) ^ 2) (exec.K i)
    have hsum :
        ∑ j ∈ Finset.range (exec.K i),
            (3 * subCost πMA j + (5 / 2 * (lsub (j + 1) : ℝ) ^ 2 - 5 / 2 * (lsub j : ℝ) ^ 2)) ≤
          ∑ j ∈ Finset.range (exec.K i), 8 * subCost πOpt j := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      have hprop := exec_sub_lsub_properties exec πOpt hi hj'
      have hLow := opt_subinterval_nonfinal_quadratic_ge (exec.sub i j) πOpt hprop.1 hprop.2.2
      have hUp := hSubUpper j (by omega)
      have hPot := threeUser_nonfinal_subinterval_potential_nonneg (lsub j : ℝ)
        ((exec.sub i j).length : ℝ)
      have hlEq : lsub (j + 1) = (exec.sub i (j + 1)).tStart - execSSub exec i j := by simp [lsub]
      rw [hlEq]; linarith
    rw [Finset.sum_add_distrib, htele, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hl0 : lsub 0 = execR exec i := by simp [lsub]
    rw [hl0] at hsum; linarith
  have hTailProps : i + 1 < M →
      execR exec (i + 1) ≤ (exec.sub i (exec.K i)).length ∧
        ∀ t : ℕ, (exec.sub i (exec.K i)).length - execR exec (i + 1) + 2 ≤ t →
          t ≤ (exec.sub i (exec.K i)).length →
          σ ((exec.sub i (exec.K i)).tStart + t - 1)
            (exec.sub i (exec.K i)).thirdMaxUser = ChannelState.bad := by
    intro hNext
    have hrEq : execR exec (i + 1) = (exec.sub i (exec.K i)).tStart +
        (exec.sub i (exec.K i)).length - execSSub exec i (exec.K i) := by
      simp only [execR, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hNext,
        Nat.add_sub_cancel]
      rw [exec.intv_adjacent i hNext, exec_sub_last_end_eq exec hi]
    have hge := execSSub_ge exec hi (j := exec.K i) (by omega)
    have := execSSub_ge exec hi (j := exec.K i) (by omega)
    have := execSSub_le exec hi (j := exec.K i) (by omega)
    have := (exec.sub i (exec.K i)).one_le_length
    have htail := execSSub_third_bad_tail exec hi (j := exec.K i) (by omega)
    rw [← hrEq] at htail; exact ⟨by omega, htail⟩
  have hrNext_cost :
      ((exec.sub i (exec.K i)).length : ℝ) ^ 2 / 2 + (execR exec (i + 1) : ℝ) ^ 2 / 2 ≤
        subCost πOpt (exec.K i) := by
    by_cases hNext : i + 1 < M
    · exact opt_subinterval_nonfinal_quadratic_ge (exec.sub i (exec.K i)) πOpt
        (hTailProps hNext).1 (hTailProps hNext).2
    · rw [show execR exec (i + 1) = 0 by simp [execR, hNext]]
      simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero]
      exact eq19_opt_subinterval_final_trajectory_ge (exec.sub i (exec.K i)) πOpt
  rw [hDecomp πMA, hDecomp πOpt, Finset.sum_range_succ, Finset.sum_range_succ]
  by_cases hK0 : exec.K i = 0
  · have hSubLen : (exec.sub i 0).length = (exec.intv i).length := by
      have hsum := exec_intv_length_eq_sum exec hi; rw [hK0] at hsum; simpa using hsum.symm
    have hFinalUp := hSubUpper 0 (by omega)
    rw [show lsub 0 = execR exec i by simp [lsub], hSubLen] at hFinalUp
    rw [hK0, hSubLen] at hrNext_cost
    rw [hK0]
    simp only [Finset.range_zero, Finset.sum_empty, zero_add]
    by_cases hNext : i + 1 < M
    · by_cases hOptNext : IsServed σ πOpt (exec.intv (i + 1)).tStart (exec.intv (i + 1)).maxUser
      · have hD1Next : execD1 exec πOpt (i + 1) = execR exec i + (exec.intv i).length := by
          simp [execD1, hNext, hK0, hOptNext]
        have hRY : (execR exec i : ℝ) * ((exec.intv i).length : ℝ) +
            ((exec.intv i).length : ℝ) ^ 2 + (execR exec (i + 1) : ℝ) ^ 2 / 2 ≤
            (intervalUserCost σ πOpt initAge (exec.intv i).tStart (exec.intv i).length
              (exec.intv i).maxUser : ℝ) + subCost πOpt 0 := by
          by_cases hOptCurr : IsServed σ πOpt (exec.intv i).tStart (exec.sub i 0).secondMaxUser
          · have := opt_userCost_from_init_ge πOpt initAge (exec.intv i).one_le_tStart
              (exec.intv i).maxUser (exec.intv i).maxUser_bad
            have hcast : (execR exec i : ℝ) + 1 ≤
                (age σ πOpt initAge (exec.intv i).tStart (exec.intv i).maxUser : ℝ) := by
              exact_mod_cast hInv.2.2 hOptCurr
            have := mul_le_mul_of_nonneg_right (le_sub_right_of_add_le hcast)
              (Nat.cast_nonneg (exec.intv i).length)
            linarith
          · have hu2 := opt_userCost_from_init_ge πOpt initAge (exec.sub i 0).one_le_tStart
              (exec.sub i 0).secondMaxUser (exec.sub i 0).secondMaxUser_bad
            have hcast : (execR exec i : ℝ) + 1 ≤
                (age σ πOpt initAge (exec.intv i).tStart (exec.sub i 0).secondMaxUser : ℝ) := by
              exact_mod_cast hInv.2.1 hOptCurr
            rw [← exec.sub_zero_tStart i hi] at hcast
            have hmul := mul_le_mul_of_nonneg_right (le_sub_right_of_add_le hcast)
              (Nat.cast_nonneg (exec.sub i 0).length)
            have hTP := hTailProps hNext; rw [hK0] at hTP
            have hu3 := opt_userCost_tail_half_sq_ge πOpt initAge
              (exec.sub i 0).one_le_tStart hTP.1 (exec.sub i 0).thirdMaxUser hTP.2
            dsimp [subCost]; rw [hSubLen] at hu2 hmul hu3 ⊢; linarith
        have := threeUser_k0_served_next_step (y := ((exec.intv i).length : ℝ))
          (d₁ := (execD1 exec πOpt i : ℝ)) (r := (execR exec i : ℝ))
          (rNext := (execR exec (i + 1) : ℝ))
        rw [hD1Next]; push_cast; linarith
      · have := threeUser_k0_unserved_next_step (y := ((exec.intv i).length : ℝ))
          (d₁ := (execD1 exec πOpt i : ℝ)) (r := (execR exec i : ℝ))
          (rNext := (execR exec (i + 1) : ℝ))
        rw [show execD1 exec πOpt (i + 1) = execR exec i by simp [execD1, hNext, hK0, hOptNext]]
        linarith
    · have hStep := threeUser_k0_unserved_next_step (y := ((exec.intv i).length : ℝ))
        (d₁ := (execD1 exec πOpt i : ℝ)) (r := (execR exec i : ℝ)) (rNext := 0)
      have : (0 : ℝ) ≤ 3 / 2 * (execR exec i : ℝ) ^ 2 := by positivity
      rw [show execD1 exec πOpt (i + 1) = 0 by simp [execD1, hNext]]
      rw [show execR exec (i + 1) = 0 by simp [execR, hNext]] at hrNext_cost ⊢
      simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div,
        add_zero] at hStep hrNext_cost ⊢
      linarith
  · have hK1 : 1 ≤ exec.K i := Nat.pos_of_ne_zero hK0
    have hFinalUp := hSubUpper (exec.K i) (by omega)
    have hLsubK : lsub (exec.K i) =
        (exec.sub i (exec.K i)).tStart - execSSub exec i (exec.K i - 1) := by simp [lsub, hK0]
    have hPrevGe := execSSub_ge exec hi (j := exec.K i - 1) (by omega)
    have hPrevAdj := exec.sub_adjacent i hi (exec.K i - 1) (by omega)
    rw [show exec.K i - 1 + 1 = exec.K i by omega] at hPrevAdj
    have hTwoLe := exec_sub_two_lengths_le exec hi hK1
    have habLeY : (lsub (exec.K i) : ℝ) + ((exec.sub i (exec.K i)).length : ℝ) ≤
        ((exec.intv i).length : ℝ) := by
      exact_mod_cast (show lsub (exec.K i) + (exec.sub i (exec.K i)).length ≤ (exec.intv i).length
        by rw [hLsubK, hPrevAdj]; omega)
    have := threeUser_final_subinterval_potential_step (y := ((exec.intv i).length : ℝ))
      (a := (lsub (exec.K i) : ℝ)) (b := ((exec.sub i (exec.K i)).length : ℝ))
      (rNext := (execR exec (i + 1) : ℝ)) (Nat.cast_nonneg _) (Nat.cast_nonneg _) habLeY
    have hD1NextSq : (execD1 exec πOpt (i + 1) : ℝ) ^ 2 ≤
        ((lsub (exec.K i) : ℝ) + ((exec.sub i (exec.K i)).length : ℝ)) ^ 2 := by
      by_cases hNext : i + 1 < M
      · rw [show execD1 exec πOpt (i + 1) = lsub (exec.K i) + (exec.sub i (exec.K i)).length by
          simp [execD1, hNext, hK0, hLsubK]]; push_cast; exact le_rfl
      · rw [show execD1 exec πOpt (i + 1) = 0 by simp [execD1, hNext]]
        simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
    linarith

/-- Repaired **Proposition 2** (trajectory form, Section III-B & Appendix):
For any $N = 3$ `ThreeUserIntervalExecution` of $M \ge 1$ intervals (covering both Case 1
$K_i \ge 1$ and Case 2/3 $K_i = 0$ transitions) and any comparison schedule $\pi_{\mathrm{opt}}$,
the ratio of total `MA-CSIT` AoI cost to total `OPT` AoI cost across all $M$ intervals is at most
$\frac{8}{3}$. -/
theorem prop2_threeUser_trajectory_competitive_ratio_le_eight_thirds {M : ℕ} (hM : 1 ≤ M)
    {σ : ChannelEnv 3} {πMA : Schedule 3} {initAge : Fin 3 → ℕ}
    (exec : ThreeUserIntervalExecution M σ πMA initAge) (πOpt : Schedule 3) :
    HasCompetitiveRatioBound (8 / 3)
      (∑ i ∈ Finset.range M,
        intervalCostReal σ πMA initAge (exec.intv i).tStart (exec.intv i).length)
      (∑ i ∈ Finset.range M,
        intervalCostReal σ πOpt initAge (exec.intv i).tStart (exec.intv i).length) := by
  have htele := Finset.sum_range_sub (fun i =>
    3 / 2 * (execD1 exec πOpt i : ℝ) ^ 2 + 5 / 2 * (execR exec i : ℝ) ^ 2) M
  have hsum :
      ∑ i ∈ Finset.range M,
          (3 * intervalCostReal σ πMA initAge (exec.intv i).tStart (exec.intv i).length +
            ((3 / 2 * (execD1 exec πOpt (i + 1) : ℝ) ^ 2 +
                5 / 2 * (execR exec (i + 1) : ℝ) ^ 2) -
              (3 / 2 * (execD1 exec πOpt i : ℝ) ^ 2 + 5 / 2 * (execR exec i : ℝ) ^ 2))) ≤
        ∑ i ∈ Finset.range M,
          8 * intervalCostReal σ πOpt initAge (exec.intv i).tStart (exec.intv i).length :=
    Finset.sum_le_sum fun i hi => by
      linarith [exec_potential_step exec πOpt (Finset.mem_range.mp hi)]
  rw [Finset.sum_add_distrib, htele, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have : (0 : ℝ) ≤ 3 / 2 * (execD1 exec πOpt M : ℝ) ^ 2 + 5 / 2 * (execR exec M : ℝ) ^ 2 := by
    positivity
  rw [show execD1 exec πOpt 0 = 0 by rfl, show execR exec 0 = 0 by rfl] at hsum
  simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, sub_zero] at hsum
  refine hasCompetitiveRatioBound_of_le ?_ (by linarith)
  have := eq18_opt_maxUser_quadratic_ge (exec.intv 0) πOpt
  have : (1 : ℝ) ≤ ((exec.intv 0).length : ℝ) := by exact_mod_cast (exec.intv 0).one_le_length
  have h0cost : 0 < intervalCostReal σ πOpt initAge
      (exec.intv 0).tStart (exec.intv 0).length := by
    rw [intervalCostReal_def, intervalCost_eq_sum_users, Nat.cast_sum]
    have := Finset.single_le_sum (f := fun u : Fin 3 =>
      (intervalUserCost σ πOpt initAge (exec.intv 0).tStart (exec.intv 0).length u : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ (exec.intv 0).maxUser)
    nlinarith
  have := Finset.single_le_sum
    (f := fun i => intervalCostReal σ πOpt initAge (exec.intv i).tStart (exec.intv i).length)
    (fun i _ => intervalCostReal_nonneg σ πOpt initAge (exec.intv i).tStart (exec.intv i).length)
    (Finset.mem_range.mpr hM)
  linarith

end

end Papers.arxiv_2109_12353
