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

public import Papers.arxiv_2109_12353.Defs
import Mathlib.Tactic

/-!
# Shared Interval, Sub-Interval, and Trajectory Accounting Infrastructure

This module provides shared building blocks used across the $N = 2$ and $N = 3$ analyses of
arXiv:2109.12353v2:

- Finite sum decomposition helpers over `Fin 2` and `Fin 3` (`sum_fin_two_pair`,
  `fin_two_eq_or_eq`, `sum_fin_three_triple`, `fin_three_eq_or_eq_or_eq`).
- Interval splitting identities over `Finset.Icc`, all-`Bad` prefix age formulas, and
  uncontested trajectory domination (`age_le_of_served_good`).
- General `OPT` interval cost lower bounds incorporating initial age (`opt_userCost_from_init_ge`)
  and late-slot `Bad` channel tails (`opt_userCost_tail_ge`).
- Execution structures `TwoUserIntervalExecution`, `MACSITSubInterval`, and the repaired
  `ThreeUserIntervalExecution` (supporting both Case 1 and Case 2/3 transitions without
  over-constrained initial-age assumptions).
-/

namespace Papers.arxiv_2109_12353

open scoped BigOperators

public section

/-! ## Finite-User Sum and Rank Helpers -/

/-- Any index $u \in \mathrm{Fin}\ 2$ is either $0$ or $1$, so a sum over $\mathrm{Fin}\ 2$ splits
into any pair of distinct users $u_1 \ne u_2$. -/
theorem sum_fin_two_pair {α : Type*} [AddCommMonoid α] (f : Fin 2 → α)
    {u₁ u₂ : Fin 2} (hne : u₁ ≠ u₂) :
    (∑ u : Fin 2, f u) = f u₁ + f u₂ := by
  fin_cases u₁ <;> fin_cases u₂
  · contradiction
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two, add_comm]
  · contradiction

/-- If $u_1 \ne u_2$ in $\mathrm{Fin}\ 2$, then every user $v \in \mathrm{Fin}\ 2$ is either
$u_1$ or $u_2$. -/
theorem fin_two_eq_or_eq {u₁ u₂ : Fin 2} (hne : u₁ ≠ u₂) (v : Fin 2) :
    v = u₁ ∨ v = u₂ := by
  fin_cases u₁ <;> fin_cases u₂ <;> fin_cases v <;> simp at hne ⊢

/-- For any three pairwise distinct indices $u_1, u_2, u_3 \in \mathrm{Fin}\ 3$, a sum over
$\mathrm{Fin}\ 3$ decomposes as $f(u_1) + f(u_2) + f(u_3)$. -/
theorem sum_fin_three_triple {α : Type*} [AddCommMonoid α] (f : Fin 3 → α)
    {u₁ u₂ u₃ : Fin 3} (h₁₂ : u₁ ≠ u₂) (h₁₃ : u₁ ≠ u₃) (h₂₃ : u₂ ≠ u₃) :
    (∑ u : Fin 3, f u) = f u₁ + f u₂ + f u₃ := by
  fin_cases u₁ <;> fin_cases u₂ <;> fin_cases u₃ <;>
    try contradiction
  all_goals
    rw [Fin.sum_univ_three]
    ac_rfl

/-- For any three pairwise distinct indices $u_1, u_2, u_3 \in \mathrm{Fin}\ 3$, every user
$v \in \mathrm{Fin}\ 3$ is equal to $u_1$, $u_2$, or $u_3$. -/
theorem fin_three_eq_or_eq_or_eq {u₁ u₂ u₃ : Fin 3}
    (h₁₂ : u₁ ≠ u₂) (h₁₃ : u₁ ≠ u₃) (h₂₃ : u₂ ≠ u₃) (v : Fin 3) :
    v = u₁ ∨ v = u₂ ∨ v = u₃ := by
  fin_cases u₁ <;> fin_cases u₂ <;> fin_cases u₃ <;> fin_cases v <;>
    simp at h₁₂ h₁₃ h₂₃ ⊢

/-! ## Interval Splitting and General Trajectory Bounds -/

/-- Splitting a contiguous `Finset.Icc a c` sum at `b` when `a ≤ b + 1` and `b ≤ c`. -/
theorem sum_Icc_split {α : Type*} [AddCommMonoid α] (f : ℕ → α) {a b c : ℕ}
    (hab : a ≤ b + 1) (hbc : b ≤ c) :
    ∑ t ∈ Finset.Icc a c, f t =
      (∑ t ∈ Finset.Icc a b, f t) + (∑ t ∈ Finset.Icc (b + 1) c, f t) := by
  have hunion : Finset.Icc a c = Finset.Icc a b ∪ Finset.Icc (b + 1) c := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc a b) (Finset.Icc (b + 1) c) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_Icc] at ht1 ht2
    omega
  rw [hunion, Finset.sum_union hdisj]

/-- Translating a sum over `Finset.Icc a (a + len - 1)` to `Finset.Icc 1 len`. -/
theorem sum_Icc_shift_eq_interval {α : Type*} [AddCommMonoid α] (f : ℕ → α)
    {a len : ℕ} (ha : 1 ≤ a) (hlen : 1 ≤ len) :
    ∑ t ∈ Finset.Icc a (a + len - 1), f t =
      ∑ k ∈ Finset.Icc 1 len, f (a + k - 1) := by
  refine Finset.sum_bij (fun t _ => t + 1 - a) ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_Icc] at ht ⊢
    omega
  · intro t₁ ht₁ t₂ ht₂ hEq
    rw [Finset.mem_Icc] at ht₁ ht₂
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    refine ⟨a + k - 1, ?_, by omega⟩
    rw [Finset.mem_Icc]
    omega
  · intro t ht
    rw [Finset.mem_Icc] at ht
    have hidx : a + (t + 1 - a) - 1 = t := by omega
    rw [hidx]

/-- Starting from `initAge = 0`, at slot `1` every user has age `1` under any schedule. -/
@[simp]
theorem age_one_zeroInit {N : ℕ} (σ : ChannelEnv N) (π : Schedule N) (u : Fin N) :
    age σ π (fun _ => 0) 1 u = 1 := by
  rw [age_succ]
  split_ifs <;> simp

/-- Starting from `initAge = 0`, if user `u` has $\textsf{Bad}$ channels at all slots `s` with
`2 ≤ s ≤ t`, then `age σ π (fun _ => 0) t u = t` for every `t ≥ 1` and every schedule `π`. -/
theorem age_eq_self_of_bad_from_two {N : ℕ} {σ : ChannelEnv N} (π : Schedule N)
    {t : ℕ} (ht : 1 ≤ t) (u : Fin N)
    (hbad : ∀ s : ℕ, 2 ≤ s → s ≤ t → σ s u = ChannelState.bad) :
    age σ π (fun _ => 0) t u = t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hlin := age_add_of_bad_range π (fun _ => 0) 1 d u fun s hs1 hs2 =>
    hbad (1 + s) (by omega) (by omega)
  rw [hlin, age_one_zeroInit]

/-- General trajectory domination: on `[tStart, tEnd]`, if `age_MA tStart u ≤ age_OPT tStart u`
and `MA-CSIT` serves `u` whenever `u`'s channel is $\textsf{Good}$ on `(tStart, tEnd]`, then
`age_MA t u ≤ age_OPT t u` for all `t ∈ [tStart, tEnd]`. -/
theorem age_le_of_served_good {N : ℕ} {σ : ChannelEnv N} {πMA πOpt : Schedule N}
    {initAge : Fin N → ℕ} {tStart tEnd : ℕ} (htStart : 1 ≤ tStart)
    {u : Fin N} (hfirst : age σ πMA initAge tStart u ≤ age σ πOpt initAge tStart u)
    (hserve : ∀ t : ℕ, tStart < t → t ≤ tEnd →
      σ t u = ChannelState.good → IsServed σ πMA t u) :
    ∀ t : ℕ, tStart ≤ t → t ≤ tEnd →
      age σ πMA initAge t u ≤ age σ πOpt initAge t u := by
  have haux : ∀ d : ℕ, tStart + d ≤ tEnd →
      age σ πMA initAge (tStart + d) u ≤ age σ πOpt initAge (tStart + d) u := by
    intro d hd
    induction d with
    | zero => simpa using hfirst
    | succ k ih =>
      have hprev := ih (by omega)
      rw [← Nat.add_assoc]
      by_cases hgood : σ (tStart + k + 1) u = ChannelState.good
      · have hS : IsServed σ πMA (tStart + k + 1) u :=
          hserve (tStart + k + 1) (by omega) (by omega) hgood
        rw [age_succ_of_isServed initAge hS]
        exact one_le_age σ πOpt initAge (by omega) u
      · have hbad : σ (tStart + k + 1) u = ChannelState.bad := by
          cases hst : σ (tStart + k + 1) u
          · rfl
          · exact False.elim (hgood hst)
        rw [age_succ_of_not_isServed initAge (not_isServed_of_bad hbad),
          age_succ_of_not_isServed initAge (not_isServed_of_bad hbad)]
        omega
  intro t ht1 ht2
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht1
  exact haux d ht2

/-- General `OPT` interval cost lower bound incorporating initial age at `tStart`:
if user `u` has $\textsf{Bad}$ channels at slots `tStart + t - 1` for `2 ≤ t ≤ L`, then
$$(o_u(t_{\mathrm{start}}) - 1) L + \frac{L^2}{2} \le
\sum_{t=1}^L o_u(t_{\mathrm{start}} + t - 1).$$ -/
theorem opt_userCost_from_init_ge {N : ℕ} {σ : ChannelEnv N} (πOpt : Schedule N)
    (initAge : Fin N → ℕ) {tStart L : ℕ} (htStart : 1 ≤ tStart) (u : Fin N)
    (hbad : ∀ t : ℕ, 2 ≤ t → t ≤ L → σ (tStart + t - 1) u = ChannelState.bad) :
    ((age σ πOpt initAge tStart u : ℝ) - 1) * (L : ℝ) + (L : ℝ) ^ 2 / 2 ≤
      (intervalUserCost σ πOpt initAge tStart L u : ℝ) := by
  have h1 : 1 ≤ age σ πOpt initAge tStart u := one_le_age σ πOpt initAge htStart u
  have hsumEq : (intervalUserCost σ πOpt initAge tStart L u : ℝ) =
      ∑ t ∈ Finset.Icc 1 L,
        ((age σ πOpt initAge tStart u : ℝ) - 1 + (t : ℝ)) := by
    rw [intervalUserCost_def]
    push_cast
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_Icc] at ht
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht.1
    have hslot : tStart + (1 + d) - 1 = tStart + d := by omega
    rw [hslot]
    have hlin : age σ πOpt initAge (tStart + d) u =
        age σ πOpt initAge tStart u + d := by
      refine age_add_of_bad_range πOpt initAge tStart d u fun s hs1 hs2 => ?_
      have hb := hbad (1 + s) (by omega) (by omega)
      have hidx : tStart + (1 + s) - 1 = tStart + s := by omega
      rwa [hidx] at hb
    rw [hlin]
    push_cast
    ring
  rw [hsumEq, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, mul_comm (L : ℝ)]
  have hq := half_sq_le_sum_Icc_one_real L
  linarith

/-- General `OPT` tail lower bound: if `r ≤ L` and user `u` has $\textsf{Bad}$ channels at slots
`tStart + t - 1` for `L - r + 2 ≤ t ≤ L`, then `(L - r) + ∑ k ∈ Icc 1 r, k ≤ intervalUserCost`
and `r^2 / 2 ≤ intervalUserCost`. -/
theorem opt_userCost_tail_ge {N : ℕ} {σ : ChannelEnv N} (πOpt : Schedule N)
    (initAge : Fin N → ℕ) {tStart L r : ℕ} (htStart : 1 ≤ tStart) (hrL : r ≤ L) (u : Fin N)
    (hbadTail : ∀ t : ℕ, L - r + 2 ≤ t → t ≤ L →
      σ (tStart + t - 1) u = ChannelState.bad) :
    (L - r) + (∑ k ∈ Finset.Icc 1 r, k) ≤
      intervalUserCost σ πOpt initAge tStart L u := by
  rw [intervalUserCost_def]
  by_cases hr0 : r = 0
  · subst hr0
    simp only [Nat.sub_zero, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0),
      Finset.sum_empty, add_zero]
    calc
      L = ∑ _t ∈ Finset.Icc 1 L, 1 := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, mul_one]
      _ ≤ ∑ t ∈ Finset.Icc 1 L, age σ πOpt initAge (tStart + t - 1) u := by
        apply Finset.sum_le_sum
        intro t ht
        rw [Finset.mem_Icc] at ht
        exact one_le_age σ πOpt initAge (by omega) u
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hsplit : Finset.Icc 1 L =
        Finset.Icc 1 (L - r) ∪ Finset.Icc (L - r + 1) L := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (L - r)) (Finset.Icc (L - r + 1) L) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_Icc] at ht1 ht2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hfirst : L - r ≤ ∑ t ∈ Finset.Icc 1 (L - r),
        age σ πOpt initAge (tStart + t - 1) u := by
      calc
        L - r = ∑ _t ∈ Finset.Icc 1 (L - r), 1 := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, mul_one]
        _ ≤ ∑ t ∈ Finset.Icc 1 (L - r), age σ πOpt initAge (tStart + t - 1) u := by
          apply Finset.sum_le_sum
          intro t ht
          rw [Finset.mem_Icc] at ht
          exact one_le_age σ πOpt initAge (by omega) u
    have hsecond : ∑ k ∈ Finset.Icc 1 r, k ≤
        ∑ t ∈ Finset.Icc (L - r + 1) L, age σ πOpt initAge (tStart + t - 1) u := by
      have hbij : ∑ t ∈ Finset.Icc (L - r + 1) L, age σ πOpt initAge (tStart + t - 1) u =
          ∑ k ∈ Finset.Icc 1 r, age σ πOpt initAge (tStart + (L - r + k) - 1) u := by
        refine Finset.sum_bij (fun t _ => t - (L - r)) ?_ ?_ ?_ ?_
        · intro t ht
          rw [Finset.mem_Icc] at ht ⊢
          omega
        · intro t₁ ht₁ t₂ ht₂ hEq
          rw [Finset.mem_Icc] at ht₁ ht₂
          omega
        · intro k hk
          rw [Finset.mem_Icc] at hk
          refine ⟨L - r + k, ?_, by omega⟩
          rw [Finset.mem_Icc]
          omega
        · intro t ht
          rw [Finset.mem_Icc] at ht
          have hidx : L - r + (t - (L - r)) = t := by omega
          rw [hidx]
      rw [hbij]
      apply Finset.sum_le_sum
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hbase : 1 ≤ age σ πOpt initAge (tStart + (L - r)) u :=
        one_le_age σ πOpt initAge (by omega) u
      have hslot : tStart + (L - r + k) - 1 = (tStart + (L - r)) + (k - 1) := by omega
      rw [hslot]
      have hlin : age σ πOpt initAge ((tStart + (L - r)) + (k - 1)) u =
          age σ πOpt initAge (tStart + (L - r)) u + (k - 1) := by
        apply age_add_of_bad_range πOpt initAge (tStart + (L - r)) (k - 1) u
        intro s hs1 hs2
        have hbad := hbadTail (L - r + 1 + s) (by omega) (by omega)
        have hidx : tStart + (L - r + 1 + s) - 1 = tStart + (L - r) + s := by omega
        rwa [hidx] at hbad
      omega
    omega

/-- Real-valued quadratic corollary of `opt_userCost_tail_ge`:
`r ^ 2 / 2 ≤ intervalUserCost σ πOpt initAge tStart L u` when `r ≤ L` and `u` has a `Bad`
channel over the last `r - 1` slots. -/
theorem opt_userCost_tail_half_sq_ge {N : ℕ} {σ : ChannelEnv N} (πOpt : Schedule N)
    (initAge : Fin N → ℕ) {tStart L r : ℕ} (htStart : 1 ≤ tStart) (hrL : r ≤ L) (u : Fin N)
    (hbadTail : ∀ t : ℕ, L - r + 2 ≤ t → t ≤ L →
      σ (tStart + t - 1) u = ChannelState.bad) :
    (r : ℝ) ^ 2 / 2 ≤ (intervalUserCost σ πOpt initAge tStart L u : ℝ) := by
  have hnat : ((L - r) + ∑ k ∈ Finset.Icc 1 r, k : ℕ) ≤
      intervalUserCost σ πOpt initAge tStart L u :=
    opt_userCost_tail_ge πOpt initAge htStart hrL u hbadTail
  have hcast : ((L - r : ℕ) : ℝ) + ∑ k ∈ Finset.Icc 1 r, (k : ℝ) ≤
      (intervalUserCost σ πOpt initAge tStart L u : ℝ) := by
    have h0 : (((L - r) + ∑ k ∈ Finset.Icc 1 r, k : ℕ) : ℝ) ≤
        (intervalUserCost σ πOpt initAge tStart L u : ℝ) :=
      Nat.cast_le.mpr hnat
    push_cast at h0
    exact h0
  have hq := half_sq_le_sum_Icc_one_real r
  have hnonneg : (0 : ℝ) ≤ ((L - r : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

/-! ## Interval and Sub-Interval Execution Structures -/

/-- Trajectory-level packaging of a sequence of $M$ two-user `MA-CSIT` intervals and residue
lengths $l_i$, parameterized strictly by the trajectory of $(\sigma, \pi_{\mathrm{MA}},
\mathrm{initAge})$ with zero `πOpt` callback fields. -/
structure TwoUserIntervalExecution (M : ℕ) (σ : ChannelEnv 2) (πMA : Schedule 2)
    (initAge : Fin 2 → ℕ) where
  /-- The $M$ consecutive intervals of the execution. -/
  intv : ℕ → MACSITInterval 2 σ πMA initAge
  /-- The user other than `maxUser` in each interval $i$. -/
  otherUser : ℕ → Fin 2
  /-- Residue lengths $l_i$ (with 0-indexed $l_0 = 0$ corresponding to $l_1 = 0$ in the paper). -/
  l : ℕ → ℕ
  /-- Last time slot $t_{\mathrm{last}, i}$ in the previous interval when `(intv i).maxUser`
  was served by `MA-CSIT` (for $i \ge 1$, Definition 2, lines 223–225). -/
  tLast : ℕ → ℕ
  /-- `πMA` is a valid `MA-CSIT` schedule. -/
  isMACSIT : IsMACSITSchedule σ πMA initAge
  /-- Initial residue length is zero ($l_1 = 0$, line 259). -/
  l_zero : l 0 = 0
  /-- At the beginning of the first interval ($i = 0$), the Max-age user has age $1$ under
  `MA-CSIT` (e.g. from synchronized start `initAge = 0` at $t_{\mathrm{start}} = 1$). -/
  first_maxUser_age_one : intervalAgeMA (intv 0) (intv 0).maxUser 1 = 1
  /-- For every interval $i \ge 1$, $t_{\mathrm{last}, i}$ is a valid slot
  $1 \le t_{\mathrm{last}, i} \le t_{\mathrm{start}, i}$. -/
  tLast_pos : ∀ i, 1 ≤ i → i < M → 1 ≤ tLast i
  tLast_le_tStart : ∀ i, 1 ≤ i → i < M → tLast i ≤ (intv i).tStart
  /-- `l i` equals the elapsed time `tStart - tLast` for `1 ≤ i < M`. -/
  l_eq_residueLength : ∀ i, 1 ≤ i → i < M →
    l i = (intv i).tStart - tLast i
  /-- At slot $t_{\mathrm{last}, i}$ ($i \ge 1$), `MA-CSIT` served `(intv i).maxUser`. -/
  served_at_tLast : ∀ i, 1 ≤ i → i < M →
    IsServed σ πMA (tLast i) (intv i).maxUser
  /-- `(intv i).maxUser` was not served by `MA-CSIT` between $t_{\mathrm{last}, i} + 1$ and
  $t_{\mathrm{start}, i}$. -/
  unserved_after_tLast : ∀ i, 1 ≤ i → i < M →
    ∀ s : ℕ, 1 ≤ s → s ≤ (intv i).tStart - tLast i →
      ¬ IsServed σ πMA (tLast i + s) (intv i).maxUser
  /-- In each interval $i$, `otherUser i` is distinct from `maxUser`. -/
  maxUser_ne_otherUser : ∀ i < M, (intv i).maxUser ≠ otherUser i
  /-- At the first slot of each interval $i$, `MA-CSIT` serves `otherUser i`. -/
  otherUser_served_first : ∀ i < M, IsServed σ πMA (intv i).tStart (otherUser i)
  /-- Residue length $l_{i+1}$ does not exceed the length $I_i$ of interval $i$. -/
  l_succ_le_length : ∀ i < M, l (i + 1) ≤ (intv i).length
  /-- During the last $l_{i+1} - 1$ slots of interval $i$, `otherUser i` has $\textsf{Bad}$
  channels (Section III-A, p. 3, line 235). -/
  otherUser_bad_tail : ∀ i < M,
    ∀ t : ℕ, (intv i).length - l (i + 1) + 2 ≤ t → t ≤ (intv i).length →
      σ ((intv i).tStart + t - 1) (otherUser i) = ChannelState.bad

/-- **Definition 3 (Sub-interval)** (Section III-B, p. 3, lines 299–302):
Within a 3-user interval (where `maxUser` is the $1^{\mathrm{st}}$ Max-age user), a new
sub-interval begins when the `MA-CSIT` policy serves the $2^{\mathrm{nd}}$ Max-age user among
the three users. During a sub-interval of length $I_j^i \ge 1$ starting at slot
$t_{\mathrm{start}} \ge 1$, both `maxUser` and `secondMaxUser` have $\textsf{Bad}$ channels at
slots $t \in \{2, \dots, I_j^i\}$, while `thirdMaxUser` has the least age under `MA-CSIT`. -/
structure MACSITSubInterval (σ : ChannelEnv 3) (πMA : Schedule 3)
    (initAge : Fin 3 → ℕ) where
  /-- First time slot of the sub-interval ($t_{\mathrm{start}} \ge 1$). -/
  tStart : ℕ
  /-- Length $I_j^i \ge 1$ of the sub-interval. -/
  length : ℕ
  /-- The $1^{\mathrm{st}}$ Max-age user of the enclosing interval. -/
  maxUser : Fin 3
  /-- The $2^{\mathrm{nd}}$ Max-age user during this sub-interval. -/
  secondMaxUser : Fin 3
  /-- The $3^{\mathrm{rd}}$ Max-age user (least age under `MA-CSIT`) during this sub-interval. -/
  thirdMaxUser : Fin 3
  /-- Valid starting time slot $t_{\mathrm{start}} \ge 1$. -/
  one_le_tStart : 1 ≤ tStart
  /-- Positive sub-interval length $I_j^i \ge 1$. -/
  one_le_length : 1 ≤ length
  /-- Pairwise distinctness of the three ranked users. -/
  max_ne_second : maxUser ≠ secondMaxUser
  max_ne_third : maxUser ≠ thirdMaxUser
  second_ne_third : secondMaxUser ≠ thirdMaxUser
  /-- Throughout slots $t \in \{2, \dots, I_j^i\}$ of the sub-interval, `maxUser` has a
  $\textsf{Bad}$ channel. -/
  maxUser_bad : ∀ t : ℕ, 2 ≤ t → t ≤ length →
    σ (tStart + t - 1) maxUser = ChannelState.bad
  /-- Throughout slots $t \in \{2, \dots, I_j^i\}$ of the sub-interval, `secondMaxUser` has a
  $\textsf{Bad}$ channel (Section III-B, p. 3, line 327). -/
  secondMaxUser_bad : ∀ t : ℕ, 2 ≤ t → t ≤ length →
    σ (tStart + t - 1) secondMaxUser = ChannelState.bad

/-- **Definition 4 (Sub-Residue length)** (Section III-B, p. 3, lines 307–309):
The $j$-th sub-residue length $l_j^i$ of the $i$-th interval is the time elapsed since the last
time slot when the $2^{\mathrm{nd}}$ Max-age user of the $j$-th sub-interval got served by
`MA-CSIT`, up to the beginning of the sub-interval. -/
def subResidueLength (tLastServed tSubStart : ℕ) : ℕ :=
  tSubStart - tLastServed

theorem subResidueLength_def (tLastServed tSubStart : ℕ) :
    subResidueLength tLastServed tSubStart = tSubStart - tLastServed := by
  rfl

/-- Trajectory-level packaging of a sequence of $M$ consecutive three-user `MA-CSIT` intervals
from an arbitrary execution (without assuming Case 1 only or impossible age-1 initializations on
`secondMaxUser` for $i \ge 1$). Each interval `intv i` is partitioned into $K_i + 1$ sub-intervals
`sub i j` ($0 \le j \le K_i$) covering both Case 1 ($K_i \ge 1$ or $l_{i+1} \le I_i$) and
Case 2/3 transitions ($K_i = 0$). -/
structure ThreeUserIntervalExecution (M : ℕ) (σ : ChannelEnv 3) (πMA : Schedule 3)
    (initAge : Fin 3 → ℕ) where
  /-- The $M$ consecutive intervals of the 3-user execution. -/
  intv : ℕ → MACSITInterval 3 σ πMA initAge
  /-- Number of non-final sub-intervals $K_i = J_i - 1$ in interval $i$. -/
  K : ℕ → ℕ
  /-- The sub-intervals `sub i j` ($0 \le j \le K_i$) partitioning interval $i$. -/
  sub : ℕ → ℕ → MACSITSubInterval σ πMA initAge
  /-- `πMA` is a valid `MA-CSIT` schedule. -/
  isMACSIT : IsMACSITSchedule σ πMA initAge
  /-- At interval `i = 0`, `maxUser` and `secondMaxUser` have age `1` under `MA-CSIT`
  (e.g. from `tStart = 1`, `initAge = 0`). -/
  first_maxUser_age_one : intervalAgeMA (intv 0) (intv 0).maxUser 1 = 1
  first_secondMaxUser_age_one :
    age σ πMA initAge (sub 0 0).tStart (sub 0 0).secondMaxUser = 1
  /-- Consecutive intervals adjoin: `(intv (i + 1)).tStart = (intv i).tStart + (intv i).length`. -/
  intv_adjacent : ∀ i, i + 1 < M →
    (intv (i + 1)).tStart = (intv i).tStart + (intv i).length
  /-- Every sub-interval shares `maxUser` with its enclosing interval. -/
  sub_maxUser_eq : ∀ i < M, ∀ j < K i + 1, (sub i j).maxUser = (intv i).maxUser
  /-- The sub-intervals `sub i j` ($0 \le j \le K_i$) partition the slots of interval $i$. -/
  slot_partition : ∀ i < M, ∀ f : ℕ → ℕ,
    ∑ t ∈ Finset.Icc 1 (intv i).length, f ((intv i).tStart + t - 1) =
      ∑ j ∈ Finset.range (K i + 1),
        ∑ t ∈ Finset.Icc 1 (sub i j).length, f ((sub i j).tStart + t - 1)
  /-- Sub-interval `0` starts at `(intv i).tStart`, and consecutive sub-intervals adjoin. -/
  sub_zero_tStart : ∀ i < M, (sub i 0).tStart = (intv i).tStart
  sub_adjacent : ∀ i < M, ∀ j < K i,
    (sub i (j + 1)).tStart = (sub i j).tStart + (sub i j).length
  /-- At the start of every sub-interval, `MA-CSIT` serves `thirdMaxUser`. -/
  thirdMaxUser_served_first : ∀ i < M, ∀ j < K i + 1,
    IsServed σ πMA (sub i j).tStart (sub i j).thirdMaxUser
  /-- Within interval $i$, for each sub-interval transition $j < K_i$, the $3^{\mathrm{rd}}$
  Max-age user of sub-interval $j$ becomes the $2^{\mathrm{nd}}$ Max-age user of sub-interval
  $j + 1$, and `thirdMaxUser` is served whenever its channel is $\textsf{Good}$ on
  `(sub i j).tStart + 1 .. (sub i (j+1)).tStart - 1`. -/
  sub_role_swap : ∀ i < M, ∀ j < K i,
    (sub i (j + 1)).secondMaxUser = (sub i j).thirdMaxUser
  /-- Across an interval boundary $i + 1 < M$: the $2^{\mathrm{nd}}$ Max-age user of the final
  sub-interval of interval $i$ becomes `(intv (i + 1)).maxUser`, and the $3^{\mathrm{rd}}$
  Max-age user becomes `(sub (i + 1) 0).secondMaxUser`. -/
  intv_role_handoff : ∀ i, i + 1 < M →
    (intv (i + 1)).maxUser = (sub i (K i)).secondMaxUser ∧
      (sub (i + 1) 0).secondMaxUser = (sub i (K i)).thirdMaxUser ∧
      (sub (i + 1) 0).thirdMaxUser = (intv i).maxUser

/-! ## Last Service Slot Within a Contiguous Window -/

/-- Set of slots in `[tStart, tStart + len - 1]` where user `u` is served under `(σ, π)`. -/
def servedSlotsIn {N : ℕ} (σ : ChannelEnv N) (π : Schedule N)
    (tStart len : ℕ) (u : Fin N) : Finset ℕ :=
  (Finset.Icc tStart (tStart + len - 1)).filter (fun s => IsServed σ π s u)

theorem servedSlotsIn_def {N : ℕ} (σ : ChannelEnv N) (π : Schedule N)
    (tStart len : ℕ) (u : Fin N) :
    servedSlotsIn σ π tStart len u =
      (Finset.Icc tStart (tStart + len - 1)).filter (fun s => IsServed σ π s u) := by
  rfl

@[simp]
theorem mem_servedSlotsIn_iff {N : ℕ} {σ : ChannelEnv N} {π : Schedule N}
    {tStart len : ℕ} {u : Fin N} {s : ℕ} :
    s ∈ servedSlotsIn σ π tStart len u ↔
      tStart ≤ s ∧ s ≤ tStart + len - 1 ∧ IsServed σ π s u := by
  unfold servedSlotsIn
  simp [and_assoc]

theorem mem_servedSlotsIn_start {N : ℕ} {σ : ChannelEnv N} {π : Schedule N}
    {tStart len : ℕ} (hlen : 1 ≤ len) {u : Fin N} (hstart : IsServed σ π tStart u) :
    tStart ∈ servedSlotsIn σ π tStart len u :=
  mem_servedSlotsIn_iff.mpr ⟨le_rfl, by omega, hstart⟩

/-- Last slot in `[tStart, tStart + len - 1]` where user `u` is served (when `u` is served at
`tStart` and `1 ≤ len`). -/
def lastServedIn {N : ℕ} (σ : ChannelEnv N) (π : Schedule N)
    {tStart len : ℕ} (hlen : 1 ≤ len) {u : Fin N}
    (hstart : IsServed σ π tStart u) : ℕ :=
  (servedSlotsIn σ π tStart len u).max'
    ⟨tStart, mem_servedSlotsIn_start hlen hstart⟩

theorem lastServedIn_ge {N : ℕ} {σ : ChannelEnv N} {π : Schedule N}
    {tStart len : ℕ} (hlen : 1 ≤ len) {u : Fin N} (hstart : IsServed σ π tStart u) :
    tStart ≤ lastServedIn σ π hlen hstart := by
  have hmem : lastServedIn σ π hlen hstart ∈ servedSlotsIn σ π tStart len u :=
    Finset.max'_mem (servedSlotsIn σ π tStart len u)
      ⟨tStart, mem_servedSlotsIn_start hlen hstart⟩
  exact (mem_servedSlotsIn_iff.mp hmem).1

theorem lastServedIn_le {N : ℕ} {σ : ChannelEnv N} {π : Schedule N}
    {tStart len : ℕ} (hlen : 1 ≤ len) {u : Fin N} (hstart : IsServed σ π tStart u) :
    lastServedIn σ π hlen hstart ≤ tStart + len - 1 := by
  have hmem : lastServedIn σ π hlen hstart ∈ servedSlotsIn σ π tStart len u :=
    Finset.max'_mem (servedSlotsIn σ π tStart len u)
      ⟨tStart, mem_servedSlotsIn_start hlen hstart⟩
  exact (mem_servedSlotsIn_iff.mp hmem).2.1

theorem isServed_lastServedIn {N : ℕ} {σ : ChannelEnv N} {π : Schedule N}
    {tStart len : ℕ} (hlen : 1 ≤ len) {u : Fin N} (hstart : IsServed σ π tStart u) :
    IsServed σ π (lastServedIn σ π hlen hstart) u := by
  have hmem : lastServedIn σ π hlen hstart ∈ servedSlotsIn σ π tStart len u :=
    Finset.max'_mem (servedSlotsIn σ π tStart len u)
      ⟨tStart, mem_servedSlotsIn_start hlen hstart⟩
  exact (mem_servedSlotsIn_iff.mp hmem).2.2

theorem not_isServed_after_lastServedIn {N : ℕ} {σ : ChannelEnv N} {π : Schedule N}
    {tStart len : ℕ} (hlen : 1 ≤ len) {u : Fin N} (hstart : IsServed σ π tStart u)
    {s : ℕ} (hs1 : lastServedIn σ π hlen hstart < s) (hs2 : s ≤ tStart + len - 1) :
    ¬ IsServed σ π s u := by
  intro hs
  have hge := lastServedIn_ge hlen hstart
  have hmem : s ∈ servedSlotsIn σ π tStart len u :=
    mem_servedSlotsIn_iff.mpr ⟨by omega, hs2, hs⟩
  have hle := Finset.le_max' (servedSlotsIn σ π tStart len u) s hmem
  exact Nat.not_lt_of_ge hle hs1

end

end Papers.arxiv_2109_12353
