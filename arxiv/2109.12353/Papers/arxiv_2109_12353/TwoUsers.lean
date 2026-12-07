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

public import Papers.arxiv_2109_12353.Intervals
import Mathlib.Tactic

/-!
# Competitive Ratio of the `MA-CSIT` Policy for $N = 2$ Users

This module formalizes Section III-A (*Competitive ratio of the `MA-CSIT` policy for $N = 2$
users*) of arXiv:2109.12353v2 (the Section IV-A tightness construction and non-vacuity witness
live in `Papers/arxiv_2109_12353/TwoUsersSimulation.lean`):

- **Equation (3)** (`eq3_twoUser_intervalCost_diff`) and **Equation (5)**
  (`eq5_twoUser_intervalCost_decomp`): 2-user interval AoI cost difference decomposition using
  **Lemma 1**.
- **Lemma 2** (`lemma2_uncontested_user_age_diff_nonpos`,
  `lemma2_twoUser_other_age_diff_nonpos`): For the user other than the Max-age user, the age
  difference between `MA-CSIT` and `OPT` is non-positive throughout the interval
  ($h_2^{i,t} - o_2^{i,t} \le 0$ for all $t$, Eq. (6)).
- **Equation (7)** (`eq7_twoUser_intervalCost_le`):
  $C_{\textsf{MA-CSIT}}(I_i) \le C_{\textsf{OPT}}(I_i) + (h_1^{i,1} - o_1^{i,1}) I_i$.
- **Definition 2 (Residue-length)** (`residueLength`), the initial age-difference bound
  $h_1^{i,1} - o_1^{i,1} \le l_i$ (`maxUser_init_diff_le_residueLength`), and **Equation (8)**
  (`eq8_twoUser_intervalCost_le_add_residue`):
  $C_{\textsf{MA-CSIT}}(I_i) \le C_{\textsf{OPT}}(I_i) + l_i I_i$.
- **Equations (9)–(10)** (`eq9_opt_otherUser_cost_ge`, `eq10_opt_twoUser_intervalCost_ge`,
  `opt_twoUser_interval_quadratic_ge`): lower bound on `OPT` AoI cost per interval
  $C_{\textsf{OPT}}(I_i) \ge \sum_{k=1}^{I_i} k + I_i - l_{i+1} + \sum_{k=1}^{l_{i+1}} k \ge
  \frac{I_i^2}{2} + \frac{l_{i+1}^2}{2}$.
- **Equations (11)–(13)** and **Proposition 1** (`prop1_twoUser_competitive_ratio_le_two`,
  `prop1_twoUser_trajectory_competitive_ratio_le_two`, `prop1_twoUser_totalAoI_le_two`): For
  $N = 2$ users, the competitive ratio of the `MA-CSIT` policy satisfies
  $\eta^{\textsf{MA-CSIT}} \le 2$, both at the interval-execution level and unconditionally over
  every horizon $T \ge 1$ starting from `initAge = 0`.
-/

namespace Papers.arxiv_2109_12353

open scoped BigOperators

public section

/-! ## Equation (3) and Equation (5) -/

/-- **Equation (3)** (Section III-A, p. 2, line 175):
For $N = 2$ users with distinct user indices $u_1 \ne u_2$, the difference between the AoI costs
incurred by `MA-CSIT` and `OPT` on the $i$-th interval decomposes as
$$C_{\textsf{MA-CSIT}}(I_i) - C_{\textsf{OPT}}(I_i) =
\sum_{t=1}^{I_i} (h_{u_1}^{i,t} - o_{u_1}^{i,t}) +
\sum_{t=1}^{I_i} (h_{u_2}^{i,t} - o_{u_2}^{i,t}).$$ -/
theorem eq3_twoUser_intervalCost_diff {σ : ChannelEnv 2} {πMA : Schedule 2}
    {initAge : Fin 2 → ℕ} (intv : MACSITInterval 2 σ πMA initAge) (πOpt : Schedule 2)
    {u₂ : Fin 2} (hne : intv.maxUser ≠ u₂) :
    intervalCostReal σ πMA initAge intv.tStart intv.length -
        intervalCostReal σ πOpt initAge intv.tStart intv.length =
      (∑ t ∈ Finset.Icc 1 intv.length,
        ((intervalAgeMA intv intv.maxUser t : ℝ) -
          (intervalAgeOPT intv πOpt intv.maxUser t : ℝ))) +
      (∑ t ∈ Finset.Icc 1 intv.length,
        ((intervalAgeMA intv u₂ t : ℝ) -
          (intervalAgeOPT intv πOpt u₂ t : ℝ))) := by
  simp only [intervalCostReal_def, intervalCost_def, intervalAgeMA_def, intervalAgeOPT_def]
  push_cast
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [sum_fin_two_pair _ hne, sum_fin_two_pair _ hne]
  ring

/-- **Equation (5)** (Section III-A, p. 3, line 198):
Applying **Lemma 1** to the Max-age user $u_1 = \mathrm{intv.maxUser}$ in **Equation (3)** yields
$$C_{\textsf{MA-CSIT}}(I_i) = C_{\textsf{OPT}}(I_i) +
(h_{u_1}^{i,1} - o_{u_1}^{i,1}) I_i + \sum_{t=1}^{I_i} (h_{u_2}^{i,t} - o_{u_2}^{i,t}).$$ -/
theorem eq5_twoUser_intervalCost_decomp {σ : ChannelEnv 2} {πMA : Schedule 2}
    {initAge : Fin 2 → ℕ} (intv : MACSITInterval 2 σ πMA initAge) (πOpt : Schedule 2)
    {u₂ : Fin 2} (hne : intv.maxUser ≠ u₂) :
    intervalCostReal σ πMA initAge intv.tStart intv.length =
      intervalCostReal σ πOpt initAge intv.tStart intv.length +
        ((intervalAgeMA intv intv.maxUser 1 : ℝ) -
          (intervalAgeOPT intv πOpt intv.maxUser 1 : ℝ)) * (intv.length : ℝ) +
        (∑ t ∈ Finset.Icc 1 intv.length,
          ((intervalAgeMA intv u₂ t : ℝ) -
            (intervalAgeOPT intv πOpt u₂ t : ℝ))) := by
  have h3 := eq3_twoUser_intervalCost_diff intv πOpt hne
  rw [sum_max_age_diff_eq intv πOpt] at h3
  linarith

/-! ## Lemma 2 and Equation (7) -/

/-- General trajectory induction for **Lemma 2** (Section III-A, p. 3, lines 203–216, and
Section III-B, p. 3, line 313):
On any contiguous window of $I$ time slots starting at $t_{\mathrm{start}} \ge 1$, if user $u$ has
$h_u(t_{\mathrm{start}}) \le o_u(t_{\mathrm{start}})$ at the first slot (for example, because
`MA-CSIT` serves $u$ at $t_{\mathrm{start}}$, giving $h_u(t_{\mathrm{start}}) = 1 \le
o_u(t_{\mathrm{start}})$) and at every subsequent slot $t \in \{2, \dots, I\}$ of the window
`MA-CSIT` serves $u$ whenever $u$'s channel is $\textsf{Good}$ (because all higher-age users have
$\textsf{Bad}$ channels during the window), then $h_u \le o_u$ at every slot of the window. -/
theorem lemma2_uncontested_user_age_le {N : ℕ} {σ : ChannelEnv N} {πMA πOpt : Schedule N}
    {initAge : Fin N → ℕ} {tStart I : ℕ} (htStart : 1 ≤ tStart) {u : Fin N}
    (hfirst : age σ πMA initAge tStart u ≤ age σ πOpt initAge tStart u)
    (hserve : ∀ t : ℕ, 2 ≤ t → t ≤ I →
      σ (tStart + t - 1) u = ChannelState.good → IsServed σ πMA (tStart + t - 1) u) :
    ∀ t : ℕ, 1 ≤ t → t ≤ I →
      age σ πMA initAge (tStart + t - 1) u ≤ age σ πOpt initAge (tStart + t - 1) u := by
  have haux : ∀ d : ℕ, 1 + d ≤ I →
      age σ πMA initAge (tStart + (1 + d) - 1) u ≤
        age σ πOpt initAge (tStart + (1 + d) - 1) u := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa using hfirst
    | succ k ih =>
      intro hkI
      have hprev := ih (by omega)
      have hslot : tStart + (1 + (k + 1)) - 1 = (tStart + (1 + k) - 1) + 1 := by omega
      rw [hslot]
      by_cases hgood : σ ((tStart + (1 + k) - 1) + 1) u = ChannelState.good
      · have hServed : IsServed σ πMA ((tStart + (1 + k) - 1) + 1) u := by
          have h2 := hserve (1 + (k + 1)) (by omega) hkI
          rw [hslot] at h2
          exact h2 hgood
        rw [age_succ_of_isServed initAge hServed]
        exact one_le_age σ πOpt initAge (by omega) u
      · have hbad : σ ((tStart + (1 + k) - 1) + 1) u = ChannelState.bad := by
          cases hst : σ ((tStart + (1 + k) - 1) + 1) u
          · rfl
          · exact False.elim (hgood hst)
        have hnotMA : ¬ IsServed σ πMA ((tStart + (1 + k) - 1) + 1) u :=
          not_isServed_of_bad hbad
        have hnotOpt : ¬ IsServed σ πOpt ((tStart + (1 + k) - 1) + 1) u :=
          not_isServed_of_bad hbad
        rw [age_succ_of_not_isServed initAge hnotMA, age_succ_of_not_isServed initAge hnotOpt]
        omega
  intro t ht1 htI
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht1
  exact haux d htI

/-- Real-difference form of the general **Lemma 2** trajectory bound:
$h_u(t_{\mathrm{start}} + t - 1) - o_u(t_{\mathrm{start}} + t - 1) \le 0$ for all
$t \in \{1, \dots, I\}$. -/
theorem lemma2_uncontested_user_age_diff_nonpos {N : ℕ} {σ : ChannelEnv N}
    {πMA πOpt : Schedule N} {initAge : Fin N → ℕ} {tStart I : ℕ} (htStart : 1 ≤ tStart)
    {u : Fin N}
    (hfirst : age σ πMA initAge tStart u ≤ age σ πOpt initAge tStart u)
    (hserve : ∀ t : ℕ, 2 ≤ t → t ≤ I →
      σ (tStart + t - 1) u = ChannelState.good → IsServed σ πMA (tStart + t - 1) u)
    {t : ℕ} (ht1 : 1 ≤ t) (htI : t ≤ I) :
    (age σ πMA initAge (tStart + t - 1) u : ℝ) -
      (age σ πOpt initAge (tStart + t - 1) u : ℝ) ≤ 0 := by
  have hle : (age σ πMA initAge (tStart + t - 1) u : ℝ) ≤
      (age σ πOpt initAge (tStart + t - 1) u : ℝ) := by
    exact_mod_cast lemma2_uncontested_user_age_le htStart hfirst hserve t ht1 htI
  linarith

/-- **Lemma 2** for $N = 2$ users (Section III-A, p. 3, lines 203–216, Eq. (6)):
Under any `MA-CSIT` schedule $\pi_{\mathrm{MA}}$, if user $u_2 \ne u_{\max}$ is served by
`MA-CSIT` at the beginning of the $i$-th interval (making $u_{\max}$ the Max-age user of the
$i$-th interval), then for every time slot $t \in \{1, \dots, I_i\}$ of the interval and any
comparison schedule $\pi_{\mathrm{opt}}$ (including `OPT`),
$$h_{u_2}^{i,t} - o_{u_2}^{i,t} \le 0.$$ -/
theorem lemma2_twoUser_other_age_diff_nonpos {σ : ChannelEnv 2} {πMA : Schedule 2}
    {initAge : Fin 2 → ℕ} (hMA : IsMACSITSchedule σ πMA initAge)
    (intv : MACSITInterval 2 σ πMA initAge) (πOpt : Schedule 2)
    {u₂ : Fin 2} (hne : intv.maxUser ≠ u₂)
    (hServedFirst : IsServed σ πMA intv.tStart u₂)
    {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ intv.length) :
    (intervalAgeMA intv u₂ t : ℝ) - (intervalAgeOPT intv πOpt u₂ t : ℝ) ≤ 0 := by
  rw [intervalAgeMA_def, intervalAgeOPT_def]
  apply lemma2_uncontested_user_age_diff_nonpos intv.one_le_tStart
  · rw [age_eq_one_of_isServed initAge intv.one_le_tStart hServedFirst]
    exact one_le_age σ πOpt initAge intv.one_le_tStart u₂
  · intro s hs2 hsLen hgood
    apply isMACSIT_isServed_of_unique_good hMA (by omega) hgood
    intro v hvu
    rcases fin_two_eq_or_eq hne v with rfl | rfl
    · exact intv.maxUser_bad s hs2 hsLen
    · exact False.elim (hvu rfl)
  · exact ht1
  · exact ht2

/-- Summing **Lemma 2** over all slots $t \in \{1, \dots, I_i\}$ of the $i$-th interval gives
$\sum_{t=1}^{I_i} (h_{u_2}^{i,t} - o_{u_2}^{i,t}) \le 0$. -/
theorem sum_twoUser_other_age_diff_nonpos {σ : ChannelEnv 2} {πMA : Schedule 2}
    {initAge : Fin 2 → ℕ} (hMA : IsMACSITSchedule σ πMA initAge)
    (intv : MACSITInterval 2 σ πMA initAge) (πOpt : Schedule 2)
    {u₂ : Fin 2} (hne : intv.maxUser ≠ u₂)
    (hServedFirst : IsServed σ πMA intv.tStart u₂) :
    ∑ t ∈ Finset.Icc 1 intv.length,
      ((intervalAgeMA intv u₂ t : ℝ) - (intervalAgeOPT intv πOpt u₂ t : ℝ)) ≤ 0 := by
  apply Finset.sum_nonpos
  intro t ht
  rw [Finset.mem_Icc] at ht
  exact lemma2_twoUser_other_age_diff_nonpos hMA intv πOpt hne hServedFirst ht.1 ht.2

/-- **Equation (7)** (Section III-A, p. 3, line 219):
Combining **Lemma 1** and **Lemma 2** with **Equation (3)** simplifies the 2-user interval cost
inequality to
$$C_{\textsf{MA-CSIT}}(I_i) \le C_{\textsf{OPT}}(I_i) + (h_1^{i,1} - o_1^{i,1}) I_i.$$ -/
theorem eq7_twoUser_intervalCost_le {σ : ChannelEnv 2} {πMA : Schedule 2}
    {initAge : Fin 2 → ℕ} (hMA : IsMACSITSchedule σ πMA initAge)
    (intv : MACSITInterval 2 σ πMA initAge) (πOpt : Schedule 2)
    {u₂ : Fin 2} (hne : intv.maxUser ≠ u₂)
    (hServedFirst : IsServed σ πMA intv.tStart u₂) :
    intervalCostReal σ πMA initAge intv.tStart intv.length ≤
      intervalCostReal σ πOpt initAge intv.tStart intv.length +
        ((intervalAgeMA intv intv.maxUser 1 : ℝ) -
          (intervalAgeOPT intv πOpt intv.maxUser 1 : ℝ)) * (intv.length : ℝ) := by
  have h5 := eq5_twoUser_intervalCost_decomp intv πOpt hne
  have h2 := sum_twoUser_other_age_diff_nonpos hMA intv πOpt hne hServedFirst
  linarith

/-! ## Definition 2 (Residue-Length) and Equation (8) -/

/-- **Definition 2 (Residue-length)** (Section III-A, p. 3, lines 223–225):
The $i$-th residue-length $l_i$ is the length of time elapsed from the last slot $t_{\mathrm{last}}$
in a preceding interval when the Max-age user of the $i$-th interval got served by the `MA-CSIT`
policy, counted up to the beginning slot $t_{\mathrm{start}}$ of the $i$-th interval. -/
def residueLength (tLast tStart : ℕ) : ℕ :=
  tStart - tLast

theorem residueLength_def (tLast tStart : ℕ) :
    residueLength tLast tStart = tStart - tLast := by
  rfl

/-- Trajectory verification of the residue-length age-difference bound
$h_{u_{\max}}^{i,1} - o_{u_{\max}}^{i,1} \le l_i$ (Section III-A, p. 3, line 229, and
Section III-B, p. 3, line 292):
If the Max-age user $u_{\max}$ of interval $i$ was last served by `MA-CSIT` at slot
$t_{\mathrm{last}} \ge 1$ ($t_{\mathrm{last}} \le t_{\mathrm{start}}$) and was not served by
`MA-CSIT` during $\{t_{\mathrm{last}} + 1, \dots, t_{\mathrm{start}}\}$, then at the beginning
of interval $i$ (slot $t_{\mathrm{start}}$) its age under `MA-CSIT` is
$1 + (t_{\mathrm{start}} - t_{\mathrm{last}}) = 1 + l_i$, while its age under `OPT` is at least
$1$, so $h_{u_{\max}}^{i,1} - o_{u_{\max}}^{i,1} \le l_i$. -/
theorem maxUser_init_diff_le_residueLength {N : ℕ} {σ : ChannelEnv N} {πMA : Schedule N}
    {initAge : Fin N → ℕ} (intv : MACSITInterval N σ πMA initAge) (πOpt : Schedule N)
    {tLast : ℕ} (htLast1 : 1 ≤ tLast) (htLastLe : tLast ≤ intv.tStart)
    (hServedLast : IsServed σ πMA tLast intv.maxUser)
    (hUnservedAfter : ∀ s : ℕ, 1 ≤ s → s ≤ intv.tStart - tLast →
      ¬ IsServed σ πMA (tLast + s) intv.maxUser) :
    (intervalAgeMA intv intv.maxUser 1 : ℝ) -
        (intervalAgeOPT intv πOpt intv.maxUser 1 : ℝ) ≤
      (residueLength tLast intv.tStart : ℝ) := by
  rw [intervalAgeMA_one, intervalAgeOPT_one, residueLength_def]
  have hStartEq : tLast + (intv.tStart - tLast) = intv.tStart := by omega
  have hAgeMA : age σ πMA initAge intv.tStart intv.maxUser =
      1 + (intv.tStart - tLast) := by
    have hstep := age_add_of_unserved initAge tLast (intv.tStart - tLast)
      intv.maxUser hUnservedAfter
    rw [hStartEq, age_eq_one_of_isServed initAge htLast1 hServedLast] at hstep
    exact hstep
  have hAgeOPT : 1 ≤ age σ πOpt initAge intv.tStart intv.maxUser :=
    one_le_age σ πOpt initAge intv.one_le_tStart intv.maxUser
  have h1 : (age σ πMA initAge intv.tStart intv.maxUser : ℝ) =
      1 + ((intv.tStart - tLast : ℕ) : ℝ) := by
    exact_mod_cast hAgeMA
  have h2 : (1 : ℝ) ≤ (age σ πOpt initAge intv.tStart intv.maxUser : ℝ) := by
    exact_mod_cast hAgeOPT
  linarith

/-- **Equation (8)** (Section III-A, p. 3, line 231):
For $N = 2$ users, if $h_1^{i,1} - o_1^{i,1} \le l_i$, then
$$C_{\textsf{MA-CSIT}}(I_i) \le C_{\textsf{OPT}}(I_i) + l_i I_i.$$ -/
theorem eq8_twoUser_intervalCost_le_add_residue {σ : ChannelEnv 2} {πMA : Schedule 2}
    {initAge : Fin 2 → ℕ} (hMA : IsMACSITSchedule σ πMA initAge)
    (intv : MACSITInterval 2 σ πMA initAge) (πOpt : Schedule 2)
    {u₂ : Fin 2} (hne : intv.maxUser ≠ u₂)
    (hServedFirst : IsServed σ πMA intv.tStart u₂)
    {l_i : ℕ}
    (hl : (intervalAgeMA intv intv.maxUser 1 : ℝ) -
      (intervalAgeOPT intv πOpt intv.maxUser 1 : ℝ) ≤ (l_i : ℝ)) :
    intervalCostReal σ πMA initAge intv.tStart intv.length ≤
      intervalCostReal σ πOpt initAge intv.tStart intv.length +
        (l_i : ℝ) * (intv.length : ℝ) := by
  have h7 := eq7_twoUser_intervalCost_le hMA intv πOpt hne hServedFirst
  have hlen : (0 : ℝ) ≤ (intv.length : ℝ) := Nat.cast_nonneg intv.length
  have hmul : ((intervalAgeMA intv intv.maxUser 1 : ℝ) -
        (intervalAgeOPT intv πOpt intv.maxUser 1 : ℝ)) * (intv.length : ℝ) ≤
      (l_i : ℝ) * (intv.length : ℝ) :=
    mul_le_mul_of_nonneg_right hl hlen
  linarith

/-! ## Equations (9)–(10): Lower Bound on `OPT` Cost per Interval -/

/-- **Equation (9)** trajectory lower bound (Section III-A, p. 3, lines 235–238, and
Section III-B, p. 3, line 337):
If during an interval (or sub-interval) of length $I$ starting at $t_{\mathrm{start}} \ge 1$,
user $u$'s channel does not become $\textsf{Good}$ after the $(I - l + 1)$-th slot of the
interval (where $l \le I$), then the AoI cost incurred by user $u$ under any policy
$\pi_{\mathrm{opt}}$ (including `OPT`) over the interval is lower bounded by
$$\sum_{k=1}^{I - l} 1 + \sum_{k=1}^{l} k = I - l + \sum_{k=1}^{l} k.$$ -/
theorem eq9_opt_otherUser_cost_ge {N : ℕ} {σ : ChannelEnv N} (πOpt : Schedule N)
    (initAge : Fin N → ℕ) {tStart I l : ℕ} (htStart : 1 ≤ tStart) (hlI : l ≤ I) (u : Fin N)
    (hbadTail : ∀ t : ℕ, I - l + 2 ≤ t → t ≤ I →
      σ (tStart + t - 1) u = ChannelState.bad) :
    (I - l) + (∑ k ∈ Finset.Icc 1 l, k) ≤
      intervalUserCost σ πOpt initAge tStart I u :=
  opt_userCost_tail_ge πOpt initAge htStart hlI u hbadTail

/-- **Equation (10)** (Section III-A, p. 3, line 241):
For $N = 2$ users, the total AoI cost under the `OPT` policy on the $i$-th interval is lower
bounded by
$$C_{\textsf{OPT}}(I_i) \ge \sum_{k=1}^{I_i} k + I_i - l_{i+1} + \sum_{k=1}^{l_{i+1}} k.$$ -/
theorem eq10_opt_twoUser_intervalCost_ge {σ : ChannelEnv 2} {πMA : Schedule 2}
    {initAge : Fin 2 → ℕ} (intv : MACSITInterval 2 σ πMA initAge) (πOpt : Schedule 2)
    {u₂ : Fin 2} (hne : intv.maxUser ≠ u₂) {lNext : ℕ} (hlNext : lNext ≤ intv.length)
    (hbadTail : ∀ t : ℕ, intv.length - lNext + 2 ≤ t → t ≤ intv.length →
      σ (intv.tStart + t - 1) u₂ = ChannelState.bad) :
    (∑ k ∈ Finset.Icc 1 intv.length, k) + (intv.length - lNext) +
        (∑ k ∈ Finset.Icc 1 lNext, k) ≤
      intervalCost σ πOpt initAge intv.tStart intv.length := by
  rw [intervalCost_eq_sum_users, sum_fin_two_pair _ hne]
  have h1 := opt_maxUser_interval_cost_ge intv πOpt
  have h2 := eq9_opt_otherUser_cost_ge πOpt initAge intv.one_le_tStart hlNext u₂ hbadTail
  omega

/-- Algebraic quadratic lower bound (Section III-A, p. 3, line 254):
For $l_{i+1} \le I_i$,
$$\sum_{k=1}^{I_i} k + I_i - l_{i+1} + \sum_{k=1}^{l_{i+1}} k =
\frac{I_i(I_i + 1)}{2} + I_i + \frac{l_{i+1}(l_{i+1} + 1)}{2} - l_{i+1} \ge
\frac{I_i^2}{2} + \frac{l_{i+1}^2}{2}.$$ -/
theorem opt_twoUser_interval_quadratic_ge {I lNext : ℕ} (hl : lNext ≤ I) :
    (I : ℝ) ^ 2 / 2 + (lNext : ℝ) ^ 2 / 2 ≤
      (∑ k ∈ Finset.Icc 1 I, (k : ℝ)) + ((I : ℝ) - (lNext : ℝ)) +
        (∑ k ∈ Finset.Icc 1 lNext, (k : ℝ)) := by
  rw [sum_Icc_one_real I, sum_Icc_one_real lNext]
  have hle : (lNext : ℝ) ≤ (I : ℝ) := Nat.cast_le.mpr hl
  have hI : (0 : ℝ) ≤ (I : ℝ) := Nat.cast_nonneg I
  linarith

/-- Combining **Equation (10)** with the quadratic lower bound (line 254) gives
$C_{\textsf{OPT}}(I_i) \ge \frac{I_i^2}{2} + \frac{l_{i+1}^2}{2}$. -/
theorem opt_twoUser_intervalCostReal_ge_quadratic {σ : ChannelEnv 2} {πMA : Schedule 2}
    {initAge : Fin 2 → ℕ} (intv : MACSITInterval 2 σ πMA initAge) (πOpt : Schedule 2)
    {u₂ : Fin 2} (hne : intv.maxUser ≠ u₂) {lNext : ℕ} (hlNext : lNext ≤ intv.length)
    (hbadTail : ∀ t : ℕ, intv.length - lNext + 2 ≤ t → t ≤ intv.length →
      σ (intv.tStart + t - 1) u₂ = ChannelState.bad) :
    (intv.length : ℝ) ^ 2 / 2 + (lNext : ℝ) ^ 2 / 2 ≤
      intervalCostReal σ πOpt initAge intv.tStart intv.length := by
  rw [intervalCostReal_def]
  have h10 : (((∑ k ∈ Finset.Icc 1 intv.length, k) + (intv.length - lNext) +
        (∑ k ∈ Finset.Icc 1 lNext, k) : ℕ) : ℝ) ≤
      (intervalCost σ πOpt initAge intv.tStart intv.length : ℝ) := by
    exact_mod_cast eq10_opt_twoUser_intervalCost_ge intv πOpt hne hlNext hbadTail
  have hsub : ((intv.length - lNext : ℕ) : ℝ) = (intv.length : ℝ) - (lNext : ℝ) :=
    Nat.cast_sub hlNext
  push_cast at h10
  have hquad := opt_twoUser_interval_quadratic_ge hlNext
  linarith

/-! ## Equations (11)–(13) and Proposition 1 ($\eta^{\textsf{MA-CSIT}} \le 2$ for $N = 2$) -/

/-- AM-GM inequality $a b \le \frac{a^2}{2} + \frac{b^2}{2}$ used in Section III-A (line 252)
and Section III-B (line 390). -/
theorem mul_le_half_sq_add_half_sq (a b : ℝ) :
    a * b ≤ a ^ 2 / 2 + b ^ 2 / 2 := by
  have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
  linarith

/-- **Equation (11)** (Section III-A, p. 3, line 245):
Summing the per-interval upper bound $C_{\textsf{MA-CSIT}}(I_i) \le C_{\textsf{OPT}}(I_i) + l_i I_i$
over all intervals $i \in \{0, \dots, M - 1\}$ yields
$$\sum_{i} C_{\textsf{MA-CSIT}}(I_i) \le \sum_{i} C_{\textsf{OPT}}(I_i) + \sum_{i} l_i I_i.$$ -/
theorem eq11_sum_intervalCost_ma_le (M : ℕ) (cMA cOPT I l : ℕ → ℝ)
    (hbound : ∀ i < M, cMA i ≤ cOPT i + l i * I i) :
    ∑ i ∈ Finset.range M, cMA i ≤
      (∑ i ∈ Finset.range M, cOPT i) + (∑ i ∈ Finset.range M, l i * I i) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  exact hbound i (Finset.mem_range.mp hi)

/-- Telescoping residue-length sum inequality (Section III-A, p. 3, lines 257–259):
When $l_0 = 0$ (corresponding to $l_1 = 0$ in 1-indexed interval notation),
$$\sum_{i=0}^{M-1} \left(\frac{l_i^2}{2} + \frac{I_i^2}{2}\right) \le
\sum_{i=0}^{M-1} \left(\frac{I_i^2}{2} + \frac{l_{i+1}^2}{2}\right).$$ -/
theorem sum_half_sq_residue_le_shifted (M : ℕ) (I l : ℕ → ℝ) (hl0 : l 0 = 0) :
    ∑ i ∈ Finset.range M, (l i ^ 2 / 2 + I i ^ 2 / 2) ≤
      ∑ i ∈ Finset.range M, (I i ^ 2 / 2 + l (i + 1) ^ 2 / 2) := by
  induction M with
  | zero => simp
  | succ m _ =>
    have hshift : ∑ i ∈ Finset.range (m + 1), l i ^ 2 / 2 =
        (∑ i ∈ Finset.range m, l (i + 1) ^ 2 / 2) + l 0 ^ 2 / 2 :=
      Finset.sum_range_succ' (fun i => l i ^ 2 / 2) m
    have hsplitL : ∑ i ∈ Finset.range (m + 1), (l i ^ 2 / 2 + I i ^ 2 / 2) =
        (∑ i ∈ Finset.range (m + 1), l i ^ 2 / 2) +
          (∑ i ∈ Finset.range (m + 1), I i ^ 2 / 2) :=
      Finset.sum_add_distrib
    have hsplitR : ∑ i ∈ Finset.range (m + 1), (I i ^ 2 / 2 + l (i + 1) ^ 2 / 2) =
        (∑ i ∈ Finset.range (m + 1), I i ^ 2 / 2) +
          (∑ i ∈ Finset.range (m + 1), l (i + 1) ^ 2 / 2) :=
      Finset.sum_add_distrib
    have hRsucc : ∑ i ∈ Finset.range (m + 1), l (i + 1) ^ 2 / 2 =
        (∑ i ∈ Finset.range m, l (i + 1) ^ 2 / 2) + l (m + 1) ^ 2 / 2 :=
      Finset.sum_range_succ (fun i => l (i + 1) ^ 2 / 2) m
    have hnonneg : 0 ≤ l (m + 1) ^ 2 / 2 := by positivity
    have hl0_sq : l 0 ^ 2 / 2 = 0 := by simp [hl0]
    linarith

/-- **Proposition 1** (Section III-A, p. 2, lines 166–168, and Eqs. (12)–(13), lines 250–260):
For $N = 2$ users, across any sequence of $M \ge 1$ intervals with positive lengths $I_i \ge 1$
and initial residue length $l_0 = 0$, the total AoI cost of the `MA-CSIT` policy is at most twice
the total AoI cost of the `OPT` policy, so the competitive ratio satisfies
$$\frac{\sum_{i} C_{\textsf{MA-CSIT}}(I_i)}{\sum_{i} C_{\textsf{OPT}}(I_i)} \le 2.$$ -/
theorem prop1_twoUser_competitive_ratio_le_two (M : ℕ) (hM : 1 ≤ M)
    (cMA cOPT I l : ℕ → ℝ)
    (hI0 : 1 ≤ I 0)
    (hl0 : l 0 = 0)
    (hUpper : ∀ i < M, cMA i ≤ cOPT i + l i * I i)
    (hLower : ∀ i < M, I i ^ 2 / 2 + l (i + 1) ^ 2 / 2 ≤ cOPT i) :
    (∑ i ∈ Finset.range M, cMA i) ≤ 2 * (∑ i ∈ Finset.range M, cOPT i) ∧
      (∑ i ∈ Finset.range M, cMA i) / (∑ i ∈ Finset.range M, cOPT i) ≤ 2 := by
  have h11 := eq11_sum_intervalCost_ma_le M cMA cOPT I l hUpper
  have hamgm : ∑ i ∈ Finset.range M, l i * I i ≤
      ∑ i ∈ Finset.range M, (l i ^ 2 / 2 + I i ^ 2 / 2) := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_half_sq_add_half_sq (l i) (I i)
  have htelesc := sum_half_sq_residue_le_shifted M I l hl0
  have hoptGe : ∑ i ∈ Finset.range M, (I i ^ 2 / 2 + l (i + 1) ^ 2 / 2) ≤
      ∑ i ∈ Finset.range M, cOPT i := by
    apply Finset.sum_le_sum
    intro i hi
    exact hLower i (Finset.mem_range.mp hi)
  have hsumLe : ∑ i ∈ Finset.range M, cMA i ≤ 2 * (∑ i ∈ Finset.range M, cOPT i) := by
    linarith
  have hoptPos : 0 < ∑ i ∈ Finset.range M, cOPT i := by
    have h0mem : 0 ∈ Finset.range M := Finset.mem_range.mpr hM
    have h0pos : 0 < I 0 ^ 2 / 2 + l 1 ^ 2 / 2 := by
      have hsq : 0 ≤ l 1 ^ 2 / 2 := by positivity
      nlinarith
    have h0le : I 0 ^ 2 / 2 + l 1 ^ 2 / 2 ≤ cOPT 0 := hLower 0 hM
    have hnonneg : ∀ i ∈ Finset.range M, 0 ≤ cOPT i := by
      intro i hi
      have hlow := hLower i (Finset.mem_range.mp hi)
      have hpos_i : 0 ≤ I i ^ 2 / 2 + l (i + 1) ^ 2 / 2 := by positivity
      linarith
    have hsingle : cOPT 0 ≤ ∑ i ∈ Finset.range M, cOPT i :=
      Finset.single_le_sum hnonneg h0mem
    linarith
  exact ⟨hsumLe, (div_le_iff₀ hoptPos).mpr hsumLe⟩

/-- Derivation of $h_1^{i,1} - o_1^{i,1} \le l_i$ for every interval $i < M$ and every comparison
schedule $\pi_{\mathrm{opt}}$ from the trajectory fields of `TwoUserIntervalExecution` via
`maxUser_init_diff_le_residueLength`. -/
theorem TwoUserIntervalExecution.init_diff_le_l {M : ℕ}
    {σ : ChannelEnv 2} {πMA : Schedule 2} {initAge : Fin 2 → ℕ}
    (exec : TwoUserIntervalExecution M σ πMA initAge) (πOpt : Schedule 2)
    {i : ℕ} (hi : i < M) :
    (intervalAgeMA (exec.intv i) (exec.intv i).maxUser 1 : ℝ) -
      (intervalAgeOPT (exec.intv i) πOpt (exec.intv i).maxUser 1 : ℝ) ≤ (exec.l i : ℝ) := by
  by_cases hi0 : i = 0
  · subst hi0
    rw [exec.first_maxUser_age_one, exec.l_zero, intervalAgeOPT_one]
    have hOpt1 : 1 ≤ age σ πOpt initAge (exec.intv 0).tStart (exec.intv 0).maxUser :=
      one_le_age σ πOpt initAge (exec.intv 0).one_le_tStart (exec.intv 0).maxUser
    have hOptR :
        (1 : ℝ) ≤ (age σ πOpt initAge (exec.intv 0).tStart (exec.intv 0).maxUser : ℝ) := by
      exact_mod_cast hOpt1
    simp only [Nat.cast_one, Nat.cast_zero]
    linarith
  · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
    rw [exec.l_eq_residueLength i hi1 hi, ← residueLength_def (exec.tLast i) (exec.intv i).tStart]
    exact maxUser_init_diff_le_residueLength (exec.intv i) πOpt
      (exec.tLast_pos i hi1 hi) (exec.tLast_le_tStart i hi1 hi)
      (exec.served_at_tLast i hi1 hi) (exec.unserved_after_tLast i hi1 hi)

/-- End-to-end trajectory version of **Proposition 1**:
For any 2-user `MA-CSIT` interval execution of $M \ge 1$ intervals and any comparison schedule
$\pi_{\mathrm{opt}}$ (including the offline optimal schedule `OPT`), the ratio of total `MA-CSIT`
AoI cost to total `OPT` AoI cost across all $M$ intervals is at most $2$. -/
theorem prop1_twoUser_trajectory_competitive_ratio_le_two {M : ℕ} (hM : 1 ≤ M)
    {σ : ChannelEnv 2} {πMA : Schedule 2} {initAge : Fin 2 → ℕ}
    (exec : TwoUserIntervalExecution M σ πMA initAge) (πOpt : Schedule 2) :
    HasCompetitiveRatioBound 2
      (∑ i ∈ Finset.range M,
        intervalCostReal σ πMA initAge (exec.intv i).tStart (exec.intv i).length)
      (∑ i ∈ Finset.range M,
        intervalCostReal σ πOpt initAge (exec.intv i).tStart (exec.intv i).length) := by
  have hI0 : (1 : ℝ) ≤ ((exec.intv 0).length : ℝ) := by
    exact_mod_cast (exec.intv 0).one_le_length
  have hl0 : ((exec.l 0 : ℕ) : ℝ) = 0 := by
    exact_mod_cast exec.l_zero
  have hUpper : ∀ i < M,
      intervalCostReal σ πMA initAge (exec.intv i).tStart (exec.intv i).length ≤
        intervalCostReal σ πOpt initAge (exec.intv i).tStart (exec.intv i).length +
          (exec.l i : ℝ) * ((exec.intv i).length : ℝ) := by
    intro i hi
    exact eq8_twoUser_intervalCost_le_add_residue exec.isMACSIT (exec.intv i) πOpt
      (exec.maxUser_ne_otherUser i hi) (exec.otherUser_served_first i hi)
      (exec.init_diff_le_l πOpt hi)
  have hLower : ∀ i < M,
      ((exec.intv i).length : ℝ) ^ 2 / 2 + (exec.l (i + 1) : ℝ) ^ 2 / 2 ≤
        intervalCostReal σ πOpt initAge (exec.intv i).tStart (exec.intv i).length := by
    intro i hi
    exact opt_twoUser_intervalCostReal_ge_quadratic (exec.intv i) πOpt
      (exec.maxUser_ne_otherUser i hi) (exec.l_succ_le_length i hi)
      (exec.otherUser_bad_tail i hi)
  have hprop := prop1_twoUser_competitive_ratio_le_two M hM
    (fun i => intervalCostReal σ πMA initAge (exec.intv i).tStart (exec.intv i).length)
    (fun i => intervalCostReal σ πOpt initAge (exec.intv i).tStart (exec.intv i).length)
    (fun i => ((exec.intv i).length : ℝ))
    (fun i => (exec.l i : ℝ))
    hI0 hl0 hUpper hLower
  have hoptPos : 0 < ∑ i ∈ Finset.range M,
      intervalCostReal σ πOpt initAge (exec.intv i).tStart (exec.intv i).length := by
    have h0mem : 0 ∈ Finset.range M := Finset.mem_range.mpr hM
    have h0le := hLower 0 hM
    have h0pos : 0 < ((exec.intv 0).length : ℝ) ^ 2 / 2 + (exec.l 1 : ℝ) ^ 2 / 2 := by
      have hsq : 0 ≤ (exec.l 1 : ℝ) ^ 2 / 2 := by positivity
      nlinarith
    have hnonneg : ∀ i ∈ Finset.range M,
        0 ≤ intervalCostReal σ πOpt initAge (exec.intv i).tStart (exec.intv i).length := by
      intro i _
      exact intervalCostReal_nonneg _ _ _ _ _
    have hsingle := Finset.single_le_sum hnonneg h0mem
    linarith
  exact hasCompetitiveRatioBound_of_le hoptPos hprop.1

/-! ## Unconditional Horizon Form of Proposition 1 -/

private lemma age_add_le {N : ℕ} (σ : ChannelEnv N) (π : Schedule N)
    (initAge : Fin N → ℕ) (t₀ d : ℕ) (u : Fin N) :
    age σ π initAge (t₀ + d) u ≤ age σ π initAge t₀ u + d := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, age_succ]
    split_ifs <;> omega

private lemma sum_Icc_eq_intervalCostReal (σ : ChannelEnv 2) (π : Schedule 2)
    {a b len : ℕ} (ha : 1 ≤ a) (hlen : 1 ≤ len) (htop : a + len - 1 = b) :
    ∑ t ∈ Finset.Icc a b, ∑ u : Fin 2, (age σ π (fun _ => 0) t u : ℝ) =
      intervalCostReal σ π (fun _ => 0) a len := by
  have hshift := sum_Icc_shift_eq_interval
    (fun t => ∑ u : Fin 2, (age σ π (fun _ => 0) t u : ℝ)) ha hlen
  rw [← htop, hshift, intervalCostReal_def, intervalCost_def]
  push_cast
  rfl

private lemma twoUser_allBad_tail_bound (σ : ChannelEnv 2) (πMA : Schedule 2)
    (hMA : IsMACSITSchedule σ πMA (fun _ => 0)) (πOpt : Schedule 2)
    {a T l : ℕ} (ha1 : 1 ≤ a) (haT : a ≤ T) {u₁ u₂ : Fin 2} (hne : u₁ ≠ u₂)
    (hServed : IsServed σ πMA a u₂)
    (hl : (age σ πMA (fun _ => 0) a u₁ : ℝ) - (age σ πOpt (fun _ => 0) a u₁ : ℝ) ≤ (l : ℝ))
    (hAllBad : ∀ t : ℕ, a + 1 ≤ t → t ≤ T → σ t u₁ = ChannelState.bad) :
    ∑ t ∈ Finset.Icc a T, ∑ u : Fin 2, (age σ πMA (fun _ => 0) t u : ℝ) ≤
      2 * (∑ t ∈ Finset.Icc a T, ∑ u : Fin 2, (age σ πOpt (fun _ => 0) t u : ℝ)) +
        (l : ℝ) ^ 2 / 2 := by
  let intv : MACSITInterval 2 σ πMA (fun _ => 0) :=
    { tStart := a
      length := T - a + 1
      maxUser := u₁
      one_le_tStart := ha1
      one_le_length := by omega
      not_served_first := fun hs => hne (isServed_unique hs hServed)
      maxUser_bad := fun t ht2 htLen => hAllBad (a + t - 1) (by omega) (by omega) }
  have h8 := eq8_twoUser_intervalCost_le_add_residue hMA intv πOpt hne hServed (l_i := l)
    (by simpa [intv] using hl)
  have hquad := opt_twoUser_intervalCostReal_ge_quadratic intv πOpt hne (lNext := 0)
    (by simp [intv]) (fun t ht2 htLen => by simp [intv] at ht2 htLen; omega)
  have hamgm := mul_le_half_sq_add_half_sq (l : ℝ) (intv.length : ℝ)
  have htop : intv.tStart + intv.length - 1 = T := by
    change a + (T - a + 1) - 1 = T
    omega
  rw [sum_Icc_eq_intervalCostReal σ πMA intv.one_le_tStart intv.one_le_length htop,
    sum_Icc_eq_intervalCostReal σ πOpt intv.one_le_tStart intv.one_le_length htop]
  simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero] at hquad
  linarith

private lemma twoUser_suffix_bound (σ : ChannelEnv 2) (πMA : Schedule 2)
    (hMA : IsMACSITSchedule σ πMA (fun _ => 0)) (πOpt : Schedule 2) (T : ℕ) :
    ∀ d : ℕ, ∀ a : ℕ, T - a ≤ d → 1 ≤ a → a ≤ T →
      ∀ {u₁ u₂ : Fin 2}, u₁ ≠ u₂ →
      IsServed σ πMA a u₂ →
      age σ πMA (fun _ => 0) a u₂ < age σ πMA (fun _ => 0) a u₁ →
      ∀ l : ℕ,
      (age σ πMA (fun _ => 0) a u₁ : ℝ) - (age σ πOpt (fun _ => 0) a u₁ : ℝ) ≤ (l : ℝ) →
      ∑ t ∈ Finset.Icc a T, ∑ u : Fin 2, (age σ πMA (fun _ => 0) t u : ℝ) ≤
        2 * (∑ t ∈ Finset.Icc a T, ∑ u : Fin 2, (age σ πOpt (fun _ => 0) t u : ℝ)) +
          (l : ℝ) ^ 2 / 2 := by
  classical
  intro d
  induction d with
  | zero =>
    intro a hda ha1 haT u₁ u₂ hne hServed _ l hl
    exact twoUser_allBad_tail_bound σ πMA hMA πOpt ha1 haT hne hServed hl
      (fun t ht1 ht2 => by omega)
  | succ d ih =>
    intro a hda ha1 haT u₁ u₂ hne hServed hStrict l hl
    let S := (Finset.Icc (a + 1) T).filter (fun t => σ t u₁ = ChannelState.good)
    by_cases hS : S.Nonempty
    · let b := S.min' hS
      have hbMem : b ∈ S := Finset.min'_mem S hS
      have hbProps : (a + 1 ≤ b ∧ b ≤ T) ∧ σ b u₁ = ChannelState.good := by
        simpa [S, Finset.mem_filter, Finset.mem_Icc] using hbMem
      have hba1 : a + 1 ≤ b := hbProps.1.1
      have hbT : b ≤ T := hbProps.1.2
      have hbGood : σ b u₁ = ChannelState.good := hbProps.2
      have hu1Bad : ∀ t : ℕ, a + 1 ≤ t → t ≤ b - 1 → σ t u₁ = ChannelState.bad := by
        intro t ht1 ht2
        have htNotMem : t ∉ S := fun hmem => by
          have hle := Finset.min'_le S t hmem
          omega
        have htMemIcc : t ∈ Finset.Icc (a + 1) T := Finset.mem_Icc.mpr ⟨ht1, by omega⟩
        have hnotGood : σ t u₁ ≠ ChannelState.good := fun hg =>
          htNotMem (Finset.mem_filter.mpr ⟨htMemIcc, hg⟩)
        cases hst : σ t u₁
        · rfl
        · exact False.elim (hnotGood hst)
      let intv : MACSITInterval 2 σ πMA (fun _ => 0) :=
        { tStart := a
          length := b - a
          maxUser := u₁
          one_le_tStart := ha1
          one_le_length := by omega
          not_served_first := fun hs => hne (isServed_unique hs hServed)
          maxUser_bad := fun t ht2 htLen => hu1Bad (a + t - 1) (by omega) (by omega) }
      let s₂ := lastServedIn σ πMA intv.one_le_length hServed
      have hs₂Ge : a ≤ s₂ := lastServedIn_ge intv.one_le_length hServed
      have hs₂Le : s₂ ≤ b - 1 := by
        have hle := lastServedIn_le intv.one_le_length hServed
        have htop : intv.tStart + intv.length - 1 = b - 1 := by
          change a + (b - a) - 1 = b - 1
          omega
        rwa [htop] at hle
      have hs₂Served : IsServed σ πMA s₂ u₂ := isServed_lastServedIn intv.one_le_length hServed
      have hs₂NotAfter : ∀ s : ℕ, s₂ < s → s ≤ b - 1 → ¬ IsServed σ πMA s u₂ := by
        intro s hs1 hs2
        have hs2' : s ≤ intv.tStart + intv.length - 1 := by
          change s ≤ a + (b - a) - 1
          omega
        exact not_isServed_after_lastServedIn intv.one_le_length hServed hs1 hs2'
      let lNext := b - s₂
      have hlNextLe : lNext ≤ intv.length := by
        change b - s₂ ≤ b - a
        omega
      have hbadTail : ∀ t : ℕ, intv.length - lNext + 2 ≤ t → t ≤ intv.length →
          σ (intv.tStart + t - 1) u₂ = ChannelState.bad := by
        intro t ht1 ht2
        change (b - a) - (b - s₂) + 2 ≤ t at ht1
        change t ≤ b - a at ht2
        have hu1b := hu1Bad (a + t - 1) (by omega) (by omega)
        cases hst : σ (a + t - 1) u₂
        · rfl
        · exfalso
          have hSvd : IsServed σ πMA (a + t - 1) u₂ := by
            apply isMACSIT_isServed_of_unique_good hMA (by omega) hst
            intro v hvu
            rcases fin_two_eq_or_eq hne v with rfl | rfl
            · exact hu1b
            · exact False.elim (hvu rfl)
          exact hs₂NotAfter (a + t - 1) (by omega) (by omega) hSvd
      have h8 := eq8_twoUser_intervalCost_le_add_residue hMA intv πOpt hne hServed (l_i := l)
        (by simpa [intv] using hl)
      have hquad := opt_twoUser_intervalCostReal_ge_quadratic intv πOpt hne hlNextLe hbadTail
      have hamgm := mul_le_half_sq_add_half_sq (l : ℝ) (intv.length : ℝ)
      have hHeadBound :
          intervalCostReal σ πMA (fun _ => 0) intv.tStart intv.length + (lNext : ℝ) ^ 2 / 2 ≤
            2 * intervalCostReal σ πOpt (fun _ => 0) intv.tStart intv.length +
              (l : ℝ) ^ 2 / 2 := by
        linarith
      have hbPredAge1 : age σ πMA (fun _ => 0) (b - 1) u₁ =
          age σ πMA (fun _ => 0) a u₁ + (b - 1 - a) := by
        have hsplit : b - 1 = a + (b - 1 - a) := by omega
        conv_lhs => rw [hsplit]
        exact age_add_of_bad_range πMA (fun _ => 0) a (b - 1 - a) u₁
          fun s hs1 hs2 => hu1Bad (a + s) (by omega) (by omega)
      have hbPredAge2 : age σ πMA (fun _ => 0) (b - 1) u₂ ≤
          age σ πMA (fun _ => 0) a u₂ + (b - 1 - a) := by
        have hsplit : b - 1 = a + (b - 1 - a) := by omega
        conv_lhs => rw [hsplit]
        exact age_add_le σ πMA (fun _ => 0) a (b - 1 - a) u₂
      have hPredStrict : age σ πMA (fun _ => 0) (b - 1) u₂ <
          age σ πMA (fun _ => 0) (b - 1) u₁ := by omega
      have hbServed1 : IsServed σ πMA b u₁ := by
        apply isMACSIT_isServed_of_strict_max_good hMA (by omega) hbGood
        intro v hvu _
        rcases fin_two_eq_or_eq hne v with rfl | rfl
        · exact False.elim (hvu rfl)
        · exact hPredStrict
      have hbAge1 : age σ πMA (fun _ => 0) b u₁ = 1 :=
        age_eq_one_of_isServed (fun _ => 0) (by omega) hbServed1
      have hbAge2 : age σ πMA (fun _ => 0) b u₂ = 1 + lNext := by
        have hsplit : b = s₂ + lNext := by omega
        have hunserved : ∀ s : ℕ, 1 ≤ s → s ≤ lNext → ¬ IsServed σ πMA (s₂ + s) u₂ := by
          intro s hs1 hs2
          by_cases hlast : s₂ + s = b
          · rw [hlast]
            intro hs2b
            exact hne (isServed_unique hbServed1 hs2b)
          · exact hs₂NotAfter (s₂ + s) (by omega) (by omega)
        have hstep := age_add_of_unserved (fun _ => 0) s₂ lNext u₂ hunserved
        rw [← hsplit, age_eq_one_of_isServed (fun _ => 0) (by omega) hs₂Served] at hstep
        exact hstep
      have hStrict' : age σ πMA (fun _ => 0) b u₁ < age σ πMA (fun _ => 0) b u₂ := by
        rw [hbAge1, hbAge2]
        omega
      have hl' : (age σ πMA (fun _ => 0) b u₂ : ℝ) -
          (age σ πOpt (fun _ => 0) b u₂ : ℝ) ≤ (lNext : ℝ) := by
        have h1 : (age σ πMA (fun _ => 0) b u₂ : ℝ) = 1 + (lNext : ℝ) := by
          exact_mod_cast hbAge2
        have h2 : (1 : ℝ) ≤ (age σ πOpt (fun _ => 0) b u₂ : ℝ) := by
          exact_mod_cast one_le_age σ πOpt (fun _ => 0) (by omega) u₂
        linarith
      have hTail := ih b (by omega) (by omega) hbT hne.symm hbServed1 hStrict' lNext hl'
      have hSplitMA := sum_Icc_split
        (fun t => ∑ u : Fin 2, (age σ πMA (fun _ => 0) t u : ℝ))
        (a := a) (b := b - 1) (c := T) (by omega) (by omega)
      have hSplitOPT := sum_Icc_split
        (fun t => ∑ u : Fin 2, (age σ πOpt (fun _ => 0) t u : ℝ))
        (a := a) (b := b - 1) (c := T) (by omega) (by omega)
      have hSuccB : (b - 1) + 1 = b := by omega
      have htop : intv.tStart + intv.length - 1 = b - 1 := by
        change a + (b - a) - 1 = b - 1
        omega
      rw [hSuccB] at hSplitMA hSplitOPT
      rw [hSplitMA, hSplitOPT,
        sum_Icc_eq_intervalCostReal σ πMA intv.one_le_tStart intv.one_le_length htop,
        sum_Icc_eq_intervalCostReal σ πOpt intv.one_le_tStart intv.one_le_length htop]
      linarith
    · refine twoUser_allBad_tail_bound σ πMA hMA πOpt ha1 haT hne hServed hl ?_
      intro t ht1 ht2
      have htNotMem : t ∉ S := fun hmem => hS ⟨t, hmem⟩
      have htMemIcc : t ∈ Finset.Icc (a + 1) T := Finset.mem_Icc.mpr ⟨ht1, ht2⟩
      have hnotGood : σ t u₁ ≠ ChannelState.good := fun hg =>
        htNotMem (Finset.mem_filter.mpr ⟨htMemIcc, hg⟩)
      cases hst : σ t u₁
      · rfl
      · exact False.elim (hnotGood hst)

/-- **Proposition 1** (unconditional horizon form, Section III-A):
For any $N = 2$ adversarial channel sequence $\sigma$, any `MA-CSIT` policy $\pi_{\mathrm{MA}}$
starting from `initAge = 0`, any horizon $T \ge 1$, and any competing schedule
$\pi_{\mathrm{opt}}$, the total AoI cost satisfies
`totalAoIReal σ πMA (fun _ => 0) T ≤ 2 * totalAoIReal σ πOpt (fun _ => 0) T`. -/
theorem prop1_twoUser_totalAoI_le_two (σ : ChannelEnv 2) (πMA : Schedule 2)
    (hMA : IsMACSITSchedule σ πMA (fun _ => 0)) {T : ℕ} (hT : 1 ≤ T) (πOpt : Schedule 2) :
    HasCompetitiveRatioBound 2
      (totalAoIReal σ πMA (fun _ => 0) T) (totalAoIReal σ πOpt (fun _ => 0) T) := by
  classical
  have hoptPos : 0 < totalAoIReal σ πOpt (fun _ => 0) T := by
    rw [totalAoIReal_def, totalAoI_def]
    have h1mem : 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨le_rfl, hT⟩
    have h1val : 2 ≤ ∑ u : Fin 2, age σ πOpt (fun _ => 0) 1 u := by
      simp
    have hsumGe : 2 ≤ ∑ t ∈ Finset.Icc 1 T, ∑ u : Fin 2, age σ πOpt (fun _ => 0) t u :=
      le_trans h1val
        (Finset.single_le_sum (fun t _ => Nat.zero_le (∑ u : Fin 2, age σ πOpt (fun _ => 0) t u))
          h1mem)
    have hcast : (2 : ℝ) ≤
        ((∑ t ∈ Finset.Icc 1 T, ∑ u : Fin 2, age σ πOpt (fun _ => 0) t u : ℕ) : ℝ) := by
      exact_mod_cast hsumGe
    linarith
  refine hasCompetitiveRatioBound_of_le hoptPos ?_
  let G := (Finset.Icc 2 T).filter (fun t => ∃ u : Fin 2, σ t u = ChannelState.good)
  by_cases hG : G.Nonempty
  · let a := G.min' hG
    have haMem : a ∈ G := Finset.min'_mem G hG
    have haProps : (2 ≤ a ∧ a ≤ T) ∧ ∃ u : Fin 2, σ a u = ChannelState.good := by
      simpa [G, Finset.mem_filter, Finset.mem_Icc] using haMem
    have ha2 : 2 ≤ a := haProps.1.1
    have haT : a ≤ T := haProps.1.2
    obtain ⟨u₂, hπu₂, hgoodu₂, _⟩ :=
      ((isMACSITSchedule_iff σ πMA (fun _ => 0)).mp hMA a (by omega)).1 haProps.2
    have hServed : IsServed σ πMA a u₂ := (isServed_iff σ πMA a u₂).mpr ⟨hπu₂, hgoodu₂⟩
    let u₁ : Fin 2 := if u₂ = 0 then 1 else 0
    have hne : u₁ ≠ u₂ := by
      fin_cases u₂ <;> simp [u₁]
    have hAllBadPre : ∀ s : ℕ, 2 ≤ s → s ≤ a - 1 → ∀ u : Fin 2, σ s u = ChannelState.bad := by
      intro s hs1 hs2 u
      have hsNotMem : s ∉ G := by
        intro hmem
        have hle := Finset.min'_le G s hmem
        omega
      have hsIcc : s ∈ Finset.Icc 2 T := Finset.mem_Icc.mpr ⟨hs1, by omega⟩
      have hnotGood : ¬ ∃ v : Fin 2, σ s v = ChannelState.good := by
        intro hex
        exact hsNotMem (Finset.mem_filter.mpr ⟨hsIcc, hex⟩)
      cases hsu : σ s u
      · rfl
      · exact False.elim (hnotGood ⟨u, hsu⟩)
    let L₀ := a - 1
    have hPrefixMA :
        ∑ t ∈ Finset.Icc 1 L₀, ∑ u : Fin 2, (age σ πMA (fun _ => 0) t u : ℝ) =
          ∑ t ∈ Finset.Icc 1 L₀, (2 * (t : ℝ)) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mem_Icc] at ht
      have heq0 := age_eq_self_of_bad_from_two πMA ht.1 0 fun s hs1 hs2 =>
        hAllBadPre s hs1 (by omega) 0
      have heq1 := age_eq_self_of_bad_from_two πMA ht.1 1 fun s hs1 hs2 =>
        hAllBadPre s hs1 (by omega) 1
      simp only [Fin.sum_univ_two]
      rw [heq0, heq1]
      ring
    have hPrefixOPT :
        ∑ t ∈ Finset.Icc 1 L₀, ∑ u : Fin 2, (age σ πOpt (fun _ => 0) t u : ℝ) =
          ∑ t ∈ Finset.Icc 1 L₀, (2 * (t : ℝ)) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mem_Icc] at ht
      have heq0 := age_eq_self_of_bad_from_two πOpt ht.1 0 fun s hs1 hs2 =>
        hAllBadPre s hs1 (by omega) 0
      have heq1 := age_eq_self_of_bad_from_two πOpt ht.1 1 fun s hs1 hs2 =>
        hAllBadPre s hs1 (by omega) 1
      simp only [Fin.sum_univ_two]
      rw [heq0, heq1]
      ring
    have hPrefixQuad : (L₀ : ℝ) ^ 2 ≤ ∑ t ∈ Finset.Icc 1 L₀, (2 * (t : ℝ)) := by
      rw [← Finset.mul_sum]
      have hq := half_sq_le_sum_Icc_one_real L₀
      linarith
    have hPrefixBound :
        ∑ t ∈ Finset.Icc 1 L₀, ∑ u : Fin 2, (age σ πMA (fun _ => 0) t u : ℝ) +
            (L₀ : ℝ) ^ 2 / 2 ≤
          2 * ∑ t ∈ Finset.Icc 1 L₀, ∑ u : Fin 2, (age σ πOpt (fun _ => 0) t u : ℝ) := by
      rw [hPrefixMA, hPrefixOPT]
      have hsqNonneg : 0 ≤ (L₀ : ℝ) ^ 2 / 2 := by positivity
      linarith
    have hPredMA1 : age σ πMA (fun _ => 0) (a - 1) u₁ = a - 1 :=
      age_eq_self_of_bad_from_two πMA (by omega) u₁ fun s hs1 hs2 =>
        hAllBadPre s hs1 hs2 u₁
    have hAgeMA1 : age σ πMA (fun _ => 0) a u₁ = a := by
      have hnotSvd : ¬ IsServed σ πMA a u₁ := fun hs => hne (isServed_unique hs hServed)
      rw [age_eq_prev_add_one_of_not_isServed (fun _ => 0) (by omega) hnotSvd, hPredMA1]
      omega
    have hAgeMA2 : age σ πMA (fun _ => 0) a u₂ = 1 :=
      age_eq_one_of_isServed (fun _ => 0) (by omega) hServed
    have hStrict : age σ πMA (fun _ => 0) a u₂ < age σ πMA (fun _ => 0) a u₁ := by
      rw [hAgeMA1, hAgeMA2]
      omega
    have hl : (age σ πMA (fun _ => 0) a u₁ : ℝ) -
        (age σ πOpt (fun _ => 0) a u₁ : ℝ) ≤ (L₀ : ℝ) := by
      have h1 : (age σ πMA (fun _ => 0) a u₁ : ℝ) = (L₀ : ℝ) + 1 := by
        have haEq : a = L₀ + 1 := by omega
        rw [hAgeMA1, haEq]
        push_cast
        ring
      have hopt1 : (1 : ℝ) ≤ (age σ πOpt (fun _ => 0) a u₁ : ℝ) := by
        exact_mod_cast one_le_age σ πOpt (fun _ => 0) (by omega) u₁
      linarith
    have hSuffix := twoUser_suffix_bound σ πMA hMA πOpt T (T - a) a le_rfl (by omega) haT
      hne hServed hStrict L₀ hl
    have hSplitMA := sum_Icc_split
      (fun t => ∑ u : Fin 2, (age σ πMA (fun _ => 0) t u : ℝ))
      (a := 1) (b := L₀) (c := T) (by omega) (by omega)
    have hSplitOPT := sum_Icc_split
      (fun t => ∑ u : Fin 2, (age σ πOpt (fun _ => 0) t u : ℝ))
      (a := 1) (b := L₀) (c := T) (by omega) (by omega)
    have hSuccA : L₀ + 1 = a := by omega
    rw [hSuccA] at hSplitMA hSplitOPT
    rw [totalAoIReal_def, totalAoI_def, totalAoIReal_def, totalAoI_def]
    push_cast
    rw [hSplitMA, hSplitOPT]
    linarith
  · have hAllBad : ∀ s : ℕ, 2 ≤ s → s ≤ T → ∀ u : Fin 2, σ s u = ChannelState.bad := by
      intro s hs1 hs2 u
      have hsNotMem : s ∉ G := fun hmem => hG ⟨s, hmem⟩
      have hsIcc : s ∈ Finset.Icc 2 T := Finset.mem_Icc.mpr ⟨hs1, hs2⟩
      have hnotGood : ¬ ∃ v : Fin 2, σ s v = ChannelState.good := by
        intro hex
        exact hsNotMem (Finset.mem_filter.mpr ⟨hsIcc, hex⟩)
      cases hsu : σ s u
      · rfl
      · exact False.elim (hnotGood ⟨u, hsu⟩)
    have hEq : totalAoI σ πMA (fun _ => 0) T = totalAoI σ πOpt (fun _ => 0) T := by
      rw [totalAoI_def, totalAoI_def]
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mem_Icc] at ht
      apply Finset.sum_congr rfl
      intro u _
      rw [age_eq_self_of_bad_from_two πMA ht.1 u (fun s hs1 hs2 => hAllBad s hs1 (by omega) u),
        age_eq_self_of_bad_from_two πOpt ht.1 u (fun s hs1 hs2 => hAllBad s hs1 (by omega) u)]
    rw [totalAoIReal_def, totalAoIReal_def, hEq]
    have hnonneg : (0 : ℝ) ≤ (totalAoI σ πOpt (fun _ => 0) T : ℝ) := Nat.cast_nonneg _
    linarith

/-- **Proposition 1** (`IsOfflineOptimal` form, Section III-A, Eq. (2)):
For any $N = 2$ adversarial channel sequence $\sigma$, any `MA-CSIT` policy $\pi_{\mathrm{MA}}$
from `initAge = 0`, any horizon $T \ge 1$, and any offline optimal schedule $\pi_{\mathrm{opt}}$,
`totalAoIReal σ πOpt (fun _ => 0) T ≤ totalAoIReal σ πMA (fun _ => 0) T` and
`HasCompetitiveRatioBound 2` holds for `totalAoIReal σ πMA (fun _ => 0) T` against
`totalAoIReal σ πOpt (fun _ => 0) T`. -/
theorem prop1_twoUser_competitive_ratio_OPT (σ : ChannelEnv 2) (πMA : Schedule 2)
    (hMA : IsMACSITSchedule σ πMA (fun _ => 0)) {T : ℕ} (hT : 1 ≤ T) (πOpt : Schedule 2)
    (hOpt : IsOfflineOptimal σ (fun _ => 0) T πOpt) :
    totalAoIReal σ πOpt (fun _ => 0) T ≤ totalAoIReal σ πMA (fun _ => 0) T ∧
      HasCompetitiveRatioBound 2
        (totalAoIReal σ πMA (fun _ => 0) T) (totalAoIReal σ πOpt (fun _ => 0) T) := by
  refine ⟨?_, prop1_twoUser_totalAoI_le_two σ πMA hMA hT πOpt⟩
  rw [totalAoIReal_def, totalAoIReal_def]
  exact Nat.cast_le.mpr ((isOfflineOptimal_iff σ (fun _ => 0) T πOpt).mp hOpt πMA)

end

end Papers.arxiv_2109_12353
