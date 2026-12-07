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
# Three-User Sub-Intervals and Case 1 Competitive Ratio Analysis

This module formalizes Section III-B (*Competitive ratio of the `MA-CSIT` policy for $N = 3$
users*, Eqs. (14)–(31)) of arXiv:2109.12353v2:

- **Equations (14)–(16)** (`eq14_threeUser_intervalCost_diff`,
  `eq15_threeUser_intervalCost_decomp`, `eq16_threeUser_intervalCost_le_add_residue`): 3-user
  interval AoI cost difference decomposition using **Lemma 1** and residue length $l_i$.
- **Sub-interval trajectory analysis and Equation (17)**
  (`secondMaxUser_init_diff_le_subResidueLength`, `subInterval_secondMaxUser_diff_const`,
  `subInterval_thirdMaxUser_diff_nonpos`, `subInterval_second_third_diff_le`,
  `subInterval_second_third_userCost_le`, `eq17_threeUser_intervalCost_le_subintervals`):
  constant age difference bounded by $l_j^i$ for the $2^{\mathrm{nd}}$ Max-age user,
  non-positive age difference for the $3^{\mathrm{rd}}$ Max-age user via uncontested trajectory
  domination (**Lemma 2**), and the sub-interval excess upper bound
  $C_{\textsf{MA-CSIT}}(I_i) \le C_{\textsf{OPT}}(I_i) + l_i I_i + \sum_j l_j^i I_j^i$.
- **Equations (18)–(20)** (`eq18_opt_maxUser_quadratic_ge`,
  `opt_subinterval_secondMaxUser_cost_ge`, `opt_subinterval_nonfinal_quadratic_ge`,
  `eq19_opt_subinterval_final_quadratic_ge`, `eq19_opt_subinterval_final_trajectory_ge`,
  `eq20_opt_subintervals_total_ge`): lower bounds on the AoI cost incurred by the
  $1^{\mathrm{st}}$, $2^{\mathrm{nd}}$, and $3^{\mathrm{rd}}$ Max-age users under `OPT`.
- **Case 1 ($l_m \le I_{m-1}$, Equations (21)–(31))** (`case1_residue_split`,
  `eq24_case1_subinterval_lower`, `subinterval_lower_eq_subQuad_add_ab`,
  `eq25_case1_intervalCost_upper`, `eq26_29_case1_ratio_bound`, `cauchy_schwarz_two_parts`,
  `eq30_case1_fin_bd`, `eq31_case1_eight_thirds`,
  `prop2_threeUser_competitive_ratio_le_eight_thirds`): the Case 1 $\frac{8}{3}$ ratio bound.
- **Potential-step algebraic helpers** (`threeUser_nonfinal_subinterval_potential_nonneg`,
  `threeUser_final_subinterval_potential_step`, `threeUser_prefix_potential_nonneg`,
  `threeUser_k0_unserved_next_step`, `threeUser_k0_served_next_step`): quadratic amortization
  identities for the potential $\Psi(d_1, r) = \frac{3}{2} d_1^2 + \frac{5}{2} r^2$.
-/

namespace Papers.arxiv_2109_12353

open scoped BigOperators

public section

private lemma am_gm_half_sq (a b : ℝ) :
    a * b ≤ a ^ 2 / 2 + b ^ 2 / 2 := by
  linarith [sq_nonneg (a - b)]

private lemma sum_sq_le_sum_sq_succ (M : ℕ) (l : ℕ → ℝ) (hl0 : l 0 = 0) :
    ∑ i ∈ Finset.range M, l i ^ 2 ≤ ∑ i ∈ Finset.range M, l (i + 1) ^ 2 := by
  cases M with
  | zero => simp
  | succ m =>
    have hL := Finset.sum_range_succ' (fun i => l i ^ 2) m
    have hR := Finset.sum_range_succ (fun i => l (i + 1) ^ 2) m
    have hnonneg : 0 ≤ l (m + 1) ^ 2 := sq_nonneg (l (m + 1))
    have hl0_sq : l 0 ^ 2 = 0 := by simp [hl0]
    linarith

/-! ## Equations (14)–(16): Three-User Interval Cost Difference -/

/-- **Equation (14)** (Section III-B, p. 3, lines 280–282):
For $N = 3$ users with pairwise distinct user indices $u_1, u_2, u_3 \in \mathrm{Fin}\ 3$
($u_1 = \mathrm{intv.maxUser}$), the AoI cost difference on the $i$-th interval decomposes as
$$C_{\textsf{MA-CSIT}}(I_i) - C_{\textsf{OPT}}(I_i) =
\sum_{t=1}^{I_i} (h_{u_1}^{i,t} - o_{u_1}^{i,t}) +
\sum_{t=1}^{I_i} (h_{u_2}^{i,t} - o_{u_2}^{i,t}) +
\sum_{t=1}^{I_i} (h_{u_3}^{i,t} - o_{u_3}^{i,t}).$$ -/
theorem eq14_threeUser_intervalCost_diff {σ : ChannelEnv 3} {πMA : Schedule 3}
    {initAge : Fin 3 → ℕ} (intv : MACSITInterval 3 σ πMA initAge) (πOpt : Schedule 3)
    {u₂ u₃ : Fin 3} (h₁₂ : intv.maxUser ≠ u₂) (h₁₃ : intv.maxUser ≠ u₃) (h₂₃ : u₂ ≠ u₃) :
    intervalCostReal σ πMA initAge intv.tStart intv.length -
        intervalCostReal σ πOpt initAge intv.tStart intv.length =
      (∑ t ∈ Finset.Icc 1 intv.length,
        ((intervalAgeMA intv intv.maxUser t : ℝ) -
          (intervalAgeOPT intv πOpt intv.maxUser t : ℝ))) +
      (∑ t ∈ Finset.Icc 1 intv.length,
        ((intervalAgeMA intv u₂ t : ℝ) -
          (intervalAgeOPT intv πOpt u₂ t : ℝ))) +
      (∑ t ∈ Finset.Icc 1 intv.length,
        ((intervalAgeMA intv u₃ t : ℝ) -
          (intervalAgeOPT intv πOpt u₃ t : ℝ))) := by
  simp only [intervalCostReal_def, intervalCost_def, intervalAgeMA_def, intervalAgeOPT_def]
  push_cast
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [sum_fin_three_triple _ h₁₂ h₁₃ h₂₃, sum_fin_three_triple _ h₁₂ h₁₃ h₂₃]
  ring

/-- **Equation (15)** (Section III-B, p. 3, lines 286–288):
Applying **Lemma 1** (`sum_max_age_diff_eq`) to the Max-age user $u_1 = \mathrm{intv.maxUser}$
in **Equation (14)** gives
$$C_{\textsf{MA-CSIT}}(I_i) = C_{\textsf{OPT}}(I_i) +
(h_{u_1}^{i,1} - o_{u_1}^{i,1}) I_i +
\sum_{t=1}^{I_i} (h_{u_2}^{i,t} - o_{u_2}^{i,t}) +
\sum_{t=1}^{I_i} (h_{u_3}^{i,t} - o_{u_3}^{i,t}).$$ -/
theorem eq15_threeUser_intervalCost_decomp {σ : ChannelEnv 3} {πMA : Schedule 3}
    {initAge : Fin 3 → ℕ} (intv : MACSITInterval 3 σ πMA initAge) (πOpt : Schedule 3)
    {u₂ u₃ : Fin 3} (h₁₂ : intv.maxUser ≠ u₂) (h₁₃ : intv.maxUser ≠ u₃) (h₂₃ : u₂ ≠ u₃) :
    intervalCostReal σ πMA initAge intv.tStart intv.length =
      intervalCostReal σ πOpt initAge intv.tStart intv.length +
        ((intervalAgeMA intv intv.maxUser 1 : ℝ) -
          (intervalAgeOPT intv πOpt intv.maxUser 1 : ℝ)) * (intv.length : ℝ) +
        (∑ t ∈ Finset.Icc 1 intv.length,
          ((intervalAgeMA intv u₂ t : ℝ) -
            (intervalAgeOPT intv πOpt u₂ t : ℝ))) +
        (∑ t ∈ Finset.Icc 1 intv.length,
          ((intervalAgeMA intv u₃ t : ℝ) -
            (intervalAgeOPT intv πOpt u₃ t : ℝ))) := by
  have h14 := eq14_threeUser_intervalCost_diff intv πOpt h₁₂ h₁₃ h₂₃
  rw [sum_max_age_diff_eq intv πOpt] at h14
  linarith

/-- **Equation (16)** (Section III-B, p. 3, line 292):
Bounding $h_{u_1}^{i,1} - o_{u_1}^{i,1} \le l_i$ by the residue length $l_i$ yields
$$C_{\textsf{MA-CSIT}}(I_i) \le C_{\textsf{OPT}}(I_i) + l_i I_i +
\sum_{t=1}^{I_i} (h_{u_2}^{i,t} - o_{u_2}^{i,t}) +
\sum_{t=1}^{I_i} (h_{u_3}^{i,t} - o_{u_3}^{i,t}).$$ -/
theorem eq16_threeUser_intervalCost_le_add_residue {σ : ChannelEnv 3} {πMA : Schedule 3}
    {initAge : Fin 3 → ℕ} (intv : MACSITInterval 3 σ πMA initAge) (πOpt : Schedule 3)
    {u₂ u₃ : Fin 3} (h₁₂ : intv.maxUser ≠ u₂) (h₁₃ : intv.maxUser ≠ u₃) (h₂₃ : u₂ ≠ u₃)
    {l_i : ℕ}
    (hl : (intervalAgeMA intv intv.maxUser 1 : ℝ) -
      (intervalAgeOPT intv πOpt intv.maxUser 1 : ℝ) ≤ (l_i : ℝ)) :
    intervalCostReal σ πMA initAge intv.tStart intv.length ≤
      intervalCostReal σ πOpt initAge intv.tStart intv.length +
        (l_i : ℝ) * (intv.length : ℝ) +
        (∑ t ∈ Finset.Icc 1 intv.length,
          ((intervalAgeMA intv u₂ t : ℝ) -
            (intervalAgeOPT intv πOpt u₂ t : ℝ))) +
        (∑ t ∈ Finset.Icc 1 intv.length,
          ((intervalAgeMA intv u₃ t : ℝ) -
            (intervalAgeOPT intv πOpt u₃ t : ℝ))) := by
  have h15 := eq15_threeUser_intervalCost_decomp intv πOpt h₁₂ h₁₃ h₂₃
  have hlen : (0 : ℝ) ≤ (intv.length : ℝ) := Nat.cast_nonneg intv.length
  have hmul : ((intervalAgeMA intv intv.maxUser 1 : ℝ) -
        (intervalAgeOPT intv πOpt intv.maxUser 1 : ℝ)) * (intv.length : ℝ) ≤
      (l_i : ℝ) * (intv.length : ℝ) :=
    mul_le_mul_of_nonneg_right hl hlen
  linarith

/-! ## Sub-Interval Trajectory Analysis and Equation (17) -/

/-- Trajectory verification of the sub-residue length initial age-difference bound for the
$2^{\mathrm{nd}}$ Max-age user of a sub-interval (Section III-B, p. 3, lines 307–315):
If `sub.secondMaxUser` was last served by `MA-CSIT` at slot $t_{\mathrm{last}} \ge 1$
($t_{\mathrm{last}} \le t_{\mathrm{start}}$) and was not served by `MA-CSIT` during
$\{t_{\mathrm{last}} + 1, \dots, t_{\mathrm{start}}\}$, then at slot $t_{\mathrm{start}}$ its age
difference against any comparison schedule $\pi_{\mathrm{opt}}$ is at most
$l_j^i = \mathrm{subResidueLength}(t_{\mathrm{last}}, t_{\mathrm{start}})$. -/
theorem secondMaxUser_init_diff_le_subResidueLength {σ : ChannelEnv 3} {πMA : Schedule 3}
    {initAge : Fin 3 → ℕ} (sub : MACSITSubInterval σ πMA initAge) (πOpt : Schedule 3)
    {tLast : ℕ} (htLast1 : 1 ≤ tLast) (htLastLe : tLast ≤ sub.tStart)
    (hServedLast : IsServed σ πMA tLast sub.secondMaxUser)
    (hUnservedAfter : ∀ s : ℕ, 1 ≤ s → s ≤ sub.tStart - tLast →
      ¬ IsServed σ πMA (tLast + s) sub.secondMaxUser) :
    (age σ πMA initAge sub.tStart sub.secondMaxUser : ℝ) -
        (age σ πOpt initAge sub.tStart sub.secondMaxUser : ℝ) ≤
      (subResidueLength tLast sub.tStart : ℝ) := by
  rw [subResidueLength_def]
  have hStartEq : tLast + (sub.tStart - tLast) = sub.tStart := by omega
  have hAgeMA : age σ πMA initAge sub.tStart sub.secondMaxUser =
      1 + (sub.tStart - tLast) := by
    have hstep := age_add_of_unserved initAge tLast (sub.tStart - tLast)
      sub.secondMaxUser hUnservedAfter
    rw [hStartEq, age_eq_one_of_isServed initAge htLast1 hServedLast] at hstep
    exact hstep
  have hAgeOPT : 1 ≤ age σ πOpt initAge sub.tStart sub.secondMaxUser :=
    one_le_age σ πOpt initAge sub.one_le_tStart sub.secondMaxUser
  have h1 : (age σ πMA initAge sub.tStart sub.secondMaxUser : ℝ) =
      1 + ((sub.tStart - tLast : ℕ) : ℝ) := by
    exact_mod_cast hAgeMA
  have h2 : (1 : ℝ) ≤ (age σ πOpt initAge sub.tStart sub.secondMaxUser : ℝ) := by
    exact_mod_cast hAgeOPT
  linarith

/-- Inside any sub-interval $j$, because `secondMaxUser` has a $\textsf{Bad}$ channel at all
slots $t \in \{2, \dots, I_j^i\}$, the age difference between `MA-CSIT` and `OPT` for
`secondMaxUser` remains constant throughout the sub-interval (analogous to **Lemma 1**). -/
theorem subInterval_secondMaxUser_diff_const {σ : ChannelEnv 3} {πMA : Schedule 3}
    {initAge : Fin 3 → ℕ} (sub : MACSITSubInterval σ πMA initAge) (πOpt : Schedule 3)
    {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ sub.length) :
    (age σ πMA initAge (sub.tStart + t - 1) sub.secondMaxUser : ℝ) -
        (age σ πOpt initAge (sub.tStart + t - 1) sub.secondMaxUser : ℝ) =
      (age σ πMA initAge sub.tStart sub.secondMaxUser : ℝ) -
        (age σ πOpt initAge sub.tStart sub.secondMaxUser : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht1
  have hslot : sub.tStart + (1 + d) - 1 = sub.tStart + d := by omega
  rw [hslot]
  have hMA_lin : age σ πMA initAge (sub.tStart + d) sub.secondMaxUser =
      age σ πMA initAge sub.tStart sub.secondMaxUser + d := by
    apply age_add_of_bad_range πMA initAge sub.tStart d sub.secondMaxUser
    intro s hs1 hs2
    have hbad := sub.secondMaxUser_bad (1 + s) (by omega) (by omega)
    have hidx : sub.tStart + (1 + s) - 1 = sub.tStart + s := by omega
    rwa [hidx] at hbad
  have hOPT_lin : age σ πOpt initAge (sub.tStart + d) sub.secondMaxUser =
      age σ πOpt initAge sub.tStart sub.secondMaxUser + d := by
    apply age_add_of_bad_range πOpt initAge sub.tStart d sub.secondMaxUser
    intro s hs1 hs2
    have hbad := sub.secondMaxUser_bad (1 + s) (by omega) (by omega)
    have hidx : sub.tStart + (1 + s) - 1 = sub.tStart + s := by omega
    rwa [hidx] at hbad
  rw [hMA_lin, hOPT_lin]
  push_cast
  ring

/-- Inside any sub-interval $j$, the age of `thirdMaxUser` (the user with the least age under
`MA-CSIT`, served at the start of the sub-interval) is upper bounded by its age under `OPT`
at every slot $t \in \{1, \dots, I_j^i\}$ (Section III-B, p. 3, line 313: "It directly follows
from Lemma 2, discussed in the previous section"). -/
theorem subInterval_thirdMaxUser_diff_nonpos {σ : ChannelEnv 3} {πMA : Schedule 3}
    {initAge : Fin 3 → ℕ} (hMA : IsMACSITSchedule σ πMA initAge)
    (sub : MACSITSubInterval σ πMA initAge) (πOpt : Schedule 3)
    (hServedFirst : IsServed σ πMA sub.tStart sub.thirdMaxUser)
    {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ sub.length) :
    (age σ πMA initAge (sub.tStart + t - 1) sub.thirdMaxUser : ℝ) -
      (age σ πOpt initAge (sub.tStart + t - 1) sub.thirdMaxUser : ℝ) ≤ 0 := by
  have hle : age σ πMA initAge (sub.tStart + t - 1) sub.thirdMaxUser ≤
      age σ πOpt initAge (sub.tStart + t - 1) sub.thirdMaxUser := by
    refine age_le_of_served_good (tEnd := sub.tStart + sub.length - 1)
      sub.one_le_tStart ?_ ?_ (sub.tStart + t - 1) (by omega) (by omega)
    · rw [age_eq_one_of_isServed initAge sub.one_le_tStart hServedFirst]
      exact one_le_age σ πOpt initAge sub.one_le_tStart sub.thirdMaxUser
    · intro s hs1 hs2 hgood
      apply isMACSIT_isServed_of_unique_good hMA (by omega) hgood
      intro v hvu
      have hsIdx : sub.tStart + (s - sub.tStart + 1) - 1 = s := by omega
      rcases fin_three_eq_or_eq_or_eq sub.max_ne_second sub.max_ne_third
        sub.second_ne_third v with rfl | rfl | rfl
      · have hbad := sub.maxUser_bad (s - sub.tStart + 1) (by omega) (by omega)
        rwa [hsIdx] at hbad
      · have hbad := sub.secondMaxUser_bad (s - sub.tStart + 1) (by omega) (by omega)
        rwa [hsIdx] at hbad
      · exact False.elim (hvu rfl)
  have hleR : (age σ πMA initAge (sub.tStart + t - 1) sub.thirdMaxUser : ℝ) ≤
      (age σ πOpt initAge (sub.tStart + t - 1) sub.thirdMaxUser : ℝ) := by
    exact_mod_cast hle
  linarith

/-- On a single sub-interval $j$ of length $I_j^i$ with sub-residue length $l_j^i$, the combined
excess AoI cost of the $2^{\mathrm{nd}}$ and $3^{\mathrm{rd}}$ Max-age users under `MA-CSIT` over
`OPT` is at most $l_j^i I_j^i$. -/
theorem subInterval_second_third_diff_le {σ : ChannelEnv 3} {πMA : Schedule 3}
    {initAge : Fin 3 → ℕ} (hMA : IsMACSITSchedule σ πMA initAge)
    (sub : MACSITSubInterval σ πMA initAge) (πOpt : Schedule 3)
    (hServedFirst : IsServed σ πMA sub.tStart sub.thirdMaxUser)
    {lSub : ℕ}
    (hlSub : (age σ πMA initAge sub.tStart sub.secondMaxUser : ℝ) -
      (age σ πOpt initAge sub.tStart sub.secondMaxUser : ℝ) ≤ (lSub : ℝ)) :
    (∑ t ∈ Finset.Icc 1 sub.length,
        ((age σ πMA initAge (sub.tStart + t - 1) sub.secondMaxUser : ℝ) -
          (age σ πOpt initAge (sub.tStart + t - 1) sub.secondMaxUser : ℝ))) +
      (∑ t ∈ Finset.Icc 1 sub.length,
        ((age σ πMA initAge (sub.tStart + t - 1) sub.thirdMaxUser : ℝ) -
          (age σ πOpt initAge (sub.tStart + t - 1) sub.thirdMaxUser : ℝ))) ≤
      (lSub : ℝ) * (sub.length : ℝ) := by
  have h2eq :
      ∑ t ∈ Finset.Icc 1 sub.length,
          ((age σ πMA initAge (sub.tStart + t - 1) sub.secondMaxUser : ℝ) -
            (age σ πOpt initAge (sub.tStart + t - 1) sub.secondMaxUser : ℝ)) =
        ((age σ πMA initAge sub.tStart sub.secondMaxUser : ℝ) -
          (age σ πOpt initAge sub.tStart sub.secondMaxUser : ℝ)) * (sub.length : ℝ) := by
    have hcongr :
        ∑ t ∈ Finset.Icc 1 sub.length,
            ((age σ πMA initAge (sub.tStart + t - 1) sub.secondMaxUser : ℝ) -
              (age σ πOpt initAge (sub.tStart + t - 1) sub.secondMaxUser : ℝ)) =
          ∑ _t ∈ Finset.Icc 1 sub.length,
            ((age σ πMA initAge sub.tStart sub.secondMaxUser : ℝ) -
              (age σ πOpt initAge sub.tStart sub.secondMaxUser : ℝ)) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mem_Icc] at ht
      exact subInterval_secondMaxUser_diff_const sub πOpt ht.1 ht.2
    rw [hcongr, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
  have h3le :
      ∑ t ∈ Finset.Icc 1 sub.length,
        ((age σ πMA initAge (sub.tStart + t - 1) sub.thirdMaxUser : ℝ) -
          (age σ πOpt initAge (sub.tStart + t - 1) sub.thirdMaxUser : ℝ)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro t ht
    rw [Finset.mem_Icc] at ht
    exact subInterval_thirdMaxUser_diff_nonpos hMA sub πOpt hServedFirst ht.1 ht.2
  have hlen : (0 : ℝ) ≤ (sub.length : ℝ) := Nat.cast_nonneg sub.length
  have hmul : ((age σ πMA initAge sub.tStart sub.secondMaxUser : ℝ) -
        (age σ πOpt initAge sub.tStart sub.secondMaxUser : ℝ)) * (sub.length : ℝ) ≤
      (lSub : ℝ) * (sub.length : ℝ) :=
    mul_le_mul_of_nonneg_right hlSub hlen
  linarith

/-- Corollary of `subInterval_second_third_diff_le` expressed in terms of `intervalUserCost`:
on sub-interval $j$, the sum of `MA-CSIT` costs for `secondMaxUser` and `thirdMaxUser` is at most
their `OPT` cost sum plus $l_j^i I_j^i$. -/
theorem subInterval_second_third_userCost_le {σ : ChannelEnv 3} {πMA : Schedule 3}
    {initAge : Fin 3 → ℕ} (hMA : IsMACSITSchedule σ πMA initAge)
    (sub : MACSITSubInterval σ πMA initAge) (πOpt : Schedule 3)
    (hServedFirst : IsServed σ πMA sub.tStart sub.thirdMaxUser)
    {lSub : ℕ}
    (hlSub : (age σ πMA initAge sub.tStart sub.secondMaxUser : ℝ) -
      (age σ πOpt initAge sub.tStart sub.secondMaxUser : ℝ) ≤ (lSub : ℝ)) :
    (intervalUserCost σ πMA initAge sub.tStart sub.length sub.secondMaxUser : ℝ) +
        (intervalUserCost σ πMA initAge sub.tStart sub.length sub.thirdMaxUser : ℝ) ≤
      (intervalUserCost σ πOpt initAge sub.tStart sub.length sub.secondMaxUser : ℝ) +
        (intervalUserCost σ πOpt initAge sub.tStart sub.length sub.thirdMaxUser : ℝ) +
        (lSub : ℝ) * (sub.length : ℝ) := by
  have hdiff := subInterval_second_third_diff_le hMA sub πOpt hServedFirst hlSub
  simp only [intervalUserCost_def]
  push_cast
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hdiff
  linarith

/-- **Equation (17)** (Section III-B, p. 3, line 315):
Summing the sub-interval bounds $l_j^i I_j^i$ over all $J_i$ sub-intervals of the $i$-th interval
yields
$$C_{\textsf{MA-CSIT}}(I_i) \le C_{\textsf{OPT}}(I_i) + l_i I_i +
\sum_{j=1}^{J_i} l_j^i I_j^i.$$ -/
theorem eq17_threeUser_intervalCost_le_subintervals (J : ℕ)
    (cMA cOPT I l : ℝ) (Isub lsub secondThirdDiff : ℕ → ℝ)
    (hDecomp : cMA ≤ cOPT + l * I + ∑ j ∈ Finset.range J, secondThirdDiff j)
    (hSubBound : ∀ j < J, secondThirdDiff j ≤ lsub j * Isub j) :
    cMA ≤ cOPT + l * I + ∑ j ∈ Finset.range J, lsub j * Isub j := by
  have hsum : ∑ j ∈ Finset.range J, secondThirdDiff j ≤
      ∑ j ∈ Finset.range J, lsub j * Isub j := by
    apply Finset.sum_le_sum
    intro j hj
    exact hSubBound j (Finset.mem_range.mp hj)
  linarith

/-! ## Equations (18)–(20): Lower Bounding the Cost of `OPT` for $N = 3$ Users -/

/-- **Equation (18)** (Section III-B, p. 3, line 324):
During the $i$-th interval of length $I_i$, the cost incurred by the Max-age user under `OPT`
is lower bounded by $\sum_{k=1}^{I_i} k \ge \frac{I_i^2}{2}$. -/
theorem eq18_opt_maxUser_quadratic_ge {σ : ChannelEnv 3} {πMA : Schedule 3}
    {initAge : Fin 3 → ℕ} (intv : MACSITInterval 3 σ πMA initAge) (πOpt : Schedule 3) :
    (intv.length : ℝ) ^ 2 / 2 ≤
      (intervalUserCost σ πOpt initAge intv.tStart intv.length intv.maxUser : ℝ) := by
  have h1 : ((∑ k ∈ Finset.Icc 1 intv.length, k : ℕ) : ℝ) ≤
      (intervalUserCost σ πOpt initAge intv.tStart intv.length intv.maxUser : ℝ) :=
    Nat.cast_le.mpr (opt_maxUser_interval_cost_ge intv πOpt)
  push_cast at h1
  have h2 := half_sq_le_sum_Icc_one_real intv.length
  linarith

/-- Trajectory lower bound on the cost incurred by `secondMaxUser` under `OPT` during any
sub-interval $j$ (Section III-B, p. 3, line 327): because `secondMaxUser` has $\textsf{Bad}$
channels for slots $2, \dots, I_j^i$, its cost under `OPT` is at least $\sum_{k=1}^{I_j^i} k$. -/
theorem opt_subinterval_secondMaxUser_cost_ge {σ : ChannelEnv 3} {πMA : Schedule 3}
    {initAge : Fin 3 → ℕ} (sub : MACSITSubInterval σ πMA initAge) (πOpt : Schedule 3) :
    ∑ k ∈ Finset.Icc 1 sub.length, k ≤
      intervalUserCost σ πOpt initAge sub.tStart sub.length sub.secondMaxUser := by
  rw [intervalUserCost_def]
  apply Finset.sum_le_sum
  intro k hk
  rw [Finset.mem_Icc] at hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk.1
  have hslot : sub.tStart + (1 + d) - 1 = sub.tStart + d := by omega
  rw [hslot]
  have hbase : 1 ≤ age σ πOpt initAge sub.tStart sub.secondMaxUser :=
    one_le_age σ πOpt initAge sub.one_le_tStart sub.secondMaxUser
  have hlin : age σ πOpt initAge (sub.tStart + d) sub.secondMaxUser =
      age σ πOpt initAge sub.tStart sub.secondMaxUser + d := by
    apply age_add_of_bad_range πOpt initAge sub.tStart d sub.secondMaxUser
    intro s hs1 hs2
    have hbad := sub.secondMaxUser_bad (1 + s) (by omega) (by omega)
    have hidx : sub.tStart + (1 + s) - 1 = sub.tStart + s := by omega
    rwa [hidx] at hbad
  omega

/-- Trajectory lower bound on the cost incurred by the $2^{\mathrm{nd}}$ and $3^{\mathrm{rd}}$
Max-age users under `OPT` during a non-final sub-interval $j \in \{1, \dots, J_i - 1\}$
(Section III-B, p. 3, line 337):
$$\sum_{k=1}^{I_j^i} k + \sum_{k=1}^{I_j^i - l_{j+1}^i} 1 + \sum_{k=1}^{l_{j+1}^i} k \ge
\frac{(I_j^i)^2}{2} + \frac{(l_{j+1}^i)^2}{2}.$$ -/
theorem opt_subinterval_nonfinal_quadratic_ge {σ : ChannelEnv 3} {πMA : Schedule 3}
    {initAge : Fin 3 → ℕ} (sub : MACSITSubInterval σ πMA initAge) (πOpt : Schedule 3)
    {lNext : ℕ} (hlNext : lNext ≤ sub.length)
    (hbadTail : ∀ t : ℕ, sub.length - lNext + 2 ≤ t → t ≤ sub.length →
      σ (sub.tStart + t - 1) sub.thirdMaxUser = ChannelState.bad) :
    (sub.length : ℝ) ^ 2 / 2 + (lNext : ℝ) ^ 2 / 2 ≤
      (intervalUserCost σ πOpt initAge sub.tStart sub.length sub.secondMaxUser : ℝ) +
        (intervalUserCost σ πOpt initAge sub.tStart sub.length sub.thirdMaxUser : ℝ) := by
  have h2 := opt_subinterval_secondMaxUser_cost_ge sub πOpt
  have h3 := opt_userCost_tail_ge πOpt initAge sub.one_le_tStart hlNext
    sub.thirdMaxUser hbadTail
  have h2R : (∑ k ∈ Finset.Icc 1 sub.length, (k : ℝ)) ≤
      (intervalUserCost σ πOpt initAge sub.tStart sub.length sub.secondMaxUser : ℝ) := by
    have hcast : ((∑ k ∈ Finset.Icc 1 sub.length, k : ℕ) : ℝ) ≤
        (intervalUserCost σ πOpt initAge sub.tStart sub.length sub.secondMaxUser : ℝ) :=
      Nat.cast_le.mpr h2
    push_cast at hcast
    exact hcast
  have h3R : ((sub.length : ℝ) - (lNext : ℝ)) + (∑ k ∈ Finset.Icc 1 lNext, (k : ℝ)) ≤
      (intervalUserCost σ πOpt initAge sub.tStart sub.length sub.thirdMaxUser : ℝ) := by
    have hcast : (((sub.length - lNext) + ∑ k ∈ Finset.Icc 1 lNext, k : ℕ) : ℝ) ≤
        (intervalUserCost σ πOpt initAge sub.tStart sub.length sub.thirdMaxUser : ℝ) :=
      Nat.cast_le.mpr h3
    have hsub : ((sub.length - lNext : ℕ) : ℝ) = (sub.length : ℝ) - (lNext : ℝ) :=
      Nat.cast_sub hlNext
    push_cast at hcast
    linarith
  rw [sum_Icc_one_real sub.length] at h2R
  rw [sum_Icc_one_real lNext] at h3R
  have hle : (lNext : ℝ) ≤ (sub.length : ℝ) := Nat.cast_le.mpr hlNext
  have hI : (0 : ℝ) ≤ (sub.length : ℝ) := Nat.cast_nonneg sub.length
  linarith

/-- **Equation (19)** algebraic form (Section III-B, p. 3, line 341):
For the final sub-interval $J_i$ of the $i$-th interval,
$$\sum_{k=1}^{I_{J_i}^i} k + \sum_{k=1}^{I_{J_i}^i} 1 \ge \frac{(I_{J_i}^i)^2}{2}.$$ -/
theorem eq19_opt_subinterval_final_quadratic_ge (I_last : ℕ) :
    (I_last : ℝ) ^ 2 / 2 ≤
      (∑ k ∈ Finset.Icc 1 I_last, (k : ℝ)) + (I_last : ℝ) := by
  have h1 := half_sq_le_sum_Icc_one_real I_last
  have h2 : (0 : ℝ) ≤ (I_last : ℝ) := Nat.cast_nonneg I_last
  linarith

/-- **Equation (19)** trajectory lower bound on `MACSITSubInterval` (Section III-B, p. 3,
lines 339–342):
On the final sub-interval $J_i$ of the $i$-th interval, the cost incurred by `secondMaxUser`
($\ge \sum_{k=1}^{I_{J_i}^i} k$) and `thirdMaxUser` ($\ge \sum_{k=1}^{I_{J_i}^i} 1 = I_{J_i}^i$)
under any comparison schedule $\pi_{\mathrm{opt}}$ (including `OPT`) is lower bounded by
$\frac{(I_{J_i}^i)^2}{2}$. -/
theorem eq19_opt_subinterval_final_trajectory_ge {σ : ChannelEnv 3} {πMA : Schedule 3}
    {initAge : Fin 3 → ℕ} (sub : MACSITSubInterval σ πMA initAge) (πOpt : Schedule 3) :
    (sub.length : ℝ) ^ 2 / 2 ≤
      (intervalUserCost σ πOpt initAge sub.tStart sub.length sub.secondMaxUser : ℝ) +
        (intervalUserCost σ πOpt initAge sub.tStart sub.length sub.thirdMaxUser : ℝ) := by
  have h2 := opt_subinterval_secondMaxUser_cost_ge sub πOpt
  have h3 := opt_userCost_tail_ge (σ := σ) πOpt initAge sub.one_le_tStart
    (Nat.zero_le sub.length) sub.thirdMaxUser (by intro t ht1 ht2; omega)
  simp only [Nat.sub_zero, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty,
    add_zero] at h3
  have h2R : (∑ k ∈ Finset.Icc 1 sub.length, (k : ℝ)) ≤
      (intervalUserCost σ πOpt initAge sub.tStart sub.length sub.secondMaxUser : ℝ) := by
    have hcast : ((∑ k ∈ Finset.Icc 1 sub.length, k : ℕ) : ℝ) ≤
        (intervalUserCost σ πOpt initAge sub.tStart sub.length sub.secondMaxUser : ℝ) :=
      Nat.cast_le.mpr h2
    push_cast at hcast
    exact hcast
  have h3R : (sub.length : ℝ) ≤
      (intervalUserCost σ πOpt initAge sub.tStart sub.length sub.thirdMaxUser : ℝ) :=
    Nat.cast_le.mpr h3
  have h19 := eq19_opt_subinterval_final_quadratic_ge sub.length
  linarith

/-- **Equation (20)** (Section III-B, p. 3, line 349):
Summing the `OPT` cost lower bounds over all $J_i$ sub-intervals of the $i$-th interval gives
$$\frac{(I_{J_i}^i)^2}{2} + \sum_{j=1}^{J_i - 1} \left(\frac{(I_j^i)^2}{2} +
\frac{(l_{j+1}^i)^2}{2}\right) \le C_{\textsf{OPT}, \{2, 3\}}(I_i).$$ -/
theorem eq20_opt_subintervals_total_ge (J_minus_one : ℕ)
    (Isub lsub costSubOPT : ℕ → ℝ)
    (hNonfinal : ∀ j < J_minus_one,
      Isub j ^ 2 / 2 + lsub (j + 1) ^ 2 / 2 ≤ costSubOPT j)
    (hFinal : Isub J_minus_one ^ 2 / 2 ≤ costSubOPT J_minus_one) :
    Isub J_minus_one ^ 2 / 2 +
        (∑ j ∈ Finset.range J_minus_one, (Isub j ^ 2 / 2 + lsub (j + 1) ^ 2 / 2)) ≤
      ∑ j ∈ Finset.range (J_minus_one + 1), costSubOPT j := by
  rw [Finset.sum_range_succ]
  have hsum : ∑ j ∈ Finset.range J_minus_one, (Isub j ^ 2 / 2 + lsub (j + 1) ^ 2 / 2) ≤
      ∑ j ∈ Finset.range J_minus_one, costSubOPT j := by
    apply Finset.sum_le_sum
    intro j hj
    exact hNonfinal j (Finset.mem_range.mp hj)
  linarith

/-! ## Case 1 ($l_m \le I_{m-1}$): Equations (21)–(31) -/

/-- **Equations (21)–(23)** (Section III-B, p. 4, lines 361–368):
When $l_{i+1} \le I_i$, the residue length $l_{i+1}$ splits into $a_{i+1} = l_{J_i}^i$ (the
sub-residue length of the last sub-interval) and $b_{i+1} = I_{J_i}^i$ (the length of the final
sub-interval), satisfying $I_{J_i}^i + l_{J_i}^i = l_{i+1}$, i.e.,
$a_{i+1} + b_{i+1} = l_{i+1}$. -/
theorem case1_residue_split {a b l : ℝ} (ha : a = l - b) :
    b + a = l ∧ a + b = l := by
  constructor <;> linarith

/-- **Equation (24)** (Section III-B, p. 4, line 371):
With $a_{i+1} = l_{J_i}^i$ and $b_{i+1} = I_{J_i}^i$, the lower bound of **Equation (20)**
rewrites as
$$\frac{b_{i+1}^2}{2} + \sum_{j=1}^{J_i - 2} \left(\frac{(I_j^i)^2}{2} +
\frac{(l_{j+1}^i)^2}{2}\right) + \frac{(I_{J_i - 1}^i)^2}{2} + \frac{a_{i+1}^2}{2}.$$ -/
theorem eq24_case1_subinterval_lower (K : ℕ) (Isub lsub : ℕ → ℝ) (aNext bNext : ℝ)
    (ha : aNext = lsub (K + 1)) (hb : bNext = Isub (K + 1)) :
    Isub (K + 1) ^ 2 / 2 +
        (∑ j ∈ Finset.range (K + 1), (Isub j ^ 2 / 2 + lsub (j + 1) ^ 2 / 2)) =
      bNext ^ 2 / 2 +
        (∑ j ∈ Finset.range K, (Isub j ^ 2 / 2 + lsub (j + 1) ^ 2 / 2)) +
        Isub K ^ 2 / 2 + aNext ^ 2 / 2 := by
  rw [Finset.sum_range_succ, ha, hb]
  ring

/-- Uniform sub-interval quadratic telescoping identity holding for all $K \in \mathbb{N}$
(both $K = 0$ and $K \ge 1$): when $l_0^i = 0$, $a_{i+1} = l_K^i$, and $b_{i+1} = I_K^i$,
$$\frac{(I_K^i)^2}{2} + \sum_{j=0}^{K - 1} \left(\frac{(I_j^i)^2}{2} +
\frac{(l_{j+1}^i)^2}{2}\right) =
\sum_{j=0}^{K - 1} \left(\frac{(l_j^i)^2}{2} + \frac{(I_j^i)^2}{2}\right) +
\frac{a_{i+1}^2}{2} + \frac{b_{i+1}^2}{2}.$$ -/
theorem subinterval_lower_eq_subQuad_add_ab (K : ℕ) (Isub lsub : ℕ → ℝ) (aNext bNext : ℝ)
    (hl0 : lsub 0 = 0) (ha : aNext = lsub K) (hb : bNext = Isub K) :
    Isub K ^ 2 / 2 +
        (∑ j ∈ Finset.range K, (Isub j ^ 2 / 2 + lsub (j + 1) ^ 2 / 2)) =
      (∑ j ∈ Finset.range K, (lsub j ^ 2 / 2 + Isub j ^ 2 / 2)) +
        aNext ^ 2 / 2 + bNext ^ 2 / 2 := by
  have hshift := Finset.sum_range_succ' (fun j => lsub j ^ 2 / 2) K
  have hsucc := Finset.sum_range_succ (fun j => lsub j ^ 2 / 2) K
  have hsplitL : ∑ j ∈ Finset.range K, (Isub j ^ 2 / 2 + lsub (j + 1) ^ 2 / 2) =
      (∑ j ∈ Finset.range K, Isub j ^ 2 / 2) + (∑ j ∈ Finset.range K, lsub (j + 1) ^ 2 / 2) :=
    Finset.sum_add_distrib
  have hsplitR : ∑ j ∈ Finset.range K, (lsub j ^ 2 / 2 + Isub j ^ 2 / 2) =
      (∑ j ∈ Finset.range K, lsub j ^ 2 / 2) + (∑ j ∈ Finset.range K, Isub j ^ 2 / 2) :=
    Finset.sum_add_distrib
  have hl0_sq : lsub 0 ^ 2 / 2 = 0 := by simp [hl0]
  rw [ha, hb]
  linarith

/-- **Equation (25)** (Section III-B, p. 4, line 375):
With $a_{i+1} = l_{J_i}^i$ and $b_{i+1} = I_{J_i}^i$, **Equation (17)** rewrites as
$$C_{\textsf{MA-CSIT}}(I_i) \le C_{\textsf{OPT}}(I_i) + l_i I_i +
\sum_{j=1}^{J_i - 1} l_j^i I_j^i + a_{i+1} b_{i+1}.$$ -/
theorem eq25_case1_intervalCost_upper (J_minus_one : ℕ)
    (cMA cOPT I l : ℝ) (Isub lsub : ℕ → ℝ) (aNext bNext : ℝ)
    (ha : aNext = lsub J_minus_one) (hb : bNext = Isub J_minus_one)
    (h17 : cMA ≤ cOPT + l * I + ∑ j ∈ Finset.range (J_minus_one + 1), lsub j * Isub j) :
    cMA ≤ cOPT + l * I + (∑ j ∈ Finset.range J_minus_one, lsub j * Isub j) +
      aNext * bNext := by
  rw [Finset.sum_range_succ, ← ha, ← hb] at h17
  linarith

/-- **Equations (26)–(29)** (Section III-B, p. 4, lines 387–417):
Applying the AM-GM inequality $l_i I_i \le \frac{l_i^2}{2} + \frac{I_i^2}{2}$ and
$a_{i+1} b_{i+1} \le \frac{a_{i+1}^2}{2} + \frac{b_{i+1}^2}{2}$ across all intervals and matching
the sub-interval terms against the `OPT` lower bound yields **Equation (28)** and
**Equation (29)**:
$$\sum_i C_{\textsf{MA-CSIT}}(I_i) \le 2 \sum_i C_{\textsf{OPT}}(I_i) +
\sum_i \frac{l_i^2}{2},$$
and hence
$$\frac{\sum_i C_{\textsf{MA-CSIT}}(I_i)}{\sum_i C_{\textsf{OPT}}(I_i)} \le
2 + \frac{\sum_i l_i^2}{\sum_i (I_i^2 + b_{i+1}^2 + a_{i+1}^2)}.$$ -/
theorem eq26_29_case1_ratio_bound (M : ℕ) (cMA cOPT I l a b subQuad : ℕ → ℝ)
    (hSubNonneg : ∀ i < M, 0 ≤ subQuad i)
    (hUpper : ∀ i < M, cMA i ≤ cOPT i + l i * I i + subQuad i + a (i + 1) * b (i + 1))
    (hLower : ∀ i < M,
      I i ^ 2 / 2 + subQuad i + a (i + 1) ^ 2 / 2 + b (i + 1) ^ 2 / 2 ≤ cOPT i)
    (hDenPos : 0 < ∑ i ∈ Finset.range M, (I i ^ 2 + b (i + 1) ^ 2 + a (i + 1) ^ 2)) :
    (∑ i ∈ Finset.range M, cMA i) ≤
      2 * (∑ i ∈ Finset.range M, cOPT i) + (∑ i ∈ Finset.range M, l i ^ 2 / 2) ∧
    (∑ i ∈ Finset.range M, cMA i) / (∑ i ∈ Finset.range M, cOPT i) ≤
      2 + (∑ i ∈ Finset.range M, l i ^ 2) /
        (∑ i ∈ Finset.range M, (I i ^ 2 + b (i + 1) ^ 2 + a (i + 1) ^ 2)) := by
  have hPerIntv : ∀ i ∈ Finset.range M, cMA i ≤ 2 * cOPT i + l i ^ 2 / 2 := fun i hi => by
    have hiM := Finset.mem_range.mp hi
    linarith [hUpper i hiM, hLower i hiM,
      am_gm_half_sq (l i) (I i), am_gm_half_sq (a (i + 1)) (b (i + 1))]
  have hSumLe : ∑ i ∈ Finset.range M, cMA i ≤
      2 * (∑ i ∈ Finset.range M, cOPT i) + (∑ i ∈ Finset.range M, l i ^ 2 / 2) := by
    calc
      ∑ i ∈ Finset.range M, cMA i ≤ ∑ i ∈ Finset.range M, (2 * cOPT i + l i ^ 2 / 2) :=
        Finset.sum_le_sum hPerIntv
      _ = 2 * (∑ i ∈ Finset.range M, cOPT i) + (∑ i ∈ Finset.range M, l i ^ 2 / 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hOptLower :
      (∑ i ∈ Finset.range M, (I i ^ 2 + b (i + 1) ^ 2 + a (i + 1) ^ 2)) / 2 ≤
        ∑ i ∈ Finset.range M, cOPT i := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i hi => ?_
    have hiM := Finset.mem_range.mp hi
    linarith [hLower i hiM, hSubNonneg i hiM]
  have hOptPos : 0 < ∑ i ∈ Finset.range M, cOPT i := by linarith
  refine ⟨hSumLe, ?_⟩
  rw [div_le_iff₀ hOptPos]
  have hFrac :
      (∑ i ∈ Finset.range M, l i ^ 2 / 2) ≤
        ((∑ i ∈ Finset.range M, l i ^ 2) /
          (∑ i ∈ Finset.range M, (I i ^ 2 + b (i + 1) ^ 2 + a (i + 1) ^ 2))) *
          (∑ i ∈ Finset.range M, cOPT i) := by
    have hNumNonneg : 0 ≤ ∑ i ∈ Finset.range M, l i ^ 2 :=
      Finset.sum_nonneg fun i _ => by positivity
    have hHalfEq : (∑ i ∈ Finset.range M, l i ^ 2 / 2) =
        ((∑ i ∈ Finset.range M, l i ^ 2) /
          (∑ i ∈ Finset.range M, (I i ^ 2 + b (i + 1) ^ 2 + a (i + 1) ^ 2))) *
          ((∑ i ∈ Finset.range M, (I i ^ 2 + b (i + 1) ^ 2 + a (i + 1) ^ 2)) / 2) := by
      rw [← Finset.sum_div]
      field_simp [ne_of_gt hDenPos]
    rw [hHalfEq]
    exact mul_le_mul_of_nonneg_left hOptLower (div_nonneg hNumNonneg (le_of_lt hDenPos))
  linarith

/-- Cauchy-Schwarz inequality for two parts $a_i + b_i = l_i$ (Section III-B, p. 4, line 440):
$$a_i^2 + b_i^2 \ge \frac{l_i^2}{2}.$$ -/
theorem cauchy_schwarz_two_parts {a b l : ℝ} (hsum : a + b = l) :
    l ^ 2 / 2 ≤ a ^ 2 + b ^ 2 := by
  subst hsum
  have hid : a ^ 2 + b ^ 2 - (a + b) ^ 2 / 2 = (a - b) ^ 2 / 2 := by ring
  linarith [sq_nonneg (a - b)]

/-- **Equation (30)** (Section III-B, p. 4, line 450):
Applying $a_{i+1}^2 + b_{i+1}^2 \ge \frac{l_{i+1}^2}{2}$ in the denominator of **Equation (29)**
yields
$$\frac{\sum_i C_{\textsf{MA-CSIT}}(I_i)}{\sum_i C_{\textsf{OPT}}(I_i)} \le
2 + \frac{\sum_i l_i^2}{\sum_i \left(I_i^2 + \frac{l_{i+1}^2}{2}\right)}.$$ -/
theorem eq30_case1_fin_bd (M : ℕ) (I l a b : ℕ → ℝ)
    (hsplit : ∀ i < M, a (i + 1) + b (i + 1) = l (i + 1))
    (hDenPos : 0 < ∑ i ∈ Finset.range M, (I i ^ 2 + l (i + 1) ^ 2 / 2)) :
    (∑ i ∈ Finset.range M, l i ^ 2) /
        (∑ i ∈ Finset.range M, (I i ^ 2 + b (i + 1) ^ 2 + a (i + 1) ^ 2)) ≤
      (∑ i ∈ Finset.range M, l i ^ 2) /
        (∑ i ∈ Finset.range M, (I i ^ 2 + l (i + 1) ^ 2 / 2)) := by
  have hNumNonneg : 0 ≤ ∑ i ∈ Finset.range M, l i ^ 2 :=
    Finset.sum_nonneg fun i _ => by positivity
  have hDenLe :
      ∑ i ∈ Finset.range M, (I i ^ 2 + l (i + 1) ^ 2 / 2) ≤
        ∑ i ∈ Finset.range M, (I i ^ 2 + b (i + 1) ^ 2 + a (i + 1) ^ 2) :=
    Finset.sum_le_sum fun i hi => by
      linarith [cauchy_schwarz_two_parts (hsplit i (Finset.mem_range.mp hi))]
  exact div_le_div_of_nonneg_left hNumNonneg hDenPos hDenLe

/-- Monotonicity of the rational bound $L / (S + L / 2) \le \frac{2}{3}$ for $0 \le L \le S$ and
$S > 0$ under the Case 1 condition $l_m \le I_{m-1}$ (Section III-B, p. 4, lines 354, 452–458,
Eq. (31)):
When $l_0 = 0$ and $l_{i+1}^2 \le I_i^2$ for all $i < M$ (i.e. $l_m \le I_{m-1}$ in 1-indexed
interval notation), we have
$\sum_{i=0}^{M-1} l_i^2 \le \sum_{i=0}^{M-1} l_{i+1}^2 \le \sum_{i=0}^{M-1} I_i^2$, so
$$2 + \frac{\sum_i l_i^2}{\sum_i \left(I_i^2 + \frac{l_{i+1}^2}{2}\right)} \le
2 + \frac{2}{3} = \frac{8}{3}.$$ -/
theorem eq31_case1_eight_thirds (M : ℕ) (I l : ℕ → ℝ) (hl0 : l 0 = 0)
    (hl_succ_le_I : ∀ i < M, l (i + 1) ^ 2 ≤ I i ^ 2)
    (hSpos : 0 < ∑ i ∈ Finset.range M, I i ^ 2) :
    2 + (∑ i ∈ Finset.range M, l i ^ 2) /
        (∑ i ∈ Finset.range M, (I i ^ 2 + l (i + 1) ^ 2 / 2)) ≤ 8 / 3 := by
  have hShift : ∑ i ∈ Finset.range M, l i ^ 2 ≤ ∑ i ∈ Finset.range M, l (i + 1) ^ 2 :=
    sum_sq_le_sum_sq_succ M l hl0
  have hNext_le_S : ∑ i ∈ Finset.range M, l (i + 1) ^ 2 ≤ ∑ i ∈ Finset.range M, I i ^ 2 :=
    Finset.sum_le_sum fun i hi => hl_succ_le_I i (Finset.mem_range.mp hi)
  have hL_nonneg : 0 ≤ ∑ i ∈ Finset.range M, l i ^ 2 :=
    Finset.sum_nonneg fun i _ => by positivity
  have hDenSplit :
      ∑ i ∈ Finset.range M, (I i ^ 2 + l (i + 1) ^ 2 / 2) =
        (∑ i ∈ Finset.range M, I i ^ 2) + (∑ i ∈ Finset.range M, l (i + 1) ^ 2) / 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_div]
  have hDenPos : 0 < ∑ i ∈ Finset.range M, (I i ^ 2 + l (i + 1) ^ 2 / 2) := by linarith
  have hFrac :
      (∑ i ∈ Finset.range M, l i ^ 2) /
          (∑ i ∈ Finset.range M, (I i ^ 2 + l (i + 1) ^ 2 / 2)) ≤ 2 / 3 := by
    rw [div_le_iff₀ hDenPos]
    linarith
  linarith

/-- **Proposition 2 (Case 1)** (Section III-B, p. 3, lines 272–274, and p. 5, line 464):
For $N = 3$ users, across any sequence of $M \ge 1$ intervals with positive lengths $I_i \ge 1$,
initial residue length $l_0 = 0$, and Case 1 residue condition $l_{i+1}^2 \le I_i^2$, the total
AoI cost of the `MA-CSIT` policy is at most $\frac{8}{3}$ times the total AoI cost of the `OPT`
policy:
$$\frac{\sum_i C_{\textsf{MA-CSIT}}(I_i)}{\sum_i C_{\textsf{OPT}}(I_i)} \le \frac{8}{3}.$$ -/
theorem prop2_threeUser_competitive_ratio_le_eight_thirds (M : ℕ) (hM : 1 ≤ M)
    (cMA cOPT I l a b subQuad : ℕ → ℝ) (hI0 : 1 ≤ I 0) (hl0 : l 0 = 0)
    (hSubNonneg : ∀ i < M, 0 ≤ subQuad i)
    (hsplit : ∀ i < M, a (i + 1) + b (i + 1) = l (i + 1))
    (hl_succ_le_I : ∀ i < M, l (i + 1) ^ 2 ≤ I i ^ 2)
    (hUpper : ∀ i < M, cMA i ≤ cOPT i + l i * I i + subQuad i + a (i + 1) * b (i + 1))
    (hLower : ∀ i < M,
      I i ^ 2 / 2 + subQuad i + a (i + 1) ^ 2 / 2 + b (i + 1) ^ 2 / 2 ≤ cOPT i) :
    (∑ i ∈ Finset.range M, cMA i) ≤ (8 / 3 : ℝ) * (∑ i ∈ Finset.range M, cOPT i) ∧
      (∑ i ∈ Finset.range M, cMA i) / (∑ i ∈ Finset.range M, cOPT i) ≤ 8 / 3 := by
  have hSpos : 0 < ∑ i ∈ Finset.range M, I i ^ 2 := by
    have h0pos : 0 < I 0 ^ 2 := by nlinarith
    have hsingle := Finset.single_le_sum (fun i _ => sq_nonneg (I i)) (Finset.mem_range.mpr hM)
    linarith
  have hDen2Pos : 0 < ∑ i ∈ Finset.range M, (I i ^ 2 + l (i + 1) ^ 2 / 2) := by
    have hle : ∑ i ∈ Finset.range M, I i ^ 2 ≤
        ∑ i ∈ Finset.range M, (I i ^ 2 + l (i + 1) ^ 2 / 2) :=
      Finset.sum_le_sum fun i _ => by linarith [show 0 ≤ l (i + 1) ^ 2 / 2 by positivity]
    linarith
  have hDen1Pos : 0 < ∑ i ∈ Finset.range M, (I i ^ 2 + b (i + 1) ^ 2 + a (i + 1) ^ 2) := by
    have hle : ∑ i ∈ Finset.range M, (I i ^ 2 + l (i + 1) ^ 2 / 2) ≤
        ∑ i ∈ Finset.range M, (I i ^ 2 + b (i + 1) ^ 2 + a (i + 1) ^ 2) :=
      Finset.sum_le_sum fun i hi => by
        linarith [cauchy_schwarz_two_parts (hsplit i (Finset.mem_range.mp hi))]
    linarith
  have h26 := eq26_29_case1_ratio_bound M cMA cOPT I l a b subQuad
    hSubNonneg hUpper hLower hDen1Pos
  have h30 := eq30_case1_fin_bd M I l a b hsplit hDen2Pos
  have h31 := eq31_case1_eight_thirds M I l hl0 hl_succ_le_I hSpos
  have hRatio : (∑ i ∈ Finset.range M, cMA i) / (∑ i ∈ Finset.range M, cOPT i) ≤ 8 / 3 := by
    linarith [h26.2]
  have hOptPos : 0 < ∑ i ∈ Finset.range M, cOPT i := by
    have h0le := hLower 0 hM
    have h0sub := hSubNonneg 0 hM
    have h0pos : 0 < I 0 ^ 2 / 2 + subQuad 0 + a 1 ^ 2 / 2 + b 1 ^ 2 / 2 := by
      have ha1 : 0 ≤ a 1 ^ 2 / 2 := by positivity
      have hb1 : 0 ≤ b 1 ^ 2 / 2 := by positivity
      nlinarith
    have hnonneg : ∀ i ∈ Finset.range M, 0 ≤ cOPT i := fun i hi => by
      have hiM := Finset.mem_range.mp hi
      have hpos_i : 0 ≤ I i ^ 2 / 2 + a (i + 1) ^ 2 / 2 + b (i + 1) ^ 2 / 2 := by positivity
      linarith [hLower i hiM, hSubNonneg i hiM]
    have hsingle := Finset.single_le_sum hnonneg (Finset.mem_range.mpr hM)
    linarith
  exact ⟨(div_le_iff₀ hOptPos).mp hRatio, hRatio⟩

/-! ## Potential-Step Algebraic Helpers -/

/-- Non-negativity of the quadratic amortization slack on a non-final sub-interval of length
$I$ with initial age difference $a$ for `secondMaxUser`:
$$\frac{5}{2} a^2 - 3 a I + \frac{5}{2} I^2 = \frac{3}{2} (a - I)^2 + a^2 + I^2 \ge 0.$$ -/
theorem threeUser_nonfinal_subinterval_potential_nonneg (a I : ℝ) :
    0 ≤ 5 / 2 * a ^ 2 - 3 * a * I + 5 / 2 * I ^ 2 := by
  nlinarith [sq_nonneg (a - I), sq_nonneg a, sq_nonneg I]

/-- Potential-step inequality on the final sub-interval of length $b$ with initial age
difference $a$ when $a + b \le y$ for the enclosing interval length $y$, eliminating
$\Psi(a + b, r_{\mathrm{next}}) = \frac{3}{2} (a + b)^2 + \frac{5}{2} r_{\mathrm{next}}^2$:
$$y^2 + \frac{5}{2} a^2 - 3 a b + \frac{5}{2} b^2 + \frac{5}{2} r_{\mathrm{next}}^2 -
  \left(\frac{3}{2} (a + b)^2 + \frac{5}{2} r_{\mathrm{next}}^2\right) \ge 0.$$ -/
theorem threeUser_final_subinterval_potential_step {y a b rNext : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : a + b ≤ y) :
    0 ≤ y ^ 2 + 5 / 2 * a ^ 2 - 3 * a * b + 5 / 2 * b ^ 2 + 5 / 2 * rNext ^ 2 -
      (3 / 2 * (a + b) ^ 2 + 5 / 2 * rNext ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

/-- Prefix potential inequality combining the first two blocks $(L_0, L_1)$:
$$\frac{3}{2} (L_0 + L_1)^2 + \frac{5}{2} r_0^2 \le
  \frac{15}{2} L_0^2 + (5 L_1^2 - 6 L_0 L_1) + \frac{5}{2} r_0^2.$$ -/
theorem threeUser_prefix_potential_nonneg {L₀ L₁ r₀ : ℝ} :
    3 / 2 * (L₀ + L₁) ^ 2 + 5 / 2 * r₀ ^ 2 ≤
      15 / 2 * L₀ ^ 2 + (5 * L₁ ^ 2 - 6 * L₀ * L₁) + 5 / 2 * r₀ ^ 2 := by
  nlinarith [sq_nonneg (4 * L₀ - 3 * L₁), sq_nonneg L₁]

/-- Potential-step inequality for $K = 0$ when the $2^{\mathrm{nd}}$ Max-age user is not served
at the next boundary, preserving residue $r$ as the new `maxUser` deficit:
$$\left(\frac{5}{2} y^2 - 3 d_1 y + \frac{3}{2} d_1^2\right) +
  \left(\frac{5}{2} y^2 - 3 r y + \frac{5}{2} r^2\right) + \frac{5}{2} r_{\mathrm{next}}^2 -
  \left(\frac{3}{2} r^2 + \frac{5}{2} r_{\mathrm{next}}^2\right) \ge 0.$$ -/
theorem threeUser_k0_unserved_next_step {y d₁ r rNext : ℝ} :
    0 ≤ (5 / 2 * y ^ 2 - 3 * d₁ * y + 3 / 2 * d₁ ^ 2) +
      (5 / 2 * y ^ 2 - 3 * r * y + 5 / 2 * r ^ 2) + 5 / 2 * rNext ^ 2 -
      (3 / 2 * r ^ 2 + 5 / 2 * rNext ^ 2) := by
  nlinarith [sq_nonneg (y - d₁), sq_nonneg (2 * r - 3 * y), sq_nonneg y]

/-- Potential-step inequality for $K = 0$ when the $2^{\mathrm{nd}}$ Max-age user carries an
accumulated residue $r + y$ into the next interval:
$$\left(\frac{5}{2} y^2 - 3 d_1 y + \frac{3}{2} d_1^2\right) + 5 r y +
  \left(\frac{5}{2} y^2 - 3 r y + \frac{5}{2} r^2\right) + \frac{5}{2} r_{\mathrm{next}}^2 -
  \left(\frac{3}{2} (r + y)^2 + \frac{5}{2} r_{\mathrm{next}}^2\right) \ge 0.$$ -/
theorem threeUser_k0_served_next_step {y d₁ r rNext : ℝ} :
    0 ≤ (5 / 2 * y ^ 2 - 3 * d₁ * y + 3 / 2 * d₁ ^ 2) + 5 * r * y +
      (5 / 2 * y ^ 2 - 3 * r * y + 5 / 2 * r ^ 2) + 5 / 2 * rNext ^ 2 -
      (3 / 2 * (r + y) ^ 2 + 5 / 2 * rNext ^ 2) := by
  nlinarith [sq_nonneg (y - d₁), sq_nonneg (2 * r - y), sq_nonneg y]

end

end Papers.arxiv_2109_12353
