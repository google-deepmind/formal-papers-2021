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

public import Papers.arxiv_2109_12353.ThreeUsersTrajectory
public import Papers.arxiv_2109_12353.ThreeUsersSuffix
import Mathlib.Tactic

/-!
# Proposition 2 for $N = 3$ Users, Policy Existence, and Multi-Interval Non-Vacuity

This module completes the competitive-ratio analysis of `MA-CSIT` for $N = 3$ users from
Section III-B and the Appendix of arXiv:2109.12353v2 under standard Lean axioms:

- **Unconditional Horizon Proposition 2** (`prop2_threeUser_totalAoI_le_eight_thirds`): for any
  3-user channel sequence $\sigma$, any `MA-CSIT` policy $\pi_{\mathrm{MA}}$ from `initAge = 0`,
  any horizon $T \ge 1$, and any competing schedule $\pi_{\mathrm{opt}}$,
  `totalAoIReal σ πMA (fun _ => 0) T ≤ (8 / 3) * totalAoIReal σ πOpt (fun _ => 0) T`.
- **Policy Existence and Offline-Optimal Corollaries** (`exists_isOfflineOptimal`,
  `exists_isMACSITSchedule`, `exists_isMaxAgeNoCSITSchedule`,
  `prop2_threeUser_competitive_ratio_OPT`).
- **Concrete $M = 2$ Multi-Interval Non-Vacuity Witness** (`threeUser_nonvacuity_witness`):
  explicit channel and `MA-CSIT` execution with $K_0 = 1$ (internal sub-interval role swap) and
  $K_1 = 0$, verifying joint satisfiability of `ThreeUserIntervalExecution` and the $\frac{8}{3}$
  competitive ratio bound.
-/

namespace Papers.arxiv_2109_12353

open scoped BigOperators

public section

/-! ## Private Trajectory Helpers -/

private lemma bad_of_not_good {s : ChannelState} (h : s ≠ ChannelState.good) :
    s = ChannelState.bad := by
  cases s with
  | bad => rfl
  | good => exact False.elim (h rfl)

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

private lemma sum_Icc_user_eq_intervalUserCost {N : ℕ} (σ : ChannelEnv N) (π : Schedule N)
    (initAge : Fin N → ℕ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (u : Fin N) :
    ∑ t ∈ Finset.Icc a b, (age σ π initAge t u : ℝ) =
      (intervalUserCost σ π initAge a (b - a + 1) u : ℝ) := by
  have hshift := sum_Icc_shift_eq_interval
    (fun t => (age σ π initAge t u : ℝ)) ha (by omega : 1 ≤ b - a + 1)
  rw [show a + (b - a + 1) - 1 = b by omega] at hshift
  rw [hshift, intervalUserCost_def]; push_cast; rfl

private lemma sum_Icc_three_split (σ : ChannelEnv 3) (π : Schedule 3)
    (a b : ℕ) {u₁ u₂ u₃ : Fin 3} (h₁₂ : u₁ ≠ u₂) (h₁₃ : u₁ ≠ u₃) (h₂₃ : u₂ ≠ u₃) :
    ∑ t ∈ Finset.Icc a b, ∑ u : Fin 3, (age σ π (fun _ => 0) t u : ℝ) =
      (∑ t ∈ Finset.Icc a b, (age σ π (fun _ => 0) t u₁ : ℝ)) +
        ∑ t ∈ Finset.Icc a b,
          ((age σ π (fun _ => 0) t u₂ : ℝ) + (age σ π (fun _ => 0) t u₃ : ℝ)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [sum_fin_three_triple _ h₁₂ h₁₃ h₂₃]; ring

private lemma filter_Icc_min'_props {a b : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hS : ((Finset.Icc a b).filter P).Nonempty) :
    let m := ((Finset.Icc a b).filter P).min' hS
    a ≤ m ∧ m ≤ b ∧ P m ∧ ∀ t : ℕ, a ≤ t → t < m → ¬ P t := by
  intro m
  have ⟨hm, hPm⟩ := Finset.mem_filter.mp (Finset.min'_mem _ hS)
  have ⟨ham, hmb⟩ := Finset.mem_Icc.mp hm
  refine ⟨ham, hmb, hPm, fun t ht1 ht2 hPt => ?_⟩
  have hle := Finset.min'_le ((Finset.Icc a b).filter P) t
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, (lt_of_lt_of_le ht2 hmb).le⟩, hPt⟩)
  exact Nat.not_lt_of_ge hle ht2

private lemma filter_Icc_empty_props {a b : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hS : ¬ ((Finset.Icc a b).filter P).Nonempty) :
    ∀ t : ℕ, a ≤ t → t ≤ b → ¬ P t := fun t ht1 ht2 hPt =>
  hS ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, ht2⟩, hPt⟩⟩

/-! ## Unconditional Horizon Proposition 2 ($N = 3$) -/

/-- **Proposition 2** (unconditional horizon form, Section III-B & Appendix):
For any $N = 3$ adversarial channel sequence $\sigma$, any `MA-CSIT` policy $\pi_{\mathrm{MA}}$
starting from `initAge = 0`, any horizon $T \ge 1$, and any competing schedule $\pi_{\mathrm{opt}}$,
the total AoI cost satisfies
`totalAoIReal σ πMA (fun _ => 0) T ≤ (8 / 3) * totalAoIReal σ πOpt (fun _ => 0) T`. -/
theorem prop2_threeUser_totalAoI_le_eight_thirds (σ : ChannelEnv 3) (πMA : Schedule 3)
    (hMA : IsMACSITSchedule σ πMA (fun _ => 0)) {T : ℕ} (hT : 1 ≤ T) (πOpt : Schedule 3) :
    HasCompetitiveRatioBound (8 / 3)
      (totalAoIReal σ πMA (fun _ => 0) T) (totalAoIReal σ πOpt (fun _ => 0) T) := by
  classical
  have hoptPos : 0 < totalAoIReal σ πOpt (fun _ => 0) T := by
    rw [totalAoIReal_def, totalAoI_def]
    have h1val : 3 ≤ ∑ u : Fin 3, age σ πOpt (fun _ => 0) 1 u := by simp
    have hsumGe : 3 ≤ ∑ t ∈ Finset.Icc 1 T, ∑ u : Fin 3, age σ πOpt (fun _ => 0) t u :=
      le_trans h1val (Finset.single_le_sum (f := fun t => ∑ u : Fin 3,
        age σ πOpt (fun _ => 0) t u) (fun _ _ => Nat.zero_le _)
        (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩))
    have hcast : (3 : ℝ) ≤
        ((∑ t ∈ Finset.Icc 1 T, ∑ u : Fin 3, age σ πOpt (fun _ => 0) t u : ℕ) : ℝ) := by
      exact_mod_cast hsumGe
    linarith
  refine hasCompetitiveRatioBound_of_le hoptPos ?_
  let P₁ := fun t => ∃ u : Fin 3, σ t u = ChannelState.good
  let G₁ := (Finset.Icc 2 T).filter P₁
  by_cases hG₁ : G₁.Nonempty
  · set a := G₁.min' hG₁
    have haProps : 2 ≤ a ∧ a ≤ T ∧ P₁ a ∧ ∀ t : ℕ, 2 ≤ t → t < a → ¬ P₁ t :=
      filter_Icc_min'_props P₁ hG₁
    obtain ⟨ha2, haT, haGood, hNotPre⟩ := haProps
    have ha2' : 2 ≤ a := ha2
    have haT' : a ≤ T := haT
    obtain ⟨u_a, hπu_a, hgoodu_a, _⟩ :=
      ((isMACSITSchedule_iff σ πMA (fun _ => 0)).mp hMA a (by omega)).1 haGood
    have hServedA : IsServed σ πMA a u_a := (isServed_iff σ πMA a u_a).mpr ⟨hπu_a, hgoodu_a⟩
    have hAllBadPre : ∀ s : ℕ, 2 ≤ s → s ≤ a - 1 → ∀ u : Fin 3, σ s u = ChannelState.bad :=
      fun s hs1 hs2 u => bad_of_not_good fun hsu => hNotPre s hs1 (by omega) ⟨u, hsu⟩
    let L₀ := a - 1
    have hPrefixEq : ∀ π : Schedule 3,
        ∑ t ∈ Finset.Icc 1 L₀, ∑ u : Fin 3, (age σ π (fun _ => 0) t u : ℝ) =
          ∑ t ∈ Finset.Icc 1 L₀, (3 * (t : ℝ)) := fun π =>
      Finset.sum_congr rfl fun t ht => by
        rw [Finset.mem_Icc] at ht; simp only [Fin.sum_univ_three]
        rw [age_eq_self_of_bad_from_two π ht.1 0 (fun s hs1 hs2 => hAllBadPre s hs1 (by omega) 0),
          age_eq_self_of_bad_from_two π ht.1 1 (fun s hs1 hs2 => hAllBadPre s hs1 (by omega) 1),
          age_eq_self_of_bad_from_two π ht.1 2 (fun s hs1 hs2 => hAllBadPre s hs1 (by omega) 2)]
        ring
    have hPrefixBound :
        3 * ∑ t ∈ Finset.Icc 1 L₀, ∑ u : Fin 3, (age σ πMA (fun _ => 0) t u : ℝ) +
            15 / 2 * (L₀ : ℝ) ^ 2 ≤
          8 * ∑ t ∈ Finset.Icc 1 L₀, ∑ u : Fin 3, (age σ πOpt (fun _ => 0) t u : ℝ) := by
      rw [hPrefixEq πMA, hPrefixEq πOpt, ← Finset.mul_sum]
      linarith [half_sq_le_sum_Icc_one_real L₀]
    have hAgeOtherA : ∀ v : Fin 3, v ≠ u_a → age σ πMA (fun _ => 0) a v = L₀ + 1 := by
      intro v hne
      have hpred := age_eq_self_of_bad_from_two πMA (by omega) v
        fun s hs1 hs2 => hAllBadPre s hs1 hs2 v
      have hns : ¬ IsServed σ πMA a v := fun hs => hne (isServed_unique hs hServedA)
      rw [age_eq_prev_add_one_of_not_isServed (fun _ => 0) (by omega) hns, hpred]
    let P₂ := fun t => ∃ v : Fin 3, v ≠ u_a ∧ σ t v = ChannelState.good
    let G₂ := (Finset.Icc (a + 1) T).filter P₂
    by_cases hG₂ : G₂.Nonempty
    · set b := G₂.min' hG₂
      have hbProps : a + 1 ≤ b ∧ b ≤ T ∧ P₂ b ∧ ∀ t : ℕ, a + 1 ≤ t → t < b → ¬ P₂ t :=
        filter_Icc_min'_props P₂ hG₂
      obtain ⟨hba1, hbT, hbGood, hNotMid⟩ := hbProps
      have hba1' : a + 1 ≤ b := hba1
      have hbT' : b ≤ T := hbT
      have hOtherBadB : ∀ s : ℕ, a + 1 ≤ s → s ≤ b - 1 →
          ∀ v : Fin 3, v ≠ u_a → σ s v = ChannelState.bad := fun s hs1 hs2 v hne =>
        bad_of_not_good fun hsv => hNotMid s hs1 (by omega) ⟨v, hne, hsv⟩
      obtain ⟨u_b, hπu_b, hgoodu_b, hmaxu_b⟩ :=
        ((isMACSITSchedule_iff σ πMA (fun _ => 0)).mp hMA b (by omega)).1
          ⟨hbGood.choose, hbGood.choose_spec.2⟩
      have hServedB : IsServed σ πMA b u_b := (isServed_iff σ πMA b u_b).mpr ⟨hπu_b, hgoodu_b⟩
      have hbaNe : u_b ≠ u_a := by
        intro hEq; subst hEq
        obtain ⟨w, hwne, hwgood⟩ := hbGood
        have hle := hmaxu_b w hwgood
        have hPredA := age_add_le σ πMA (fun _ => 0) a (b - 1 - a) u_b
        rw [show a + (b - 1 - a) = b - 1 by omega,
          age_eq_one_of_isServed (fun _ => 0) (by omega) hServedA] at hPredA
        have hPredW := age_add_of_bad_interval πMA (fun _ => 0) (by omega : a ≤ b - 1) w
          fun s hs1 hs2 => hOtherBadB s hs1 hs2 w hwne
        rw [hAgeOtherA w hwne] at hPredW; omega
      let u_c : Fin 3 := (Finset.univ.erase u_a |>.erase u_b).min' (by
        have hcard : (Finset.univ.erase u_a |>.erase u_b : Finset (Fin 3)).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbaNe, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        exact Finset.card_pos.mp (by omega))
      have hucMem : u_c ∈ (Finset.univ.erase u_a |>.erase u_b : Finset (Fin 3)) :=
        Finset.min'_mem _ _
      have hcaNe : u_c ≠ u_a := (Finset.mem_erase.mp (Finset.mem_erase.mp hucMem).2).1
      have hcbNe : u_c ≠ u_b := (Finset.mem_erase.mp hucMem).1
      let L₁ := b - a
      let s_a := lastServedIn σ πMA (tStart := a) (len := L₁) (by omega) hServedA
      let r₀ := b - s_a
      have hsaGe : a ≤ s_a := lastServedIn_ge (by omega : 1 ≤ L₁) hServedA
      have hsaLe : s_a ≤ b - 1 := by
        have := lastServedIn_le (by omega : 1 ≤ L₁) hServedA; omega
      have hSvd_sa := isServed_lastServedIn (by omega : 1 ≤ L₁) hServedA
      have hsaNotAfter : ∀ s : ℕ, s_a < s → s ≤ b - 1 → ¬ IsServed σ πMA s u_a :=
        fun s hs1 hs2 => not_isServed_after_lastServedIn (by omega : 1 ≤ L₁) hServedA hs1
          (by omega)
      have hsaBadAfter : ∀ s : ℕ, s_a < s → s ≤ b - 1 → σ s u_a = ChannelState.bad :=
        fun s hs1 hs2 => bad_of_not_isServed_other_bad hMA hcbNe.symm hbaNe hcaNe
          (by omega) (hOtherBadB s (by omega) hs2 u_b hbaNe)
          (hOtherBadB s (by omega) hs2 u_c hcaNe) (hsaNotAfter s hs1 hs2)
      have hUaLeOPT : ∀ t : ℕ, a ≤ t → t ≤ b - 1 →
          age σ πMA (fun _ => 0) t u_a ≤ age σ πOpt (fun _ => 0) t u_a := by
        apply age_le_of_served_good (by omega : 1 ≤ a)
        · rw [age_eq_one_of_isServed (fun _ => 0) (by omega) hServedA]
          exact one_le_age σ πOpt (fun _ => 0) (by omega) u_a
        · intro s hs1 hs2 hgood
          apply isMACSIT_isServed_of_unique_good hMA (by omega) hgood
          intro v hvu
          rcases fin_three_eq_or_eq_or_eq hbaNe.symm hcaNe.symm hcbNe.symm v with rfl | rfl | rfl
          · exact False.elim (hvu rfl)
          · exact hOtherBadB s hs1 hs2 _ hbaNe
          · exact hOtherBadB s hs1 hs2 _ hcaNe
      have hUaTail := opt_userCost_tail_half_sq_ge πOpt (fun _ => 0) (by omega : 1 ≤ a)
        (by omega : r₀ ≤ L₁) u_a (fun t ht1 ht2 => hsaBadAfter (a + t - 1) (by omega) (by omega))
      have hSumUaOPT := sum_Icc_user_eq_intervalUserCost σ πOpt (fun _ => 0)
        (by omega : 1 ≤ a) (by omega : a ≤ b - 1) u_a
      have hUaBound :
          3 * ∑ t ∈ Finset.Icc a (b - 1), (age σ πMA (fun _ => 0) t u_a : ℝ) +
              5 / 2 * (r₀ : ℝ) ^ 2 ≤
            8 * ∑ t ∈ Finset.Icc a (b - 1), (age σ πOpt (fun _ => 0) t u_a : ℝ) := by
        have hle : ∑ t ∈ Finset.Icc a (b - 1), (age σ πMA (fun _ => 0) t u_a : ℝ) ≤
            ∑ t ∈ Finset.Icc a (b - 1), (age σ πOpt (fun _ => 0) t u_a : ℝ) :=
          Finset.sum_le_sum fun t ht => by
            rw [Finset.mem_Icc] at ht; exact_mod_cast hUaLeOPT t ht.1 ht.2
        rw [show b - 1 - a + 1 = L₁ by omega] at hSumUaOPT
        rw [← hSumUaOPT] at hUaTail; linarith
      have hOtherBound : ∀ v : Fin 3, v ≠ u_a →
          3 * ∑ t ∈ Finset.Icc a (b - 1), (age σ πMA (fun _ => 0) t v : ℝ) ≤
            8 * ∑ t ∈ Finset.Icc a (b - 1), (age σ πOpt (fun _ => 0) t v : ℝ) +
              3 * (L₀ : ℝ) * (L₁ : ℝ) - 5 / 2 * (L₁ : ℝ) ^ 2 := fun v hne => by
        have hSumVOPT := sum_Icc_user_eq_intervalUserCost σ πOpt (fun _ => 0)
          (by omega : 1 ≤ a) (by omega : a ≤ b - 1) v
        rw [show b - 1 - a + 1 = L₁ by omega] at hSumVOPT
        have hUp : ∑ t ∈ Finset.Icc a (b - 1), (age σ πMA (fun _ => 0) t v : ℝ) ≤
            ∑ t ∈ Finset.Icc a (b - 1), (age σ πOpt (fun _ => 0) t v : ℝ) +
              (L₀ : ℝ) * (L₁ : ℝ) := by
          have h1 : ∑ t ∈ Finset.Icc a (b - 1),
              ((age σ πMA (fun _ => 0) t v : ℝ) - (age σ πOpt (fun _ => 0) t v : ℝ)) ≤
              ∑ _t ∈ Finset.Icc a (b - 1), (L₀ : ℝ) :=
            Finset.sum_le_sum fun t ht => by
              rw [Finset.mem_Icc] at ht
              have hMAt := age_add_of_bad_interval πMA (fun _ => 0) ht.1 v
                (fun s hs1 hs2 => hOtherBadB s hs1 (by omega) v hne)
              have hOPTt := age_add_of_bad_interval πOpt (fun _ => 0) ht.1 v
                (fun s hs1 hs2 => hOtherBadB s hs1 (by omega) v hne)
              have h1 : (1 : ℝ) ≤ (age σ πOpt (fun _ => 0) a v : ℝ) := by
                exact_mod_cast one_le_age σ πOpt (fun _ => 0) (by omega) v
              have h2 : (age σ πMA (fun _ => 0) a v : ℝ) = (L₀ : ℝ) + 1 := by
                exact_mod_cast hAgeOtherA v hne
              rw [hMAt, hOPTt]; push_cast; linarith
          rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
            show b - 1 + 1 - a = L₁ by omega, nsmul_eq_mul, mul_comm] at h1
          linarith
        have hLow := opt_userCost_tail_half_sq_ge πOpt (fun _ => 0) (by omega : 1 ≤ a)
          (r := L₁) le_rfl v (fun t ht1 ht2 => hOtherBadB (a + t - 1) (by omega) (by omega) v hne)
        rw [← hSumVOPT] at hLow; linarith
      have hMidBound :
          3 * ∑ t ∈ Finset.Icc a (b - 1), ∑ u : Fin 3, (age σ πMA (fun _ => 0) t u : ℝ) +
              (5 * (L₁ : ℝ) ^ 2 - 6 * (L₀ : ℝ) * (L₁ : ℝ) + 5 / 2 * (r₀ : ℝ) ^ 2) ≤
            8 * ∑ t ∈ Finset.Icc a (b - 1), ∑ u : Fin 3, (age σ πOpt (fun _ => 0) t u : ℝ) := by
        rw [sum_Icc_three_split σ πMA a (b - 1) hbaNe.symm hcaNe.symm hcbNe.symm,
          sum_Icc_three_split σ πOpt a (b - 1) hbaNe.symm hcaNe.symm hcbNe.symm,
          Finset.sum_add_distrib, Finset.sum_add_distrib]
        linarith [hOtherBound u_b hbaNe, hOtherBound u_c hcaNe]
      have hPrefPot := threeUser_prefix_potential_nonneg (L₀ := (L₀ : ℝ)) (L₁ := (L₁ : ℝ))
        (r₀ := (r₀ : ℝ))
      have hbAgeUb : age σ πMA (fun _ => 0) b u_b = 1 :=
        age_eq_one_of_isServed (fun _ => 0) (by omega) hServedB
      have hbAgeUa := age_add_of_unserved_end (fun _ => 0) (by omega : 1 ≤ s_a)
        (by omega : s_a ≤ b) u_a hSvd_sa hsaNotAfter
        (fun _ hs => hbaNe.symm (isServed_unique hs hServedB))
      have hbAgeUc : age σ πMA (fun _ => 0) b u_c = 1 + (L₀ + L₁) := by
        have hstep := age_add_of_unserved (fun _ => 0) a L₁ u_c fun s hs1 hs2 => by
          by_cases hlast : a + s = b
          · rw [hlast]; exact fun hs => hcbNe (isServed_unique hs hServedB)
          · exact not_isServed_of_bad (hOtherBadB (a + s) (by omega) (by omega) u_c hcaNe)
        rw [show a + L₁ = b by omega, hAgeOtherA u_c hcaNe] at hstep; omega
      have hOrd12 : age σ πMA (fun _ => 0) b u_b < age σ πMA (fun _ => 0) b u_a := by
        rw [hbAgeUb, hbAgeUa]; omega
      have hOrd23 : age σ πMA (fun _ => 0) b u_a < age σ πMA (fun _ => 0) b u_c := by
        rw [hbAgeUa, hbAgeUc]; omega
      have hd₁B : (age σ πMA (fun _ => 0) b u_c : ℝ) -
          (age σ πOpt (fun _ => 0) b u_c : ℝ) ≤ ((L₀ + L₁ : ℕ) : ℝ) := by
        have h1 : (1 : ℝ) ≤ (age σ πOpt (fun _ => 0) b u_c : ℝ) := by
          exact_mod_cast one_le_age σ πOpt (fun _ => 0) (by omega) u_c
        have h2 : (age σ πMA (fun _ => 0) b u_c : ℝ) = 1 + ((L₀ + L₁ : ℕ) : ℝ) := by
          exact_mod_cast hbAgeUc
        linarith
      have hrSubB : (age σ πMA (fun _ => 0) b u_a : ℝ) -
          (age σ πOpt (fun _ => 0) b u_a : ℝ) ≤ (r₀ : ℝ) := by
        have h1 : (1 : ℝ) ≤ (age σ πOpt (fun _ => 0) b u_a : ℝ) := by
          exact_mod_cast one_le_age σ πOpt (fun _ => 0) (by omega) u_a
        have h2 : (age σ πMA (fun _ => 0) b u_a : ℝ) = 1 + (r₀ : ℝ) := by
          exact_mod_cast hbAgeUa
        linarith
      have hOptNotB : ¬ IsServed σ πOpt b u_a → r₀ + 1 ≤ age σ πOpt (fun _ => 0) b u_a :=
        fun hns => opt_age_ge_after_bad_run πOpt (fun _ => 0) (by omega) (by omega) u_a
          hsaBadAfter hns
      have hOptYesB : IsServed σ πOpt b u_a → r₀ + 1 ≤ age σ πOpt (fun _ => 0) b u_c :=
        fun hsaOpt => opt_age_ge_after_bad_run πOpt (fun _ => 0) (by omega) (by omega) u_c
          (fun s hs1 hs2 => hOtherBadB s (by omega) hs2 u_c hcaNe)
          (fun hs => hcaNe (isServed_unique hs hsaOpt))
      have hSuffix := threeUser_suffix_bound σ πMA hMA πOpt T (T - b) b le_rfl (by omega) hbT'
        hcaNe hcbNe hbaNe.symm hServedB hOrd12 hOrd23 (L₀ + L₁) r₀ (by omega)
        hd₁B hbAgeUa hrSubB hOptNotB hOptYesB
      have hSplit1MA := sum_Icc_split
        (fun t => ∑ u : Fin 3, (age σ πMA (fun _ => 0) t u : ℝ))
        (a := 1) (b := L₀) (c := T) (by omega) (by omega)
      have hSplit1OPT := sum_Icc_split
        (fun t => ∑ u : Fin 3, (age σ πOpt (fun _ => 0) t u : ℝ))
        (a := 1) (b := L₀) (c := T) (by omega) (by omega)
      rw [show L₀ + 1 = a by omega] at hSplit1MA hSplit1OPT
      have hSplit2MA := sum_Icc_split
        (fun t => ∑ u : Fin 3, (age σ πMA (fun _ => 0) t u : ℝ))
        (a := a) (b := b - 1) (c := T) (by omega) (by omega)
      have hSplit2OPT := sum_Icc_split
        (fun t => ∑ u : Fin 3, (age σ πOpt (fun _ => 0) t u : ℝ))
        (a := a) (b := b - 1) (c := T) (by omega) (by omega)
      rw [show b - 1 + 1 = b by omega] at hSplit2MA hSplit2OPT
      rw [totalAoIReal_def, totalAoI_def, totalAoIReal_def, totalAoI_def]
      push_cast; rw [hSplit1MA, hSplit1OPT, hSplit2MA, hSplit2OPT]
      push_cast at hSuffix; linarith
    · have hOtherBadTail : ∀ s : ℕ, a + 1 ≤ s → s ≤ T →
          ∀ v : Fin 3, v ≠ u_a → σ s v = ChannelState.bad := fun s hs1 hs2 v hne =>
        bad_of_not_good fun hsv => filter_Icc_empty_props P₂ hG₂ s hs1 hs2 ⟨v, hne, hsv⟩
      let u_b : Fin 3 := if u_a = 0 then 1 else 0
      let u_c : Fin 3 := if u_a = 2 then 1 else 2
      have hbaNe : u_b ≠ u_a := by fin_cases u_a <;> simp [u_b]
      have hcaNe : u_c ≠ u_a := by fin_cases u_a <;> simp [u_c]
      have hcbNe : u_c ≠ u_b := by fin_cases u_a <;> simp [u_b, u_c]
      have hUaLeOPT : ∀ t : ℕ, a ≤ t → t ≤ T →
          age σ πMA (fun _ => 0) t u_a ≤ age σ πOpt (fun _ => 0) t u_a := by
        apply age_le_of_served_good (by omega : 1 ≤ a)
        · rw [age_eq_one_of_isServed (fun _ => 0) (by omega) hServedA]
          exact one_le_age σ πOpt (fun _ => 0) (by omega) u_a
        · intro s hs1 hs2 hgood
          apply isMACSIT_isServed_of_unique_good hMA (by omega) hgood
          intro v hvu
          rcases fin_three_eq_or_eq_or_eq hbaNe.symm hcaNe.symm hcbNe.symm v with rfl | rfl | rfl
          · exact False.elim (hvu rfl)
          · exact hOtherBadTail s hs1 hs2 _ hbaNe
          · exact hOtherBadTail s hs1 hs2 _ hcaNe
      have hUaBound :
          3 * ∑ t ∈ Finset.Icc a T, (age σ πMA (fun _ => 0) t u_a : ℝ) ≤
            8 * ∑ t ∈ Finset.Icc a T, (age σ πOpt (fun _ => 0) t u_a : ℝ) := by
        have hle : ∑ t ∈ Finset.Icc a T, (age σ πMA (fun _ => 0) t u_a : ℝ) ≤
            ∑ t ∈ Finset.Icc a T, (age σ πOpt (fun _ => 0) t u_a : ℝ) :=
          Finset.sum_le_sum fun t ht => by
            rw [Finset.mem_Icc] at ht; exact_mod_cast hUaLeOPT t ht.1 ht.2
        have hnonneg : 0 ≤ ∑ t ∈ Finset.Icc a T, (age σ πOpt (fun _ => 0) t u_a : ℝ) :=
          Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        linarith
      let L₁ := T - a + 1
      have hOtherBound : ∀ v : Fin 3, v ≠ u_a →
          3 * ∑ t ∈ Finset.Icc a T, (age σ πMA (fun _ => 0) t v : ℝ) ≤
            8 * ∑ t ∈ Finset.Icc a T, (age σ πOpt (fun _ => 0) t v : ℝ) +
              3 * (L₀ : ℝ) * (L₁ : ℝ) - 5 / 2 * (L₁ : ℝ) ^ 2 := fun v hne => by
        have hSumVOPT := sum_Icc_user_eq_intervalUserCost σ πOpt (fun _ => 0)
          (by omega : 1 ≤ a) haT' v
        have hUp : ∑ t ∈ Finset.Icc a T, (age σ πMA (fun _ => 0) t v : ℝ) ≤
            ∑ t ∈ Finset.Icc a T, (age σ πOpt (fun _ => 0) t v : ℝ) + (L₀ : ℝ) * (L₁ : ℝ) := by
          have h1 : ∑ t ∈ Finset.Icc a T,
              ((age σ πMA (fun _ => 0) t v : ℝ) - (age σ πOpt (fun _ => 0) t v : ℝ)) ≤
              ∑ _t ∈ Finset.Icc a T, (L₀ : ℝ) :=
            Finset.sum_le_sum fun t ht => by
              rw [Finset.mem_Icc] at ht
              have hMAt := age_add_of_bad_interval πMA (fun _ => 0) ht.1 v
                (fun s hs1 hs2 => hOtherBadTail s hs1 (by omega) v hne)
              have hOPTt := age_add_of_bad_interval πOpt (fun _ => 0) ht.1 v
                (fun s hs1 hs2 => hOtherBadTail s hs1 (by omega) v hne)
              have h1 : (1 : ℝ) ≤ (age σ πOpt (fun _ => 0) a v : ℝ) := by
                exact_mod_cast one_le_age σ πOpt (fun _ => 0) (by omega) v
              have h2 : (age σ πMA (fun _ => 0) a v : ℝ) = (L₀ : ℝ) + 1 := by
                exact_mod_cast hAgeOtherA v hne
              rw [hMAt, hOPTt]; push_cast; linarith
          rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
            show T + 1 - a = L₁ by omega, nsmul_eq_mul, mul_comm] at h1
          linarith
        have hLow := opt_userCost_tail_half_sq_ge πOpt (fun _ => 0) (by omega : 1 ≤ a)
          (r := L₁) le_rfl v
          (fun t ht1 ht2 => hOtherBadTail (a + t - 1) (by omega) (by omega) v hne)
        rw [← hSumVOPT] at hLow; linarith
      have hTailBound :
          3 * ∑ t ∈ Finset.Icc a T, ∑ u : Fin 3, (age σ πMA (fun _ => 0) t u : ℝ) +
              (5 * (L₁ : ℝ) ^ 2 - 6 * (L₀ : ℝ) * (L₁ : ℝ)) ≤
            8 * ∑ t ∈ Finset.Icc a T, ∑ u : Fin 3, (age σ πOpt (fun _ => 0) t u : ℝ) := by
        rw [sum_Icc_three_split σ πMA a T hbaNe.symm hcaNe.symm hcbNe.symm,
          sum_Icc_three_split σ πOpt a T hbaNe.symm hcaNe.symm hcbNe.symm,
          Finset.sum_add_distrib, Finset.sum_add_distrib]
        linarith [hOtherBound u_b hbaNe, hOtherBound u_c hcaNe]
      have hPrefPot := threeUser_prefix_potential_nonneg (L₀ := (L₀ : ℝ)) (L₁ := (L₁ : ℝ))
        (r₀ := 0)
      have hNonnegPot : (0 : ℝ) ≤ 3 / 2 * ((L₀ : ℝ) + (L₁ : ℝ)) ^ 2 := by positivity
      have hSplitMA := sum_Icc_split
        (fun t => ∑ u : Fin 3, (age σ πMA (fun _ => 0) t u : ℝ))
        (a := 1) (b := L₀) (c := T) (by omega) (by omega)
      have hSplitOPT := sum_Icc_split
        (fun t => ∑ u : Fin 3, (age σ πOpt (fun _ => 0) t u : ℝ))
        (a := 1) (b := L₀) (c := T) (by omega) (by omega)
      rw [show L₀ + 1 = a by omega] at hSplitMA hSplitOPT
      rw [totalAoIReal_def, totalAoI_def, totalAoIReal_def, totalAoI_def]
      push_cast; rw [hSplitMA, hSplitOPT]; linarith
  · have hAllBad : ∀ s : ℕ, 2 ≤ s → s ≤ T → ∀ u : Fin 3, σ s u = ChannelState.bad :=
      fun s hs1 hs2 u => bad_of_not_good fun hsu =>
        filter_Icc_empty_props P₁ hG₁ s hs1 hs2 ⟨u, hsu⟩
    have hEq : totalAoI σ πMA (fun _ => 0) T = totalAoI σ πOpt (fun _ => 0) T := by
      rw [totalAoI_def, totalAoI_def]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_Icc] at ht
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [age_eq_self_of_bad_from_two πMA ht.1 u (fun s hs1 hs2 => hAllBad s hs1 (by omega) u),
        age_eq_self_of_bad_from_two πOpt ht.1 u (fun s hs1 hs2 => hAllBad s hs1 (by omega) u)]
    rw [totalAoIReal_def, totalAoIReal_def, hEq]
    have hnonneg : (0 : ℝ) ≤ (totalAoI σ πOpt (fun _ => 0) T : ℝ) := Nat.cast_nonneg _
    linarith

/-! ## Policy Existence and `IsOfflineOptimal` Corollaries -/

/-- Existence of an offline optimal schedule (`OPT`) for any channel sequence $\sigma$, initial
age vector `initAge`, and horizon $T$. -/
theorem exists_isOfflineOptimal {N : ℕ} (σ : ChannelEnv N) (initAge : Fin N → ℕ) (T : ℕ) :
    ∃ πOpt : Schedule N, IsOfflineOptimal σ initAge T πOpt := by
  classical
  have hEx : ∃ c : ℕ, ∃ π : Schedule N, totalAoI σ π initAge T = c :=
    ⟨totalAoI σ (fun _ => none) initAge T, fun _ => none, rfl⟩
  let πOpt := (Nat.find_spec hEx).choose
  have hπOpt : totalAoI σ πOpt initAge T = Nat.find hEx :=
    (Nat.find_spec hEx).choose_spec
  refine ⟨πOpt, (isOfflineOptimal_iff σ initAge T πOpt).mpr fun π => ?_⟩
  rw [hπOpt]
  exact Nat.find_min' hEx ⟨π, rfl⟩

private noncomputable def macsitStepChoice {N : ℕ} (σ : ChannelEnv N) (t : ℕ)
    (prevAge : Fin N → ℕ) : Option (Fin N) :=
  let goodUsers := Finset.univ.filter (fun u : Fin N => σ t u = ChannelState.good)
  if h : goodUsers.Nonempty then
    some (Finset.exists_max_image goodUsers prevAge h).choose
  else none

private noncomputable def macsitRec {N : ℕ} (σ : ChannelEnv N) (initAge : Fin N → ℕ) :
    ℕ → (Fin N → ℕ) × Option (Fin N)
  | 0 => (initAge, none)
  | t + 1 =>
    let prev := (macsitRec σ initAge t).1
    let c := macsitStepChoice σ (t + 1) prev
    let next : Fin N → ℕ := fun u =>
      if c = some u ∧ σ (t + 1) u = ChannelState.good then 1 else prev u + 1
    (next, c)

private noncomputable def macsitSchedule {N : ℕ} (σ : ChannelEnv N) (initAge : Fin N → ℕ) :
    Schedule N :=
  fun t => (macsitRec σ initAge t).2

private lemma age_macsitSchedule_eq {N : ℕ} (σ : ChannelEnv N) (initAge : Fin N → ℕ) (t : ℕ) :
    age σ (macsitSchedule σ initAge) initAge t = (macsitRec σ initAge t).1 := by
  ext u
  induction t with
  | zero => simp [age_zero, macsitRec]
  | succ k ih =>
    rw [age_succ, macsitRec]
    simp only [isServed_iff, macsitSchedule, macsitRec, ih]

/-- Existence of an online `MA-CSIT` schedule for any channel sequence $\sigma$ and initial age
vector `initAge`. -/
theorem exists_isMACSITSchedule {N : ℕ} (σ : ChannelEnv N) (initAge : Fin N → ℕ) :
    ∃ πMA : Schedule N, IsMACSITSchedule σ πMA initAge := by
  refine ⟨macsitSchedule σ initAge, ?_⟩
  rw [isMACSITSchedule_iff]
  intro t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [Nat.add_sub_cancel, age_macsitSchedule_eq]
  change ((∃ u : Fin N, σ (k + 1) u = ChannelState.good) →
      ∃ u : Fin N, macsitStepChoice σ (k + 1) (macsitRec σ initAge k).1 = some u ∧
        σ (k + 1) u = ChannelState.good ∧
        ∀ v : Fin N, σ (k + 1) v = ChannelState.good →
          (macsitRec σ initAge k).1 v ≤ (macsitRec σ initAge k).1 u) ∧
    ((∀ u : Fin N, σ (k + 1) u = ChannelState.bad) →
      macsitStepChoice σ (k + 1) (macsitRec σ initAge k).1 = none)
  let goodUsers := Finset.univ.filter (fun u : Fin N => σ (k + 1) u = ChannelState.good)
  refine ⟨?_, ?_⟩
  · intro ⟨u, hu⟩
    have hne : goodUsers.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
    let hspec := (Finset.exists_max_image goodUsers (macsitRec σ initAge k).1 hne).choose_spec
    refine ⟨_, dite_eq_left hne, (Finset.mem_filter.mp hspec.1).2, ?_⟩
    exact fun v hv => hspec.2 v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
  · intro hbad
    have hnot : ¬ goodUsers.Nonempty := fun ⟨u, hu⟩ => by
      have hg := (Finset.mem_filter.mp hu).2
      rw [hbad u] at hg; contradiction
    exact dite_eq_right hnot

private noncomputable def maxAgeNoCSITStepChoice {N : ℕ} [NeZero N]
    (prevAge : Fin N → ℕ) : Option (Fin N) :=
  some (Finset.exists_max_image Finset.univ prevAge Finset.univ_nonempty).choose

private noncomputable def maxAgeNoCSITRec {N : ℕ} [NeZero N] (σ : ChannelEnv N)
    (initAge : Fin N → ℕ) : ℕ → (Fin N → ℕ) × Option (Fin N)
  | 0 => (initAge, none)
  | t + 1 =>
    let prev := (maxAgeNoCSITRec σ initAge t).1
    let c := maxAgeNoCSITStepChoice prev
    let next : Fin N → ℕ := fun u =>
      if c = some u ∧ σ (t + 1) u = ChannelState.good then 1 else prev u + 1
    (next, c)

private noncomputable def maxAgeNoCSITSchedule {N : ℕ} [NeZero N] (σ : ChannelEnv N)
    (initAge : Fin N → ℕ) : Schedule N :=
  fun t => (maxAgeNoCSITRec σ initAge t).2

private lemma age_maxAgeNoCSITSchedule_eq {N : ℕ} [NeZero N] (σ : ChannelEnv N)
    (initAge : Fin N → ℕ) (t : ℕ) :
    age σ (maxAgeNoCSITSchedule σ initAge) initAge t =
      (maxAgeNoCSITRec σ initAge t).1 := by
  ext u
  induction t with
  | zero => simp [age_zero, maxAgeNoCSITRec]
  | succ k ih =>
    rw [age_succ, maxAgeNoCSITRec]
    simp only [isServed_iff, maxAgeNoCSITSchedule, maxAgeNoCSITRec, ih]

/-- Existence of a baseline Max-Age (`MA`) schedule without CSIT for any channel sequence $\sigma$
and initial age vector `initAge` when $N \ge 1$. -/
theorem exists_isMaxAgeNoCSITSchedule {N : ℕ} [NeZero N] (σ : ChannelEnv N)
    (initAge : Fin N → ℕ) :
    ∃ π : Schedule N, IsMaxAgeNoCSITSchedule σ π initAge := by
  refine ⟨maxAgeNoCSITSchedule σ initAge, ?_⟩
  rw [isMaxAgeNoCSITSchedule_iff]
  intro t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [Nat.add_sub_cancel, age_maxAgeNoCSITSchedule_eq]
  have hspec := (Finset.exists_max_image Finset.univ
    (maxAgeNoCSITRec σ initAge k).1 Finset.univ_nonempty).choose_spec
  exact ⟨_, rfl, fun v => hspec.2 v (Finset.mem_univ v)⟩

/-- **Proposition 2** against an offline optimal schedule `OPT`:
for any 3-user channel sequence $\sigma$, any `MA-CSIT` policy $\pi_{\mathrm{MA}}$ from
`initAge = 0`, any horizon $T \ge 1$, and any offline optimal schedule $\pi_{\mathrm{opt}}$,
`OPT` achieves at most the total AoI of `MA-CSIT` and the competitive ratio is at most
$\frac{8}{3}$. -/
theorem prop2_threeUser_competitive_ratio_OPT (σ : ChannelEnv 3) (πMA : Schedule 3)
    (hMA : IsMACSITSchedule σ πMA (fun _ => 0)) {T : ℕ} (hT : 1 ≤ T)
    (πOpt : Schedule 3) (hOpt : IsOfflineOptimal σ (fun _ => 0) T πOpt) :
    totalAoIReal σ πOpt (fun _ => 0) T ≤ totalAoIReal σ πMA (fun _ => 0) T ∧
      HasCompetitiveRatioBound (8 / 3)
        (totalAoIReal σ πMA (fun _ => 0) T) (totalAoIReal σ πOpt (fun _ => 0) T) := by
  refine ⟨?_, prop2_threeUser_totalAoI_le_eight_thirds σ πMA hMA hT πOpt⟩
  rw [totalAoIReal_def, totalAoIReal_def]
  exact_mod_cast (isOfflineOptimal_iff σ (fun _ => 0) T πOpt).mp hOpt πMA

/-! ## Concrete $M = 2$ Multi-Interval Non-Vacuity Witness -/

private def witnessThreeUserEnv : ChannelEnv 3 :=
  fun t u =>
    if t = 1 then ChannelState.good
    else if t = 3 then if u = 2 then ChannelState.good else ChannelState.bad
    else if t = 5 then if u = 1 then ChannelState.good else ChannelState.bad
    else ChannelState.bad

private def witnessThreeUserScheduleMA : Schedule 3 :=
  fun t =>
    if t = 1 then some 0
    else if t = 3 then some 2
    else if t = 5 then some 1
    else none

/-- Joint non-vacuity witness showing that `ThreeUserIntervalExecution 2` is inhabited on a genuine
3-user adversarial channel execution with two consecutive adjoining intervals (`K 0 = 1` with a
non-trivial internal sub-interval role swap and `K 1 = 0`) and competitive ratio $\eta \le
\frac{8}{3}$ against **every** comparison schedule $\pi_{\mathrm{opt}}$. -/
theorem threeUser_nonvacuity_witness :
    ∃ (σ : ChannelEnv 3) (πMA : Schedule 3)
      (exec : ThreeUserIntervalExecution 2 σ πMA (fun _ => 0)),
      exec.K 0 = 1 ∧
      (exec.intv 1).tStart = (exec.intv 0).tStart + (exec.intv 0).length ∧
      (exec.intv 0).length = 4 ∧
      (exec.intv 1).length = 2 ∧
      ∀ πOpt : Schedule 3,
        HasCompetitiveRatioBound (8 / 3)
          (∑ i ∈ Finset.range 2,
            intervalCostReal σ πMA (fun _ => 0) (exec.intv i).tStart (exec.intv i).length)
          (∑ i ∈ Finset.range 2,
            intervalCostReal σ πOpt (fun _ => 0) (exec.intv i).tStart (exec.intv i).length) := by
  let σ : ChannelEnv 3 := witnessThreeUserEnv
  let πMA : Schedule 3 := witnessThreeUserScheduleMA
  let initAge : Fin 3 → ℕ := fun _ => 0
  have hMA : IsMACSITSchedule σ πMA initAge := by
    rw [isMACSITSchedule_iff]
    intro t ht
    by_cases hlt : t ≤ 5
    · interval_cases t
      · refine ⟨fun _ => ⟨0, by simp [πMA, witnessThreeUserScheduleMA],
            by simp [σ, witnessThreeUserEnv], fun v _ => by simp [initAge]⟩,
          fun h => by have h0 := h 0; simp [σ, witnessThreeUserEnv] at h0⟩
      · refine ⟨fun ⟨u, hu⟩ => by simp [σ, witnessThreeUserEnv] at hu,
          fun _ => by simp [πMA, witnessThreeUserScheduleMA]⟩
      · refine ⟨fun _ => ⟨2, by simp [πMA, witnessThreeUserScheduleMA],
            by simp [σ, witnessThreeUserEnv], fun v hv => ?_⟩,
          fun h => by have h2 := h 2; simp [σ, witnessThreeUserEnv] at h2⟩
        fin_cases v <;> simp [σ, witnessThreeUserEnv] at hv ⊢
      · refine ⟨fun ⟨u, hu⟩ => by simp [σ, witnessThreeUserEnv] at hu,
          fun _ => by simp [πMA, witnessThreeUserScheduleMA]⟩
      · refine ⟨fun _ => ⟨1, by simp [πMA, witnessThreeUserScheduleMA],
            by simp [σ, witnessThreeUserEnv], fun v hv => ?_⟩,
          fun h => by have h1 := h 1; simp [σ, witnessThreeUserEnv] at h1⟩
        fin_cases v <;> simp [σ, witnessThreeUserEnv] at hv ⊢
    · have hne : t ≠ 1 ∧ t ≠ 3 ∧ t ≠ 5 := by omega
      exact ⟨fun ⟨u, hu⟩ => by simp [σ, witnessThreeUserEnv, hne] at hu,
        fun _ => by simp [πMA, witnessThreeUserScheduleMA, hne]⟩
  have hS10 : IsServed σ πMA 1 0 := (isServed_iff σ πMA 1 0).mpr
    ⟨by simp [πMA, witnessThreeUserScheduleMA], by simp [σ, witnessThreeUserEnv]⟩
  have hS32 : IsServed σ πMA 3 2 := (isServed_iff σ πMA 3 2).mpr
    ⟨by simp [πMA, witnessThreeUserScheduleMA], by simp [σ, witnessThreeUserEnv]⟩
  have hS51 : IsServed σ πMA 5 1 := (isServed_iff σ πMA 5 1).mpr
    ⟨by simp [πMA, witnessThreeUserScheduleMA], by simp [σ, witnessThreeUserEnv]⟩
  let intv0 : MACSITInterval 3 σ πMA initAge :=
    { tStart := 1, length := 4, maxUser := 1
      one_le_tStart := le_rfl, one_le_length := by decide
      not_served_first := fun h => absurd (isServed_unique hS10 h) (by decide)
      maxUser_bad := fun t ht2 htLen => by interval_cases t <;> simp [σ, witnessThreeUserEnv] }
  let intv1 : MACSITInterval 3 σ πMA initAge :=
    { tStart := 5, length := 2, maxUser := 0
      one_le_tStart := by decide, one_le_length := by decide
      not_served_first := fun h => absurd (isServed_unique hS51 h) (by decide)
      maxUser_bad := fun t ht2 htLen => by
        rw [show t = 2 by omega]; simp [σ, witnessThreeUserEnv] }
  let sub00 : MACSITSubInterval σ πMA initAge :=
    { tStart := 1, length := 2, maxUser := 1, secondMaxUser := 2, thirdMaxUser := 0
      one_le_tStart := le_rfl, one_le_length := by decide
      max_ne_second := by decide, max_ne_third := by decide, second_ne_third := by decide
      maxUser_bad := fun t ht2 htLen => by rw [show t = 2 by omega]; simp [σ, witnessThreeUserEnv]
      secondMaxUser_bad := fun t ht2 htLen => by
        rw [show t = 2 by omega]; simp [σ, witnessThreeUserEnv] }
  let sub01 : MACSITSubInterval σ πMA initAge :=
    { tStart := 3, length := 2, maxUser := 1, secondMaxUser := 0, thirdMaxUser := 2
      one_le_tStart := by decide, one_le_length := by decide
      max_ne_second := by decide, max_ne_third := by decide, second_ne_third := by decide
      maxUser_bad := fun t ht2 htLen => by rw [show t = 2 by omega]; simp [σ, witnessThreeUserEnv]
      secondMaxUser_bad := fun t ht2 htLen => by
        rw [show t = 2 by omega]; simp [σ, witnessThreeUserEnv] }
  let sub10 : MACSITSubInterval σ πMA initAge :=
    { tStart := 5, length := 2, maxUser := 0, secondMaxUser := 2, thirdMaxUser := 1
      one_le_tStart := by decide, one_le_length := by decide
      max_ne_second := by decide, max_ne_third := by decide, second_ne_third := by decide
      maxUser_bad := fun t ht2 htLen => by rw [show t = 2 by omega]; simp [σ, witnessThreeUserEnv]
      secondMaxUser_bad := fun t ht2 htLen => by
        rw [show t = 2 by omega]; simp [σ, witnessThreeUserEnv] }
  let exec : ThreeUserIntervalExecution 2 σ πMA initAge :=
    { intv := fun i => if i = 0 then intv0 else intv1
      K := fun i => if i = 0 then 1 else 0
      sub := fun i j => if i = 0 then (if j = 0 then sub00 else sub01) else sub10
      isMACSIT := hMA
      first_maxUser_age_one := by
        rw [intervalAgeMA_one]; change age σ πMA initAge 1 1 = 1
        have hns : ¬ IsServed σ πMA 1 1 := fun h => absurd (isServed_unique hS10 h) (by decide)
        rw [age_succ_of_not_isServed initAge hns, age_zero]
      first_secondMaxUser_age_one := by
        change age σ πMA initAge 1 2 = 1
        have hns : ¬ IsServed σ πMA 1 2 := fun h => absurd (isServed_unique hS10 h) (by decide)
        rw [age_succ_of_not_isServed initAge hns, age_zero]
      intv_adjacent := fun i hi => by
        obtain rfl : i = 0 := by omega
        simp [intv0, intv1]
      sub_maxUser_eq := fun i hi j hj => by
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · dsimp at hj; rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> rfl
        · dsimp at hj; obtain rfl : j = 0 := by omega
          simp [sub10, intv1]
      slot_partition := fun i hi f => by
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · simp only [intv0, sub00, sub01, ↓reduceIte, Finset.sum_range_succ,
            Finset.sum_range_zero, zero_add]
          rw [sum_Icc_split (fun t => f (1 + t - 1)) (a := 1) (b := 2) (c := 4)
            (by decide) (by decide)]
          have hs1 : ∑ t ∈ Finset.Icc 1 2, f (1 + t - 1) = ∑ t ∈ Finset.Icc 1 2, f t :=
            Finset.sum_congr rfl fun t _ => by simp
          have hs2 : ∑ t ∈ Finset.Icc 3 4, f (1 + t - 1) = ∑ t ∈ Finset.Icc 1 2, f (3 + t - 1) :=
            Finset.sum_bij (fun t _ => t - 2)
              (fun t ht => by rw [Finset.mem_Icc] at ht ⊢; omega)
              (fun t₁ ht₁ t₂ ht₂ h => by rw [Finset.mem_Icc] at ht₁ ht₂; omega)
              (fun k hk => ⟨k + 2, by rw [Finset.mem_Icc] at hk ⊢; omega, by omega⟩)
              (fun t ht => by rw [Finset.mem_Icc] at ht; congr 1; omega)
          rw [hs1, hs2]
          exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun t _ => by simp) rfl
        · simp [intv1, sub10]
      sub_zero_tStart := fun i hi => by
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
          simp [intv0, intv1, sub00, sub10]
      sub_adjacent := fun i hi j hj => by
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · dsimp at hj; obtain rfl : j = 0 := by omega
          simp [sub00, sub01]
        · dsimp at hj; omega
      thirdMaxUser_served_first := fun i hi j hj => by
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · dsimp at hj; rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
          · exact hS10
          · exact hS32
        · dsimp at hj; obtain rfl : j = 0 := by omega
          simpa [sub10] using hS51
      sub_role_swap := fun i hi j hj => by
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · dsimp at hj; obtain rfl : j = 0 := by omega
          simp [sub00, sub01]
        · dsimp at hj; omega
      intv_role_handoff := fun i hi => by
        obtain rfl : i = 0 := by omega
        simp [intv0, intv1, sub01, sub10] }
  refine ⟨σ, πMA, exec, rfl, rfl, rfl, rfl, ?_⟩
  exact fun πOpt =>
    prop2_threeUser_trajectory_competitive_ratio_le_eight_thirds (by decide) exec πOpt

end

end Papers.arxiv_2109_12353
