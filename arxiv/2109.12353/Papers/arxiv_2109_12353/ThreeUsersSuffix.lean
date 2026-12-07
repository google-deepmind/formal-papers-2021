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
# Three-User Sub-Interval Chain and Tail Inductive Suffix Bound

This module formalizes the inductive sub-interval chain and tail interval-suffix bound used in
the unconditional horizon competitive-ratio proof for $N = 3$ users under `MA-CSIT`
(Section III-B and the Appendix of arXiv:2109.12353v2):

- `threeUser_subinterval_chain`: strong induction across consecutive sub-intervals inside a single
  $3$-user interval $[t_{\mathrm{start}}, t_{\mathrm{end}}]$, tracking the final sub-interval
  parameters $(a, b)$, last service slot $s_{\mathrm{last}}$, and the quadratic amortization
  potential for the $2^{\mathrm{nd}}$ and $3^{\mathrm{rd}}$ Max-age users.
- `threeUser_suffix_bound`: strong induction over an arbitrary interval suffix
  $[t_{\mathrm{start}}, T]$, combining both Case 1 ($K_i \ge 1$) and Case 2/3 ($K_i = 0$)
  transitions via the potential $\Psi(d_1, r) = \frac{3}{2} d_1^2 + \frac{5}{2} r^2$ under
  standard Lean axioms.
-/

namespace Papers.arxiv_2109_12353

open scoped BigOperators

public section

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
  | succ k ih =>
    rw [← Nat.add_assoc, age_succ]
    split_ifs <;> omega

private lemma age_add_of_bad_interval {N : ℕ} {σ : ChannelEnv N} (π : Schedule N)
    (initAge : Fin N → ℕ) {a b : ℕ} (hab : a ≤ b) (u : Fin N)
    (hbad : ∀ s : ℕ, a + 1 ≤ s → s ≤ b → σ s u = ChannelState.bad) :
    age σ π initAge b u = age σ π initAge a u + (b - a) := by
  have hsplit : b = a + (b - a) := by omega
  conv_lhs => rw [hsplit]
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
  have hadd : sLast + (b - sLast) = b := by omega
  rw [hadd, age_eq_one_of_isServed initAge hs1 hSvd] at hstep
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
  have hadd : sLast + (b - sLast) = b := by omega
  rw [hadd] at hstep
  have h1 := one_le_age σ πOpt initAge hs1 u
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
    apply isMACSIT_isServed_of_unique_good hMA hs hst
    intro v hvu
    rcases fin_three_eq_or_eq_or_eq h₁₂ h₁₃ h₂₃ v with rfl | rfl | rfl
    · exact hb1
    · exact hb2
    · exact False.elim (hvu rfl)

private lemma sum_Icc_user_eq_intervalUserCost {N : ℕ} (σ : ChannelEnv N) (π : Schedule N)
    (initAge : Fin N → ℕ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (u : Fin N) :
    ∑ t ∈ Finset.Icc a b, (age σ π initAge t u : ℝ) =
      (intervalUserCost σ π initAge a (b - a + 1) u : ℝ) := by
  have htop : a + (b - a + 1) - 1 = b := by omega
  have hshift := sum_Icc_shift_eq_interval
    (fun t => (age σ π initAge t u : ℝ)) ha (by omega : 1 ≤ b - a + 1)
  rw [htop] at hshift
  rw [hshift, intervalUserCost_def]
  push_cast
  rfl

private lemma sum_Icc_three_split (σ : ChannelEnv 3) (π : Schedule 3)
    (a b : ℕ) {u₁ u₂ u₃ : Fin 3} (h₁₂ : u₁ ≠ u₂) (h₁₃ : u₁ ≠ u₃) (h₂₃ : u₂ ≠ u₃) :
    ∑ t ∈ Finset.Icc a b, ∑ u : Fin 3, (age σ π (fun _ => 0) t u : ℝ) =
      (∑ t ∈ Finset.Icc a b, (age σ π (fun _ => 0) t u₁ : ℝ)) +
        ∑ t ∈ Finset.Icc a b,
          ((age σ π (fun _ => 0) t u₂ : ℝ) + (age σ π (fun _ => 0) t u₃ : ℝ)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [sum_fin_three_triple _ h₁₂ h₁₃ h₂₃]
  ring

private lemma filter_Icc_min'_props {a b : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hS : ((Finset.Icc a b).filter P).Nonempty) :
    let m := ((Finset.Icc a b).filter P).min' hS
    a ≤ m ∧ m ≤ b ∧ P m ∧ ∀ t : ℕ, a ≤ t → t < m → ¬ P t := by
  intro m
  have hmem : m ∈ (Finset.Icc a b).filter P := Finset.min'_mem _ hS
  have ⟨hm, hPm⟩ := Finset.mem_filter.mp hmem
  have ⟨ham, hmb⟩ := Finset.mem_Icc.mp hm
  refine ⟨ham, hmb, hPm, fun t ht1 ht2 hPt => ?_⟩
  have htb : t ≤ b := lt_of_lt_of_le ht2 hmb |>.le
  have hle : m ≤ t := Finset.min'_le ((Finset.Icc a b).filter P) t
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, htb⟩, hPt⟩)
  exact Nat.not_lt_of_ge hle ht2

private lemma filter_Icc_empty_props {a b : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hS : ¬ ((Finset.Icc a b).filter P).Nonempty) :
    ∀ t : ℕ, a ≤ t → t ≤ b → ¬ P t := fun t ht1 ht2 hPt =>
  hS ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, ht2⟩, hPt⟩⟩

private lemma subinterval_window_step (σ : ChannelEnv 3) (πMA : Schedule 3)
    (hMA : IsMACSITSchedule σ πMA (fun _ => 0)) (πOpt : Schedule 3)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    {u₁ u₂ u₃ : Fin 3} (h₁₂ : u₁ ≠ u₂) (h₁₃ : u₁ ≠ u₃) (h₂₃ : u₂ ≠ u₃)
    (hServed : IsServed σ πMA a u₃)
    (hu1Bad : ∀ t : ℕ, a + 1 ≤ t → t ≤ b → σ t u₁ = ChannelState.bad)
    (hu2Bad : ∀ t : ℕ, a + 1 ≤ t → t ≤ b → σ t u₂ = ChannelState.bad)
    {r : ℕ}
    (hrSub : (age σ πMA (fun _ => 0) a u₂ : ℝ) - (age σ πOpt (fun _ => 0) a u₂ : ℝ) ≤
      (r : ℝ)) :
    let sLast := lastServedIn σ πMA (tStart := a) (len := b - a + 1) (by omega) hServed
    a ≤ sLast ∧ sLast ≤ b ∧ IsServed σ πMA sLast u₃ ∧
      (∀ s : ℕ, sLast < s → s ≤ b → ¬ IsServed σ πMA s u₃) ∧
      (∀ s : ℕ, sLast < s → s ≤ b → σ s u₃ = ChannelState.bad) ∧
      b + 1 - sLast ≤ b - a + 1 ∧
      (∑ t ∈ Finset.Icc a b,
          ((age σ πMA (fun _ => 0) t u₂ : ℝ) + (age σ πMA (fun _ => 0) t u₃ : ℝ)) ≤
        ∑ t ∈ Finset.Icc a b,
          ((age σ πOpt (fun _ => 0) t u₂ : ℝ) + (age σ πOpt (fun _ => 0) t u₃ : ℝ)) +
          (r : ℝ) * ((b - a + 1 : ℕ) : ℝ)) ∧
      (((b - a + 1 : ℕ) : ℝ) ^ 2 / 2 + ((b + 1 - sLast : ℕ) : ℝ) ^ 2 / 2 ≤
        ∑ t ∈ Finset.Icc a b,
          ((age σ πOpt (fun _ => 0) t u₂ : ℝ) + (age σ πOpt (fun _ => 0) t u₃ : ℝ))) := by
  intro sLast
  let sub : MACSITSubInterval σ πMA (fun _ => 0) :=
    { tStart := a, length := b - a + 1
      maxUser := u₁, secondMaxUser := u₂, thirdMaxUser := u₃
      one_le_tStart := ha, one_le_length := by omega
      max_ne_second := h₁₂, max_ne_third := h₁₃, second_ne_third := h₂₃
      maxUser_bad := fun t ht2 htl => hu1Bad (a + t - 1) (by omega) (by omega)
      secondMaxUser_bad := fun t ht2 htl => hu2Bad (a + t - 1) (by omega) (by omega) }
  have hge : a ≤ sLast := lastServedIn_ge (by omega : 1 ≤ b - a + 1) hServed
  have hle : sLast ≤ b := by
    have h := lastServedIn_le (by omega : 1 ≤ b - a + 1) hServed; omega
  have hSvd := isServed_lastServedIn (by omega : 1 ≤ b - a + 1) hServed
  have hNotAfter : ∀ s : ℕ, sLast < s → s ≤ b → ¬ IsServed σ πMA s u₃ := fun s hs1 hs2 =>
    not_isServed_after_lastServedIn (by omega : 1 ≤ b - a + 1) hServed hs1 (by omega)
  have hBadAfter : ∀ s : ℕ, sLast < s → s ≤ b → σ s u₃ = ChannelState.bad := fun s hs1 hs2 =>
    bad_of_not_isServed_other_bad hMA h₁₂ h₁₃ h₂₃ (by omega)
      (hu1Bad s (by omega) hs2) (hu2Bad s (by omega) hs2) (hNotAfter s hs1 hs2)
  have hUp := subInterval_second_third_userCost_le hMA sub πOpt hServed (lSub := r)
    (by dsimp only [sub]; exact hrSub)
  have hLow := opt_subinterval_nonfinal_quadratic_ge sub πOpt (lNext := b + 1 - sLast)
    (by dsimp only [sub]; omega) (fun t ht1 ht2 => by
      dsimp only [sub] at ht1 ht2
      exact hBadAfter (a + t - 1) (by omega) (by omega))
  have hSum2MA := sum_Icc_user_eq_intervalUserCost σ πMA (fun _ => 0) ha hab u₂
  have hSum3MA := sum_Icc_user_eq_intervalUserCost σ πMA (fun _ => 0) ha hab u₃
  have hSum2OPT := sum_Icc_user_eq_intervalUserCost σ πOpt (fun _ => 0) ha hab u₂
  have hSum3OPT := sum_Icc_user_eq_intervalUserCost σ πOpt (fun _ => 0) ha hab u₃
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  refine ⟨hge, hle, hSvd, hNotAfter, hBadAfter, by omega, ?_, ?_⟩
  · dsimp only [sub] at hUp
    rw [hSum2MA, hSum3MA, hSum2OPT, hSum3OPT]
    exact hUp
  · dsimp only [sub] at hLow
    rw [hSum2OPT, hSum3OPT]
    exact hLow

/-- Inductive sub-interval chain bound inside a $3$-user `MA-CSIT` interval
$[t_{\mathrm{start}}, t_{\mathrm{end}}]$ (Section III-B and Appendix): starting from an internal
sub-interval slot $\mathrm{subStart} \in (t_{\mathrm{start}}, t_{\mathrm{end}}]$ where $u_3$ is
served and $u_2$ has sub-residue $r \le \mathrm{subStart} - t_{\mathrm{start}}$, produces the
final sub-interval parameters $(v_2, v_3, s_{\mathrm{last}}, a, b)$ satisfying $a + b \le
t_{\mathrm{end}} - t_{\mathrm{start}} + 1$, together with the quadratic potential-amortized bound
on the combined cost of users $\{u_2, u_3\}$ over $[\mathrm{subStart}, t_{\mathrm{end}}]$. -/
theorem threeUser_subinterval_chain (σ : ChannelEnv 3) (πMA : Schedule 3)
    (hMA : IsMACSITSchedule σ πMA (fun _ => 0)) (πOpt : Schedule 3)
    {tStart tEnd : ℕ} (htStart : 1 ≤ tStart) (u₁ : Fin 3)
    (hu1Bad : ∀ t : ℕ, tStart + 1 ≤ t → t ≤ tEnd → σ t u₁ = ChannelState.bad) :
    ∀ d : ℕ, ∀ subStart : ℕ, tEnd - subStart ≤ d → tStart < subStart → subStart ≤ tEnd →
      ∀ {u₂ u₃ : Fin 3}, u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ →
      IsServed σ πMA subStart u₃ →
      age σ πMA (fun _ => 0) subStart u₃ < age σ πMA (fun _ => 0) subStart u₂ →
      age σ πMA (fun _ => 0) subStart u₂ < age σ πMA (fun _ => 0) subStart u₁ →
      ∀ r : ℕ, 1 ≤ r →
      age σ πMA (fun _ => 0) subStart u₂ = 1 + r →
      (age σ πMA (fun _ => 0) subStart u₂ : ℝ) -
        (age σ πOpt (fun _ => 0) subStart u₂ : ℝ) ≤ (r : ℝ) →
      r ≤ subStart - tStart →
      ∃ (v₂ v₃ : Fin 3) (sLast a b : ℕ),
        u₁ ≠ v₂ ∧ u₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧ subStart ≤ sLast ∧ sLast ≤ tEnd ∧
        IsServed σ πMA sLast v₃ ∧
        (∀ s : ℕ, sLast < s → s ≤ tEnd → ¬ IsServed σ πMA s v₃) ∧
        (∀ s : ℕ, sLast < s → s ≤ tEnd → σ s v₃ = ChannelState.bad) ∧
        (∀ s : ℕ, sLast < s → s ≤ tEnd → σ s v₂ = ChannelState.bad) ∧
        1 ≤ a ∧ 1 ≤ b ∧ tEnd + 1 - sLast ≤ b ∧ a + b ≤ tEnd - tStart + 1 ∧
        age σ πMA (fun _ => 0) tEnd v₂ = a + b ∧
        3 * ∑ t ∈ Finset.Icc subStart tEnd,
            ((age σ πMA (fun _ => 0) t u₂ : ℝ) + (age σ πMA (fun _ => 0) t u₃ : ℝ)) ≤
          8 * ∑ t ∈ Finset.Icc subStart tEnd,
            ((age σ πOpt (fun _ => 0) t u₂ : ℝ) + (age σ πOpt (fun _ => 0) t u₃ : ℝ)) +
            5 / 2 * (r : ℝ) ^ 2 -
            (5 / 2 * (a : ℝ) ^ 2 - 3 * (a : ℝ) * (b : ℝ) + 5 / 2 * (b : ℝ) ^ 2 +
              5 / 2 * ((tEnd + 1 - sLast : ℕ) : ℝ) ^ 2) := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro subStart hd hts hse u₂ u₃ h₁₂ h₁₃ h₂₃ hServed hOrd32 hOrd21 r hr1 hrMA hrSub hR_le
    let P := fun t => σ t u₂ = ChannelState.good
    let S₂ := (Finset.Icc (subStart + 1) tEnd).filter P
    by_cases hS₂ : S₂.Nonempty
    · set c := S₂.min' hS₂
      have hcProps : subStart + 1 ≤ c ∧ c ≤ tEnd ∧ P c ∧
          ∀ t : ℕ, subStart + 1 ≤ t → t < c → ¬ P t := filter_Icc_min'_props P hS₂
      obtain ⟨hcs1, hcEnd, hcGood, hu2NotGood⟩ := hcProps
      have hu2Bad : ∀ t : ℕ, subStart + 1 ≤ t → t ≤ c - 1 → σ t u₂ = ChannelState.bad :=
        fun t ht1 ht2 => bad_of_not_good (hu2NotGood t ht1 (by omega))
      have hWin := subinterval_window_step σ πMA hMA πOpt (by omega) (by omega : subStart ≤ c - 1)
        h₁₂ h₁₃ h₂₃ hServed (fun t ht1 ht2 => hu1Bad t (by omega) (by omega)) hu2Bad hrSub
      let sLastSub := lastServedIn σ πMA (tStart := subStart)
        (len := c - 1 - subStart + 1) (by omega) hServed
      let r' := c - sLastSub
      have hsLastGe : subStart ≤ sLastSub := hWin.1
      have hsLastLe : sLastSub ≤ c - 1 := hWin.2.1
      have hcPredAge2 := age_add_of_bad_interval πMA (fun _ => 0)
        (by omega : subStart ≤ c - 1) u₂ (fun s hs1 hs2 => hu2Bad s hs1 hs2)
      have hcPredAge3 := age_add_le σ πMA (fun _ => 0) subStart (c - 1 - subStart) u₃
      have hsplitC1 : subStart + (c - 1 - subStart) = c - 1 := by omega
      rw [hsplitC1] at hcPredAge3
      have hcServed2 : IsServed σ πMA c u₂ := by
        apply isMACSIT_isServed_of_strict_max_good hMA (by omega) hcGood
        intro v hvu hgoodv
        rcases fin_three_eq_or_eq_or_eq h₁₂ h₁₃ h₂₃ v with rfl | rfl | rfl
        · rw [hu1Bad c (by omega) hcEnd] at hgoodv; contradiction
        · exact False.elim (hvu rfl)
        · omega
      have hnsEnd3 : ¬ IsServed σ πMA c u₃ := fun hs => h₂₃ (isServed_unique hcServed2 hs)
      have hcAge3 := age_add_of_unserved_end (fun _ => 0) (by omega : 1 ≤ sLastSub)
        (by omega : sLastSub ≤ c) u₃ hWin.2.2.1
        (fun s hs1 hs2 => hWin.2.2.2.1 s hs1 hs2) (fun _ => hnsEnd3)
      have hcAge2 : age σ πMA (fun _ => 0) c u₂ = 1 :=
        age_eq_one_of_isServed (fun _ => 0) (by omega) hcServed2
      have hcAge1 := age_add_of_bad_interval πMA (fun _ => 0) (by omega : subStart ≤ c) u₁
        (fun s hs1 hs2 => hu1Bad s (by omega) (by omega))
      have hOrd23' : age σ πMA (fun _ => 0) c u₂ < age σ πMA (fun _ => 0) c u₃ := by
        rw [hcAge2, hcAge3]; omega
      have hOrd31' : age σ πMA (fun _ => 0) c u₃ < age σ πMA (fun _ => 0) c u₁ := by
        have := one_le_age σ πMA (fun _ => 0) (by omega : 1 ≤ subStart) u₃; omega
      have hrSub' : (age σ πMA (fun _ => 0) c u₃ : ℝ) -
          (age σ πOpt (fun _ => 0) c u₃ : ℝ) ≤ (r' : ℝ) := by
        have h1 : (1 : ℝ) ≤ (age σ πOpt (fun _ => 0) c u₃ : ℝ) := by
          exact_mod_cast one_le_age σ πOpt (fun _ => 0) (by omega) u₃
        have h2 : (age σ πMA (fun _ => 0) c u₃ : ℝ) = 1 + (r' : ℝ) := by exact_mod_cast hcAge3
        linarith only [h1, h2]
      obtain ⟨v₂, v₃, sLast, a, b, hv12, hv13, hv23, hsG, hsL, hsS, hsNS, hsB3, hsB2,
          ha1, hb1, hTailLen, habLe, hMAEnd, hTailB⟩ :=
        ih (tEnd - c) (by omega) c le_rfl (by omega) hcEnd h₁₃ h₁₂ h₂₃.symm hcServed2 hOrd23'
          hOrd31' r' (by omega) hcAge3 hrSub' (by omega)
      have hHeadPot := threeUser_nonfinal_subinterval_potential_nonneg (r : ℝ)
        ((c - 1 - subStart + 1 : ℕ) : ℝ)
      have hr'Eq : ((c - 1 + 1 - sLastSub : ℕ) : ℝ) = (r' : ℝ) := by congr 1; omega
      have hHeadUp := hWin.2.2.2.2.2.2.1
      have hHeadLow := hWin.2.2.2.2.2.2.2
      rw [hr'Eq] at hHeadLow
      have hSplitMA := sum_Icc_split
        (fun t => (age σ πMA (fun _ => 0) t u₂ : ℝ) + (age σ πMA (fun _ => 0) t u₃ : ℝ))
        (a := subStart) (b := c - 1) (c := tEnd) (by omega) (by omega)
      have hSplitOPT := sum_Icc_split
        (fun t => (age σ πOpt (fun _ => 0) t u₂ : ℝ) + (age σ πOpt (fun _ => 0) t u₃ : ℝ))
        (a := subStart) (b := c - 1) (c := tEnd) (by omega) (by omega)
      have hSuccC : c - 1 + 1 = c := by omega
      rw [hSuccC] at hSplitMA hSplitOPT
      have hCommMA : ∑ t ∈ Finset.Icc c tEnd,
          ((age σ πMA (fun _ => 0) t u₃ : ℝ) + (age σ πMA (fun _ => 0) t u₂ : ℝ)) =
          ∑ t ∈ Finset.Icc c tEnd,
          ((age σ πMA (fun _ => 0) t u₂ : ℝ) + (age σ πMA (fun _ => 0) t u₃ : ℝ)) :=
        Finset.sum_congr rfl fun _ _ => add_comm _ _
      have hCommOPT : ∑ t ∈ Finset.Icc c tEnd,
          ((age σ πOpt (fun _ => 0) t u₃ : ℝ) + (age σ πOpt (fun _ => 0) t u₂ : ℝ)) =
          ∑ t ∈ Finset.Icc c tEnd,
          ((age σ πOpt (fun _ => 0) t u₂ : ℝ) + (age σ πOpt (fun _ => 0) t u₃ : ℝ)) :=
        Finset.sum_congr rfl fun _ _ => add_comm _ _
      rw [hCommMA, hCommOPT] at hTailB
      refine ⟨v₂, v₃, sLast, a, b, hv12, hv13, hv23, by omega, hsL, hsS, hsNS, hsB3, hsB2,
        ha1, hb1, hTailLen, habLe, hMAEnd, ?_⟩
      linarith only [hHeadUp, hHeadLow, hTailB, hHeadPot, hSplitMA, hSplitOPT]
    · have hu2Bad : ∀ t : ℕ, subStart + 1 ≤ t → t ≤ tEnd → σ t u₂ = ChannelState.bad :=
        fun t ht1 ht2 => bad_of_not_good (filter_Icc_empty_props P hS₂ t ht1 ht2)
      have hWin := subinterval_window_step σ πMA hMA πOpt (by omega) hse
        h₁₂ h₁₃ h₂₃ hServed (fun t ht1 ht2 => hu1Bad t (by omega) ht2) hu2Bad hrSub
      let sLast := lastServedIn σ πMA (tStart := subStart)
        (len := tEnd - subStart + 1) (by omega) hServed
      have hsLastGe : subStart ≤ sLast := hWin.1
      have hEndAge2 : age σ πMA (fun _ => 0) tEnd u₂ = r + (tEnd - subStart + 1) := by
        have hlin := age_add_of_bad_interval πMA (fun _ => 0) hse u₂ hu2Bad
        rw [hlin, hrMA]; omega
      refine ⟨u₂, u₃, sLast, r, tEnd - subStart + 1, h₁₂, h₁₃, h₂₃, hsLastGe, hWin.2.1,
        hWin.2.2.1, hWin.2.2.2.1, hWin.2.2.2.2.1,
        fun s hs1 hs2 => hu2Bad s (by omega) hs2,
        hr1, by omega, by omega, by omega, hEndAge2, ?_⟩
      have hUp := hWin.2.2.2.2.2.2.1
      have hLow := hWin.2.2.2.2.2.2.2
      linarith only [hUp, hLow]

/-- Tail inductive competitive-ratio bound for $N = 3$ users over an arbitrary suffix
$[t_{\mathrm{start}}, T]$ with $t_{\mathrm{start}} \ge 2$ (Section III-B and Appendix):
given rank order $h_{u_3}(t_{\mathrm{start}}) < h_{u_2}(t_{\mathrm{start}}) <
h_{u_1}(t_{\mathrm{start}})$ with $u_3$ served at $t_{\mathrm{start}}$, `maxUser` deficit at
most $d_1$, `secondMaxUser` sub-residue $r \ge 1$ satisfying $h_{u_2}(t_{\mathrm{start}}) =
1 + r$, and the `OPT` entry lower bounds at $t_{\mathrm{start}}$, the suffix AoI costs satisfy
$$3 \sum_{t=t_{\mathrm{start}}}^T \sum_u h_u(t) \le
8 \sum_{t=t_{\mathrm{start}}}^T \sum_u o_u(t) + \frac{3}{2} d_1^2 + \frac{5}{2} r^2.$$ -/
theorem threeUser_suffix_bound (σ : ChannelEnv 3) (πMA : Schedule 3)
    (hMA : IsMACSITSchedule σ πMA (fun _ => 0)) (πOpt : Schedule 3) (T : ℕ) :
    ∀ d : ℕ, ∀ tStart : ℕ, T - tStart ≤ d → 2 ≤ tStart → tStart ≤ T →
      ∀ {u₁ u₂ u₃ : Fin 3}, u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ →
      IsServed σ πMA tStart u₃ →
      age σ πMA (fun _ => 0) tStart u₃ < age σ πMA (fun _ => 0) tStart u₂ →
      age σ πMA (fun _ => 0) tStart u₂ < age σ πMA (fun _ => 0) tStart u₁ →
      ∀ d₁ r : ℕ, 1 ≤ r →
      (age σ πMA (fun _ => 0) tStart u₁ : ℝ) -
        (age σ πOpt (fun _ => 0) tStart u₁ : ℝ) ≤ (d₁ : ℝ) →
      age σ πMA (fun _ => 0) tStart u₂ = 1 + r →
      (age σ πMA (fun _ => 0) tStart u₂ : ℝ) -
        (age σ πOpt (fun _ => 0) tStart u₂ : ℝ) ≤ (r : ℝ) →
      (¬ IsServed σ πOpt tStart u₂ → r + 1 ≤ age σ πOpt (fun _ => 0) tStart u₂) →
      (IsServed σ πOpt tStart u₂ → r + 1 ≤ age σ πOpt (fun _ => 0) tStart u₁) →
      3 * ∑ t ∈ Finset.Icc tStart T, ∑ u : Fin 3, (age σ πMA (fun _ => 0) t u : ℝ) ≤
        8 * ∑ t ∈ Finset.Icc tStart T, ∑ u : Fin 3, (age σ πOpt (fun _ => 0) t u : ℝ) +
          3 / 2 * (d₁ : ℝ) ^ 2 + 5 / 2 * (r : ℝ) ^ 2 := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro tStart hd ht2 htT u₁ u₂ u₃ h₁₂ h₁₃ h₂₃ hServed hOrd32 hOrd21
      d₁ r hr1 hd₁ hrMA hrSub hOptNot hOptYes
    let P₁ := fun t => σ t u₁ = ChannelState.good
    let S₁ := (Finset.Icc (tStart + 1) T).filter P₁
    let tEnd := if hS₁ : S₁.Nonempty then S₁.min' hS₁ - 1 else T
    have htEndPos : ∀ h : S₁.Nonempty, tEnd = S₁.min' h - 1 := fun h => dite_eq_left h
    have htEndNeg : ∀ h : ¬ S₁.Nonempty, tEnd = T := fun h => dite_eq_right h
    have htEndGe : tStart ≤ tEnd := by
      by_cases hS₁ : S₁.Nonempty
      · set b₁ := S₁.min' hS₁
        have hp : tStart + 1 ≤ b₁ ∧ b₁ ≤ T ∧ P₁ b₁ ∧
            ∀ t : ℕ, tStart + 1 ≤ t → t < b₁ → ¬ P₁ t := filter_Icc_min'_props P₁ hS₁
        rw [htEndPos hS₁]; omega
      · rw [htEndNeg hS₁]; exact htT
    have htEndLe : tEnd ≤ T := by
      by_cases hS₁ : S₁.Nonempty
      · set b₁ := S₁.min' hS₁
        have hp : tStart + 1 ≤ b₁ ∧ b₁ ≤ T ∧ P₁ b₁ ∧
            ∀ t : ℕ, tStart + 1 ≤ t → t < b₁ → ¬ P₁ t := filter_Icc_min'_props P₁ hS₁
        rw [htEndPos hS₁]; omega
      · rw [htEndNeg hS₁]
    have hu1Bad : ∀ t : ℕ, tStart + 1 ≤ t → t ≤ tEnd → σ t u₁ = ChannelState.bad := by
      intro t ht1 ht2'
      by_cases hS₁ : S₁.Nonempty
      · set b₁ := S₁.min' hS₁
        have hp : tStart + 1 ≤ b₁ ∧ b₁ ≤ T ∧ P₁ b₁ ∧
            ∀ t : ℕ, tStart + 1 ≤ t → t < b₁ → ¬ P₁ t := filter_Icc_min'_props P₁ hS₁
        rw [htEndPos hS₁] at ht2'
        cases hst : σ t u₁
        · rfl
        · exact False.elim (hp.2.2.2 t ht1 (by omega) hst)
      · cases hst : σ t u₁
        · rfl
        · exact False.elim (filter_Icc_empty_props P₁ hS₁ t ht1 (by omega) hst)
    let y := tEnd - tStart + 1
    let intv : MACSITInterval 3 σ πMA (fun _ => 0) :=
      { tStart := tStart, length := y, maxUser := u₁
        one_le_tStart := by omega, one_le_length := by omega
        not_served_first := fun hs => h₁₃ (isServed_unique hs hServed)
        maxUser_bad := fun t h2t htL => hu1Bad (tStart + t - 1) (by omega) (by omega) }
    have hSum1MA := sum_Icc_user_eq_intervalUserCost σ πMA (fun _ => 0)
      (by omega : 1 ≤ tStart) htEndGe u₁
    have hSum1OPT := sum_Icc_user_eq_intervalUserCost σ πOpt (fun _ => 0)
      (by omega : 1 ≤ tStart) htEndGe u₁
    have hU1Upper :
        (∑ t ∈ Finset.Icc tStart tEnd, (age σ πMA (fun _ => 0) t u₁ : ℝ)) ≤
          (∑ t ∈ Finset.Icc tStart tEnd, (age σ πOpt (fun _ => 0) t u₁ : ℝ)) +
            (d₁ : ℝ) * (y : ℝ) := by
      have hsum := sum_max_age_diff_eq intv πOpt
      have hd1' : (intervalAgeMA intv intv.maxUser 1 : ℝ) -
          (intervalAgeOPT intv πOpt intv.maxUser 1 : ℝ) ≤ (d₁ : ℝ) := by
        dsimp only [intv]
        rw [intervalAgeMA_one, intervalAgeOPT_one]
        exact hd₁
      have hmul := mul_le_mul_of_nonneg_right hd1' (Nat.cast_nonneg y)
      dsimp only [intv] at hsum hmul
      simp only [intervalAgeMA_def, intervalAgeOPT_def] at hsum hmul
      rw [Finset.sum_sub_distrib] at hsum
      have hyEq : tEnd - tStart + 1 = y := rfl
      rw [hSum1MA, hSum1OPT, hyEq, intervalUserCost_def, intervalUserCost_def]
      push_cast
      linarith only [hsum, hmul]
    have hU1Lower : (y : ℝ) ^ 2 / 2 ≤
        ∑ t ∈ Finset.Icc tStart tEnd, (age σ πOpt (fun _ => 0) t u₁ : ℝ) := by
      have h18 := eq18_opt_maxUser_quadratic_ge intv πOpt
      dsimp only [intv] at h18
      change (y : ℝ) ^ 2 / 2 ≤ (intervalUserCost σ πOpt (fun _ => 0) tStart y u₁ : ℝ) at h18
      have hyEq : tEnd - tStart + 1 = y := rfl
      rw [hSum1OPT, hyEq]
      exact h18
    have hU1Quad : (y : ℝ) ^ 2 ≤ 5 / 2 * (y : ℝ) ^ 2 - 3 * (d₁ : ℝ) * (y : ℝ) +
        3 / 2 * (d₁ : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((y : ℝ) - (d₁ : ℝ))]
    have hDecompMA := sum_Icc_three_split σ πMA tStart tEnd h₁₂ h₁₃ h₂₃
    have hDecompOPT := sum_Icc_three_split σ πOpt tStart tEnd h₁₂ h₁₃ h₂₃
    let P₂ := fun t => σ t u₂ = ChannelState.good
    let S₂ := (Finset.Icc (tStart + 1) tEnd).filter P₂
    by_cases hS₂ : S₂.Nonempty
    · set c := S₂.min' hS₂
      have hcProps : tStart + 1 ≤ c ∧ c ≤ tEnd ∧ P₂ c ∧
          ∀ t : ℕ, tStart + 1 ≤ t → t < c → ¬ P₂ t :=
        filter_Icc_min'_props P₂ hS₂
      obtain ⟨hcs1, hcEnd, hcGood, hu2NotGood⟩ := hcProps
      have hu2Bad : ∀ t : ℕ, tStart + 1 ≤ t → t ≤ c - 1 → σ t u₂ = ChannelState.bad :=
        fun t ht1 ht2' => bad_of_not_good (hu2NotGood t ht1 (by omega))
      have hWin := subinterval_window_step σ πMA hMA πOpt (by omega) (by omega : tStart ≤ c - 1)
        h₁₂ h₁₃ h₂₃ hServed (fun t ht1 ht2' => hu1Bad t ht1 (by omega)) hu2Bad hrSub
      let sLastSub := lastServedIn σ πMA (tStart := tStart) (len := c - 1 - tStart + 1)
        (by omega) hServed
      let r₁ := c - sLastSub
      have hsLastGe : tStart ≤ sLastSub := hWin.1
      have hsLastLe : sLastSub ≤ c - 1 := hWin.2.1
      have hcPredAge2 := age_add_of_bad_interval πMA (fun _ => 0) (by omega : tStart ≤ c - 1) u₂
        (fun s hs1 hs2 => hu2Bad s hs1 hs2)
      have hcPredAge3 := age_add_le σ πMA (fun _ => 0) tStart (c - 1 - tStart) u₃
      have hsplitC1 : tStart + (c - 1 - tStart) = c - 1 := by omega
      rw [hsplitC1] at hcPredAge3
      have hcServed2 : IsServed σ πMA c u₂ := by
        apply isMACSIT_isServed_of_strict_max_good hMA (by omega) hcGood
        intro v hvu hgoodv
        rcases fin_three_eq_or_eq_or_eq h₁₂ h₁₃ h₂₃ v with rfl | rfl | rfl
        · rw [hu1Bad c (by omega) hcEnd] at hgoodv; contradiction
        · exact False.elim (hvu rfl)
        · omega
      have hnsEnd3 : ¬ IsServed σ πMA c u₃ := fun hs => h₂₃ (isServed_unique hcServed2 hs)
      have hcAge3 := age_add_of_unserved_end (fun _ => 0) (by omega : 1 ≤ sLastSub)
        (by omega : sLastSub ≤ c) u₃ hWin.2.2.1
        (fun s hs1 hs2 => hWin.2.2.2.1 s hs1 hs2) (fun _ => hnsEnd3)
      have hcAge2 : age σ πMA (fun _ => 0) c u₂ = 1 :=
        age_eq_one_of_isServed (fun _ => 0) (by omega) hcServed2
      have hcAge1 := age_add_of_bad_interval πMA (fun _ => 0) (by omega : tStart ≤ c) u₁
        (fun s hs1 hs2 => hu1Bad s (by omega) (by omega))
      have hOrd23' : age σ πMA (fun _ => 0) c u₂ < age σ πMA (fun _ => 0) c u₃ := by
        rw [hcAge2, hcAge3]; omega
      have hOrd31' : age σ πMA (fun _ => 0) c u₃ < age σ πMA (fun _ => 0) c u₁ := by
        have := one_le_age σ πMA (fun _ => 0) (by omega : 1 ≤ tStart) u₃; omega
      have hrSub' : (age σ πMA (fun _ => 0) c u₃ : ℝ) -
          (age σ πOpt (fun _ => 0) c u₃ : ℝ) ≤ (r₁ : ℝ) := by
        have h1 : (1 : ℝ) ≤ (age σ πOpt (fun _ => 0) c u₃ : ℝ) := by
          exact_mod_cast one_le_age σ πOpt (fun _ => 0) (by omega) u₃
        have h2 : (age σ πMA (fun _ => 0) c u₃ : ℝ) = 1 + (r₁ : ℝ) := by exact_mod_cast hcAge3
        linarith only [h1, h2]
      obtain ⟨v₂, v₃, sLast, a, b, hv12, hv13, hv23, hsG, hsL, hsS, hsNS, hsB3, hsB2,
          ha1, hb1, hTailLen, habLe, hMAEnd, hTailB⟩ :=
        threeUser_subinterval_chain σ πMA hMA πOpt (by omega : 1 ≤ tStart) u₁ hu1Bad
          (tEnd - c) c le_rfl (by omega) hcEnd h₁₃ h₁₂ h₂₃.symm hcServed2 hOrd23' hOrd31'
          r₁ (by omega) hcAge3 hrSub' (by omega)
      have hHeadPot := threeUser_nonfinal_subinterval_potential_nonneg (r : ℝ)
        ((c - 1 - tStart + 1 : ℕ) : ℝ)
      have hr₁Eq : ((c - 1 + 1 - sLastSub : ℕ) : ℝ) = (r₁ : ℝ) := by congr 1; omega
      have hHeadUp := hWin.2.2.2.2.2.2.1
      have hHeadLow := hWin.2.2.2.2.2.2.2
      rw [hr₁Eq] at hHeadLow
      have hSplitMA23 := sum_Icc_split
        (fun t => (age σ πMA (fun _ => 0) t u₂ : ℝ) + (age σ πMA (fun _ => 0) t u₃ : ℝ))
        (a := tStart) (b := c - 1) (c := tEnd) (by omega) (by omega)
      have hSplitOPT23 := sum_Icc_split
        (fun t => (age σ πOpt (fun _ => 0) t u₂ : ℝ) + (age σ πOpt (fun _ => 0) t u₃ : ℝ))
        (a := tStart) (b := c - 1) (c := tEnd) (by omega) (by omega)
      have hSuccC : c - 1 + 1 = c := by omega
      rw [hSuccC] at hSplitMA23 hSplitOPT23
      have hCommMA : ∑ t ∈ Finset.Icc c tEnd,
          ((age σ πMA (fun _ => 0) t u₃ : ℝ) + (age σ πMA (fun _ => 0) t u₂ : ℝ)) =
          ∑ t ∈ Finset.Icc c tEnd,
          ((age σ πMA (fun _ => 0) t u₂ : ℝ) + (age σ πMA (fun _ => 0) t u₃ : ℝ)) :=
        Finset.sum_congr rfl fun _ _ => add_comm _ _
      have hCommOPT : ∑ t ∈ Finset.Icc c tEnd,
          ((age σ πOpt (fun _ => 0) t u₃ : ℝ) + (age σ πOpt (fun _ => 0) t u₂ : ℝ)) =
          ∑ t ∈ Finset.Icc c tEnd,
          ((age σ πOpt (fun _ => 0) t u₂ : ℝ) + (age σ πOpt (fun _ => 0) t u₃ : ℝ)) :=
        Finset.sum_congr rfl fun _ _ => add_comm _ _
      rw [hCommMA, hCommOPT] at hTailB
      have hFinalStep := threeUser_final_subinterval_potential_step (y := (y : ℝ))
        (a := (a : ℝ)) (b := (b : ℝ)) (rNext := ((tEnd + 1 - sLast : ℕ) : ℝ))
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast habLe)
      have habCast : ((a + b : ℕ) : ℝ) = (a : ℝ) + (b : ℝ) := Nat.cast_add a b
      rw [← habCast] at hFinalStep
      have hBlockBound :
          3 * ∑ t ∈ Finset.Icc tStart tEnd, ∑ u : Fin 3, (age σ πMA (fun _ => 0) t u : ℝ) +
              (3 / 2 * ((a + b : ℕ) : ℝ) ^ 2 + 5 / 2 * ((tEnd + 1 - sLast : ℕ) : ℝ) ^ 2) ≤
            8 * ∑ t ∈ Finset.Icc tStart tEnd, ∑ u : Fin 3, (age σ πOpt (fun _ => 0) t u : ℝ) +
              3 / 2 * (d₁ : ℝ) ^ 2 + 5 / 2 * (r : ℝ) ^ 2 := by
        rw [hDecompMA, hDecompOPT]
        linarith only [hU1Upper, hU1Lower, hU1Quad, hHeadUp, hHeadLow, hHeadPot, hTailB,
          hSplitMA23, hSplitOPT23, hFinalStep]
      by_cases hS₁ : S₁.Nonempty
      · set b₁ := S₁.min' hS₁
        have hp₁ : tStart + 1 ≤ b₁ ∧ b₁ ≤ T ∧ P₁ b₁ ∧
            ∀ t : ℕ, tStart + 1 ≤ t → t < b₁ → ¬ P₁ t :=
          filter_Icc_min'_props P₁ hS₁
        have htEndEq : tEnd = b₁ - 1 := htEndPos hS₁
        have hb₁PredAge1 := age_add_of_bad_interval πMA (fun _ => 0) htEndGe u₁
          (fun s hs1 hs2 => hu1Bad s hs1 hs2)
        have hb₁PredAge3 : age σ πMA (fun _ => 0) tEnd v₃ ≤ 1 + (tEnd - sLast) := by
          have hle := age_add_le σ πMA (fun _ => 0) sLast (tEnd - sLast) v₃
          have hsplit : sLast + (tEnd - sLast) = tEnd := by omega
          rw [hsplit, age_eq_one_of_isServed (fun _ => 0) (by omega) hsS] at hle
          exact hle
        have h1_u3 := one_le_age σ πMA (fun _ => 0) (by omega : 1 ≤ tStart) u₃
        have hb₁Served1 : IsServed σ πMA b₁ u₁ := by
          apply isMACSIT_isServed_of_strict_max_good hMA (by omega) hp₁.2.2.1
          intro v hvu _
          rw [← htEndEq]
          rcases fin_three_eq_or_eq_or_eq hv12 hv13 hv23 v with rfl | rfl | rfl
          · exact False.elim (hvu rfl)
          · omega
          · omega
        have hnsB₁v₂ : ¬ IsServed σ πMA b₁ v₂ := fun hs => hv12 (isServed_unique hb₁Served1 hs)
        have hnsB₁v₃ : ¬ IsServed σ πMA b₁ v₃ := fun hs => hv13 (isServed_unique hb₁Served1 hs)
        let rNext := b₁ - sLast
        have hrNextEq : tEnd + 1 - sLast = rNext := by omega
        have hb₁Age1 : age σ πMA (fun _ => 0) b₁ u₁ = 1 :=
          age_eq_one_of_isServed (fun _ => 0) (by omega) hb₁Served1
        have hb₁Age2 : age σ πMA (fun _ => 0) b₁ v₂ = 1 + (a + b) := by
          have hb₁Succ : b₁ = tEnd + 1 := by omega
          rw [hb₁Succ, age_succ_of_not_isServed (fun _ => 0) (by rwa [← hb₁Succ]), hMAEnd]
          ring
        have hb₁Age3 := age_add_of_unserved_end (fun _ => 0) (by omega : 1 ≤ sLast)
          (by omega : sLast ≤ b₁) v₃ hsS (fun s hs1 hs2 => hsNS s hs1 (by omega))
          (fun _ => hnsB₁v₃)
        have hOrd13' : age σ πMA (fun _ => 0) b₁ u₁ < age σ πMA (fun _ => 0) b₁ v₃ := by
          rw [hb₁Age1, hb₁Age3]; omega
        have hOrd32' : age σ πMA (fun _ => 0) b₁ v₃ < age σ πMA (fun _ => 0) b₁ v₂ := by
          rw [hb₁Age3, hb₁Age2]; omega
        have hd₁' : (age σ πMA (fun _ => 0) b₁ v₂ : ℝ) -
            (age σ πOpt (fun _ => 0) b₁ v₂ : ℝ) ≤ ((a + b : ℕ) : ℝ) := by
          have h1 : (1 : ℝ) ≤ (age σ πOpt (fun _ => 0) b₁ v₂ : ℝ) := by
            exact_mod_cast one_le_age σ πOpt (fun _ => 0) (by omega) v₂
          have h2 : (age σ πMA (fun _ => 0) b₁ v₂ : ℝ) = 1 + ((a + b : ℕ) : ℝ) := by
            exact_mod_cast hb₁Age2
          linarith only [h1, h2]
        have hrSubNext : (age σ πMA (fun _ => 0) b₁ v₃ : ℝ) -
            (age σ πOpt (fun _ => 0) b₁ v₃ : ℝ) ≤ (rNext : ℝ) := by
          have h1 : (1 : ℝ) ≤ (age σ πOpt (fun _ => 0) b₁ v₃ : ℝ) := by
            exact_mod_cast one_le_age σ πOpt (fun _ => 0) (by omega) v₃
          have h2 : (age σ πMA (fun _ => 0) b₁ v₃ : ℝ) = 1 + (rNext : ℝ) := by
            exact_mod_cast hb₁Age3
          linarith only [h1, h2]
        have hOptNot' : ¬ IsServed σ πOpt b₁ v₃ → rNext + 1 ≤ age σ πOpt (fun _ => 0) b₁ v₃ :=
          fun hns => opt_age_ge_after_bad_run πOpt (fun _ => 0) (by omega) (by omega) v₃
            (fun s hs1 hs2 => hsB3 s hs1 (by omega)) hns
        have hOptYes' : IsServed σ πOpt b₁ v₃ → rNext + 1 ≤ age σ πOpt (fun _ => 0) b₁ v₂ :=
          fun hs3 => opt_age_ge_after_bad_run πOpt (fun _ => 0) (by omega) (by omega) v₂
            (fun s hs1 hs2 => hsB2 s hs1 (by omega))
            (fun hs2 => hv23 (isServed_unique hs2 hs3))
        have hTailSuffix := ih (T - b₁) (by omega) b₁ le_rfl (by omega) hp₁.2.1
          hv23 hv12.symm hv13.symm hb₁Served1 hOrd13' hOrd32' (a + b) rNext (by omega)
          hd₁' hb₁Age3 hrSubNext hOptNot' hOptYes'
        have hSplitMA := sum_Icc_split
          (fun t => ∑ u : Fin 3, (age σ πMA (fun _ => 0) t u : ℝ))
          (a := tStart) (b := tEnd) (c := T) (by omega) (by omega)
        have hSplitOPT := sum_Icc_split
          (fun t => ∑ u : Fin 3, (age σ πOpt (fun _ => 0) t u : ℝ))
          (a := tStart) (b := tEnd) (c := T) (by omega) (by omega)
        have hSuccEnd : tEnd + 1 = b₁ := by omega
        rw [hSuccEnd] at hSplitMA hSplitOPT
        rw [hrNextEq] at hBlockBound
        rw [hSplitMA, hSplitOPT]
        linarith only [hBlockBound, hTailSuffix]
      · have htEndT : tEnd = T := htEndNeg hS₁
        have hNonnegTail : (0 : ℝ) ≤
            3 / 2 * ((a + b : ℕ) : ℝ) ^ 2 + 5 / 2 * ((tEnd + 1 - sLast : ℕ) : ℝ) ^ 2 := by
          positivity
        rw [← htEndT]; linarith only [hBlockBound, hNonnegTail]
    · have hu2Bad : ∀ t : ℕ, tStart + 1 ≤ t → t ≤ tEnd → σ t u₂ = ChannelState.bad :=
        fun t ht1 ht2' => bad_of_not_good (filter_Icc_empty_props P₂ hS₂ t ht1 ht2')
      have hWin := subinterval_window_step σ πMA hMA πOpt (by omega) htEndGe
        h₁₂ h₁₃ h₂₃ hServed hu1Bad hu2Bad hrSub
      let sLast := lastServedIn σ πMA (tStart := tStart) (len := y) (by omega) hServed
      have hsLastGe : tStart ≤ sLast := hWin.1
      have hsLastLe : sLast ≤ tEnd := hWin.2.1
      have hyEq : ((tEnd - tStart + 1 : ℕ) : ℝ) = (y : ℝ) := rfl
      have hUp23 := hWin.2.2.2.2.2.2.1
      have hLow23 := hWin.2.2.2.2.2.2.2
      rw [hyEq] at hUp23 hLow23
      by_cases hS₁ : S₁.Nonempty
      · set b₁ := S₁.min' hS₁
        have hp₁ : tStart + 1 ≤ b₁ ∧ b₁ ≤ T ∧ P₁ b₁ ∧
            ∀ t : ℕ, tStart + 1 ≤ t → t < b₁ → ¬ P₁ t :=
          filter_Icc_min'_props P₁ hS₁
        have htEndEq : tEnd = b₁ - 1 := htEndPos hS₁
        have hb₁PredAge1 := age_add_of_bad_interval πMA (fun _ => 0) htEndGe u₁
          (fun s hs1 hs2 => hu1Bad s hs1 hs2)
        have hb₁PredAge2 := age_add_of_bad_interval πMA (fun _ => 0) htEndGe u₂
          (fun s hs1 hs2 => hu2Bad s hs1 hs2)
        have hb₁PredAge3 := age_add_le σ πMA (fun _ => 0) tStart (tEnd - tStart) u₃
        have hsplitEnd : tStart + (tEnd - tStart) = tEnd := by omega
        rw [hsplitEnd] at hb₁PredAge3
        have hb₁Served1 : IsServed σ πMA b₁ u₁ := by
          apply isMACSIT_isServed_of_strict_max_good hMA (by omega) hp₁.2.2.1
          intro v hvu _
          rw [← htEndEq]
          rcases fin_three_eq_or_eq_or_eq h₁₂ h₁₃ h₂₃ v with rfl | rfl | rfl
          · exact False.elim (hvu rfl)
          · omega
          · omega
        have hnsB₁u₂ : ¬ IsServed σ πMA b₁ u₂ := fun hs => h₁₂ (isServed_unique hb₁Served1 hs)
        have hnsB₁u₃ : ¬ IsServed σ πMA b₁ u₃ := fun hs => h₁₃ (isServed_unique hb₁Served1 hs)
        let rNext := b₁ - sLast
        have hrNextEq : tEnd + 1 - sLast = rNext := by omega
        have hrNextLe : rNext ≤ y := by have := hWin.2.2.2.2.2.1; omega
        have hb₁Age1 : age σ πMA (fun _ => 0) b₁ u₁ = 1 :=
          age_eq_one_of_isServed (fun _ => 0) (by omega) hb₁Served1
        have hb₁Age2 : age σ πMA (fun _ => 0) b₁ u₂ = 1 + (r + y) := by
          have hb₁Succ : b₁ = tEnd + 1 := by omega
          rw [hb₁Succ, age_succ_of_not_isServed (fun _ => 0) (by rwa [← hb₁Succ]),
            hb₁PredAge2, hrMA]
          omega
        have hb₁Age3 := age_add_of_unserved_end (fun _ => 0) (by omega : 1 ≤ sLast)
          (by omega : sLast ≤ b₁) u₃ hWin.2.2.1
          (fun s hs1 hs2 => hWin.2.2.2.1 s hs1 (by omega)) (fun _ => hnsB₁u₃)
        have hOrd13' : age σ πMA (fun _ => 0) b₁ u₁ < age σ πMA (fun _ => 0) b₁ u₃ := by
          rw [hb₁Age1, hb₁Age3]; omega
        have hOrd32' : age σ πMA (fun _ => 0) b₁ u₃ < age σ πMA (fun _ => 0) b₁ u₂ := by
          rw [hb₁Age3, hb₁Age2]; omega
        have hrSubNext : (age σ πMA (fun _ => 0) b₁ u₃ : ℝ) -
            (age σ πOpt (fun _ => 0) b₁ u₃ : ℝ) ≤ (rNext : ℝ) := by
          have h1 : (1 : ℝ) ≤ (age σ πOpt (fun _ => 0) b₁ u₃ : ℝ) := by
            exact_mod_cast one_le_age σ πOpt (fun _ => 0) (by omega) u₃
          have h2 : (age σ πMA (fun _ => 0) b₁ u₃ : ℝ) = 1 + (rNext : ℝ) := by
            exact_mod_cast hb₁Age3
          linarith only [h1, h2]
        have hOptNot' : ¬ IsServed σ πOpt b₁ u₃ → rNext + 1 ≤ age σ πOpt (fun _ => 0) b₁ u₃ :=
          fun hns => opt_age_ge_after_bad_run πOpt (fun _ => 0) (by omega) (by omega) u₃
            (fun s hs1 hs2 => hWin.2.2.2.2.1 s hs1 (by omega)) hns
        have hOptYes' : IsServed σ πOpt b₁ u₃ → rNext + 1 ≤ age σ πOpt (fun _ => 0) b₁ u₂ :=
          fun hs3 => opt_age_ge_after_bad_run πOpt (fun _ => 0) (by omega) (by omega) u₂
            (fun s hs1 hs2 => hu2Bad s (by omega) (by omega))
            (fun hs2 => h₂₃ (isServed_unique hs2 hs3))
        have hSplitMA := sum_Icc_split
          (fun t => ∑ u : Fin 3, (age σ πMA (fun _ => 0) t u : ℝ))
          (a := tStart) (b := tEnd) (c := T) (by omega) (by omega)
        have hSplitOPT := sum_Icc_split
          (fun t => ∑ u : Fin 3, (age σ πOpt (fun _ => 0) t u : ℝ))
          (a := tStart) (b := tEnd) (c := T) (by omega) (by omega)
        have hSuccEnd : tEnd + 1 = b₁ := by omega
        rw [hSuccEnd] at hSplitMA hSplitOPT
        by_cases hOptB1 : IsServed σ πOpt b₁ u₂
        · have hd₁' : (age σ πMA (fun _ => 0) b₁ u₂ : ℝ) -
              (age σ πOpt (fun _ => 0) b₁ u₂ : ℝ) ≤ ((r + y : ℕ) : ℝ) := by
            have hma : (age σ πMA (fun _ => 0) b₁ u₂ : ℝ) = 1 + ((r + y : ℕ) : ℝ) := by
              exact_mod_cast hb₁Age2
            have hopt : (age σ πOpt (fun _ => 0) b₁ u₂ : ℝ) = 1 := by
              exact_mod_cast age_eq_one_of_isServed (fun _ => 0) (by omega) hOptB1
            linarith only [hma, hopt]
          have hRY : (r : ℝ) * (y : ℝ) + (y : ℝ) ^ 2 + (rNext : ℝ) ^ 2 / 2 ≤
              (∑ t ∈ Finset.Icc tStart tEnd, (age σ πOpt (fun _ => 0) t u₁ : ℝ)) +
                ∑ t ∈ Finset.Icc tStart tEnd,
                  ((age σ πOpt (fun _ => 0) t u₂ : ℝ) + (age σ πOpt (fun _ => 0) t u₃ : ℝ)) := by
            by_cases hOptCurr : IsServed σ πOpt tStart u₂
            · have h1 := hOptYes hOptCurr
              have hu1Init := opt_userCost_from_init_ge πOpt (fun _ => 0)
                (by omega : 1 ≤ tStart) u₁ intv.maxUser_bad
              have hRle : (r : ℝ) ≤ (age σ πOpt (fun _ => 0) tStart u₁ : ℝ) - 1 := by
                have hcast : (r : ℝ) + 1 ≤ (age σ πOpt (fun _ => 0) tStart u₁ : ℝ) := by
                  exact_mod_cast h1
                linarith only [hcast]
              have hmul := mul_le_mul_of_nonneg_right hRle (Nat.cast_nonneg y)
              rw [← hSum1OPT] at hu1Init
              rw [hrNextEq] at hLow23
              linarith only [hU1Lower, hLow23, hu1Init, hmul]
            · have h2 := hOptNot hOptCurr
              have hu2Init := opt_userCost_from_init_ge πOpt (fun _ => 0)
                (by omega : 1 ≤ tStart) (L := y) u₂ (fun t h2t htL =>
                  hu2Bad (tStart + t - 1) (by omega) (by omega))
              have hSum2OPT := sum_Icc_user_eq_intervalUserCost σ πOpt (fun _ => 0)
                (by omega : 1 ≤ tStart) htEndGe u₂
              have hRle : (r : ℝ) ≤ (age σ πOpt (fun _ => 0) tStart u₂ : ℝ) - 1 := by
                have hcast : (r : ℝ) + 1 ≤ (age σ πOpt (fun _ => 0) tStart u₂ : ℝ) := by
                  exact_mod_cast h2
                linarith only [hcast]
              have hmul := mul_le_mul_of_nonneg_right hRle (Nat.cast_nonneg y)
              rw [← hSum2OPT] at hu2Init
              have hu3Tail := opt_userCost_tail_half_sq_ge πOpt (fun _ => 0)
                (by omega : 1 ≤ tStart) hrNextLe u₃ (fun t ht1 ht2' =>
                  hWin.2.2.2.2.1 (tStart + t - 1) (by omega) (by omega))
              have hSum3OPT := sum_Icc_user_eq_intervalUserCost σ πOpt (fun _ => 0)
                (by omega : 1 ≤ tStart) htEndGe u₃
              rw [← hSum3OPT] at hu3Tail
              rw [Finset.sum_add_distrib]
              linarith only [hU1Lower, hu2Init, hmul, hu3Tail]
          have hTailSuffix := ih (T - b₁) (by omega) b₁ le_rfl (by omega) hp₁.2.1
            h₂₃ h₁₂.symm h₁₃.symm hb₁Served1 hOrd13' hOrd32' (r + y) rNext (by omega)
            hd₁' hb₁Age3 hrSubNext hOptNot' hOptYes'
          have hStep := threeUser_k0_served_next_step (y := (y : ℝ)) (d₁ := (d₁ : ℝ))
            (r := (r : ℝ)) (rNext := (rNext : ℝ))
          have hryCast : ((r + y : ℕ) : ℝ) = (r : ℝ) + (y : ℝ) := Nat.cast_add r y
          rw [← hryCast] at hStep
          rw [hDecompMA] at hSplitMA
          rw [hDecompOPT] at hSplitOPT
          rw [hSplitMA, hSplitOPT]
          linarith only [hU1Upper, hU1Lower, hUp23, hRY, hTailSuffix, hStep]
        · have hb₁Age2OPT := age_add_of_unserved (fun _ => 0) tStart y u₂ (π := πOpt)
            fun s hs1 hs2 => by
              by_cases hlast : tStart + s = b₁
              · rw [hlast]; exact hOptB1
              · exact not_isServed_of_bad (hu2Bad (tStart + s) (by omega) (by omega))
          have haddY : tStart + y = b₁ := by omega
          rw [haddY] at hb₁Age2OPT
          have hd₁' : (age σ πMA (fun _ => 0) b₁ u₂ : ℝ) -
              (age σ πOpt (fun _ => 0) b₁ u₂ : ℝ) ≤ (r : ℝ) := by
            have h1 : (age σ πMA (fun _ => 0) b₁ u₂ : ℝ) = 1 + (r : ℝ) + (y : ℝ) := by
              have h := congrArg (Nat.cast : ℕ → ℝ) hb₁Age2
              rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at h; linarith only [h]
            have h2 : (age σ πOpt (fun _ => 0) b₁ u₂ : ℝ) =
                (age σ πOpt (fun _ => 0) tStart u₂ : ℝ) + (y : ℝ) := by
              exact_mod_cast hb₁Age2OPT
            have h3 : (age σ πMA (fun _ => 0) tStart u₂ : ℝ) = 1 + (r : ℝ) := by
              exact_mod_cast hrMA
            linarith only [h1, h2, h3, hrSub]
          have hTailSuffix := ih (T - b₁) (by omega) b₁ le_rfl (by omega) hp₁.2.1
            h₂₃ h₁₂.symm h₁₃.symm hb₁Served1 hOrd13' hOrd32' r rNext (by omega)
            hd₁' hb₁Age3 hrSubNext hOptNot' hOptYes'
          have hStep := threeUser_k0_unserved_next_step (y := (y : ℝ)) (d₁ := (d₁ : ℝ))
            (r := (r : ℝ)) (rNext := (rNext : ℝ))
          rw [hrNextEq] at hLow23
          rw [hDecompMA] at hSplitMA
          rw [hDecompOPT] at hSplitOPT
          rw [hSplitMA, hSplitOPT]
          linarith only [hU1Upper, hU1Lower, hUp23, hLow23, hTailSuffix, hStep]
      · have htEndT : tEnd = T := htEndNeg hS₁
        have hStep := threeUser_k0_unserved_next_step (y := (y : ℝ)) (d₁ := (d₁ : ℝ))
          (r := (r : ℝ)) (rNext := ((tEnd + 1 - sLast : ℕ) : ℝ))
        have hRNonneg : (0 : ℝ) ≤ 3 / 2 * (r : ℝ) ^ 2 := by positivity
        have hRNextNonneg : (0 : ℝ) ≤ 5 / 2 * ((tEnd + 1 - sLast : ℕ) : ℝ) ^ 2 := by positivity
        rw [← htEndT, hDecompMA, hDecompOPT]
        linarith only [hU1Upper, hU1Lower, hUp23, hLow23, hStep, hRNonneg, hRNextNonneg]

end

end Papers.arxiv_2109_12353
