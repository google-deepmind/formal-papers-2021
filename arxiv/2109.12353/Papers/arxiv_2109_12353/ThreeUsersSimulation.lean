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
# Section IV-B: Tightness Construction for $N = 3$ Users

This module formalizes Section IV-B (*Simulation Results: $N = 3$ users case*, Fig. 6) of
arXiv:2109.12353v2 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Periodic channel and policy construction** (`simThreeUserPeriodicEnv`,
  `simThreeUserPeriodicMA`, `simThreeUserPeriodicMA_isMACSIT`, `simThreeUserPeriodicAlt`):
  full-horizon periodic extension of period $\Delta = 6m$ ($m \ge 4$) starting from `initAge = 0`,
  proving `simThreeUserPeriodicMA m` satisfies `IsMACSITSchedule`.
- **Exact total AoI and asymptotic tightness** (`simThreeUserPeriodicMA_totalAoI`,
  `simThreeUserPeriodicAlt_totalAoI`, `simThreeUserPeriodic_cost_ratio_bounds`): closed-form AoI
  evaluations over $T = R \cdot (6m)$ ($R \ge 1$), establishing cost ratio $\le \frac{9}{4} \le
  \frac{8}{3}$ and convergence to $\frac{9}{4} = 2.25$ within $\frac{2}{R} + \frac{5}{m}$.
-/

namespace Papers.arxiv_2109_12353

open scoped BigOperators

public section

/-! ## Section IV-B: Full-Horizon Periodic Construction ($m \ge 4$, $R \ge 1$) -/

/-- Full-horizon periodic extension of the Section IV-B 3-user channel configuration of period
$\Delta = 6 m$ ($m \ge 4$), rotating cyclically by
$q = \lfloor (t - 1) / (2m) \rfloor \bmod 3 \in \mathrm{Fin}\ 3$ with within-phase offset
$r = (t - 1) \bmod (2m) + 1 \in \{1, \dots, 2m\}$. -/
def simThreeUserPeriodicEnv (m : ℕ) : ChannelEnv 3 :=
  fun t u =>
    if t = 0 then ChannelState.bad
    else
      let q : Fin 3 := ⟨((t - 1) / (2 * m)) % 3, Nat.mod_lt _ (by decide)⟩
      let r : ℕ := (t - 1) % (2 * m) + 1
      let v : Fin 3 := u - q
      if r = 1 then if v = 0 ∨ v = 1 then ChannelState.good else ChannelState.bad
      else if r = 2 then if v = 0 then ChannelState.good else ChannelState.bad
      else if r = 3 then if v = 2 then ChannelState.good else ChannelState.bad
      else if r = m then if v = 0 ∨ v = 2 then ChannelState.good else ChannelState.bad
      else if r = m + 1 then if v = 0 then ChannelState.good else ChannelState.bad
      else ChannelState.bad

/-- `MA-CSIT` scheduling policy on `simThreeUserPeriodicEnv m` from `initAge = 0`:
serves $q$ at $r \in \{1, 2, m, m + 1\}$, serves $2 + q$ at $r = 3$, and idles otherwise. -/
def simThreeUserPeriodicMA (m : ℕ) : Schedule 3 :=
  fun t =>
    if t = 0 then none
    else
      let q : Fin 3 := ⟨((t - 1) / (2 * m)) % 3, Nat.mod_lt _ (by decide)⟩
      let r : ℕ := (t - 1) % (2 * m) + 1
      if r = 1 ∨ r = 2 ∨ r = m ∨ r = m + 1 then some q
      else if r = 3 then some (2 + q)
      else none

/-- Alternating comparison schedule on `simThreeUserPeriodicEnv m`:
serves $1 + q$ at $r = 1$, $q$ at $r \in \{2, m + 1\}$, $2 + q$ at $r \in \{3, m\}$, and idles. -/
def simThreeUserPeriodicAlt (m : ℕ) : Schedule 3 :=
  fun t =>
    if t = 0 then none
    else
      let q : Fin 3 := ⟨((t - 1) / (2 * m)) % 3, Nat.mod_lt _ (by decide)⟩
      let r : ℕ := (t - 1) % (2 * m) + 1
      if r = 1 then some (1 + q)
      else if r = 2 ∨ r = m + 1 then some q
      else if r = 3 ∨ r = m then some (2 + q)
      else none

private def phaseRot (p : ℕ) : Fin 3 := ⟨p % 3, Nat.mod_lt p (by decide)⟩

private lemma rot_ne {a b : Fin 3} (h : a ≠ b) (q : Fin 3) : a + q ≠ b + q :=
  fun hEq => h (add_right_cancel hEq)

private lemma rot_succ_0 (p : ℕ) : phaseRot (p + 1) = 1 + phaseRot p := by
  apply Fin.ext; simp [phaseRot, Fin.val_add]; omega
private lemma rot_succ_1 (p : ℕ) : 1 + phaseRot (p + 1) = 2 + phaseRot p := by
  rw [rot_succ_0]; apply Fin.ext; simp [Fin.val_add]; omega
private lemma rot_succ_2 (p : ℕ) : 2 + phaseRot (p + 1) = phaseRot p := by
  rw [rot_succ_0]; apply Fin.ext; simp [Fin.val_add]; omega

private lemma slot_phase_props {m : ℕ} (p : ℕ) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * m) :
    2 * m * p + r ≠ 0 ∧
      (⟨((2 * m * p + r - 1) / (2 * m)) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = phaseRot p ∧
      (2 * m * p + r - 1) % (2 * m) + 1 = r := by
  have hpos : 0 < 2 * m := by omega
  have heq : 2 * m * p + r - 1 = (r - 1) + 2 * m * p := by omega
  have hdiv : (2 * m * p + r - 1) / (2 * m) = p := by
    rw [heq, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega), zero_add]
  have hmod : (2 * m * p + r - 1) % (2 * m) + 1 = r := by
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega
  exact ⟨by omega, Fin.ext (by simp [phaseRot, hdiv]), hmod⟩

private lemma periodicEnv_rot_slot {m p r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * m) (i : Fin 3) :
    simThreeUserPeriodicEnv m (2 * m * p + r) (i + phaseRot p) =
      if r = 1 then if i = 0 ∨ i = 1 then ChannelState.good else ChannelState.bad
      else if r = 2 then if i = 0 then ChannelState.good else ChannelState.bad
      else if r = 3 then if i = 2 then ChannelState.good else ChannelState.bad
      else if r = m then if i = 0 ∨ i = 2 then ChannelState.good else ChannelState.bad
      else if r = m + 1 then if i = 0 then ChannelState.good else ChannelState.bad
      else ChannelState.bad := by
  obtain ⟨hne0, hq, hm⟩ := slot_phase_props p hr1 hr2
  rw [simThreeUserPeriodicEnv, ite_eq_right_iff.mpr (fun h => absurd h hne0)]
  dsimp only; rw [hq, hm, add_sub_cancel_right]

private lemma isServed_pair {σ : ChannelEnv 3} {π : Schedule 3} {t : ℕ} {u : Fin 3}
    (h : IsServed σ π t u) : π t = some u ∧ σ t u = ChannelState.good := by
  rwa [← isServed_iff]

private lemma periodicEnv_good_cases {m p r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * m) {v : Fin 3}
    (hv : simThreeUserPeriodicEnv m (2 * m * p + r) v = ChannelState.good) :
    (r = 1 ∧ (v = phaseRot p ∨ v = 1 + phaseRot p)) ∨ (r = 2 ∧ v = phaseRot p) ∨
      (r = 3 ∧ v = 2 + phaseRot p) ∨ (r = m ∧ (v = phaseRot p ∨ v = 2 + phaseRot p)) ∨
      (r = m + 1 ∧ v = phaseRot p) := by
  rw [← sub_add_cancel v (phaseRot p), periodicEnv_rot_slot hr1 hr2] at hv
  have hv_eq : ∀ i : Fin 3, v - phaseRot p = i → v = i + phaseRot p := fun i h => by
    rw [← sub_add_cancel v (phaseRot p), h]
  have hv0 : v - phaseRot p = 0 → v = phaseRot p := fun h => by
    simpa [zero_add] using hv_eq 0 h
  split_ifs at hv with h1 hc1 h2 hc2 h3 hc3 hm0 hcm hm1 hcm1
  · exact Or.inl ⟨h1, hc1.imp hv0 (hv_eq 1)⟩
  · exact Or.inr (Or.inl ⟨h2, hv0 hc2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h3, hv_eq 2 hc3⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hm0, hcm.imp hv0 (hv_eq 2)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hm1, hv0 hcm1⟩)))

private lemma periodicMA_slot {m p r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * m) :
    simThreeUserPeriodicMA m (2 * m * p + r) =
      if r = 1 ∨ r = 2 ∨ r = m ∨ r = m + 1 then some (phaseRot p)
      else if r = 3 then some (2 + phaseRot p) else none := by
  obtain ⟨hne0, hq, hm⟩ := slot_phase_props p hr1 hr2
  rw [simThreeUserPeriodicMA, ite_eq_right_iff.mpr (fun h => absurd h hne0)]
  dsimp only; rw [hq, hm]

private lemma periodicAlt_slot {m p r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * m) :
    simThreeUserPeriodicAlt m (2 * m * p + r) =
      if r = 1 then some (1 + phaseRot p)
      else if r = 2 ∨ r = m + 1 then some (phaseRot p)
      else if r = 3 ∨ r = m then some (2 + phaseRot p) else none := by
  obtain ⟨hne0, hq, hm⟩ := slot_phase_props p hr1 hr2
  rw [simThreeUserPeriodicAlt, ite_eq_right_iff.mpr (fun h => absurd h hne0)]
  dsimp only; rw [hq, hm]

private lemma periodicMA_isServed_iff {m p r : ℕ} (hm : 4 ≤ m) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * m)
    (u : Fin 3) :
    IsServed (simThreeUserPeriodicEnv m) (simThreeUserPeriodicMA m) (2 * m * p + r) u ↔
      (u = phaseRot p ∧ (r = 1 ∨ r = 2 ∨ r = m ∨ r = m + 1)) ∨
        (u = 2 + phaseRot p ∧ r = 3) := by
  rw [isServed_iff, periodicMA_slot hr1 hr2]
  constructor
  · rintro ⟨hπ, _⟩
    split_ifs at hπ with hA hB
    · exact Or.inl ⟨(Option.some.inj hπ).symm, hA⟩
    · exact Or.inr ⟨(Option.some.inj hπ).symm, hB⟩
  · rintro (⟨rfl, hA⟩ | ⟨rfl, rfl⟩)
    · refine ⟨by simp [hA], ?_⟩
      rw [← zero_add (phaseRot p), periodicEnv_rot_slot hr1 hr2]
      rcases hA with rfl | rfl | hrm | hrm1
      · simp
      · simp
      · simp [hrm, show m ≠ 1 ∧ m ≠ 2 ∧ m ≠ 3 by omega]
      · simp [hrm1, show m + 1 ≠ 1 ∧ m + 1 ≠ 2 ∧ m + 1 ≠ 3 ∧ m + 1 ≠ m by omega]
    · refine ⟨by simp [show (3 : ℕ) ≠ m ∧ m ≠ 2 by omega], ?_⟩
      rw [periodicEnv_rot_slot hr1 hr2]; simp

private lemma periodicAlt_isServed_iff {m p r : ℕ} (hm : 4 ≤ m) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * m)
    (u : Fin 3) :
    IsServed (simThreeUserPeriodicEnv m) (simThreeUserPeriodicAlt m) (2 * m * p + r) u ↔
      (u = 1 + phaseRot p ∧ r = 1) ∨
        (u = phaseRot p ∧ (r = 2 ∨ r = m + 1)) ∨
        (u = 2 + phaseRot p ∧ (r = 3 ∨ r = m)) := by
  rw [isServed_iff, periodicAlt_slot hr1 hr2]
  constructor
  · rintro ⟨hπ, _⟩
    split_ifs at hπ with h1 h2 h3
    · exact Or.inl ⟨(Option.some.inj hπ).symm, h1⟩
    · exact Or.inr (Or.inl ⟨(Option.some.inj hπ).symm, h2⟩)
    · exact Or.inr (Or.inr ⟨(Option.some.inj hπ).symm, h3⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, hA⟩ | ⟨rfl, hB⟩)
    · refine ⟨by simp, ?_⟩; rw [periodicEnv_rot_slot hr1 hr2]; simp
    · refine ⟨by simp [hA, show r ≠ 1 by rcases hA with rfl | h <;> omega], ?_⟩
      rw [← zero_add (phaseRot p), periodicEnv_rot_slot hr1 hr2]
      rcases hA with rfl | h
      · simp
      · simp [h, show m + 1 ≠ 1 ∧ m + 1 ≠ 2 ∧ m + 1 ≠ 3 ∧ m + 1 ≠ m by omega]
    · refine ⟨by simp [hB, show r ≠ 1 ∧ r ≠ 2 ∧ r ≠ m + 1 by rcases hB with rfl | h <;> omega],
          ?_⟩
      rw [periodicEnv_rot_slot hr1 hr2]
      rcases hB with rfl | h
      · simp
      · simp [h, show m ≠ 1 ∧ m ≠ 2 ∧ m ≠ 3 by omega]

private lemma age_phase_from {m p r₀ r : ℕ} (π : Schedule 3) (hr₀ : 1 ≤ r₀) (hrr : r₀ ≤ r)
    (u : Fin 3) (hS : IsServed (simThreeUserPeriodicEnv m) π (2 * m * p + r₀) u)
    (hns : ∀ s, r₀ < s → s ≤ r → ¬ IsServed (simThreeUserPeriodicEnv m) π (2 * m * p + s) u) :
    age (simThreeUserPeriodicEnv m) π (fun _ => 0) (2 * m * p + r) u = r - (r₀ - 1) := by
  rw [show 2 * m * p + r = (2 * m * p + r₀) + (r - r₀) by omega,
    age_add_of_unserved _ (2 * m * p + r₀) (r - r₀) u fun s hs1 hs2 => by
      rw [Nat.add_assoc]; exact hns (r₀ + s) (by omega) (by omega),
    age_eq_one_of_isServed _ (by omega) hS]
  omega

private lemma sum_Icc_sub_congr {a b c : ℕ} {f : ℕ → ℕ} (hcb : c ≤ b) (ha : a = c + 1)
    (hf : ∀ r, a ≤ r → r ≤ b → f r = r - c) :
    ∑ r ∈ Finset.Icc a b, (f r : ℝ) =
      ((b - c : ℕ) : ℝ) * (((b - c : ℕ) : ℝ) + 1) / 2 := by
  subst ha
  have hnat : ∑ r ∈ Finset.Icc (c + 1) b, f r = ∑ k ∈ Finset.Icc 1 (b - c), k :=
    Finset.sum_bij (fun r _ => r - c)
      (fun r hr => Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hr; omega))
      (fun r₁ hr₁ r₂ hr₂ h => by rw [Finset.mem_Icc] at hr₁ hr₂; omega)
      (fun k hk => ⟨k + c, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hk; omega), by omega⟩)
      (fun r hr => by rw [Finset.mem_Icc] at hr; exact hf r hr.1 hr.2)
  have hcast : ∑ r ∈ Finset.Icc (c + 1) b, (f r : ℝ) = ∑ k ∈ Finset.Icc 1 (b - c), (k : ℝ) := by
    simpa [Nat.cast_sum] using congrArg (Nat.cast : ℕ → ℝ) hnat
  rw [hcast, sum_Icc_one_real]

private lemma periodic_phase_sum {m p : ℕ} (hm : 4 ≤ m) (f : ℕ → Fin 3 → ℕ) :
    (∑ t ∈ Finset.Icc (2 * m * p + 1) (2 * m * (p + 1)), ∑ u : Fin 3, (f t u : ℝ)) =
      (∑ r ∈ Finset.Icc 1 (2 * m), (f (2 * m * p + r) (phaseRot p) : ℝ)) +
        (∑ r ∈ Finset.Icc 1 (2 * m), (f (2 * m * p + r) (1 + phaseRot p) : ℝ)) +
        (∑ r ∈ Finset.Icc 1 (2 * m), (f (2 * m * p + r) (2 + phaseRot p) : ℝ)) := by
  have hshift := sum_Icc_shift_eq_interval (fun t => ∑ u : Fin 3, (f t u : ℝ))
    (a := 2 * m * p + 1) (len := 2 * m) (by omega) (by omega)
  rw [show (2 * m * p + 1) + 2 * m - 1 = 2 * m * (p + 1) by rw [Nat.mul_add, Nat.mul_one]; omega]
    at hshift
  have hreidx : ∑ r ∈ Finset.Icc 1 (2 * m), ∑ u : Fin 3, (f (2 * m * p + 1 + r - 1) u : ℝ) =
      ∑ r ∈ Finset.Icc 1 (2 * m), ∑ u : Fin 3, (f (2 * m * p + r) u : ℝ) :=
    Finset.sum_congr rfl fun r hr => by
      rw [Finset.mem_Icc] at hr; rw [show 2 * m * p + 1 + r - 1 = 2 * m * p + r by omega]
  rw [hshift, hreidx, Finset.sum_comm]
  exact sum_fin_three_triple
    (fun u => ∑ r ∈ Finset.Icc 1 (2 * m), (f (2 * m * p + r) u : ℝ))
    (u₁ := phaseRot p) (u₂ := 1 + phaseRot p) (u₃ := 2 + phaseRot p)
    (by simp) (by simp) (rot_ne (by decide : (1 : Fin 3) ≠ 2) (phaseRot p))

private lemma periodicMA_phase_ages {m p : ℕ} (hm : 4 ≤ m) :
    let env := simThreeUserPeriodicEnv m
    let π := simThreeUserPeriodicMA m
    let q := phaseRot p
    let a₁ := age env π (fun _ => 0) (2 * m * p) (1 + q)
    let a₂ := age env π (fun _ => 0) (2 * m * p) (2 + q)
    (age env π (fun _ => 0) (2 * m * p + 1) q = 1) ∧
    (∀ r, 2 ≤ r → r ≤ m - 1 → age env π (fun _ => 0) (2 * m * p + r) q = r - 1) ∧
    (age env π (fun _ => 0) (2 * m * p + m) q = 1) ∧
    (∀ r, m + 1 ≤ r → r ≤ 2 * m → age env π (fun _ => 0) (2 * m * p + r) q = r - m) ∧
    (∀ r, 1 ≤ r → r ≤ 2 * m → age env π (fun _ => 0) (2 * m * p + r) (1 + q) = a₁ + r) ∧
    (age env π (fun _ => 0) (2 * m * p + 1) (2 + q) = a₂ + 1) ∧
    (age env π (fun _ => 0) (2 * m * p + 2) (2 + q) = a₂ + 2) ∧
    (∀ r, 3 ≤ r → r ≤ 2 * m → age env π (fun _ => 0) (2 * m * p + r) (2 + q) = r - 2) := by
  intro env π q a₁ a₂
  have hne01 : q ≠ 1 + q := by simp
  have hne02 : q ≠ 2 + q := by simp
  have hne12 : 1 + q ≠ 2 + q := rot_ne (by decide : (1 : Fin 3) ≠ 2) q
  have hS : ∀ {r}, 1 ≤ r → r ≤ 2 * m → (r = 1 ∨ r = 2 ∨ r = m ∨ r = m + 1) →
      IsServed env π (2 * m * p + r) q := fun h1 h2 h =>
    (periodicMA_isServed_iff hm h1 h2 q).mpr (Or.inl ⟨rfl, h⟩)
  have hS3 := (periodicMA_isServed_iff (p := p) hm (by omega) (by omega) (2 + q)).mpr
    (Or.inr ⟨rfl, rfl⟩)
  have hns0 : ∀ s, 3 ≤ s → s ≤ 2 * m → s ≠ m → s ≠ m + 1 →
      ¬ IsServed env π (2 * m * p + s) q := fun s h1 h2 hsm hsm1 h =>
    (periodicMA_isServed_iff hm (by omega) h2 _).mp h |>.elim
      (fun x => by have := x.2; omega) (fun x => hne02 x.1)
  have hns1 : ∀ s, 1 ≤ s → s ≤ 2 * m → ¬ IsServed env π (2 * m * p + s) (1 + q) :=
    fun s h1 h2 h => (periodicMA_isServed_iff hm h1 h2 _).mp h |>.elim
      (fun x => hne01 x.1.symm) (fun x => hne12 x.1)
  have hns2 : ∀ s, 1 ≤ s → s ≤ 2 * m → s ≠ 3 → ¬ IsServed env π (2 * m * p + s) (2 + q) :=
    fun s h1 h2 hs3 h => (periodicMA_isServed_iff hm h1 h2 _).mp h |>.elim
      (fun x => hne02 x.1.symm) (fun x => hs3 x.2)
  refine ⟨age_eq_one_of_isServed _ (by omega) (hS le_rfl (by omega) (Or.inl rfl)),
    fun r hr1 hr2 => age_phase_from π (by omega) hr1 q
      (hS (by omega) (by omega) (Or.inr (Or.inl rfl)))
      fun s h1 h2 => hns0 s (by omega) (by omega) (by omega) (by omega),
    age_eq_one_of_isServed _ (by omega) (hS (by omega) (by omega) (Or.inr (Or.inr (Or.inl rfl)))),
    fun r hr1 hr2 => (age_phase_from π (by omega) hr1 q
      (hS (by omega) (by omega) (Or.inr (Or.inr (Or.inr rfl))))
      fun s h1 h2 => hns0 s (by omega) (by omega) (by omega) (by omega)).trans (by omega),
    fun r _ hr2 => age_add_of_unserved _ (2 * m * p) r (1 + q)
      fun s h1 _ => hns1 s h1 (by omega),
    age_add_of_unserved _ (2 * m * p) 1 (2 + q) fun s h1 h2 => hns2 s h1 (by omega) (by omega),
    age_add_of_unserved _ (2 * m * p) 2 (2 + q) fun s h1 h2 => hns2 s h1 (by omega) (by omega),
    fun r hr1 hr2 => age_phase_from π (by omega) hr1 (2 + q) hS3
      fun s h1 h2 => hns2 s (by omega) (by omega) (by omega)⟩

private lemma periodicMA_phase_sum {m p : ℕ} (hm : 4 ≤ m) :
    let env := simThreeUserPeriodicEnv m
    let π := simThreeUserPeriodicMA m
    let q := phaseRot p
    let a₁ := age env π (fun _ => 0) (2 * m * p) (1 + q)
    let a₂ := age env π (fun _ => 0) (2 * m * p) (2 + q)
    (∑ t ∈ Finset.Icc (2 * m * p + 1) (2 * m * (p + 1)), ∑ u : Fin 3,
      (age env π (fun _ => 0) t u : ℝ)) =
      2 * (m : ℝ) * (a₁ : ℝ) + 2 * (a₂ : ℝ) + 5 * (m : ℝ) ^ 2 - 3 * (m : ℝ) + 7 := by
  intro env π q a₁ a₂
  have h := periodicMA_phase_ages (p := p) hm
  rw [periodic_phase_sum hm]
  have hsum0 : ∑ r ∈ Finset.Icc 1 (2 * m),
      (age env π (fun _ => 0) (2 * m * p + r) q : ℝ) = (m : ℝ) ^ 2 - (m : ℝ) + 3 := by
    rw [sum_Icc_split _ (a := 1) (b := m) (c := 2 * m) (by omega) (by omega),
      sum_Icc_split _ (a := 1) (b := 1) (c := m) (by omega) (by omega),
      sum_Icc_split _ (a := 2) (b := m - 1) (c := m) (by omega) (by omega),
      show m - 1 + 1 = m by omega, Finset.Icc_self, Finset.sum_singleton, Finset.Icc_self,
      Finset.sum_singleton, h.1, h.2.2.1, sum_Icc_sub_congr (by omega : 1 ≤ m - 1) rfl h.2.1,
      sum_Icc_sub_congr (by omega : m ≤ 2 * m) rfl h.2.2.2.1, show m - 1 - 1 = m - 2 by omega,
      show 2 * m - m = m by omega, Nat.cast_sub (by omega : 2 ≤ m)]
    push_cast; ring
  have hsum1 : ∑ r ∈ Finset.Icc 1 (2 * m),
      (age env π (fun _ => 0) (2 * m * p + r) (1 + q) : ℝ) =
      2 * (m : ℝ) * (a₁ : ℝ) + 2 * (m : ℝ) ^ 2 + (m : ℝ) := by
    have hc : ∑ r ∈ Finset.Icc 1 (2 * m), (age env π (fun _ => 0) (2 * m * p + r) (1 + q) : ℝ) =
        ∑ r ∈ Finset.Icc 1 (2 * m), ((a₁ : ℝ) + (r : ℝ)) :=
      Finset.sum_congr rfl fun r hr => by
        rw [Finset.mem_Icc] at hr; rw [h.2.2.2.2.1 r hr.1 hr.2]; push_cast; rfl
    rw [hc, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, sum_Icc_one_real]; push_cast; ring
  have hsum2 : ∑ r ∈ Finset.Icc 1 (2 * m),
      (age env π (fun _ => 0) (2 * m * p + r) (2 + q) : ℝ) =
      2 * (a₂ : ℝ) + 2 * (m : ℝ) ^ 2 - 3 * (m : ℝ) + 4 := by
    rw [sum_Icc_split _ (a := 1) (b := 1) (c := 2 * m) (by omega) (by omega),
      sum_Icc_split _ (a := 2) (b := 2) (c := 2 * m) (by omega) (by omega),
      Finset.Icc_self, Finset.sum_singleton, Finset.Icc_self, Finset.sum_singleton,
      h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, sum_Icc_sub_congr (by omega : 2 ≤ 2 * m) rfl h.2.2.2.2.2.2.2,
      Nat.cast_sub (by omega : 2 ≤ 2 * m)]
    push_cast; ring
  rw [hsum0, hsum1, hsum2]; ring

private lemma periodicMA_boundary {m p : ℕ} (hm : 4 ≤ m) (hp : 1 ≤ p) :
    let env := simThreeUserPeriodicEnv m
    let π := simThreeUserPeriodicMA m
    let q := phaseRot p
    age env π (fun _ => 0) (2 * m * p) q = (if p = 1 then 2 * m else 4 * m - 2) ∧
    age env π (fun _ => 0) (2 * m * p) (1 + q) = 2 * m - 2 ∧
    age env π (fun _ => 0) (2 * m * p) (2 + q) = m := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hp
  induction j with
  | zero =>
    dsimp only; have h := periodicMA_phase_ages (p := 0) hm
    rw [show 1 + 0 = 0 + 1 by rfl, show 2 * m * (0 + 1) = 2 * m * 0 + 2 * m by ring,
      rot_succ_2 0, rot_succ_1 0, rot_succ_0 0]
    refine ⟨?_, h.2.2.2.2.2.2.2 (2 * m) (by omega) le_rfl,
      by rw [h.2.2.2.1 (2 * m) (by omega) le_rfl]; omega⟩
    rw [h.2.2.2.2.1 (2 * m) (by omega) le_rfl]; simp [age_zero]
  | succ i ih =>
    dsimp only; have ihp := ih (by omega); have h := periodicMA_phase_ages (p := 1 + i) hm
    rw [show 1 + (i + 1) = 1 + i + 1 by ring,
      show 2 * m * (1 + i + 1) = 2 * m * (1 + i) + 2 * m by ring,
      rot_succ_2 (1 + i), rot_succ_1 (1 + i), rot_succ_0 (1 + i)]
    refine ⟨?_, h.2.2.2.2.2.2.2 (2 * m) (by omega) le_rfl,
      by rw [h.2.2.2.1 (2 * m) (by omega) le_rfl]; omega⟩
    rw [ite_eq_right_iff.mpr (fun he => absurd he (by omega)),
      h.2.2.2.2.1 (2 * m) (by omega) le_rfl, ihp.2.1]; omega

/-- Verification that `simThreeUserPeriodicMA m` is a genuine `IsMACSITSchedule` on
`simThreeUserPeriodicEnv m` starting from `initAge = 0` for all $m \ge 4$. -/
theorem simThreeUserPeriodicMA_isMACSIT {m : ℕ} (hm : 4 ≤ m) :
    IsMACSITSchedule (simThreeUserPeriodicEnv m) (simThreeUserPeriodicMA m) (fun _ => 0) := by
  rw [isMACSITSchedule_iff]
  intro t ht
  obtain ⟨p, r, hr1, hr2, htr⟩ : ∃ p r, 1 ≤ r ∧ r ≤ 2 * m ∧ t = 2 * m * p + r :=
    ⟨(t - 1) / (2 * m), (t - 1) % (2 * m) + 1, by omega,
      Nat.succ_le_of_lt (Nat.mod_lt _ (by omega)),
      by have := Nat.div_add_mod (t - 1) (2 * m); omega⟩
  rw [htr]; let q := phaseRot p; refine ⟨?_, ?_⟩
  · intro ⟨_, huGood⟩
    rcases periodicEnv_good_cases hr1 hr2 huGood with
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hrm, _⟩ | ⟨rfl, _⟩
    · have hS := isServed_pair <| (periodicMA_isServed_iff hm hr1 hr2 q).mpr
        (Or.inl ⟨rfl, Or.inl rfl⟩)
      refine ⟨q, hS.1, hS.2, fun v hv => ?_⟩
      rcases periodicEnv_good_cases hr1 hr2 hv with
        ⟨_, rfl | rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> try omega
      · exact le_rfl
      · rcases Nat.eq_zero_or_pos p with rfl | hp
        · simp [age_zero]
        · have hb := periodicMA_boundary hm hp; dsimp only at hb
          rw [Nat.add_sub_cancel, hb.1, hb.2.1]; split_ifs <;> omega
    · have hS := isServed_pair <| (periodicMA_isServed_iff hm hr1 hr2 q).mpr
        (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)
      refine ⟨q, hS.1, hS.2, fun v hv => ?_⟩
      rcases periodicEnv_good_cases hr1 hr2 hv with
        ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact le_rfl | omega
    · have hS := isServed_pair <| (periodicMA_isServed_iff hm hr1 hr2 (2 + q)).mpr
        (Or.inr ⟨rfl, rfl⟩)
      refine ⟨2 + q, hS.1, hS.2, fun v hv => ?_⟩
      rcases periodicEnv_good_cases hr1 hr2 hv with
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact le_rfl | omega
    · have hS := isServed_pair <| (periodicMA_isServed_iff hm hr1 hr2 q).mpr
        (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl hrm))⟩)
      refine ⟨q, hS.1, hS.2, fun v hv => ?_⟩
      rcases periodicEnv_good_cases hr1 hr2 hv with
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl | rfl⟩ | ⟨h, _⟩ <;> try omega
      · exact le_rfl
      · have ha := periodicMA_phase_ages (p := p) hm
        rw [show 2 * m * p + r - 1 = 2 * m * p + (m - 1) by omega,
          ha.2.1 (m - 1) (by omega) le_rfl, ha.2.2.2.2.2.2.2 (m - 1) (by omega) (by omega)]; omega
    · have hS := isServed_pair <| (periodicMA_isServed_iff hm hr1 hr2 q).mpr
        (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩)
      refine ⟨q, hS.1, hS.2, fun v hv => ?_⟩
      rcases periodicEnv_good_cases hr1 hr2 hv with
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ <;> first | exact le_rfl | omega
  · intro hAllBad; rw [periodicMA_slot hr1 hr2]; split_ifs with h1 h2
    · exact absurd (isServed_pair ((periodicMA_isServed_iff hm hr1 hr2 q).mpr
        (Or.inl ⟨rfl, h1⟩))).2 (by rw [hAllBad q]; decide)
    · exact absurd (isServed_pair ((periodicMA_isServed_iff hm hr1 hr2 (2 + q)).mpr
        (Or.inr ⟨rfl, h2⟩))).2 (by rw [hAllBad (2 + q)]; decide)
    · rfl

private lemma periodicAlt_phase_ages {m p : ℕ} (hm : 4 ≤ m) :
    let env := simThreeUserPeriodicEnv m
    let π := simThreeUserPeriodicAlt m
    let q := phaseRot p
    let a₀ := age env π (fun _ => 0) (2 * m * p) q
    let a₂ := age env π (fun _ => 0) (2 * m * p) (2 + q)
    (age env π (fun _ => 0) (2 * m * p + 1) q = a₀ + 1) ∧
    (∀ r, 2 ≤ r → r ≤ m → age env π (fun _ => 0) (2 * m * p + r) q = r - 1) ∧
    (∀ r, m + 1 ≤ r → r ≤ 2 * m → age env π (fun _ => 0) (2 * m * p + r) q = r - m) ∧
    (∀ r, 1 ≤ r → r ≤ 2 * m → age env π (fun _ => 0) (2 * m * p + r) (1 + q) = r) ∧
    (age env π (fun _ => 0) (2 * m * p + 1) (2 + q) = a₂ + 1) ∧
    (age env π (fun _ => 0) (2 * m * p + 2) (2 + q) = a₂ + 2) ∧
    (∀ r, 3 ≤ r → r ≤ m - 1 → age env π (fun _ => 0) (2 * m * p + r) (2 + q) = r - 2) ∧
    (∀ r, m ≤ r → r ≤ 2 * m → age env π (fun _ => 0) (2 * m * p + r) (2 + q) = r - (m - 1)) := by
  intro env π q a₀ a₂
  have hne01 : q ≠ 1 + q := by simp
  have hne02 : q ≠ 2 + q := by simp
  have hne12 : 1 + q ≠ 2 + q := rot_ne (by decide : (1 : Fin 3) ≠ 2) q
  have hS1 := (periodicAlt_isServed_iff (p := p) hm le_rfl (by omega) (1 + q)).mpr
    (Or.inl ⟨rfl, rfl⟩)
  have hS_q : ∀ {r}, 1 ≤ r → r ≤ 2 * m → (r = 2 ∨ r = m + 1) →
      IsServed env π (2 * m * p + r) q := fun h1 h2 h =>
    (periodicAlt_isServed_iff hm h1 h2 q).mpr (Or.inr (Or.inl ⟨rfl, h⟩))
  have hS_2 : ∀ {r}, 1 ≤ r → r ≤ 2 * m → (r = 3 ∨ r = m) →
      IsServed env π (2 * m * p + r) (2 + q) := fun h1 h2 h =>
    (periodicAlt_isServed_iff hm h1 h2 (2 + q)).mpr (Or.inr (Or.inr ⟨rfl, h⟩))
  have hns0 : ∀ s, 1 ≤ s → s ≤ 2 * m → s ≠ 2 → s ≠ m + 1 →
      ¬ IsServed env π (2 * m * p + s) q := fun s h1 h2 hs2 hsm1 h =>
    (periodicAlt_isServed_iff hm h1 h2 _).mp h |>.elim (fun x => hne01 x.1)
      (fun y => y.elim (fun x => by have := x.2; omega) (fun x => hne02 x.1))
  have hns1 : ∀ s, 2 ≤ s → s ≤ 2 * m → ¬ IsServed env π (2 * m * p + s) (1 + q) :=
    fun s h1 h2 h => (periodicAlt_isServed_iff hm (by omega) h2 _).mp h |>.elim
      (fun x => by omega) (fun y => y.elim (fun x => hne01 x.1.symm) (fun x => hne12 x.1))
  have hns2 : ∀ s, 1 ≤ s → s ≤ 2 * m → s ≠ 3 → s ≠ m →
      ¬ IsServed env π (2 * m * p + s) (2 + q) := fun s h1 h2 hs3 hsm h =>
    (periodicAlt_isServed_iff hm h1 h2 _).mp h |>.elim (fun x => hne12 x.1.symm)
      (fun y => y.elim (fun x => hne02 x.1.symm) (fun x => by have := x.2; omega))
  refine ⟨age_succ_of_not_isServed _ (hns0 1 le_rfl (by omega) (by decide) (by omega)),
    fun r hr1 hr2 => age_phase_from π (by omega) hr1 q (hS_q (by omega) (by omega) (Or.inl rfl))
      fun s h1 h2 => hns0 s (by omega) (by omega) (by omega) (by omega),
    fun r hr1 hr2 => (age_phase_from π (by omega) hr1 q (hS_q (by omega) (by omega) (Or.inr rfl))
      fun s h1 h2 => hns0 s (by omega) (by omega) (by omega) (by omega)).trans (by omega),
    fun r hr1 hr2 => age_phase_from π le_rfl hr1 (1 + q) hS1
      fun s h1 h2 => hns1 s (by omega) (by omega),
    age_add_of_unserved _ (2 * m * p) 1 (2 + q)
      fun s h1 h2 => hns2 s h1 (by omega) (by omega) (by omega),
    age_add_of_unserved _ (2 * m * p) 2 (2 + q)
      fun s h1 h2 => hns2 s h1 (by omega) (by omega) (by omega),
    fun r hr1 hr2 => age_phase_from π (by omega) hr1 (2 + q)
      (hS_2 (by omega) (by omega) (Or.inl rfl))
      fun s h1 h2 => hns2 s (by omega) (by omega) (by omega) (by omega),
    fun r hr1 hr2 => age_phase_from π (by omega) hr1 (2 + q)
      (hS_2 (by omega) (by omega) (Or.inr rfl))
      fun s h1 h2 => hns2 s (by omega) (by omega) (by omega) (by omega)⟩

private lemma periodicAlt_phase_sum {m p : ℕ} (hm : 4 ≤ m) :
    let env := simThreeUserPeriodicEnv m
    let π := simThreeUserPeriodicAlt m
    let q := phaseRot p
    let a₀ := age env π (fun _ => 0) (2 * m * p) q
    let a₂ := age env π (fun _ => 0) (2 * m * p) (2 + q)
    (∑ t ∈ Finset.Icc (2 * m * p + 1) (2 * m * (p + 1)), ∑ u : Fin 3,
      (age env π (fun _ => 0) t u : ℝ)) =
      (a₀ : ℝ) + 2 * (a₂ : ℝ) + 4 * (m : ℝ) ^ 2 + 8 := by
  intro env π q a₀ a₂
  have h := periodicAlt_phase_ages (p := p) hm
  rw [periodic_phase_sum hm]
  have hsum0 : ∑ r ∈ Finset.Icc 1 (2 * m),
      (age env π (fun _ => 0) (2 * m * p + r) q : ℝ) = (a₀ : ℝ) + (m : ℝ) ^ 2 + 1 := by
    rw [sum_Icc_split _ (a := 1) (b := 1) (c := 2 * m) (by omega) (by omega),
      sum_Icc_split _ (a := 2) (b := m) (c := 2 * m) (by omega) (by omega),
      Finset.Icc_self, Finset.sum_singleton, h.1, sum_Icc_sub_congr (by omega : 1 ≤ m) rfl h.2.1,
      sum_Icc_sub_congr (by omega : m ≤ 2 * m) rfl h.2.2.1, show 2 * m - m = m by omega,
      Nat.cast_sub (by omega : 1 ≤ m)]
    push_cast; ring
  have hsum1 : ∑ r ∈ Finset.Icc 1 (2 * m),
      (age env π (fun _ => 0) (2 * m * p + r) (1 + q) : ℝ) = 2 * (m : ℝ) ^ 2 + (m : ℝ) := by
    have hc : ∑ r ∈ Finset.Icc 1 (2 * m), (age env π (fun _ => 0) (2 * m * p + r) (1 + q) : ℝ) =
        ∑ r ∈ Finset.Icc 1 (2 * m), (r : ℝ) :=
      Finset.sum_congr rfl fun r hr => by rw [Finset.mem_Icc] at hr; rw [h.2.2.2.1 r hr.1 hr.2]
    rw [hc, sum_Icc_one_real]; push_cast; ring
  have hsum2 : ∑ r ∈ Finset.Icc 1 (2 * m),
      (age env π (fun _ => 0) (2 * m * p + r) (2 + q) : ℝ) =
      2 * (a₂ : ℝ) + (m : ℝ) ^ 2 - (m : ℝ) + 7 := by
    rw [sum_Icc_split _ (a := 1) (b := 1) (c := 2 * m) (by omega) (by omega),
      sum_Icc_split _ (a := 2) (b := 2) (c := 2 * m) (by omega) (by omega),
      sum_Icc_split _ (a := 3) (b := m - 1) (c := 2 * m) (by omega) (by omega),
      show m - 1 + 1 = m by omega, Finset.Icc_self, Finset.sum_singleton, Finset.Icc_self,
      Finset.sum_singleton, h.2.2.2.2.1, h.2.2.2.2.2.1,
      sum_Icc_sub_congr (by omega : 2 ≤ m - 1) rfl h.2.2.2.2.2.2.1,
      sum_Icc_sub_congr (by omega : m - 1 ≤ 2 * m) (by omega) h.2.2.2.2.2.2.2,
      show m - 1 - 2 = m - 3 by omega, show 2 * m - (m - 1) = m + 1 by omega,
      Nat.cast_sub (by omega : 3 ≤ m)]
    push_cast; ring
  rw [hsum0, hsum1, hsum2]; ring

private lemma periodicAlt_boundary {m p : ℕ} (hm : 4 ≤ m) (hp : 1 ≤ p) :
    let env := simThreeUserPeriodicEnv m
    let π := simThreeUserPeriodicAlt m
    let q := phaseRot p
    age env π (fun _ => 0) (2 * m * p) q = 2 * m ∧
    age env π (fun _ => 0) (2 * m * p) (1 + q) = m + 1 ∧
    age env π (fun _ => 0) (2 * m * p) (2 + q) = m := by
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  dsimp only; have h := periodicAlt_phase_ages (p := k) hm
  rw [hk, show 2 * m * (k + 1) = 2 * m * k + 2 * m by ring,
    rot_succ_2 k, rot_succ_1 k, rot_succ_0 k]
  refine ⟨h.2.2.2.1 (2 * m) (by omega) le_rfl,
    by rw [h.2.2.2.2.2.2.2 (2 * m) (by omega) le_rfl]; omega,
    by rw [h.2.2.1 (2 * m) (by omega) le_rfl]; omega⟩

private lemma periodic_phases_totalAoI {m P c₀ cₛ : ℕ} (hm : 4 ≤ m) (hP : 1 ≤ P)
    (π : Schedule 3)
    (h0 : (∑ t ∈ Finset.Icc 1 (2 * m), ∑ u : Fin 3,
      (age (simThreeUserPeriodicEnv m) π (fun _ => 0) t u : ℝ)) = (c₀ : ℝ))
    (hs : ∀ p : ℕ, 1 ≤ p →
      (∑ t ∈ Finset.Icc (2 * m * p + 1) (2 * m * (p + 1)), ∑ u : Fin 3,
        (age (simThreeUserPeriodicEnv m) π (fun _ => 0) t u : ℝ)) = (cₛ : ℝ)) :
    totalAoI (simThreeUserPeriodicEnv m) π (fun _ => 0) (P * (2 * m)) =
      c₀ + (P - 1) * cₛ := by
  rw [totalAoI_def]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hP
  induction j with
  | zero =>
    simp only [Nat.add_zero, Nat.one_mul, Nat.sub_self, Nat.zero_mul]
    exact @Nat.cast_injective ℝ _ _ _ _ (by simpa [Nat.cast_sum] using h0)
  | succ i ih =>
    have hsplit := sum_Icc_split
      (fun t => ∑ u : Fin 3, age (simThreeUserPeriodicEnv m) π (fun _ => 0) t u)
      (a := 1) (b := (1 + i) * (2 * m)) (c := (1 + (i + 1)) * (2 * m)) (by omega) (by nlinarith)
    have hperR := hs (1 + i) (by omega)
    rw [show 2 * m * (1 + i) + 1 = (1 + i) * (2 * m) + 1 by ring,
      show 2 * m * ((1 + i) + 1) = (1 + (i + 1)) * (2 * m) by ring] at hperR
    have hper : ∑ t ∈ Finset.Icc ((1 + i) * (2 * m) + 1) ((1 + (i + 1)) * (2 * m)),
        ∑ u : Fin 3, age (simThreeUserPeriodicEnv m) π (fun _ => 0) t u = cₛ :=
      @Nat.cast_injective ℝ _ _ _ _ (by simpa [Nat.cast_sum] using hperR)
    rw [hsplit, ih (by omega), hper, show 1 + (i + 1) - 1 = (1 + i - 1) + 1 by omega,
      Nat.add_mul, Nat.one_mul, Nat.add_assoc]

/-- Exact full-horizon total AoI cost of `simThreeUserPeriodicMA m` over $R \ge 1$ periods of
length $6m$ ($m \ge 4$) starting from `initAge = 0`. -/
theorem simThreeUserPeriodicMA_totalAoI {m R : ℕ} (hm : 4 ≤ m) (hR : 1 ≤ R) :
    totalAoI (simThreeUserPeriodicEnv m) (simThreeUserPeriodicMA m) (fun _ => 0)
        (R * (6 * m)) =
      (5 * m ^ 2 - 3 * m + 7) + (3 * R - 1) * (9 * m ^ 2 - 5 * m + 7) := by
  rw [show R * (6 * m) = (3 * R) * (2 * m) by ring]
  refine periodic_phases_totalAoI hm (by omega) (simThreeUserPeriodicMA m) ?_ ?_
  · have h0 := periodicMA_phase_sum (p := 0) hm
    simp only [zero_add, Nat.mul_one, age_zero, Nat.cast_zero, mul_zero] at h0
    rw [h0]; push_cast; rw [Nat.cast_sub (by nlinarith : 3 * m ≤ 5 * m ^ 2)]; push_cast; ring
  · intro p hp
    have hk := periodicMA_phase_sum (p := p) hm
    have hb := periodicMA_boundary hm hp; dsimp only at hk hb
    rw [hb.2.1, hb.2.2] at hk; rw [hk]; push_cast
    rw [Nat.cast_sub (by nlinarith : 5 * m ≤ 9 * m ^ 2), Nat.cast_sub (by omega : 2 ≤ 2 * m)]
    push_cast; ring

/-- Exact full-horizon total AoI cost of `simThreeUserPeriodicAlt m` over $R \ge 1$ periods of
length $6m$ ($m \ge 4$) starting from `initAge = 0`. -/
theorem simThreeUserPeriodicAlt_totalAoI {m R : ℕ} (hm : 4 ≤ m) (hR : 1 ≤ R) :
    totalAoI (simThreeUserPeriodicEnv m) (simThreeUserPeriodicAlt m) (fun _ => 0)
        (R * (6 * m)) =
      (4 * m ^ 2 + 8) + (3 * R - 1) * (4 * m ^ 2 + 4 * m + 8) := by
  rw [show R * (6 * m) = (3 * R) * (2 * m) by ring]
  refine periodic_phases_totalAoI hm (by omega) (simThreeUserPeriodicAlt m) ?_ ?_
  · have h0 := periodicAlt_phase_sum (p := 0) hm
    simp only [zero_add, Nat.mul_one, age_zero, Nat.cast_zero, mul_zero] at h0
    rw [h0]; push_cast; ring
  · intro p hp
    have hk := periodicAlt_phase_sum (p := p) hm
    have hb := periodicAlt_boundary hm hp; dsimp only at hk hb
    rw [hb.1, hb.2.2] at hk; rw [hk]; push_cast; ring

/-- Full-horizon Section IV-B tightness bounds ($m \ge 4$, $R \ge 1$):
the total AoI ratio of `simThreeUserPeriodicMA m` to `simThreeUserPeriodicAlt m` is at most
$\frac{9}{4} \le \frac{8}{3}$ and within $\frac{2}{R} + \frac{5}{m}$ of $\frac{9}{4}$. -/
theorem simThreeUserPeriodic_cost_ratio_bounds {m R : ℕ} (hm : 4 ≤ m) (hR : 1 ≤ R) :
    0 < totalAoIReal (simThreeUserPeriodicEnv m) (simThreeUserPeriodicAlt m)
          (fun _ => 0) (R * (6 * m)) ∧
      totalAoIReal (simThreeUserPeriodicEnv m) (simThreeUserPeriodicMA m)
          (fun _ => 0) (R * (6 * m)) /
        totalAoIReal (simThreeUserPeriodicEnv m) (simThreeUserPeriodicAlt m)
          (fun _ => 0) (R * (6 * m)) ≤ 9 / 4 ∧
      (9 / 4 : ℝ) ≤ 8 / 3 ∧
      (9 / 4 : ℝ) - totalAoIReal (simThreeUserPeriodicEnv m) (simThreeUserPeriodicMA m)
            (fun _ => 0) (R * (6 * m)) /
          totalAoIReal (simThreeUserPeriodicEnv m) (simThreeUserPeriodicAlt m)
            (fun _ => 0) (R * (6 * m)) ≤ 2 / (R : ℝ) + 5 / (m : ℝ) := by
  rw [totalAoIReal_def, totalAoIReal_def,
    simThreeUserPeriodicMA_totalAoI hm hR, simThreeUserPeriodicAlt_totalAoI hm hR]
  have hmR : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hRR : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  set m' : ℝ := (m : ℝ); set R' : ℝ := (R : ℝ)
  set ma : ℝ := (5 * m' ^ 2 - 3 * m' + 7) + (3 * R' - 1) * (9 * m' ^ 2 - 5 * m' + 7)
  set alt : ℝ := (4 * m' ^ 2 + 8) + (3 * R' - 1) * (4 * m' ^ 2 + 4 * m' + 8)
  have hcastMA : (((5 * m ^ 2 - 3 * m + 7) + (3 * R - 1) * (9 * m ^ 2 - 5 * m + 7) : ℕ) : ℝ) =
      ma := by
    push_cast; rw [Nat.cast_sub (by nlinarith : 3 * m ≤ 5 * m ^ 2),
      Nat.cast_sub (by omega : 1 ≤ 3 * R), Nat.cast_sub (by nlinarith : 5 * m ≤ 9 * m ^ 2)]
    dsimp [ma, m', R']; push_cast; ring
  have hcastAlt : (((4 * m ^ 2 + 8) + (3 * R - 1) * (4 * m ^ 2 + 4 * m + 8) : ℕ) : ℝ) = alt := by
    push_cast; rw [Nat.cast_sub (by omega : 1 ≤ 3 * R)]; dsimp [alt, m', R']; push_cast; ring
  rw [hcastMA, hcastAlt]
  have haltPos : 0 < alt := by dsimp [alt]; nlinarith
  refine ⟨haltPos, ?_, by norm_num, ?_⟩
  · rw [div_le_iff₀ haltPos]
    have hnn : 0 ≤ 9 * alt - 4 * ma := by
      rw [show 9 * alt - 4 * ma = (16 * m' ^ 2 + 12 * m' + 44) +
          (3 * R' - 1) * (56 * m' + 44) by dsimp [alt, ma]; ring]
      nlinarith
    linarith
  · rw [div_add_div _ _ (ne_of_gt (by linarith : 0 < R')) (ne_of_gt (by linarith : 0 < m')),
      div_sub_div _ _ (by norm_num) (ne_of_gt haltPos),
      div_le_div_iff₀ (by positivity) (mul_pos (by linarith : 0 < R') (by linarith : 0 < m'))]
    set r : ℝ := R' - 1; set d : ℝ := m' - 4
    have hr0 : 0 ≤ r := by dsimp [r]; linarith
    have hd0 : 0 ≤ d := by dsimp [d]; linarith
    have hnn : 0 ≤ 4 * (2 * m' + 5 * R') * alt - (9 * alt - 4 * ma) * (R' * m') := by
      rw [show 4 * (2 * m' + 5 * R') * alt - (9 * alt - 4 * ma) * (R' * m') =
          80 * d ^ 3 * r + 80 * d ^ 3 + 72 * d ^ 2 * r ^ 2 + 1244 * d ^ 2 * r + 1140 * d ^ 2 +
            684 * d * r ^ 2 + 6440 * d * r + 5500 * d + 2064 * r ^ 2 + 11936 * r + 9360 by
          dsimp [alt, ma, r, d]; ring]
      positivity
    linarith

end

end Papers.arxiv_2109_12353
