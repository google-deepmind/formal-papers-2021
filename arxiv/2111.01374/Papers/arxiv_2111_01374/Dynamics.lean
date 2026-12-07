module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghavendra Bhat, "A Game of Primes",
   arXiv:2111.01374 (v5), https://arxiv.org/abs/2111.01374. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_01374.Defs
public import Mathlib.Data.Set.Card

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamical Axioms and General Theorems for the Game of Primes

This module formalizes Sections 3 and 4 (Theorems 4.1–4.3) of Raghavendra N. Bhat's
"A Game of Primes" (`arXiv:2111.01374v5`), together with a bitmask transition bridge for
fast kernel evaluation on finite grids:

- **Axiom 3.1**: Eventual periodicity of every GOPM trajectory within at most $2^{n^2}$ steps,
  minimal cycle period `GopmGrid.cyclePeriod`, preperiod `GopmGrid.cyclePreperiod`, and active
  cycle length `GopmGrid.activeCycleLength`.
- **Axiom 3.2**: Necessary and sufficient condition for the game to start (`∃ c, 3 ≤
  G.primeNeighborCount c`).
- **Theorem 4.1**: Every state has at most two predecessors among all occurred states
  `G.occurredStates`.
- **Theorem 4.2**: If some cell has at least `4` prime neighbors, that cell alternates every
  day and the cycle length is even and at least `2`.
- **Theorem 4.3**: Every corner cell with at least one prime neighbor is immortal.
- **Bitmask simulation**: Fast `ℕ`-bitmask transition `gridStepMask` / `gridStateMask` proven
  equivalent to `G.step` / `G.state`.

## Source correspondence

- `main.tex`, Section 3 (`Axioms`, lines 153–158) and
  Section 4 (`Theorems`, lines 159–261).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_01374

/-! ### Section 3: Axiom 3.1 (Eventual Periodicity and Minimal Cycle Length) -/

/-- A GOPM trajectory `G.state` is eventually periodic from day `t₀` with positive period `p`
if `G.state (t + p) = G.state t` for all `t ≥ t₀` (Section 3, Axiom 3.1). -/
def GopmGrid.IsEventuallyPeriodicFrom (G : GopmGrid) (t₀ p : ℕ) : Prop :=
  0 < p ∧ ∀ t, t₀ ≤ t → G.state (t + p) = G.state t

lemma GopmGrid.isEventuallyPeriodicFrom_def (G : GopmGrid) (t₀ p : ℕ) :
    G.IsEventuallyPeriodicFrom t₀ p = (0 < p ∧ ∀ t, t₀ ≤ t → G.state (t + p) = G.state t) := by
  unfold GopmGrid.IsEventuallyPeriodicFrom; rfl

@[simp]
lemma GopmGrid.isEventuallyPeriodicFrom_iff (G : GopmGrid) (t₀ p : ℕ) :
    G.IsEventuallyPeriodicFrom t₀ p ↔ 0 < p ∧ ∀ t, t₀ ≤ t → G.state (t + p) = G.state t := by
  rw [GopmGrid.isEventuallyPeriodicFrom_def]

lemma GopmGrid.IsEventuallyPeriodicFrom.of_state_eq {G : GopmGrid} {t₀ p : ℕ}
    (hp : 0 < p) (heq : G.state (t₀ + p) = G.state t₀) :
    G.IsEventuallyPeriodicFrom t₀ p := by
  rw [GopmGrid.isEventuallyPeriodicFrom_iff]
  refine ⟨hp, fun t ht ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero => simpa using heq
  | succ d ih =>
    have h1 : t₀ + (d + 1) + p = (t₀ + d + p) + 1 := by omega
    have h2 : t₀ + (d + 1) = (t₀ + d) + 1 := by omega
    rw [h1, h2, G.state_succ, G.state_succ, ih (Nat.le_add_right t₀ d)]

lemma GopmGrid.IsEventuallyPeriodicFrom.state_add_mul {G : GopmGrid} {t₀ p : ℕ}
    (h : G.IsEventuallyPeriodicFrom t₀ p) (k t : ℕ) (ht : t₀ ≤ t) :
    G.state (t + k * p) = G.state t := by
  rw [GopmGrid.isEventuallyPeriodicFrom_iff] at h
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : t + (k + 1) * p = (t + k * p) + p := by ring
    rw [h1, h.2 (t + k * p) (by omega), ih]

/-- A GOPM trajectory `G.state` has a periodic tail of positive period `p` if it is eventually
periodic from some day `t₀` (Section 3, Axiom 3.1). -/
def GopmGrid.HasPeriodicTail (G : GopmGrid) (p : ℕ) : Prop :=
  0 < p ∧ ∃ t₀, ∀ t, t₀ ≤ t → G.state (t + p) = G.state t

lemma GopmGrid.hasPeriodicTail_def (G : GopmGrid) (p : ℕ) :
    G.HasPeriodicTail p = (0 < p ∧ ∃ t₀, ∀ t, t₀ ≤ t → G.state (t + p) = G.state t) := by
  unfold GopmGrid.HasPeriodicTail; rfl

@[simp]
lemma GopmGrid.hasPeriodicTail_iff (G : GopmGrid) (p : ℕ) :
    G.HasPeriodicTail p ↔ 0 < p ∧ ∃ t₀, ∀ t, t₀ ≤ t → G.state (t + p) = G.state t := by
  rw [GopmGrid.hasPeriodicTail_def]

lemma GopmGrid.HasPeriodicTail.of_state_eq {G : GopmGrid} {t₁ t₂ : ℕ}
    (hlt : t₁ < t₂) (heq : G.state t₁ = G.state t₂) :
    G.HasPeriodicTail (t₂ - t₁) := by
  have hp : 0 < t₂ - t₁ := by omega
  have heq' : G.state (t₁ + (t₂ - t₁)) = G.state t₁ := by
    have hadd : t₁ + (t₂ - t₁) = t₂ := by omega
    rw [hadd, heq]
  rcases GopmGrid.IsEventuallyPeriodicFrom.of_state_eq hp heq' with ⟨_, htail⟩
  exact ⟨hp, t₁, htail⟩

/-- **Axiom 3.1 (Pigeonhole Bound)**: Within the first `2 ^ (G.dim * G.dim)` days, some grid
configuration must repeat (Section 3, Axiom 3.1). -/
theorem axiom_3_1_exists_repeat_le (G : GopmGrid) :
    ∃ t₁ t₂, t₁ < t₂ ∧ t₂ ≤ 2 ^ (G.dim * G.dim) ∧ G.state t₁ = G.state t₂ := by
  let f : Fin (2 ^ (G.dim * G.dim) + 1) → GridState G.dim := fun k ↦ G.state k.val
  have hnot_inj : ¬ Function.Injective f := by
    intro hinj
    have hle := Fintype.card_le_of_injective f hinj
    simp [Fintype.card_pi, Fintype.card_prod] at hle
  unfold Function.Injective at hnot_inj
  push Not at hnot_inj
  obtain ⟨i, j, heq, hne⟩ := hnot_inj
  have hval_ne : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · exact ⟨i.val, j.val, hlt, Nat.le_of_lt_succ j.isLt, heq⟩
  · exact ⟨j.val, i.val, hgt, Nat.le_of_lt_succ i.isLt, heq.symm⟩

/-- **Axiom 3.1**: Every GOPM grid trajectory eventually enters a repeating cycle of states
(Section 3, Axiom 3.1). -/
theorem axiom_3_1_exists_eventual_cycle (G : GopmGrid) :
    ∃ t₀ p : ℕ, G.IsEventuallyPeriodicFrom t₀ p := by
  obtain ⟨t₁, t₂, hlt, _, heq⟩ := axiom_3_1_exists_repeat_le G
  have hp : 0 < t₂ - t₁ := by omega
  have heq' : G.state (t₁ + (t₂ - t₁)) = G.state t₁ := by
    have hadd : t₁ + (t₂ - t₁) = t₂ := by omega
    rw [hadd, heq]
  exact ⟨t₁, t₂ - t₁, GopmGrid.IsEventuallyPeriodicFrom.of_state_eq hp heq'⟩

lemma exists_hasPeriodicTail (G : GopmGrid) : ∃ p, G.HasPeriodicTail p := by
  obtain ⟨t₀, p, hp⟩ := axiom_3_1_exists_eventual_cycle G
  rw [GopmGrid.isEventuallyPeriodicFrom_iff] at hp
  exact ⟨p, hp.1, t₀, hp.2⟩

/-- The minimal positive eventual period (cycle length) of the GOPM grid `G`
(Section 3, Axiom 3.1; Section 4, Theorem 4.2). -/
noncomputable def GopmGrid.cyclePeriod (G : GopmGrid) : ℕ :=
  @Nat.find G.HasPeriodicTail (Classical.decPred _) (exists_hasPeriodicTail G)

lemma GopmGrid.cyclePeriod_def (G : GopmGrid) :
    G.cyclePeriod =
      @Nat.find G.HasPeriodicTail (Classical.decPred _) (exists_hasPeriodicTail G) := by
  unfold GopmGrid.cyclePeriod; rfl

theorem GopmGrid.hasPeriodicTail_cyclePeriod (G : GopmGrid) :
    G.HasPeriodicTail G.cyclePeriod :=
  @Nat.find_spec G.HasPeriodicTail (Classical.decPred _) (exists_hasPeriodicTail G)

theorem GopmGrid.cyclePeriod_pos (G : GopmGrid) : 0 < G.cyclePeriod :=
  (G.hasPeriodicTail_cyclePeriod).1

theorem GopmGrid.cyclePeriod_le_of_hasPeriodicTail {G : GopmGrid} {p : ℕ}
    (hp : G.HasPeriodicTail p) : G.cyclePeriod ≤ p :=
  @Nat.find_min' G.HasPeriodicTail (Classical.decPred _) (exists_hasPeriodicTail G) p hp

theorem GopmGrid.cyclePeriod_dvd_of_hasPeriodicTail {G : GopmGrid} {p : ℕ}
    (hp : G.HasPeriodicTail p) : G.cyclePeriod ∣ p := by
  apply Nat.dvd_of_mod_eq_zero
  by_contra hmod
  set d := G.cyclePeriod
  set r := p % d
  have hr_pos : 0 < r := Nat.pos_of_ne_zero hmod
  have hr_lt : r < d := Nat.mod_lt p G.cyclePeriod_pos
  obtain ⟨hd_pos, t₁, ht₁⟩ := G.hasPeriodicTail_cyclePeriod
  obtain ⟨_, t₂, ht₂⟩ := hp
  have hd_evp : G.IsEventuallyPeriodicFrom t₁ d := ⟨hd_pos, ht₁⟩
  have htail_r : G.HasPeriodicTail r := by
    refine ⟨hr_pos, max t₁ t₂, fun t ht ↦ ?_⟩
    have ht_t₁ : t₁ ≤ t + r := by omega
    have ht_t₂ : t₂ ≤ t := by omega
    have hdiv : (t + r) + (p / d) * d = t + p := by
      have hdm := Nat.div_add_mod p d
      have hmul : (p / d) * d = d * (p / d) := Nat.mul_comm _ _
      omega
    calc
      G.state (t + r) = G.state ((t + r) + (p / d) * d) :=
        (hd_evp.state_add_mul (p / d) (t + r) ht_t₁).symm
      _ = G.state (t + p) := by rw [hdiv]
      _ = G.state t := ht₂ t ht_t₂
  have hle : d ≤ r := G.cyclePeriod_le_of_hasPeriodicTail htail_r
  omega

theorem GopmGrid.cyclePeriod_eq_of_first_repeat {G : GopmGrid} {t₀ t₁ : ℕ}
    (hlt : t₀ < t₁) (heq : G.state t₀ = G.state t₁)
    (hmin : ∀ k, 1 ≤ k → k < t₁ - t₀ → G.state (t₀ + k) ≠ G.state t₀) :
    G.cyclePeriod = t₁ - t₀ := by
  have hp : G.HasPeriodicTail (t₁ - t₀) := GopmGrid.HasPeriodicTail.of_state_eq hlt heq
  have hle : G.cyclePeriod ≤ t₁ - t₀ := G.cyclePeriod_le_of_hasPeriodicTail hp
  by_contra hne
  have hlt_per : G.cyclePeriod < t₁ - t₀ := lt_of_le_of_ne hle hne
  have hd_pos : 1 ≤ G.cyclePeriod := G.cyclePeriod_pos
  obtain ⟨_, T, hT⟩ := G.hasPeriodicTail_cyclePeriod
  have hevp : G.IsEventuallyPeriodicFrom t₀ (t₁ - t₀) := by
    refine ⟨by omega, ?_⟩
    have heq' : G.state (t₀ + (t₁ - t₀)) = G.state t₀ := by
      have hadd : t₀ + (t₁ - t₀) = t₁ := by omega
      rw [hadd, heq]
    exact (GopmGrid.IsEventuallyPeriodicFrom.of_state_eq (by omega) heq').2
  have hT_le : T ≤ t₀ + T * (t₁ - t₀) := by
    have h1 : T * 1 ≤ T * (t₁ - t₀) := Nat.mul_le_mul_left T (by omega)
    omega
  have hstep_eq : G.state (t₀ + G.cyclePeriod) = G.state t₀ := by
    calc
      G.state (t₀ + G.cyclePeriod)
          = G.state ((t₀ + G.cyclePeriod) + T * (t₁ - t₀)) :=
            (hevp.state_add_mul T (t₀ + G.cyclePeriod) (by omega)).symm
      _ = G.state ((t₀ + T * (t₁ - t₀)) + G.cyclePeriod) := by
            congr 1; omega
      _ = G.state (t₀ + T * (t₁ - t₀)) := hT _ hT_le
      _ = G.state t₀ := hevp.state_add_mul T t₀ (le_refl t₀)
  exact hmin G.cyclePeriod hd_pos hlt_per hstep_eq

lemma exists_isEventuallyPeriodicFrom_cyclePeriod (G : GopmGrid) :
    ∃ t₀, G.IsEventuallyPeriodicFrom t₀ G.cyclePeriod := by
  obtain ⟨hp, t₀, ht₀⟩ := G.hasPeriodicTail_cyclePeriod
  exact ⟨t₀, hp, ht₀⟩

/-- The earliest day from which `G.state` repeats with period `G.cyclePeriod`
(Section 3, Axiom 3.1). -/
noncomputable def GopmGrid.cyclePreperiod (G : GopmGrid) : ℕ :=
  @Nat.find (fun t₀ ↦ G.IsEventuallyPeriodicFrom t₀ G.cyclePeriod)
    (Classical.decPred _) (exists_isEventuallyPeriodicFrom_cyclePeriod G)

lemma GopmGrid.cyclePreperiod_def (G : GopmGrid) :
    G.cyclePreperiod =
      @Nat.find (fun t₀ ↦ G.IsEventuallyPeriodicFrom t₀ G.cyclePeriod)
        (Classical.decPred _) (exists_isEventuallyPeriodicFrom_cyclePeriod G) := by
  unfold GopmGrid.cyclePreperiod; rfl

theorem GopmGrid.isEventuallyPeriodicFrom_cyclePreperiod (G : GopmGrid) :
    G.IsEventuallyPeriodicFrom G.cyclePreperiod G.cyclePeriod :=
  @Nat.find_spec (fun t₀ ↦ G.IsEventuallyPeriodicFrom t₀ G.cyclePeriod)
    (Classical.decPred _) (exists_isEventuallyPeriodicFrom_cyclePeriod G)

/-- Active cycle length of `G`: `0` when the game never starts (`G.state 1 = initialState G.dim`),
and `G.cyclePeriod` otherwise (Section 5). -/
noncomputable def GopmGrid.activeCycleLength (G : GopmGrid) : ℕ :=
  if G.state 1 = initialState G.dim then 0 else G.cyclePeriod

lemma GopmGrid.activeCycleLength_def (G : GopmGrid) :
    G.activeCycleLength = if G.state 1 = initialState G.dim then 0 else G.cyclePeriod := by
  unfold GopmGrid.activeCycleLength; rfl

@[simp]
lemma GopmGrid.activeCycleLength_eq_zero_iff (G : GopmGrid) :
    G.activeCycleLength = 0 ↔ G.state 1 = initialState G.dim := by
  rw [GopmGrid.activeCycleLength_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (Nat.ne_of_gt G.cyclePeriod_pos) h

lemma GopmGrid.activeCycleLength_eq_cyclePeriod_of_ne {G : GopmGrid}
    (h : G.state 1 ≠ initialState G.dim) :
    G.activeCycleLength = G.cyclePeriod := by
  rw [GopmGrid.activeCycleLength_def]
  exact ite_eq_right_iff.mpr fun h1 ↦ False.elim (h h1)

/-! ### Section 3: Axiom 3.2 (Condition for Game Start) -/

/-- **Axiom 3.2 (Day 1 Formulation)**: The game starts on day `1`
(`G.state 1 ≠ initialState G.dim`) if and only if at least one cell in `G` has at least three
prime neighbors (Section 3, Axiom 3.2). -/
theorem axiom_3_2_game_starts_iff (G : GopmGrid) :
    G.state 1 ≠ initialState G.dim ↔ ∃ c, 3 ≤ G.primeNeighborCount c := by
  constructor
  · intro hne
    by_contra hno
    push Not at hno
    apply hne
    funext c
    rw [G.state_one_apply, initialState_apply, decide_eq_false_iff_not]
    exact not_le_of_gt (hno c)
  · rintro ⟨c, hc⟩ heq
    have h1 := congrFun heq c
    rw [G.state_one_apply, initialState_apply, decide_eq_false_iff_not] at h1
    exact h1 hc

/-- If every cell in `G` has fewer than three prime neighbors, then `G.state t` remains equal
to `initialState G.dim` for all days `t` (Section 3, Axiom 3.2). -/
theorem state_eq_initialState_of_forall_lt_three (G : GopmGrid)
    (h : ∀ c, G.primeNeighborCount c < 3) (t : ℕ) :
    G.state t = initialState G.dim := by
  have h1 : G.state 1 = initialState G.dim := by
    by_contra hne
    obtain ⟨c, hc⟩ := (axiom_3_2_game_starts_iff G).mp hne
    exact not_lt_of_ge hc (h c)
  induction t with
  | zero => exact G.state_zero
  | succ t ih =>
    rw [G.state_succ, ih, ← G.state_zero, ← G.state_succ, zero_add, G.state_zero]
    exact h1

/-- **Axiom 3.2**: At least one cell ever becomes excited during the game if and only if
at least one cell in `G` has at least three prime neighbors (Section 3, Axiom 3.2). -/
theorem axiom_3_2_exists_excited_iff (G : GopmGrid) :
    (∃ t, G.state t ≠ initialState G.dim) ↔ ∃ c, 3 ≤ G.primeNeighborCount c := by
  constructor
  · rintro ⟨t, ht⟩
    by_contra hno
    push Not at hno
    exact ht (state_eq_initialState_of_forall_lt_three G hno t)
  · rintro ⟨c, hc⟩
    exact ⟨1, (axiom_3_2_game_starts_iff G).mpr ⟨c, hc⟩⟩

theorem cyclePeriod_eq_one_of_state_one_eq (G : GopmGrid) (h : G.state 1 = initialState G.dim) :
    G.cyclePeriod = 1 := by
  have hp : G.HasPeriodicTail 1 := by
    have h01 : G.state (0 + 1) = G.state 0 := by
      rw [zero_add, h, G.state_zero]
    rcases GopmGrid.IsEventuallyPeriodicFrom.of_state_eq Nat.zero_lt_one h01 with ⟨_, htail⟩
    exact ⟨Nat.zero_lt_one, 0, htail⟩
  have hle : G.cyclePeriod ≤ 1 := G.cyclePeriod_le_of_hasPeriodicTail hp
  have hpos : 0 < G.cyclePeriod := G.cyclePeriod_pos
  omega

/-! ### Section 4: Theorem 4.1 (At Most Two Predecessors in Occurred States) -/

/-- The set of all grid states that actually occur along the trajectory `G.state`
(Section 4, Theorem 4.1). -/
def GopmGrid.occurredStates (G : GopmGrid) : Set (GridState G.dim) :=
  Set.range G.state

lemma GopmGrid.occurredStates_def (G : GopmGrid) :
    G.occurredStates = Set.range G.state := by
  unfold GopmGrid.occurredStates; rfl

@[simp]
lemma GopmGrid.mem_occurredStates_iff (G : GopmGrid) (s : GridState G.dim) :
    s ∈ G.occurredStates ↔ ∃ t, G.state t = s := by
  rw [GopmGrid.occurredStates_def, Set.mem_range]

theorem GopmGrid.occurredStates_finite (G : GopmGrid) : G.occurredStates.Finite :=
  Set.toFinite _

private lemma three_times_not_distinct_of_state_succ_eq (G : GopmGrid) (k : GridState G.dim) :
    ∀ v u w : ℕ, u ≤ v → v ≤ w →
      G.state (u + 1) = k → G.state (v + 1) = k → G.state (w + 1) = k →
      G.state u = G.state v ∨ G.state u = G.state w ∨ G.state v = G.state w := by
  intro v
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    intro u w huv hvw hu hv hw
    by_cases huv_eq : u = v
    · exact Or.inl (congrArg G.state huv_eq)
    by_cases hvw_eq : v = w
    · exact Or.inr (Or.inr (congrArg G.state hvw_eq))
    have huv_lt : u < v := lt_of_le_of_ne huv huv_eq
    have hvw_lt : v < w := lt_of_le_of_ne hvw hvw_eq
    have huw_le : u + 1 ≤ w := by omega
    obtain ⟨p, hp⟩ : ∃ p, p = (v + 1) - (u + 1) := ⟨_, rfl⟩
    have hp_pos : 0 < p := by omega
    have hrep : G.state ((u + 1) + p) = G.state (u + 1) := by
      have hadd : (u + 1) + p = v + 1 := by omega
      rw [hadd, hv, hu]
    have hevp : G.IsEventuallyPeriodicFrom (u + 1) p :=
      GopmGrid.IsEventuallyPeriodicFrom.of_state_eq hp_pos hrep
    obtain ⟨q, hq⟩ : ∃ q, q = (w - (u + 1)) / p := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, r = (w - (u + 1)) % p := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m, m = (u + 1) + r := ⟨_, rfl⟩
    have hw_eq : w = m + q * p := by
      have hdm := Nat.div_add_mod (w - (u + 1)) p
      have hmul : q * p = p * ((w - (u + 1)) / p) := by rw [hq, Nat.mul_comm]
      omega
    have hm_state : G.state w = G.state m := by
      rw [hw_eq]
      exact hevp.state_add_mul q m (by omega)
    have hr_lt : r < p := hr ▸ Nat.mod_lt (w - (u + 1)) hp_pos
    have hm_le_v : m ≤ v := by omega
    by_cases hmv_eq : m = v
    · right; right
      rw [hm_state, hmv_eq]
    · have hmv_lt : m < v := lt_of_le_of_ne hm_le_v hmv_eq
      have hm_succ : G.state (m + 1) = k := by
        rw [G.state_succ, ← hm_state, ← G.state_succ, hw]
      rcases ih m hmv_lt u v (by omega) hm_le_v hu hm_succ hv with h1 | h2 | h3
      · rw [← hm_state] at h1
        exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · rw [← hm_state] at h3
        exact Or.inr (Or.inr h3.symm)

/-- **Theorem 4.1 (Three-Predecessor Collision)**: Among occurred states `G.occurredStates`, no
three distinct states can transition to the same state `k` in one step (Section 4, Theorem 4.1). -/
theorem theorem_4_1_three_predecessors_not_distinct (G : GopmGrid)
    {a b c k : GridState G.dim}
    (ha : a ∈ G.occurredStates) (hb : b ∈ G.occurredStates) (hc : c ∈ G.occurredStates)
    (hsa : G.step a = k) (hsb : G.step b = k) (hsc : G.step c = k) :
    a = b ∨ a = c ∨ b = c := by
  obtain ⟨ta, rfl⟩ := (G.mem_occurredStates_iff a).mp ha
  obtain ⟨tb, rfl⟩ := (G.mem_occurredStates_iff b).mp hb
  obtain ⟨tc, rfl⟩ := (G.mem_occurredStates_iff c).mp hc
  rw [← G.state_succ] at hsa hsb hsc
  rcases le_total ta tb with hab | hba
  · rcases le_total tb tc with hbc | hcb
    · exact three_times_not_distinct_of_state_succ_eq G k tb ta tc hab hbc hsa hsb hsc
    · rcases le_total ta tc with hac | hca
      · rcases three_times_not_distinct_of_state_succ_eq G k tc ta tb hac hcb hsa hsc hsb with
          h1 | h2 | h3
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h2
        · exact Or.inr (Or.inr h3.symm)
      · rcases three_times_not_distinct_of_state_succ_eq G k ta tc tb hca hab hsc hsa hsb with
          h1 | h2 | h3
        · exact Or.inr (Or.inl h1.symm)
        · exact Or.inr (Or.inr h2.symm)
        · exact Or.inl h3
  · rcases le_total ta tc with hac | hca
    · rcases three_times_not_distinct_of_state_succ_eq G k ta tb tc hba hac hsb hsa hsc with
        h1 | h2 | h3
      · exact Or.inl h1.symm
      · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl h3)
    · rcases le_total tb tc with hbc | hcb
      · rcases three_times_not_distinct_of_state_succ_eq G k tc tb ta hbc hca hsb hsc hsa with
          h1 | h2 | h3
        · exact Or.inr (Or.inr h1)
        · exact Or.inl h2.symm
        · exact Or.inr (Or.inl h3.symm)
      · rcases three_times_not_distinct_of_state_succ_eq G k tb tc ta hcb hba hsc hsb hsa with
          h1 | h2 | h3
        · exact Or.inr (Or.inr h1.symm)
        · exact Or.inr (Or.inl h2.symm)
        · exact Or.inl h3.symm

/-- **Theorem 4.1 (Pair Cover)**: For every state `k`, all predecessors of `k` in
`G.occurredStates` lie in a two-element set `{a, b}` (Section 4, Theorem 4.1). -/
theorem theorem_4_1_predecessors_subset_pair (G : GopmGrid) (k : GridState G.dim) :
    ∃ a b : GridState G.dim, ∀ x ∈ G.occurredStates, G.step x = k → x = a ∨ x = b := by
  by_cases hempty : ∀ x ∈ G.occurredStates, G.step x ≠ k
  · exact ⟨initialState G.dim, initialState G.dim, fun x hx hxk ↦ False.elim (hempty x hx hxk)⟩
  · push Not at hempty
    obtain ⟨a, ha_occ, ha_step⟩ := hempty
    by_cases hall_a : ∀ x ∈ G.occurredStates, G.step x = k → x = a
    · exact ⟨a, a, fun x hx hxk ↦ Or.inl (hall_a x hx hxk)⟩
    · push Not at hall_a
      obtain ⟨b, hb_occ, hb_step, hba⟩ := hall_a
      refine ⟨a, b, fun x hx hxk ↦ ?_⟩
      rcases theorem_4_1_three_predecessors_not_distinct G ha_occ hb_occ hx ha_step hb_step hxk with
        hab | hax | hbx
      · exact False.elim (hba hab.symm)
      · exact Or.inl hax.symm
      · exact Or.inr hbx.symm

/-- **Theorem 4.1 (Cardinality Bound)**: In an already-run GOPM grid `G`, at most two occurred
states can transition to any given state `k` (Section 4, Theorem 4.1). -/
theorem theorem_4_1_predecessors_ncard_le_two (G : GopmGrid) (k : GridState G.dim) :
    ({x ∈ G.occurredStates | G.step x = k}).ncard ≤ 2 := by
  obtain ⟨a, b, hab⟩ := theorem_4_1_predecessors_subset_pair G k
  have hsub : {x ∈ G.occurredStates | G.step x = k} ⊆ ({a, b} : Set (GridState G.dim)) := by
    intro x hx
    rcases hab x hx.1 hx.2 with rfl | rfl <;> simp
  calc
    ({x ∈ G.occurredStates | G.step x = k}).ncard
        ≤ ({a, b} : Set (GridState G.dim)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = (insert a ({b} : Set (GridState G.dim))).ncard := rfl
    _ ≤ ({b} : Set (GridState G.dim)).ncard + 1 := Set.ncard_insert_le a {b}
    _ = 2 := by rw [Set.ncard_singleton]

/-! ### Section 4: Theorem 4.2 (Even Cycle Length from `≥ 4` Prime Neighbors) -/

/-- Any cell `c` with at least `4` prime neighbors alternates between dormant (`false`) on even
days and excited (`true`) on odd days (Section 4, proof of Theorem 4.2). -/
theorem cell_alternates_of_four_le_primeNeighborCount {G : GopmGrid}
    {c : Fin G.dim × Fin G.dim} (hc : 4 ≤ G.primeNeighborCount c) (t : ℕ) :
    G.state t c = decide (Odd t) := by
  induction t with
  | zero =>
    rw [G.state_zero, initialState_apply]
    decide
  | succ t ih =>
    have hen : 4 ≤ G.enablerCount (G.state t) c :=
      le_trans hc (G.primeNeighborCount_le_enablerCount (G.state t) c)
    rw [G.state_succ]
    by_cases hst : G.state t c = false
    · have hnot_odd : ¬ Odd t := by
        rw [ih, decide_eq_false_iff_not] at hst
        exact hst
      have hodd_succ : Odd (t + 1) := by
        rw [Nat.odd_iff] at hnot_odd ⊢
        omega
      rw [(G.step_dormant_iff hst).mpr (by omega), decide_eq_true hodd_succ]
    · have hst_true : G.state t c = true := Bool.eq_true_of_not_eq_false hst
      have hodd : Odd t := by
        rw [ih, decide_eq_true_eq] at hst_true
        exact hst_true
      have hnot_odd_succ : ¬ Odd (t + 1) := by
        rw [Nat.odd_iff] at hodd ⊢
        omega
      have hfalse : G.step (G.state t) c = false := by
        rw [Bool.eq_false_iff, ne_eq, G.step_excited_iff hst_true]
        omega
      rw [hfalse, decide_eq_false hnot_odd_succ]

/-- **Theorem 4.2 (Tail Period Parity)**: Every eventual period `p` of a GOPM grid possessing a
cell with at least `4` prime neighbors is even (Section 4, Theorem 4.2). -/
theorem theorem_4_2_even_period_of_four_le_primeNeighborCount {G : GopmGrid}
    (h : ∃ c, 4 ≤ G.primeNeighborCount c) {p : ℕ} (hp : G.HasPeriodicTail p) :
    Even p := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨_, t₀, ht₀⟩ := hp
  have heq := congrFun (ht₀ t₀ (le_refl t₀)) c
  rw [cell_alternates_of_four_le_primeNeighborCount hc (t₀ + p),
    cell_alternates_of_four_le_primeNeighborCount hc t₀, decide_eq_decide] at heq
  simp only [Nat.odd_iff] at heq
  rw [Nat.even_iff]
  omega

/-- **Theorem 4.2**: If a GOPM grid has at least one cell with four or more prime neighbors,
then `G.cyclePeriod` and `G.activeCycleLength` are even and `2 ≤ G.activeCycleLength`
(Section 4, Theorem 4.2). -/
theorem theorem_4_2_even_cycleLength (G : GopmGrid)
    (h : ∃ c, 4 ≤ G.primeNeighborCount c) :
    Even G.cyclePeriod ∧ Even G.activeCycleLength ∧ 2 ≤ G.activeCycleLength := by
  have heven : Even G.cyclePeriod :=
    theorem_4_2_even_period_of_four_le_primeNeighborCount h G.hasPeriodicTail_cyclePeriod
  obtain ⟨c, hc⟩ := h
  have hne : G.state 1 ≠ initialState G.dim :=
    (axiom_3_2_game_starts_iff G).mpr ⟨c, by omega⟩
  have hact : G.activeCycleLength = G.cyclePeriod :=
    G.activeCycleLength_eq_cyclePeriod_of_ne hne
  have hpos : 0 < G.cyclePeriod := G.cyclePeriod_pos
  have hge2 : 2 ≤ G.cyclePeriod := by
    rw [Nat.even_iff] at heven
    omega
  exact ⟨heven, hact ▸ heven, hact ▸ hge2⟩

/-! ### Section 4: Theorem 4.3 (Immortal Corner Elements) -/

private lemma two_le_dim_of_one_le_primeNeighborCount {G : GopmGrid}
    {c : Fin G.dim × Fin G.dim} (hp : 1 ≤ G.primeNeighborCount c) :
    2 ≤ G.dim := by
  by_contra hlt
  have hdim : G.dim = 0 ∨ G.dim = 1 := by omega
  rcases hdim with h0 | h1
  · exact Fin.elim0 (h0 ▸ c.1)
  · have hemp : mooreNeighbors G.dim c = ∅ := by
      ext q
      simp only [mem_mooreNeighbors_iff, Finset.notMem_empty, iff_false, not_and]
      intro hne
      exfalso
      apply hne
      apply Prod.ext <;> apply Fin.ext <;> have hq1 := q.1.isLt <;> have hq2 := q.2.isLt <;>
        have hc1 := c.1.isLt <;> have hc2 := c.2.isLt <;> omega
    have hle := G.primeNeighborCount_le_card_mooreNeighbors c
    rw [hemp, Finset.card_empty] at hle
    omega

/-- **Theorem 4.3**: If a corner cell `c` in a GOPM grid `G` has at least one prime neighbor,
then `c` is immortal (`G.IsImmortal c`) (Section 4, Theorem 4.3). -/
theorem theorem_4_3_corner_immortal (G : GopmGrid) {c : Fin G.dim × Fin G.dim}
    (hc : IsCornerCell G.dim c) (hp : 1 ≤ G.primeNeighborCount c) :
    G.IsImmortal c := by
  have hdim : 2 ≤ G.dim := two_le_dim_of_one_le_primeNeighborCount hp
  have hcard : (mooreNeighbors G.dim c).card = 3 := card_mooreNeighbors_of_isCornerCell hdim hc
  rw [G.isImmortal_def]
  intro t₀ t ht ht₀
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero => simpa using ht₀
  | succ d ih =>
    have hlow : 1 ≤ G.enablerCount (G.state (t₀ + d)) c :=
      le_trans hp (G.primeNeighborCount_le_enablerCount (G.state (t₀ + d)) c)
    have hhigh : G.enablerCount (G.state (t₀ + d)) c ≤ 3 := by
      rw [← hcard]
      exact G.enablerCount_le_card_mooreNeighbors (G.state (t₀ + d)) c
    have hsucc : t₀ + (d + 1) = (t₀ + d) + 1 := by omega
    rw [hsucc, G.state_succ, G.step_excited_iff (ih (Nat.le_add_right t₀ d))]
    exact ⟨hlow, hhigh⟩

/-! ### Computable Bitmask Simulation Bridge for Finite Grids -/

/-- Row-major flat bit index `r * n + c` of coordinates `(r, c)` in an `n × n` grid. -/
@[expose] def flatGridIndex (n r c : ℕ) : ℕ :=
  r * n + c

/-- Row-major list of all coordinate pairs `(r, c)` in `[0, n) × [0, n)`. -/
@[expose] def allCellsList (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun r ↦ (List.range n).map fun c ↦ (r, c)

/-- Packs a Boolean predicate `p` over a list `L` into a `ℕ` bitmask at bit positions `idx a`. -/
@[expose] def buildMask {α : Type*} (L : List α) (idx : α → ℕ) (p : α → Bool) : ℕ :=
  L.foldl (fun acc a ↦ if p a then acc ||| (1 <<< idx a) else acc) 0

/-- Direct 8-neighbor enabled-bit count around `(r, c)` in an `n × n` bitmask `enablers`. -/
@[expose] def maskNeighborCount (n enablers r c : ℕ) : ℕ :=
  (if 0 < r ∧ 0 < c then (enablers.testBit ((r - 1) * n + (c - 1))).toNat else 0) +
  (if 0 < r then (enablers.testBit ((r - 1) * n + c)).toNat else 0) +
  (if 0 < r ∧ c + 1 < n then (enablers.testBit ((r - 1) * n + (c + 1))).toNat else 0) +
  (if 0 < c then (enablers.testBit (r * n + (c - 1))).toNat else 0) +
  (if c + 1 < n then (enablers.testBit (r * n + (c + 1))).toNat else 0) +
  (if r + 1 < n ∧ 0 < c then (enablers.testBit ((r + 1) * n + (c - 1))).toNat else 0) +
  (if r + 1 < n then (enablers.testBit ((r + 1) * n + c)).toNat else 0) +
  (if r + 1 < n ∧ c + 1 < n then (enablers.testBit ((r + 1) * n + (c + 1))).toNat else 0)

/-- Precomputed `ℕ` bitmask of prime entries in `G`. -/
@[expose] def primeMask (G : GopmGrid) : ℕ :=
  buildMask (allCellsList G.dim) (fun rc ↦ rc.1 * G.dim + rc.2) fun rc ↦
    let v := G.start + G.gap * (rc.1 * G.dim + if Even rc.1 then rc.2 else G.dim - 1 - rc.2)
    decide v.Prime

/-- Direct 8-neighbor prime-bit count around `(r, c)` in `G` using `primeMask G`. -/
@[expose] def maskPrimeNeighborCount (G : GopmGrid) (r c : ℕ) : ℕ :=
  maskNeighborCount G.dim (primeMask G) r c

/-- Single-day `ℕ` bitmask transition step for dimension `n` and prime bitmask `pmask`. -/
@[expose] def gridStepMask (n pmask smask : ℕ) : ℕ :=
  let enablers := pmask ||| smask
  buildMask (allCellsList n) (fun rc ↦ rc.1 * n + rc.2) fun rc ↦
    let cnt := maskNeighborCount n enablers rc.1 rc.2
    if smask.testBit (rc.1 * n + rc.2) = false then
      decide (3 ≤ cnt)
    else
      decide (1 ≤ cnt ∧ cnt ≤ 3)

/-- Day-`t` `ℕ` bitmask of the GOPM grid `G`. -/
@[expose] def gridStateMask (G : GopmGrid) (t : ℕ) : ℕ :=
  (gridStepMask G.dim (primeMask G))^[t] 0

lemma gridStateMask_def (G : GopmGrid) (t : ℕ) :
    gridStateMask G t = (gridStepMask G.dim (primeMask G))^[t] 0 := rfl

lemma gridStateMask_succ (G : GopmGrid) (t : ℕ) :
    gridStateMask G (t + 1) = gridStepMask G.dim (primeMask G) (gridStateMask G t) := by
  simp [gridStateMask, Function.iterate_succ_apply']

/-- Decodes an `n × n` `ℕ` bitmask into a `GridState n`. -/
@[expose] def maskToGridState (n mask : ℕ) : GridState n :=
  fun c ↦ mask.testBit (c.1.val * n + c.2.val)

private lemma testBit_or_one_shiftLeft (acc k m : ℕ) :
    (acc ||| (1 <<< k)).testBit m = (acc.testBit m || decide (k = m)) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hkm : k ≤ m
  · simp only [hkm, decide_true, Bool.true_and]
    rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
    · simp
    · have hne : k ≠ m := Nat.ne_of_lt hlt
      have hsub : m - k ≠ 0 := by omega
      simp [hne, Nat.testBit_one_eq_true_iff_self_eq_zero, hsub]
  · have hne : k ≠ m := by omega
    simp [hkm, hne]

private lemma testBit_foldl_mask_of_mem {α : Type*} (L : List α)
    (idx : α → ℕ) (p : α → Bool) (hnodup : L.Nodup)
    (hinj : ∀ a ∈ L, ∀ b ∈ L, idx a = idx b → a = b) :
    ∀ (init : ℕ) (x : α), x ∈ L → init.testBit (idx x) = false →
      (L.foldl (fun acc a ↦ if p a then acc ||| (1 <<< idx a) else acc) init).testBit (idx x) =
        p x := by
  classical
  induction L with
  | nil => intro init x hx _; cases hx
  | cons a L' ih =>
    intro init x hx hinit
    rw [List.nodup_cons] at hnodup
    simp only [List.foldl_cons]
    have hinj' : ∀ u ∈ L', ∀ v ∈ L', idx u = idx v → u = v :=
      fun u hu v hv h ↦ hinj u (List.mem_cons_of_mem a hu) v (List.mem_cons_of_mem a hv) h
    by_cases hxL' : x ∈ L'
    · apply ih hnodup.2 hinj' _ x hxL'
      have hne_idx : idx a ≠ idx x := fun heq ↦
        hnodup.1 ((hinj a (List.mem_cons_self ..) x (List.mem_cons_of_mem a hxL') heq) ▸ hxL')
      split_ifs
      · rw [testBit_or_one_shiftLeft]
        simp [hinit, hne_idx]
      · exact hinit
    · have hxa : x = a := by
        rcases List.mem_cons.mp hx with rfl | hmem
        · rfl
        · exact False.elim (hxL' hmem)
      subst hxa
      have hpres : ∀ (M : List α) (acc : ℕ),
          (∀ b ∈ M, idx b ≠ idx x) →
          (M.foldl (fun acc b ↦ if p b then acc ||| (1 <<< idx b) else acc) acc).testBit (idx x) =
            acc.testBit (idx x) := by
        intro M
        induction M with
        | nil => intro acc _; rfl
        | cons b M' ihM =>
          intro acc hb
          simp only [List.foldl_cons]
          rw [ihM _ (fun c hc ↦ hb c (List.mem_cons_of_mem b hc))]
          have hne := hb b (List.mem_cons_self ..)
          split_ifs
          · rw [testBit_or_one_shiftLeft]
            simp [hne]
          · rfl
      rw [hpres L' _ (fun b hb heq ↦ hxL' ((hinj b (List.mem_cons_of_mem x hb) x
        (List.mem_cons_self ..) heq) ▸ hb))]
      split_ifs with hpx
      · rw [testBit_or_one_shiftLeft]
        simp [hpx]
      · have hpx' : p x = false := Bool.eq_false_of_not_eq_true hpx
        rw [hinit, hpx']

private lemma allCellsList_nodup (n : ℕ) : (allCellsList n).Nodup := by
  unfold allCellsList
  rw [List.nodup_flatMap]
  refine ⟨fun r _ ↦ (List.nodup_range).map (fun c₁ c₂ h ↦ (Prod.mk.inj h).2), ?_⟩
  refine (List.nodup_range).imp_of_mem fun _ _ hne p hp₁ hp₂ ↦ ?_
  simp only [List.mem_map] at hp₁ hp₂
  obtain ⟨c₁, _, rfl⟩ := hp₁
  obtain ⟨c₂, _, h2⟩ := hp₂
  exact hne (Prod.mk.inj h2).1.symm

private lemma mem_allCellsList_iff {n r c : ℕ} :
    (r, c) ∈ allCellsList n ↔ r < n ∧ c < n := by
  simp [allCellsList, List.mem_flatMap, List.mem_map, List.mem_range]

private lemma allCellsList_idx_inj {n : ℕ} :
    ∀ a ∈ allCellsList n, ∀ b ∈ allCellsList n, a.1 * n + a.2 = b.1 * n + b.2 → a = b := by
  intro a ha b hb h
  rw [mem_allCellsList_iff] at ha hb
  have hr : a.1 = b.1 := by
    have h1 := congrArg (· / n) h
    have hn : 0 < n := by omega
    rw [Nat.mul_comm a.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt ha.2, add_zero,
      Nat.mul_comm b.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt hb.2, add_zero] at h1
    exact h1
  have hc : a.2 = b.2 := by
    rw [hr] at h
    omega
  exact Prod.ext hr hc

private lemma testBit_primeMask (G : GopmGrid) (c : Fin G.dim × Fin G.dim) :
    (primeMask G).testBit (c.1.val * G.dim + c.2.val) = decide (G.val c).Prime := by
  unfold primeMask buildMask
  have hmem : (c.1.val, c.2.val) ∈ allCellsList G.dim :=
    mem_allCellsList_iff.mpr ⟨c.1.isLt, c.2.isLt⟩
  rw [testBit_foldl_mask_of_mem _ _ _ (allCellsList_nodup G.dim) allCellsList_idx_inj
    0 (c.1.val, c.2.val) hmem (by simp)]
  rw [G.val_def, snakeIndex_def]

private def dopt {α : Type*} (cond : Prop) [Decidable cond] (a : cond → α) : Option α :=
  if h : cond then some (a h) else none

private lemma some_eq_dopt_iff {α : Type*} (cond : Prop) [Decidable cond] (a : cond → α) (x : α) :
    some x = dopt cond a ↔ ∃ h : cond, a h = x := by
  unfold dopt
  split_ifs with hc <;> simp [hc, eq_comm]

private lemma length_filter_filterMap_dopt {α : Type*} (cond : Prop) [Decidable cond]
    (a : cond → α) (L : List (Option α)) (P : α → Bool) :
    (((dopt cond a :: L).filterMap id).filter P).length =
      (if h : cond then (P (a h)).toNat else 0) + ((L.filterMap id).filter P).length := by
  unfold dopt
  split_ifs with hc
  · cases hpa : P (a hc) <;> simp [hpa, Nat.add_comm]
  · simp

private lemma nodup_filterMap_dopt {α : Type*} (cond : Prop) [Decidable cond]
    (a : cond → α) {L : List (Option α)} (hL : (L.filterMap id).Nodup)
    (ha : ∀ h : cond, a h ∉ L.filterMap id) :
    ((dopt cond a :: L).filterMap id).Nodup := by
  unfold dopt
  split_ifs with hc
  · simp only [List.filterMap_cons, id_eq, List.nodup_cons]
    exact ⟨ha hc, hL⟩
  · simpa using hL

private def mooreOpts (n : ℕ) (c : Fin n × Fin n) : List (Option (Fin n × Fin n)) :=
  [ dopt (0 < c.1.val ∧ 0 < c.2.val) fun _ ↦
      (⟨c.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) c.1.isLt⟩,
       ⟨c.2.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) c.2.isLt⟩),
    dopt (0 < c.1.val) fun _ ↦
      (⟨c.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) c.1.isLt⟩, c.2),
    dopt (0 < c.1.val ∧ c.2.val + 1 < n) fun h ↦
      (⟨c.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) c.1.isLt⟩, ⟨c.2.val + 1, h.2⟩),
    dopt (0 < c.2.val) fun _ ↦
      (c.1, ⟨c.2.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) c.2.isLt⟩),
    dopt (c.2.val + 1 < n) fun h ↦
      (c.1, ⟨c.2.val + 1, h⟩),
    dopt (c.1.val + 1 < n ∧ 0 < c.2.val) fun h ↦
      (⟨c.1.val + 1, h.1⟩, ⟨c.2.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) c.2.isLt⟩),
    dopt (c.1.val + 1 < n) fun h ↦
      (⟨c.1.val + 1, h⟩, c.2),
    dopt (c.1.val + 1 < n ∧ c.2.val + 1 < n) fun h ↦
      (⟨c.1.val + 1, h.1⟩, ⟨c.2.val + 1, h.2⟩) ]

private def mooreList (n : ℕ) (c : Fin n × Fin n) : List (Fin n × Fin n) :=
  (mooreOpts n c).filterMap id

private lemma mem_mooreList_iff {n : ℕ} {c q : Fin n × Fin n} :
    q ∈ mooreList n c ↔ q ∈ mooreNeighbors n c := by
  simp only [mooreList, mooreOpts, List.mem_filterMap, id_eq, exists_eq_right,
    List.mem_cons, List.not_mem_nil, or_false, some_eq_dopt_iff, mem_mooreNeighbors_iff,
    Prod.ext_iff, Fin.ext_iff]
  have hc1 := c.1.isLt
  have hc2 := c.2.isLt
  have hq1 := q.1.isLt
  have hq2 := q.2.isLt
  constructor
  · intro hor
    rcases hor with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      refine ⟨fun heq ↦ ?_, by omega, by omega⟩ <;>
      have hq1_eq : q.1.val = c.1.val := congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq <;>
      have hq2_eq : q.2.val = c.2.val := congrArg (fun p : Fin n × Fin n ↦ p.2.val) heq <;>
      omega
  · rintro ⟨hne, hqr, hqc⟩
    have hqr' : q.1.val ≤ c.1.val + 1 ∧ c.1.val ≤ q.1.val + 1 := by omega
    have hqc' : q.2.val ≤ c.2.val + 1 ∧ c.2.val ≤ q.2.val + 1 := by omega
    rcases hqr' with ⟨hqr1, hqr2⟩
    rcases hqc' with ⟨hqc1, hqc2⟩
    clear hqr hqc
    have hne' : q.1.val ≠ c.1.val ∨ q.2.val ≠ c.2.val := by
      by_contra hboth
      push Not at hboth
      exact hne (Prod.ext (Fin.ext hboth.1) (Fin.ext hboth.2))
    rcases Nat.lt_trichotomy q.1.val c.1.val with h1 | h1 | h1 <;>
      rcases Nat.lt_trichotomy q.2.val c.2.val with h2 | h2 | h2
    · exact Or.inl ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega, h2.symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega⟩, by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h1.symm, by omega⟩)))
    · exact False.elim (by omega)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h1.symm, by omega⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨⟨by omega, by omega⟩, by omega, by omega⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by omega, by omega, h2.symm⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨⟨by omega, by omega⟩, by omega, by omega⟩))))))

private lemma mooreList_nodup (n : ℕ) (c : Fin n × Fin n) : (mooreList n c).Nodup := by
  unfold mooreList mooreOpts
  refine nodup_filterMap_dopt _ _ (nodup_filterMap_dopt _ _ (nodup_filterMap_dopt _ _
    (nodup_filterMap_dopt _ _ (nodup_filterMap_dopt _ _ (nodup_filterMap_dopt _ _
    (nodup_filterMap_dopt _ _ (nodup_filterMap_dopt _ _ (by simp)
    (by simp))
    fun _ h ↦ ?_) fun _ h ↦ ?_) fun _ h ↦ ?_) fun _ h ↦ ?_)
    fun _ h ↦ ?_) fun _ h ↦ ?_) fun _ h ↦ ?_ <;>
  · simp only [List.mem_filterMap, id_eq, exists_eq_right, List.mem_cons, List.not_mem_nil,
      or_false, some_eq_dopt_iff, Prod.ext_iff, Fin.ext_iff] at h
    omega

private lemma length_filter_mooreList (n enablers : ℕ) (c : Fin n × Fin n) :
    ((mooreList n c).filter fun q ↦ enablers.testBit (q.1.val * n + q.2.val)).length =
      maskNeighborCount n enablers c.1.val c.2.val := by
  unfold mooreList mooreOpts
  repeat rw [length_filter_filterMap_dopt]
  simp [maskNeighborCount, Nat.add_assoc]

theorem maskNeighborCount_eq_enablerCount (G : GopmGrid) (smask : ℕ)
    (c : Fin G.dim × Fin G.dim) :
    maskNeighborCount G.dim (primeMask G ||| smask) c.1.val c.2.val =
      G.enablerCount (maskToGridState G.dim smask) c := by
  have hset : G.enablerNeighbors (maskToGridState G.dim smask) c =
      ((mooreList G.dim c).filter fun q ↦
        (primeMask G ||| smask).testBit (q.1.val * G.dim + q.2.val)).toFinset := by
    ext q
    simp only [G.mem_enablerNeighbors_iff, List.mem_toFinset, List.mem_filter, mem_mooreList_iff,
      Nat.testBit_or, testBit_primeMask, maskToGridState, Bool.or_eq_true, decide_eq_true_eq]
  rw [G.enablerCount_def, hset,
    List.toFinset_card_of_nodup ((mooreList_nodup G.dim c).filter _),
    length_filter_mooreList]

theorem maskPrimeNeighborCount_eq_primeNeighborCount (G : GopmGrid)
    (c : Fin G.dim × Fin G.dim) :
    maskPrimeNeighborCount G c.1.val c.2.val = G.primeNeighborCount c := by
  have h0 : maskToGridState G.dim 0 = initialState G.dim := by
    funext q; simp [maskToGridState]
  have h := maskNeighborCount_eq_enablerCount G 0 c
  rw [Nat.or_zero, h0, G.enablerCount_initialState] at h
  exact h

theorem maskToGridState_gridStepMask (G : GopmGrid) (smask : ℕ) :
    maskToGridState G.dim (gridStepMask G.dim (primeMask G) smask) =
      G.step (maskToGridState G.dim smask) := by
  funext c
  rw [maskToGridState, gridStepMask, buildMask]
  have hmem : (c.1.val, c.2.val) ∈ allCellsList G.dim :=
    mem_allCellsList_iff.mpr ⟨c.1.isLt, c.2.isLt⟩
  rw [testBit_foldl_mask_of_mem _ _ _ (allCellsList_nodup G.dim) allCellsList_idx_inj
    0 (c.1.val, c.2.val) hmem (by simp)]
  rw [G.step_apply, maskNeighborCount_eq_enablerCount]
  rfl

theorem maskToGridState_gridStateMask (G : GopmGrid) (t : ℕ) :
    maskToGridState G.dim (gridStateMask G t) = G.state t := by
  induction t with
  | zero =>
    funext c
    simp [gridStateMask, maskToGridState]
  | succ t ih =>
    rw [gridStateMask, Function.iterate_succ_apply', ← gridStateMask,
      maskToGridState_gridStepMask, ih, ← G.state_succ]

private lemma testBit_buildMask_eq_false {α : Type*} (L : List α) (idx : α → ℕ)
    (p : α → Bool) (k : ℕ) (hk : ∀ a ∈ L, idx a ≠ k) :
    (buildMask L idx p).testBit k = false := by
  unfold buildMask
  have hfold : ∀ (M : List α) (init : ℕ),
      (∀ a ∈ M, idx a ≠ k) → init.testBit k = false →
      (M.foldl (fun acc a ↦ if p a then acc ||| (1 <<< idx a) else acc) init).testBit k =
        false := by
    intro M
    induction M with
    | nil => intro init _ hinit; exact hinit
    | cons a M' ih =>
      intro init ha hinit
      simp only [List.foldl_cons]
      apply ih _ (fun b hb ↦ ha b (List.mem_cons_of_mem a hb))
      have hne := ha a (List.mem_cons_self ..)
      split_ifs
      · rw [testBit_or_one_shiftLeft]
        simp [hinit, hne]
      · exact hinit
  exact hfold L 0 hk (by simp)

theorem state_eq_iff_gridStateMask_eq (G : GopmGrid) (t₁ t₂ : ℕ) :
    G.state t₁ = G.state t₂ ↔ gridStateMask G t₁ = gridStateMask G t₂ := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < G.dim * G.dim
    · have hn : 0 < G.dim := by
        by_contra h0
        have hdim0 : G.dim = 0 := by omega
        rw [hdim0] at hk
        simp at hk
      have hr : k / G.dim < G.dim := Nat.div_lt_of_lt_mul hk
      have hc : k % G.dim < G.dim := Nat.mod_lt k hn
      let cell : Fin G.dim × Fin G.dim := (⟨k / G.dim, hr⟩, ⟨k % G.dim, hc⟩)
      have hidx : cell.1.val * G.dim + cell.2.val = k := by
        change (k / G.dim) * G.dim + (k % G.dim) = k
        rw [Nat.mul_comm, Nat.div_add_mod]
      have hcell := congrFun h cell
      rw [← maskToGridState_gridStateMask G t₁, ← maskToGridState_gridStateMask G t₂] at hcell
      simp only [maskToGridState, hidx] at hcell
      exact hcell
    · have hzero : ∀ t, (gridStateMask G t).testBit k = false := by
        intro t
        cases t with
        | zero => simp [gridStateMask]
        | succ t =>
          rw [gridStateMask, Function.iterate_succ_apply', ← gridStateMask, gridStepMask]
          apply testBit_buildMask_eq_false
          intro p hp
          rw [mem_allCellsList_iff] at hp
          have hm : (p.1 + 1) * G.dim ≤ G.dim * G.dim := Nat.mul_le_mul_right G.dim hp.1
          have hlt_sq : p.1 * G.dim + p.2 < G.dim * G.dim := by linarith
          omega
      rw [hzero t₁, hzero t₂]
  · intro h
    rw [← maskToGridState_gridStateMask G t₁, ← maskToGridState_gridStateMask G t₂, h]

end Papers.arxiv_2111_01374
