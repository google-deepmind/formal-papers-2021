module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benyamin Khanzadeh Holasou, "Collatz
   mapping on $\mathbb{Z}/10\mathbb{Z}$", arXiv:2102.02650 (v2),
   https://arxiv.org/abs/2102.02650. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2102_02650.ClosedLoops
public import Papers.arxiv_2102_02650.ResidueClasses

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith

/-!
# The Generalized Collatz Reformulation and Cycle-Boundedness Analysis

This module formalizes Section 5 of Benyamin Khanzadeh Holasou, *Collatz mapping on
$\mathbb{Z}/10\mathbb{Z}$* (`arXiv:2102.02650v2`), including the open proposition
`GeneralizedCollatzConjecture` (Conjecture 1), the equivalence between `IsBoundedCollatzOrbit` and
non-divergence to `Filter.atTop`, the unconditional pigeonhole convergence theorem for bounded
orbits avoiding non-trivial cycles (with a non-degenerate witness), the unconditional equivalences
relating `GeneralizedCollatzConjecture`, `NoNonTrivialCollatzCycles`, and
`NumberTheory.CollatzConjecture`, and explicit witnesses/disproofs documented in
`README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2102_02650.HasNoNonTrivialCycle`,
  `Papers.arxiv_2102_02650.hasNoNonTrivialCycle_iff_collatzStar`: non-revisiting property `(C1)`
  outside the trivial cycle `{1, 2, 4}` (equivalently, under `collatzStar`).
* `Papers.arxiv_2102_02650.NoNonTrivialCycleOnOrbit`: condition that the forward Collatz orbit
  of `m` enters no non-trivial cycle.
* `Papers.arxiv_2102_02650.IsBoundedCollatzOrbit`,
  `Papers.arxiv_2102_02650.isBoundedCollatzOrbit_iff_not_tendsto_atTop`: boundedness property
  `(C2)`, equivalent to non-divergence to `Filter.atTop`.
* `Papers.arxiv_2102_02650.GeneralizedCollatzConjecture`: Conjecture 1 of `main.tex:190–196`
  stated as a `Prop`.
* `Papers.arxiv_2102_02650.eventually_one_of_bounded_of_no_orbit_cycle`,
  `Papers.arxiv_2102_02650.nonTrivial_bounded_no_orbit_cycle_witness`: unconditional convergence
  of bounded orbits avoiding non-trivial cycles, with non-degenerate witness `m = 3`.
* `Papers.arxiv_2102_02650.NoNonTrivialCollatzCycles`,
  `Papers.arxiv_2102_02650.generalizedCollatzConjecture_iff_noNonTrivialCycles`: unconditional
  equivalence between `GeneralizedCollatzConjecture` and the absence of non-trivial Collatz cycles.
* `Papers.arxiv_2102_02650.collatzConjecture_imp_generalizedCollatzConjecture`,
  `Papers.arxiv_2102_02650.generalizedCollatzConjecture_iff_collatzConjecture_of_bounded`,
  `Papers.arxiv_2102_02650.collatzConjecture_iff_generalizedCollatzConjecture_and_bounded`:
  implication, bounded-orbit equivalence, and exact unconditional characterization relating
  `NumberTheory.CollatzConjecture` and `GeneralizedCollatzConjecture`.
* `Papers.arxiv_2102_02650.not_unguarded_generalizedCollatzConjecture`,
  `Papers.arxiv_2102_02650.not_unguarded_collatzStar_generalizedCollatzConjecture`: disproofs of
  the unguarded literal `(C1)` formulation of Conjecture 1 under `PNat.collatzStep` and
  `collatzStar`.

## Source correspondence

* `main.tex` (`arXiv:2102.02650v2`):
  * Section 5, Conjecture 1 (`main.tex:190–196`): `HasNoNonTrivialCycle`,
    `IsBoundedCollatzOrbit`, `isBoundedCollatzOrbit_iff_not_tendsto_atTop`,
    `GeneralizedCollatzConjecture`, `not_unguarded_generalizedCollatzConjecture`,
    `not_unguarded_collatzStar_generalizedCollatzConjecture`.
  * Section 5, equivalence discussion (`main.tex:198`):
    `eventually_one_of_bounded_of_no_orbit_cycle`,
    `nonTrivial_bounded_no_orbit_cycle_witness`,
    `generalizedCollatzConjecture_iff_noNonTrivialCycles`,
    `collatzConjecture_imp_generalizedCollatzConjecture`,
    `generalizedCollatzConjecture_iff_collatzConjecture_of_bounded`,
    `collatzConjecture_iff_generalizedCollatzConjecture_and_bounded`.

## Formalization Notes

* For `m ∈ {1, 2, 4}`, `∃ n ≥ 1, (PNat.collatzStep^[n]) m = 1` holds while
  `(PNat.collatzStep^[3]) m = m` and the sequence oscillates perpetually on `(1, 4, 2)` without
  converging to a limit in `ℕ+` (`trivialCycle_revisits_self`), refuting the unguarded literal
  `(C1)` statement of Conjecture 1 (`not_unguarded_generalizedCollatzConjecture`,
  `not_unguarded_collatzStar_generalizedCollatzConjecture`).
* In `main.tex:198`, Conjecture 1 is stated to be equivalent to `NumberTheory.CollatzConjecture`;
  unconditionally, Conjecture 1 is equivalent to `NoNonTrivialCollatzCycles`, and
  `NumberTheory.CollatzConjecture` is equivalent to `GeneralizedCollatzConjecture` together with
  boundedness of all orbits (`collatzConjecture_iff_generalizedCollatzConjecture_and_bounded`).
-/

@[expose] public section

namespace Papers.arxiv_2102_02650

/-! ### 1. Cycle-Avoidance `(C1)`, Orbit Boundedness `(C2)`, and Conjecture 1 -/

/-- Non-revisiting property `(C1)` outside the trivial cycle `{1, 2, 4}`: if `m ∉ {1, 2, 4}`, then
no positive iterate `(PNat.collatzStep^[n]) m` (`n ≥ 1`) returns to `m`. -/
def HasNoNonTrivialCycle (m : ℕ+) : Prop :=
  m ∉ ({1, 2, 4} : Set ℕ+) → ∀ n : ℕ, 1 ≤ n → (PNat.collatzStep^[n]) m ≠ m

/-- Definitional unfolding of `HasNoNonTrivialCycle`. -/
lemma hasNoNonTrivialCycle_def (m : ℕ+) :
    HasNoNonTrivialCycle m =
      (m ∉ ({1, 2, 4} : Set ℕ+) → ∀ n : ℕ, 1 ≤ n → (PNat.collatzStep^[n]) m ≠ m) :=
  rfl

private lemma iterate_one_mem_trivial_set (d : ℕ) :
    (PNat.collatzStep^[d]) 1 ∈ ({1, 2, 4} : Set ℕ+) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ih ⊢
    rcases ih with h1 | h2 | h4
    · rw [h1, PNat.collatzStep_one]; right; right; rfl
    · rw [h2, PNat.collatzStep_two]; left; rfl
    · rw [h4, PNat.collatzStep_four]; right; left; rfl

private lemma mem_trivial_set_of_period_of_eventually_one {m : ℕ+} {n r : ℕ}
    (hn : 1 ≤ n) (hper : (PNat.collatzStep^[n]) m = m) (hr1 : (PNat.collatzStep^[r]) m = 1) :
    m ∈ ({1, 2, 4} : Set ℕ+) := by
  have hper_mul : ∀ q : ℕ, (PNat.collatzStep^[q * n]) m = m := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Nat.add_comm (q * n) n, Function.iterate_add_apply, ih, hper]
  have hr_le : r ≤ r * n := Nat.le_mul_of_pos_right r hn
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hr_le
  have hstep : (PNat.collatzStep^[r * n]) m = (PNat.collatzStep^[d]) 1 := by
    rw [hd, Nat.add_comm r d, Function.iterate_add_apply, hr1]
  rw [← hper_mul r, hstep]
  exact iterate_one_mem_trivial_set d

private lemma collatzStar_iterate_eq_of_forall_ne_one {m : ℕ+} {n : ℕ}
    (hno1 : ∀ i < n, (PNat.collatzStep^[i]) m ≠ 1) :
    (collatzStar^[n]) m = (PNat.collatzStep^[n]) m := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hk : (collatzStar^[k]) m = (PNat.collatzStep^[k]) m :=
      ih fun i hi ↦ hno1 i (Nat.lt_succ_of_lt hi)
    have hne1 : (PNat.collatzStep^[k]) m ≠ 1 := hno1 k (Nat.lt_succ_self k)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hk, collatzStar_def]
    simp [hne1]

private lemma collatzStar_iterate_eq_one_of_le {m : ℕ+} {n : ℕ}
    (hex : ∃ j ≤ n, (PNat.collatzStep^[j]) m = 1) :
    (collatzStar^[n]) m = 1 := by
  induction n with
  | zero =>
    obtain ⟨j, hj0, hj1⟩ := hex
    have hj : j = 0 := by omega
    subst hj
    exact hj1
  | succ k ih =>
    by_cases hex_k : ∃ j ≤ k, (PNat.collatzStep^[j]) m = 1
    · rw [Function.iterate_succ_apply', ih hex_k, collatzStar_one]
    · obtain ⟨j, hjle, hj1⟩ := hex
      have hjk : j = k + 1 := by
        by_contra hne
        exact hex_k ⟨j, by omega, hj1⟩
      subst hjk
      have hno_k : ∀ i < k + 1, (PNat.collatzStep^[i]) m ≠ 1 := by
        intro i hi hi1
        exact hex_k ⟨i, by omega, hi1⟩
      have heq_k : (collatzStar^[k]) m = (PNat.collatzStep^[k]) m :=
        collatzStar_iterate_eq_of_forall_ne_one fun i hi ↦ hno_k i (Nat.lt_succ_of_lt hi)
      have hnek : (PNat.collatzStep^[k]) m ≠ 1 := hno_k k (Nat.lt_succ_self k)
      rw [Function.iterate_succ_apply', heq_k, collatzStar_def]
      simp [hnek, ← Function.iterate_succ_apply', hj1]

/-- For `m ∉ {1, 2, 4}`, `HasNoNonTrivialCycle m` is equivalent to `collatzStar^[n] m ≠ m` for all
`n ≥ 1`. -/
theorem hasNoNonTrivialCycle_iff_collatzStar {m : ℕ+} (hm : m ∉ ({1, 2, 4} : Set ℕ+)) :
    HasNoNonTrivialCycle m ↔ ∀ n : ℕ, 1 ≤ n → (collatzStar^[n]) m ≠ m := by
  rw [hasNoNonTrivialCycle_def]
  refine ⟨fun h n hn ↦ ?_, fun h _ n hn ↦ ?_⟩
  · by_cases hhit : ∃ i ≤ n, (PNat.collatzStep^[i]) m = 1
    · rw [collatzStar_iterate_eq_one_of_le hhit]
      intro h1
      exact hm (by simp [h1.symm])
    · push Not at hhit
      rw [collatzStar_iterate_eq_of_forall_ne_one (fun i hi ↦ hhit i (le_of_lt hi))]
      exact h hm n hn
  · intro heq
    have hno1 : ∀ i < n, (PNat.collatzStep^[i]) m ≠ 1 :=
      fun i _ hi1 ↦ hm (mem_trivial_set_of_period_of_eventually_one hn heq hi1)
    exact h n hn ((collatzStar_iterate_eq_of_forall_ne_one hno1).trans heq)

/-- Condition that the forward Collatz orbit of `m` enters no non-trivial cycle. -/
def NoNonTrivialCycleOnOrbit (m : ℕ+) : Prop :=
  ∀ k : ℕ, HasNoNonTrivialCycle ((PNat.collatzStep^[k]) m)

/-- Boundedness property `(C2)`: the forward Collatz orbit of `m` is bounded above in `ℕ` (does
not diverge to infinity). -/
def IsBoundedCollatzOrbit (m : ℕ+) : Prop :=
  BddAbove (Set.range fun n : ℕ ↦ ((PNat.collatzStep^[n]) m : ℕ))

/-- A Collatz orbit is bounded above in `ℕ` if and only if its values do not diverge to
`Filter.atTop` (`lim_{n → ∞} Col^n(m) ≠ ∞`). -/
theorem isBoundedCollatzOrbit_iff_not_tendsto_atTop (m : ℕ+) :
    IsBoundedCollatzOrbit m ↔
      ¬ Filter.Tendsto (fun n : ℕ ↦ ((PNat.collatzStep^[n]) m : ℕ))
        Filter.atTop Filter.atTop := by
  constructor
  · rintro ⟨M, hM⟩ htend
    rw [Filter.tendsto_atTop_atTop] at htend
    obtain ⟨N, hN⟩ := htend (M + 1)
    have hle : ((PNat.collatzStep^[N]) m : ℕ) ≤ M := hM ⟨N, rfl⟩
    have hge : M + 1 ≤ ((PNat.collatzStep^[N]) m : ℕ) := hN N le_rfl
    omega
  · intro hnot
    rw [Filter.tendsto_atTop_atTop] at hnot
    push Not at hnot
    obtain ⟨B, hB⟩ := hnot
    let S : Set ℕ := {n : ℕ | ((PNat.collatzStep^[n]) m : ℕ) ≤ B}
    have hS_inf : S.Infinite := by
      apply Set.infinite_of_forall_exists_gt
      intro a
      obtain ⟨b, hba, hlt⟩ := hB (a + 1)
      exact ⟨b, le_of_lt hlt, by omega⟩
    have : Infinite S := Set.infinite_coe_iff.mpr hS_inf
    let g : S → Fin (B + 1) := fun n ↦
      ⟨((PNat.collatzStep^[n.1]) m : ℕ), Nat.lt_succ_of_le n.2⟩
    obtain ⟨a, b, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite g
    have hne_val : a.1 ≠ b.1 := fun h ↦ hne (Subtype.ext h)
    have hval_eq : (PNat.collatzStep^[a.1]) m = (PNat.collatzStep^[b.1]) m :=
      Subtype.ext (congrArg Fin.val heq)
    obtain ⟨n₁, n₂, hlt, hval⟩ :
        ∃ n₁ n₂ : ℕ, n₁ < n₂ ∧ (PNat.collatzStep^[n₁]) m = (PNat.collatzStep^[n₂]) m := by
      rcases lt_or_gt_of_ne hne_val with h | h
      · exact ⟨a.1, b.1, h, hval_eq⟩
      · exact ⟨b.1, a.1, h, hval_eq.symm⟩
    let p : ℕ := n₂ - n₁
    have hp : 1 ≤ p := by omega
    have hper : (PNat.collatzStep^[p]) ((PNat.collatzStep^[n₁]) m) = (PNat.collatzStep^[n₁]) m := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt), hval]
    have hper_mul : ∀ q : ℕ,
        (PNat.collatzStep^[q * p]) ((PNat.collatzStep^[n₁]) m) = (PNat.collatzStep^[n₁]) m := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.succ_mul, Nat.add_comm (q * p) p, Function.iterate_add_apply, ih, hper]
    let T : Finset ℕ := (Finset.range n₂).image (fun i ↦ ((PNat.collatzStep^[i]) m : ℕ))
    have hT_ne : T.Nonempty :=
      ⟨(m : ℕ), Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
    refine ⟨T.max' hT_ne, ?_⟩
    rintro _ ⟨k, rfl⟩
    apply Finset.le_max' T
    by_cases hk : k < n₂
    · exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩
    · let d : ℕ := k - n₁
      have hmod_lt : d % p < p := Nat.mod_lt d hp
      refine Finset.mem_image.mpr ⟨d % p + n₁, Finset.mem_range.mpr (by omega), ?_⟩
      have hk_eq : k = d % p + ((d / p) * p + n₁) := by
        have hdiv : d % p + p * (d / p) = d := Nat.mod_add_div d p
        rw [Nat.mul_comm] at hdiv
        omega
      congr 1
      conv_rhs => rw [hk_eq]
      rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
        hper_mul (d / p)]

/-- **Conjecture 1 (Generalized Collatz)** of `arXiv:2102.02650v2` (`main.tex:190–196`): a positive
integer `m : ℕ+` reaches `1` in `n ≥ 1` steps under `PNat.collatzStep` if and only if it has no
non-trivial cycle (`HasNoNonTrivialCycle m`) and a bounded orbit (`IsBoundedCollatzOrbit m`). -/
def GeneralizedCollatzConjecture : Prop :=
  ∀ m : ℕ+,
    (∃ n : ℕ, 1 ≤ n ∧ (PNat.collatzStep^[n]) m = 1) ↔
      HasNoNonTrivialCycle m ∧ IsBoundedCollatzOrbit m

/-- The open conjecture that no positive integer lies on a non-trivial Collatz cycle. -/
def NoNonTrivialCollatzCycles : Prop :=
  ∀ m : ℕ+, HasNoNonTrivialCycle m

/-! ### 2. Unconditional Pigeonhole Theorem and Equivalence Analysis -/

private lemma reaches_one_of_mem_trivial_set {y : ℕ+} (hy : y ∈ ({1, 2, 4} : Set ℕ+)) :
    ∃ r : ℕ, 1 ≤ r ∧ (PNat.collatzStep^[r]) y = 1 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl
  · exact ⟨3, by omega, rfl⟩
  · exact ⟨1, by omega, rfl⟩
  · exact ⟨2, by omega, rfl⟩

private lemma isBoundedCollatzOrbit_of_eventually_one {m : ℕ+} {n : ℕ}
    (hn1 : (PNat.collatzStep^[n]) m = 1) :
    IsBoundedCollatzOrbit m := by
  let S : Finset ℕ :=
    (Finset.range (n + 1)).image (fun i ↦ ((PNat.collatzStep^[i]) m : ℕ))
  have hne : S.Nonempty := ⟨(m : ℕ), Finset.mem_image.mpr ⟨0, by simp, rfl⟩⟩
  refine ⟨max 4 (S.max' hne), ?_⟩
  rintro _ ⟨k, rfl⟩
  by_cases hk : k ≤ n
  · exact le_trans
      (Finset.le_max' S _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩))
      (le_max_right 4 _)
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show n ≤ k by omega)
    have hstep : (PNat.collatzStep^[k]) m = (PNat.collatzStep^[d]) 1 := by
      rw [hd, Nat.add_comm n d, Function.iterate_add_apply, hn1]
    have hmem : (PNat.collatzStep^[d]) 1 ∈ ({1, 2, 4} : Set ℕ+) :=
      iterate_one_mem_trivial_set d
    have hle4 : (((PNat.collatzStep^[k]) m : ℕ+) : ℕ) ≤ 4 := by
      rw [hstep]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h1 | h2 | h4
      · rw [h1]; decide
      · rw [h2]; decide
      · rw [h4]; decide
    exact le_trans hle4 (le_max_left 4 _)

/-- **Unconditional Bounded-Orbit Convergence**: if the forward Collatz orbit of `m` is bounded
above and enters no non-trivial cycle, then `(PNat.collatzStep^[n]) m = 1` for some `n ≥ 1`. -/
theorem eventually_one_of_bounded_of_no_orbit_cycle {m : ℕ+}
    (horb : NoNonTrivialCycleOnOrbit m) (hbdd : IsBoundedCollatzOrbit m) :
    ∃ n : ℕ, 1 ≤ n ∧ (PNat.collatzStep^[n]) m = 1 := by
  obtain ⟨M, hM⟩ := hbdd
  let f : ℕ → Fin (M + 1) := fun n ↦
    ⟨((PNat.collatzStep^[n]) m : ℕ), Nat.lt_succ_of_le (hM ⟨n, rfl⟩)⟩
  obtain ⟨n₁, n₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hval_eq : (PNat.collatzStep^[n₁]) m = (PNat.collatzStep^[n₂]) m :=
    Subtype.ext (congrArg Fin.val heq)
  wlog hlt : n₁ < n₂ generalizing n₁ n₂
  · exact this n₂ n₁ hne.symm heq.symm hval_eq.symm (lt_of_le_of_ne (Nat.not_lt.mp hlt) hne.symm)
  let p : ℕ := n₂ - n₁
  have hp : 1 ≤ p := by omega
  have hperiod :
      (PNat.collatzStep^[p]) ((PNat.collatzStep^[n₁]) m) = (PNat.collatzStep^[n₁]) m := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt), hval_eq]
  have hy_mem : (PNat.collatzStep^[n₁]) m ∈ ({1, 2, 4} : Set ℕ+) := by
    by_contra hnot
    exact horb n₁ hnot p hp hperiod
  obtain ⟨r, hr1, hr⟩ := reaches_one_of_mem_trivial_set hy_mem
  refine ⟨r + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, hr]

/-- Unconditional non-degenerate joint-hypothesis witness for
`eventually_one_of_bounded_of_no_orbit_cycle`: `m = 3` lies outside `{1, 2, 4}`, enters no
non-trivial cycle along its forward orbit, and has a bounded forward orbit. -/
theorem nonTrivial_bounded_no_orbit_cycle_witness :
    (3 : ℕ+) ∉ ({1, 2, 4} : Set ℕ+) ∧
      NoNonTrivialCycleOnOrbit 3 ∧ IsBoundedCollatzOrbit 3 := by
  have h7 : (PNat.collatzStep^[7]) 3 = 1 := by decide
  refine ⟨?_, ?_, isBoundedCollatzOrbit_of_eventually_one h7⟩
  · intro h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h | h <;> exact absurd h (by decide)
  · intro k hnot n hn hper
    by_cases hk : k ≤ 7
    · have hreach : (PNat.collatzStep^[7 - k]) ((PNat.collatzStep^[k]) 3) = 1 := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk, h7]
      exact hnot (mem_trivial_set_of_period_of_eventually_one hn hper hreach)
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 7 ≤ k by omega)
      have hstep : (PNat.collatzStep^[k]) 3 = (PNat.collatzStep^[d]) 1 := by
        rw [hd, Nat.add_comm 7 d, Function.iterate_add_apply, h7]
      exact hnot (hstep ▸ iterate_one_mem_trivial_set d)

private lemma collatzStep_iterate_two_pow_mul (t : ℕ) (m : ℕ+) :
    (PNat.collatzStep^[t]) ⟨2 ^ t * (m : ℕ), Nat.mul_pos (Nat.pow_pos (by omega)) m.pos⟩ = m := by
  induction t with
  | zero =>
    apply Subtype.ext
    change 2 ^ 0 * (m : ℕ) = (m : ℕ)
    simp
  | succ t ih =>
    let xₜ : ℕ+ := ⟨2 ^ t * (m : ℕ), Nat.mul_pos (Nat.pow_pos (by omega)) m.pos⟩
    let xₜ₁ : ℕ+ := ⟨2 ^ (t + 1) * (m : ℕ), Nat.mul_pos (Nat.pow_pos (by omega)) m.pos⟩
    have hxₜ₁ : xₜ₁ = ⟨2 * (xₜ : ℕ), by have := xₜ.pos; omega⟩ := by
      apply Subtype.ext
      change 2 ^ (t + 1) * (m : ℕ) = 2 * (2 ^ t * (m : ℕ))
      rw [pow_succ']
      exact Nat.mul_assoc 2 (2 ^ t) (m : ℕ)
    have hstep : PNat.collatzStep xₜ₁ = xₜ := by
      rw [hxₜ₁]
      exact collatzStep_two_mul xₜ
    have hgoal : (PNat.collatzStep^[t + 1]) xₜ₁ = m := by
      rw [Function.iterate_succ_apply, hstep, ih]
    exact hgoal

/-- **Unconditional Equivalence**: `GeneralizedCollatzConjecture` holds if and only if
`NoNonTrivialCollatzCycles` holds (there exist no non-trivial Collatz cycles). -/
theorem generalizedCollatzConjecture_iff_noNonTrivialCycles :
    GeneralizedCollatzConjecture ↔ NoNonTrivialCollatzCycles := by
  constructor
  · intro hgen m₀ hm_not n hn hperiod
    let S : Finset ℕ := (Finset.range n).image (fun i ↦ ((PNat.collatzStep^[i]) m₀ : ℕ))
    have hne : S.Nonempty := ⟨(m₀ : ℕ), Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hn, rfl⟩⟩
    let M : ℕ := S.max' hne
    have hcycle_le : ∀ k : ℕ, ((PNat.collatzStep^[k]) m₀ : ℕ) ≤ M := by
      intro k
      have hk_mod : ((PNat.collatzStep^[k]) m₀ : ℕ) ∈ S := by
        refine Finset.mem_image.mpr ⟨k % n, Finset.mem_range.mpr (Nat.mod_lt k hn), ?_⟩
        have hk_eq : k = (k / n) * n + k % n := by
          rw [Nat.mul_comm]
          exact (Nat.div_add_mod k n).symm
        have hiter_mul : ∀ q : ℕ, (PNat.collatzStep^[q * n]) m₀ = m₀ := by
          intro q
          induction q with
          | zero => simp
          | succ q ih =>
            rw [Nat.succ_mul, Nat.add_comm (q * n) n, Function.iterate_add_apply, ih, hperiod]
        congr 1
        conv_rhs => rw [hk_eq, Nat.add_comm ((k / n) * n) (k % n)]
        rw [Function.iterate_add_apply, hiter_mul (k / n)]
      exact Finset.le_max' S _ hk_mod
    let y : ℕ+ := ⟨2 ^ (M + 1) * (m₀ : ℕ), Nat.mul_pos (Nat.pow_pos (by omega)) m₀.pos⟩
    have hy_step : (PNat.collatzStep^[M + 1]) y = m₀ := collatzStep_iterate_two_pow_mul (M + 1) m₀
    have hy_gt : M < (y : ℕ) := by
      have hpow : M + 1 < 2 ^ (M + 1) := Nat.lt_two_pow_self
      have hmpos : 1 ≤ (m₀ : ℕ) := m₀.pos
      have hyval : (y : ℕ) = 2 ^ (M + 1) * (m₀ : ℕ) := rfl
      nlinarith
    have hy_bdd : IsBoundedCollatzOrbit y := by
      let Sy : Finset ℕ :=
        (Finset.range (M + 1)).image (fun i ↦ ((PNat.collatzStep^[i]) y : ℕ))
      have hney : Sy.Nonempty := ⟨(y : ℕ), Finset.mem_image.mpr ⟨0, by simp, rfl⟩⟩
      refine ⟨max M (Sy.max' hney), ?_⟩
      rintro _ ⟨k, rfl⟩
      by_cases hk : k ≤ M
      · exact le_trans
          (Finset.le_max' Sy _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩))
          (le_max_right M _)
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show M + 1 ≤ k by omega)
        have hstep : (PNat.collatzStep^[k]) y = (PNat.collatzStep^[d]) m₀ := by
          rw [hd, Nat.add_comm (M + 1) d, Function.iterate_add_apply, hy_step]
        have hval :
            ((fun n ↦ ((PNat.collatzStep^[n]) y : ℕ)) k) = ((PNat.collatzStep^[d]) m₀ : ℕ) :=
          congrArg Subtype.val hstep
        rw [hval]
        exact le_trans (hcycle_le d) (le_max_left M _)
    have hy_cyc : HasNoNonTrivialCycle y := by
      intro _ p hp hper_y
      have hper_mul : ∀ q : ℕ, (PNat.collatzStep^[q * p]) y = y := by
        intro q
        induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.succ_mul, Nat.add_comm (q * p) p, Function.iterate_add_apply, ih, hper_y]
      have hle : M + 1 ≤ (M + 1) * p := Nat.le_mul_of_pos_right (M + 1) hp
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      have hstep : (PNat.collatzStep^[(M + 1) * p]) y = (PNat.collatzStep^[d]) m₀ := by
        rw [hd, Nat.add_comm (M + 1) d, Function.iterate_add_apply, hy_step]
      rw [hper_mul (M + 1)] at hstep
      have hval : (y : ℕ) = ((PNat.collatzStep^[d]) m₀ : ℕ) := congrArg Subtype.val hstep
      have hleM := hcycle_le d
      omega
    obtain ⟨r, _, hr1⟩ := (hgen y).mpr ⟨hy_cyc, hy_bdd⟩
    have hm_in : m₀ ∈ ({1, 2, 4} : Set ℕ+) := by
      have hstep_r : (PNat.collatzStep^[r]) m₀ = (PNat.collatzStep^[M + 1]) 1 := by
        rw [← hy_step, ← Function.iterate_add_apply, Nat.add_comm r (M + 1),
          Function.iterate_add_apply, hr1]
      have hmem1 : (PNat.collatzStep^[r]) m₀ ∈ ({1, 2, 4} : Set ℕ+) := by
        rw [hstep_r]
        exact iterate_one_mem_trivial_set (M + 1)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem1
      rcases hmem1 with h1 | h2 | h4
      · exact mem_trivial_set_of_period_of_eventually_one hn hperiod h1
      · have hr1' : (PNat.collatzStep^[1 + r]) m₀ = 1 := by
          rw [Function.iterate_add_apply, h2]; rfl
        exact mem_trivial_set_of_period_of_eventually_one hn hperiod hr1'
      · have hr1' : (PNat.collatzStep^[2 + r]) m₀ = 1 := by
          rw [Function.iterate_add_apply, h4]; rfl
        exact mem_trivial_set_of_period_of_eventually_one hn hperiod hr1'
    exact hm_not hm_in
  · intro hnocyc m
    constructor
    · rintro ⟨n, _, hn1⟩
      exact ⟨hnocyc m, isBoundedCollatzOrbit_of_eventually_one hn1⟩
    · rintro ⟨_, hbdd⟩
      exact eventually_one_of_bounded_of_no_orbit_cycle (fun k ↦ hnocyc _) hbdd

/-- The classical Collatz conjecture `NumberTheory.CollatzConjecture` implies
`GeneralizedCollatzConjecture`. -/
theorem collatzConjecture_imp_generalizedCollatzConjecture
    (hc : NumberTheory.CollatzConjecture) : GeneralizedCollatzConjecture := by
  rw [generalizedCollatzConjecture_iff_noNonTrivialCycles]
  intro m hm_not n hn hperiod
  obtain ⟨r, hr1⟩ := hc m
  exact hm_not (mem_trivial_set_of_period_of_eventually_one hn hperiod hr1)

/-- Assuming every forward Collatz orbit is bounded above (no divergent trajectories),
`GeneralizedCollatzConjecture` is equivalent to `NumberTheory.CollatzConjecture`. -/
theorem generalizedCollatzConjecture_iff_collatzConjecture_of_bounded
    (hbdd : ∀ m : ℕ+, IsBoundedCollatzOrbit m) :
    GeneralizedCollatzConjecture ↔ NumberTheory.CollatzConjecture := by
  constructor
  · intro hgen m
    obtain ⟨n, _, hn1⟩ := (hgen m).mpr
      ⟨generalizedCollatzConjecture_iff_noNonTrivialCycles.mp hgen m, hbdd m⟩
    exact ⟨n, hn1⟩
  · exact collatzConjecture_imp_generalizedCollatzConjecture

/-- Exact unconditional characterization relating `NumberTheory.CollatzConjecture` and
`GeneralizedCollatzConjecture`: the classical Collatz conjecture holds if and only if
`GeneralizedCollatzConjecture` holds and every forward Collatz orbit is bounded above. -/
theorem collatzConjecture_iff_generalizedCollatzConjecture_and_bounded :
    NumberTheory.CollatzConjecture ↔
      GeneralizedCollatzConjecture ∧ ∀ m : ℕ+, IsBoundedCollatzOrbit m := by
  constructor
  · intro hc
    refine ⟨collatzConjecture_imp_generalizedCollatzConjecture hc, fun m ↦ ?_⟩
    obtain ⟨n, hn1⟩ := hc m
    exact isBoundedCollatzOrbit_of_eventually_one hn1
  · rintro ⟨hgen, hbdd⟩
    exact (generalizedCollatzConjecture_iff_collatzConjecture_of_bounded hbdd).mp hgen

/-! ### 3. Compiling Witnesses for Source Discrepancies (`README.md#formalization-notes`) -/

/-- Witness for `main.tex:68`: in the fundamental loop `trivialCycle = (1, 4, 2, 1)`, entry
`a_2 = 2` does not equal `Col^2(a_1) = Col^2(4) = 1`, confirming that `a_i = Col^i(a_{i-1})`
was a typographical index error for `a_i = Col(a_{i-1})`. -/
theorem trivialCycle_two_ne_iterate_two :
    trivialCycle 2 ≠ (PNat.collatzStep^[2]) (trivialCycle 1) := by
  decide

/-- Witness for `main.tex:116` and `main.tex:132`: evaluating `PNat.collatzStep` at the single
integer `2` produces `1 ∉ [6]⁺`, whereas `12 ∈ [2]⁺` produces `6 ∈ [6]⁺` (`(P2)`). -/
theorem collatzStep_two_notMem_six :
    PNat.collatzStep 2 ∉ posResidueClass 6 ∧
      (12 : ℕ+) ∈ posResidueClass 2 ∧ PNat.collatzStep 12 ∈ posResidueClass 6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_posResidueClass, PNat.collatzStep_two]
    decide
  · rw [mem_posResidueClass]
    decide
  · rw [mem_posResidueClass]
    have h12 : PNat.collatzStep 12 = 6 := by
      apply Subtype.ext
      exact PNat.collatzStep_of_even (n := 12) (by decide)
    rw [h12]
    decide

/-- Witness for `main.tex:193`: every `m ∈ {1, 2, 4}` reaches `1` in `n ≥ 1` steps while also
revisiting `m` after `3` steps. -/
theorem trivialCycle_revisits_self :
    ∀ m ∈ ({1, 2, 4} : Set ℕ+),
      (PNat.collatzStep^[3]) m = m ∧ ∃ n : ℕ, 1 ≤ n ∧ (PNat.collatzStep^[n]) m = 1 := by
  intro m hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with rfl | rfl | rfl
  · exact ⟨rfl, 3, by omega, rfl⟩
  · exact ⟨rfl, 1, by omega, rfl⟩
  · exact ⟨rfl, 2, by omega, rfl⟩

/-- Disproof of the unguarded literal `(C1)` formulation of Conjecture 1 under `PNat.collatzStep`,
refuted at `m = 1` via `trivialCycle_revisits_self`. -/
theorem not_unguarded_generalizedCollatzConjecture :
    ¬ ∀ m : ℕ+,
      (∃ n : ℕ, 1 ≤ n ∧ (PNat.collatzStep^[n]) m = 1) ↔
        (∀ n : ℕ, 1 ≤ n → (PNat.collatzStep^[n]) m ≠ m) ∧ IsBoundedCollatzOrbit m := by
  intro h
  have h1 := trivialCycle_revisits_self 1 (by simp)
  exact ((h 1).mp h1.2).1 3 (by omega) h1.1

/-- Disproof of the unguarded literal `(C1)` formulation of Conjecture 1 under `collatzStar`,
refuted at `m = 1` since `collatzStar 1 = 1`. -/
theorem not_unguarded_collatzStar_generalizedCollatzConjecture :
    ¬ ∀ m : ℕ+,
      (∃ n : ℕ, 1 ≤ n ∧ (collatzStar^[n]) m = 1) ↔
        (∀ n : ℕ, 1 ≤ n → (collatzStar^[n]) m ≠ m) ∧ IsBoundedCollatzOrbit m := by
  intro h
  have h1 : (collatzStar^[1]) 1 = 1 := collatzStar_one
  exact ((h 1).mp ⟨1, le_rfl, h1⟩).1 1 le_rfl h1

end Papers.arxiv_2102_02650
