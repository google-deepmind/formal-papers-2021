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

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Basic
public import Papers.arxiv_2102_02650.ResidueClasses

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Closed Loops, the Absorbing Map $\mathrm{Col}_*$, and Preimage Fibers

This module formalizes Section 1 and Subsection 2.1 of Benyamin Khanzadeh Holasou,
*Collatz mapping on $\mathbb{Z}/10\mathbb{Z}$* (`arXiv:2102.02650v2`), using the canonical
Collatz map `PNat.collatzStep : ℕ+ → ℕ+` and open conjecture `NumberTheory.CollatzConjecture`.

## Main declarations

* `Papers.arxiv_2102_02650.collatzConjecture_iff_exists_pos`: equivalence between
  `NumberTheory.CollatzConjecture` and the positive-step formulation requiring $k \ge 1$.
* `Papers.arxiv_2102_02650.IsClosedLoop`: predicate for a closed loop $(a_0, \dots, a_k)$ of
  length $k \ge 1$ under `PNat.collatzStep`.
* `Papers.arxiv_2102_02650.IsClosedLoop.iterate_eq`,
  `Papers.arxiv_2102_02650.IsClosedLoop.iterate_mul_eq`: iteration identities
  $\mathrm{Col}^i(a_0) = a_i$ and $\mathrm{Col}^{mk}(a_0) = a_0$.
* `Papers.arxiv_2102_02650.repeatLoop`, `Papers.arxiv_2102_02650.repeatLoop_one_apply`,
  `Papers.arxiv_2102_02650.isClosedLoop_repeatLoop`: $m$-fold concatenation $a^m$ of a closed
  loop $a$ for $m \ge 1$, recovering $a$ at $m = 1$.
* `Papers.arxiv_2102_02650.trivialCycle`, `Papers.arxiv_2102_02650.isClosedLoop_trivialCycle`,
  `Papers.arxiv_2102_02650.iterate_add_mul_three_eq_one`: the fundamental cycle $(1, 4, 2, 1)$
  and the stabilization identity $\mathrm{Col}^{3m+k}(x) = 1$.
* `Papers.arxiv_2102_02650.collatzStar`,
  `Papers.arxiv_2102_02650.exists_collatzStar_iterate_eq_one_iff`: the modified Collatz map
  $\mathrm{Col}_*$ fixing $1$, and equivalence of reaching $1$ with `PNat.collatzStep`.
* `Papers.arxiv_2102_02650.collatzStep_two_mul_add_one_mod_six`,
  `Papers.arxiv_2102_02650.collatzStep_two_mul`,
  `Papers.arxiv_2102_02650.collatzStep_preimage_eq`: forward parity identities modulo $6$ and
  exact characterization of $\mathrm{Col}^{-1}(\{x\})$.

## Source correspondence

* `main.tex` (`arXiv:2102.02650v2`):
  * Section 1 (`main.tex:53–56`): `PNat.collatzStep`, `NumberTheory.CollatzConjecture`,
    `collatzConjecture_iff_exists_pos`.
  * Subsection 2.1 (`main.tex:68–70`): `IsClosedLoop`, `IsClosedLoop.iterate_eq`,
    `IsClosedLoop.iterate_mul_eq`, `repeatLoop`, `repeatLoop_one_apply`,
    `isClosedLoop_repeatLoop`, `trivialCycle`, `isClosedLoop_trivialCycle`,
    `iterate_add_mul_three_eq_one`.
  * Subsection 2.1 (`main.tex:72–76`): `collatzStar`, `collatzStar_one`, `collatzStar_of_even`,
    `collatzStar_of_odd_gt_one`, `collatzStar_iterate_one`,
    `exists_collatzStar_iterate_eq_one_iff`.
  * Subsection 2.1 (`main.tex:78`): `collatzStep_two_mul_add_one_mod_six`,
    `collatzStep_two_mul`, `collatzStep_preimage_eq`.

## Formalization Notes

* In `main.tex:68`, the transition condition for a closed loop $(a_0, \dots, a_k)$ is printed as
  $a_i = \mathrm{Col}^i(a_{i-1})$ rather than $a_i = \mathrm{Col}(a_{i-1})$. Here
  `IsClosedLoop` uses the intended single-step relation $a_{i+1} = \mathrm{Col}(a_i)$,
  which agrees with $(1, 4, 2, 1)$ and $\mathrm{Col}^{mk}(a_0) = a_0$.
* In the displayed concatenation formula for $a^m$ in `main.tex:68`, the underbrace after $a_0$
  counts $(m-1)$ copies of $(a_1, \dots, a_k)$ rather than $m$ copies (equivalently, $(m-1)$
  copies appended after $(a_0, \dots, a_k)$). Here `repeatLoop` has length $mk$, and
  `repeatLoop_one_apply` confirms that $m = 1$ recovers $a$.
-/

@[expose] public section

namespace Papers.arxiv_2102_02650

/-! ### 1. Closed Loops and the Fundamental Cycle $(1, 4, 2, 1)$ -/

/-- The Collatz conjecture is equivalent to the positive-step formulation requiring an integer
`k ≥ 1` such that `(PNat.collatzStep^[k]) x = 1` for every `x : ℕ+`. -/
theorem collatzConjecture_iff_exists_pos :
    NumberTheory.CollatzConjecture ↔
      ∀ x : ℕ+, ∃ k : ℕ, 1 ≤ k ∧ (PNat.collatzStep^[k]) x = 1 := by
  rw [NumberTheory.collatzConjecture_iff]
  constructor
  · intro h x
    obtain ⟨m, hm⟩ := h x
    cases m with
    | zero =>
      have hx : x = 1 := hm
      rw [hx]
      exact ⟨3, by omega, PNat.collatzStep_iterate_three_one⟩
    | succ m =>
      exact ⟨m + 1, by omega, hm⟩
  · intro h x
    obtain ⟨k, _, hk⟩ := h x
    exact ⟨k, hk⟩

/-- A closed loop (or cycle) of length `k ≥ 1` under the Collatz map `PNat.collatzStep` is a
sequence `a : Fin (k + 1) → ℕ+` satisfying `a k = a 0` and `a (i + 1) = PNat.collatzStep (a i)`
for all `0 ≤ i < k`. -/
def IsClosedLoop (k : ℕ) (a : Fin (k + 1) → ℕ+) : Prop :=
  1 ≤ k ∧ a (Fin.last k) = a 0 ∧
    ∀ i : Fin k, a i.succ = PNat.collatzStep (a i.castSucc)

/-- Definitional unfolding of `IsClosedLoop`. -/
lemma isClosedLoop_def (k : ℕ) (a : Fin (k + 1) → ℕ+) :
    IsClosedLoop k a =
      (1 ≤ k ∧ a (Fin.last k) = a 0 ∧
        ∀ i : Fin k, a i.succ = PNat.collatzStep (a i.castSucc)) :=
  rfl

/-- Every entry `a i` of a closed loop equals the `i`-fold iterate
`(PNat.collatzStep^[i]) (a 0)`. -/
theorem IsClosedLoop.iterate_eq {k : ℕ} {a : Fin (k + 1) → ℕ+}
    (ha : IsClosedLoop k a) (i : Fin (k + 1)) :
    a i = (PNat.collatzStep^[i.1]) (a 0) := by
  obtain ⟨_, _, hstep⟩ := ha
  obtain ⟨j, hj⟩ := i
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj' : j < k + 1 := Nat.lt_of_succ_lt hj
    have hlt : j < k := Nat.lt_of_succ_lt_succ hj
    have hstepj := hstep ⟨j, hlt⟩
    rw [Function.iterate_succ_apply', ← ih hj']
    exact hstepj

/-- A closed loop of length `k` returns to `a 0` after `k` Collatz steps. -/
theorem IsClosedLoop.iterate_period_eq {k : ℕ} {a : Fin (k + 1) → ℕ+}
    (ha : IsClosedLoop k a) :
    (PNat.collatzStep^[k]) (a 0) = a 0 := by
  have hlast := ha.iterate_eq (Fin.last k)
  simpa [ha.2.1] using hlast.symm

/-- Iterating `m * k` times from the base point `a 0` of a closed loop of length `k` returns to
`a 0` for every `m : ℕ`. -/
theorem IsClosedLoop.iterate_mul_eq {k : ℕ} {a : Fin (k + 1) → ℕ+}
    (ha : IsClosedLoop k a) (m : ℕ) :
    (PNat.collatzStep^[m * k]) (a 0) = a 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Nat.add_comm (m * k) k, Function.iterate_add_apply, ih,
      ha.iterate_period_eq]

/-- The `m`-fold concatenation `a^m` (`m ≥ 1`) of a closed loop `a` of length `k`, obtained by
concatenating `m - 1` copies of `(a_1, ..., a_k)` after `(a_0, ..., a_k)`. -/
def repeatLoop (m k : ℕ) (hk : k ≠ 0) (a : Fin (k + 1) → ℕ+) : Fin (m * k + 1) → ℕ+ :=
  fun i ↦ a ⟨i.1 % k, Nat.lt_succ_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero hk))⟩

/-- Definitional unfolding of `repeatLoop`. -/
lemma repeatLoop_def (m k : ℕ) (hk : k ≠ 0) (a : Fin (k + 1) → ℕ+) (i : Fin (m * k + 1)) :
    repeatLoop m k hk a i =
      a ⟨i.1 % k, Nat.lt_succ_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero hk))⟩ :=
  rfl

/-- Repeating a closed loop `a` once (`m = 1`) recovers `a` entrywise. -/
theorem repeatLoop_one_apply {k : ℕ} {a : Fin (k + 1) → ℕ+}
    (ha : IsClosedLoop k a) (i : Fin (k + 1)) :
    repeatLoop 1 k (by obtain ⟨hk, _⟩ := ha; omega) a ⟨i.1, by omega⟩ = a i := by
  obtain ⟨hk, hclosed, _⟩ := ha
  rw [repeatLoop_def]
  by_cases hi : i.1 < k
  · congr 1
    ext
    exact Nat.mod_eq_of_lt hi
  · have hik : i.1 = k := by omega
    have hi_last : i = Fin.last k := Fin.ext hik
    have hzero :
        (⟨i.1 % k, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩ : Fin (k + 1)) = 0 := by
      ext
      simp [hik]
    rw [hzero, hi_last, hclosed]

/-- The `m`-fold concatenation `repeatLoop m k hk a` of a closed loop `a` is itself a closed loop
of length `m * k` whenever `1 ≤ m`. -/
theorem isClosedLoop_repeatLoop {m k : ℕ} (hm : 1 ≤ m) {a : Fin (k + 1) → ℕ+}
    (ha : IsClosedLoop k a) :
    IsClosedLoop (m * k) (repeatLoop m k (by obtain ⟨hk, _⟩ := ha; omega) a) := by
  obtain ⟨hk, hclosed, hstep⟩ := ha
  refine ⟨Nat.mul_le_mul hm hk, ?_, ?_⟩
  · have hmod0 : 0 % k = 0 := Nat.zero_mod k
    have hmodmk : (m * k) % k = 0 := Nat.mul_mod_left m k
    simp [repeatLoop_def, hmod0, hmodmk]
  · intro i
    have hkpos : 0 < k := hk
    simp only [repeatLoop_def, Fin.val_succ, Fin.val_castSucc]
    have hadd_mod : (i.1 + 1) % k = (i.1 % k + 1) % k := by
      rw [Nat.add_mod, Nat.add_mod (i.1 % k) 1 k, Nat.mod_mod]
    by_cases hwrap : i.1 % k + 1 = k
    · have hmod_succ : (i.1 + 1) % k = 0 := by
        rw [hadd_mod, hwrap, Nat.mod_self]
      have hidx_zero :
          (⟨(i.1 + 1) % k, Nat.lt_succ_of_lt (Nat.mod_lt _ hkpos)⟩ : Fin (k + 1)) = 0 := by
        ext; exact hmod_succ
      have hidx_last :
          (⟨i.1 % k, Nat.lt_succ_of_lt (Nat.mod_lt _ hkpos)⟩ : Fin (k + 1)) =
            (⟨k - 1, by omega⟩ : Fin k).castSucc := by
        ext; dsimp; omega
      have hsucc_last : (⟨k - 1, by omega⟩ : Fin k).succ = Fin.last k := by
        ext; dsimp; omega
      rw [hidx_zero, hidx_last, ← hclosed, ← hsucc_last]
      exact hstep ⟨k - 1, by omega⟩
    · have hlt : i.1 % k < k := Nat.mod_lt _ hkpos
      have hmod_succ : (i.1 + 1) % k = i.1 % k + 1 := by
        rw [hadd_mod, Nat.mod_eq_of_lt (by omega)]
      have hidx_succ :
          (⟨(i.1 + 1) % k, Nat.lt_succ_of_lt (Nat.mod_lt _ hkpos)⟩ : Fin (k + 1)) =
            (⟨i.1 % k, hlt⟩ : Fin k).succ := by
        ext; exact hmod_succ
      have hidx_cast :
          (⟨i.1 % k, Nat.lt_succ_of_lt (Nat.mod_lt _ hkpos)⟩ : Fin (k + 1)) =
            (⟨i.1 % k, hlt⟩ : Fin k).castSucc := by
        ext; rfl
      rw [hidx_succ, hidx_cast]
      exact hstep ⟨i.1 % k, hlt⟩

/-- The fundamental closed loop `(1, 4, 2, 1)` of length `3`. -/
def trivialCycle : Fin 4 → ℕ+ := ![1, 4, 2, 1]

/-- `(1, 4, 2, 1)` is a closed loop of length `3` under `PNat.collatzStep`. -/
theorem isClosedLoop_trivialCycle : IsClosedLoop 3 trivialCycle := by
  refine ⟨by omega, rfl, ?_⟩
  intro i
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

/-- If `(PNat.collatzStep^[k]) x = 1`, then `(PNat.collatzStep^[3 * m + k]) x = 1` for all
`m : ℕ`. -/
theorem iterate_add_mul_three_eq_one {x : ℕ+} {k : ℕ}
    (hk : (PNat.collatzStep^[k]) x = 1) (m : ℕ) :
    (PNat.collatzStep^[3 * m + k]) x = 1 := by
  rw [Function.iterate_add_apply, hk, Nat.mul_comm 3 m]
  exact isClosedLoop_trivialCycle.iterate_mul_eq m

/-! ### 2. The Absorbing Modified Collatz Map $\mathrm{Col}_*$ -/

/-- The modified Collatz map $\mathrm{Col}_* : \mathbb{N}^+ \to \mathbb{N}^+$, which agrees
with `PNat.collatzStep` for all $x > 1$ and fixes $1$. -/
def collatzStar (x : ℕ+) : ℕ+ :=
  if x = 1 then 1 else PNat.collatzStep x

/-- Definitional unfolding of `collatzStar`. -/
lemma collatzStar_def (x : ℕ+) :
    collatzStar x = if x = 1 then 1 else PNat.collatzStep x :=
  rfl

/-- `collatzStar 1 = 1`. -/
@[simp, grind =]
theorem collatzStar_one : collatzStar 1 = 1 := by
  simp [collatzStar_def]

/-- Evaluation of `collatzStar` on an even positive integer. -/
theorem collatzStar_of_even {x : ℕ+} (he : Even (x : ℕ)) :
    ((collatzStar x : ℕ+) : ℕ) = (x : ℕ) / 2 := by
  have hne : x ≠ 1 := by
    intro h1
    subst h1
    norm_num at he
  simp [collatzStar_def, hne, PNat.collatzStep_of_even he]

/-- Evaluation of `collatzStar` on an odd integer `x > 1`. -/
theorem collatzStar_of_odd_gt_one {x : ℕ+} (ho : ¬ Even (x : ℕ)) (hx : 1 < x) :
    ((collatzStar x : ℕ+) : ℕ) = 3 * (x : ℕ) + 1 := by
  have hne : x ≠ 1 := ne_of_gt hx
  simp [collatzStar_def, hne, PNat.collatzStep_of_odd ho]

/-- Every iterate of `collatzStar` starting at `1` equals `1`. -/
@[simp, grind =]
theorem collatzStar_iterate_one (m : ℕ) : (collatzStar^[m]) 1 = 1 :=
  Function.iterate_fixed collatzStar_one m

private lemma collatzStar_iterate_of_ne_one {x : ℕ+} {m : ℕ}
    (hne : ∀ i < m, (PNat.collatzStep^[i]) x ≠ 1) :
    (collatzStar^[m]) x = (PNat.collatzStep^[m]) x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hprev : (collatzStar^[m]) x = (PNat.collatzStep^[m]) x :=
      ih fun i hi ↦ hne i (Nat.lt_succ_of_lt hi)
    have hne_m : (PNat.collatzStep^[m]) x ≠ 1 := hne m (Nat.lt_succ_self m)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hprev, collatzStar_def]
    simp [hne_m]

/-- A positive integer reaches `1` under `collatzStar` if and only if it reaches `1` under
`PNat.collatzStep`. -/
theorem exists_collatzStar_iterate_eq_one_iff {x : ℕ+} :
    (∃ m : ℕ, (collatzStar^[m]) x = 1) ↔ (∃ m : ℕ, (PNat.collatzStep^[m]) x = 1) := by
  constructor
  · rintro ⟨m, hm⟩
    induction m generalizing x with
    | zero => exact ⟨0, hm⟩
    | succ m ih =>
      by_cases hx1 : x = 1
      · subst hx1; exact ⟨0, rfl⟩
      · rw [Function.iterate_succ_apply, collatzStar_def] at hm
        simp only [hx1, ↓reduceIte] at hm
        obtain ⟨k, hk⟩ := ih hm
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  · rintro ⟨m, hm⟩
    classical
    have hex : ∃ n : ℕ, (PNat.collatzStep^[n]) x = 1 := ⟨m, hm⟩
    let k : ℕ := Nat.find hex
    have hk_eq : (PNat.collatzStep^[k]) x = 1 := Nat.find_spec hex
    have hk_min : ∀ i < k, (PNat.collatzStep^[i]) x ≠ 1 := fun i hi ↦ Nat.find_min hex hi
    exact ⟨k, (collatzStar_iterate_of_ne_one hk_min).trans hk_eq⟩

/-! ### 3. Forward Modulo-$6$ Identities and Preimage Fibers -/

/-- Forward evaluation of `PNat.collatzStep` on an odd positive integer `2 * t + 1` gives
`6 * t + 4`. -/
theorem collatzStep_two_mul_add_one (t : ℕ) :
    ((PNat.collatzStep ⟨2 * t + 1, Nat.succ_pos _⟩ : ℕ+) : ℕ) = 6 * t + 4 := by
  let x : ℕ+ := ⟨2 * t + 1, Nat.succ_pos _⟩
  have ho : ¬ Even (x : ℕ) := by
    rw [Nat.even_iff]
    change ¬ (2 * t + 1) % 2 = 0
    omega
  change ((PNat.collatzStep x : ℕ+) : ℕ) = 6 * t + 4
  rw [PNat.collatzStep_of_odd ho]
  change 3 * (2 * t + 1) + 1 = 6 * t + 4
  omega

/-- For every `t : ℕ`, `PNat.collatzStep (2 * t + 1) ≡ 4 [MOD 6]`. -/
theorem collatzStep_two_mul_add_one_mod_six (t : ℕ) :
    ((PNat.collatzStep ⟨2 * t + 1, Nat.succ_pos _⟩ : ℕ+) : ℕ) % 6 = 4 := by
  rw [collatzStep_two_mul_add_one]
  omega

/-- Forward evaluation of `PNat.collatzStep` on an even positive integer `2 * t` gives `t`. -/
theorem collatzStep_two_mul (t : ℕ+) :
    PNat.collatzStep ⟨2 * (t : ℕ), by have := t.pos; omega⟩ = t := by
  let x : ℕ+ := ⟨2 * (t : ℕ), by have := t.pos; omega⟩
  have he : Even (x : ℕ) := ⟨(t : ℕ), by change 2 * (t : ℕ) = (t : ℕ) + (t : ℕ); omega⟩
  apply Subtype.ext
  change ((PNat.collatzStep x : ℕ+) : ℕ) = (t : ℕ)
  rw [PNat.collatzStep_of_even he]
  change (2 * (t : ℕ)) / 2 = (t : ℕ)
  omega

/-- Exact characterization of the preimage fiber `PNat.collatzStep ⁻¹' {x}` for `x : ℕ+`:
it consists of `2 * x`, together with `(x - 1) / 3` if and only if `x ≡ 4 [MOD 6]`. -/
theorem collatzStep_preimage_eq (x : ℕ+) :
    {y : ℕ+ | PNat.collatzStep y = x} =
      if h : (x : ℕ) % 6 = 4 then
        {(⟨2 * (x : ℕ), by have := x.pos; omega⟩ : ℕ+),
          (⟨((x : ℕ) - 1) / 3, by have := x.pos; omega⟩ : ℕ+)}
      else
        {(⟨2 * (x : ℕ), by have := x.pos; omega⟩ : ℕ+)} := by
  set n : ℕ := (x : ℕ)
  have hn : 0 < n := x.pos
  ext y
  set m : ℕ := (y : ℕ)
  have hm : 0 < m := y.pos
  rw [Set.mem_ofPred_eq]
  split_ifs with hx6
  · have hx6' : n % 6 = 4 := hx6
    constructor
    · intro hy
      by_cases he : Even m
      · left
        apply Subtype.ext
        have hval : ((PNat.collatzStep y : ℕ+) : ℕ) = n := congrArg Subtype.val hy
        rw [PNat.collatzStep_of_even he] at hval
        rw [Nat.even_iff] at he
        change m = 2 * n
        omega
      · right
        apply Subtype.ext
        have hval : ((PNat.collatzStep y : ℕ+) : ℕ) = n := congrArg Subtype.val hy
        rw [PNat.collatzStep_of_odd he] at hval
        rw [Nat.even_iff] at he
        change m = (n - 1) / 3
        omega
    · intro hy
      rcases hy with rfl | rfl
      · exact collatzStep_two_mul x
      · let z : ℕ+ := ⟨(n - 1) / 3, by omega⟩
        have ho : ¬ Even (z : ℕ) := by
          rw [Nat.even_iff]
          change ¬ ((n - 1) / 3) % 2 = 0
          omega
        apply Subtype.ext
        change ((PNat.collatzStep z : ℕ+) : ℕ) = n
        rw [PNat.collatzStep_of_odd ho]
        change 3 * ((n - 1) / 3) + 1 = n
        omega
  · have hx6' : ¬ n % 6 = 4 := hx6
    constructor
    · intro hy
      by_cases he : Even m
      · apply Subtype.ext
        have hval : ((PNat.collatzStep y : ℕ+) : ℕ) = n := congrArg Subtype.val hy
        rw [PNat.collatzStep_of_even he] at hval
        rw [Nat.even_iff] at he
        change m = 2 * n
        omega
      · exfalso
        have hval : ((PNat.collatzStep y : ℕ+) : ℕ) = n := congrArg Subtype.val hy
        rw [PNat.collatzStep_of_odd he] at hval
        rw [Nat.even_iff] at he
        change 3 * m + 1 = n at hval
        omega
    · intro hy
      subst hy
      exact collatzStep_two_mul x

end Papers.arxiv_2102_02650
