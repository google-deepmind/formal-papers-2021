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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.PNat.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Positive Residue Classes Modulo $10$ and Collatz Transition Rules

This module formalizes Section 3 of Benyamin Khanzadeh Holasou, *Collatz mapping on
$\mathbb{Z}/10\mathbb{Z}$* (`arXiv:2102.02650v2`), including the partition of $\mathbb{N}^+$ into
residue classes $[k]^+ = [k] \cap \mathbb{N}^+$ modulo $10$, the base-$10$ expansion formula,
the parity-class transition lemma, and the ten transition rules `(P0)`–`(P9)`.

## Main declarations

* `Papers.arxiv_2102_02650.posResidueClass`: the positive residue class
  $[r]^+ = \{x \in \mathbb{N}^+ \mid (x : \mathbb{Z}/10\mathbb{Z}) = r\}$ for
  $r \in \mathbb{Z}/10\mathbb{Z}$.
* `Papers.arxiv_2102_02650.iUnion_posResidueClass`,
  `Papers.arxiv_2102_02650.pairwise_disjoint_posResidueClass`: partition of $\mathbb{N}^+$ into
  $[0]^+ \sqcup \dots \sqcup [9]^+$.
* `Papers.arxiv_2102_02650.mem_posResidueClass_natCast_iff`,
  `Papers.arxiv_2102_02650.posResidueClass_natCast_eq_add_zero`,
  `Papers.arxiv_2102_02650.posResidueClass_zero_eq_add_zero`,
  `Papers.arxiv_2102_02650.zero_mem_ten_mul_and_notMem_posResidueClass_zero`,
  `Papers.arxiv_2102_02650.notMem_add_zero_posResidueClass`,
  `Papers.arxiv_2102_02650.mem_posResidueClass_iff_decimal`: arithmetic, boundary
  counterexamples, and base-$10$ expansions of $[k]^+$ for $0 \le k < 10$.
* `Papers.arxiv_2102_02650.collatzStep_mem_of_mem_two_mul_add_one`,
  `Papers.arxiv_2102_02650.collatzStep_mem_of_mem_two_mul`,
  `Papers.arxiv_2102_02650.collatzStep_image_two_mul`: parity-class transitions under
  `PNat.collatzStep`.
* `Papers.arxiv_2102_02650.collatzStep_image_zero` through
  `Papers.arxiv_2102_02650.collatzStep_image_nine_subset`: the ten residue-class transition
  properties `(P0)`–`(P9)`.

## Source correspondence

* `main.tex` (`arXiv:2102.02650v2`):
  * Section 3 (`main.tex:86–92`): `posResidueClass`, `iUnion_posResidueClass`,
    `pairwise_disjoint_posResidueClass`, `mem_posResidueClass_natCast_iff`,
    `posResidueClass_natCast_eq_add_zero`, `posResidueClass_zero_eq_add_zero`,
    `zero_mem_ten_mul_and_notMem_posResidueClass_zero`, `notMem_add_zero_posResidueClass`.
  * Equation `` (`main.tex:94`): `mem_posResidueClass_iff_decimal`.
  * Lemma `` (`main.tex:98–104`): `collatzStep_mem_of_mem_two_mul_add_one`,
    `collatzStep_mem_of_mem_two_mul`, `collatzStep_image_two_mul`.
  * Remark `` (`main.tex:111–120`): `collatzStep_image_zero` through
    `collatzStep_image_nine_subset` (`(P0)`–`(P9)`).

## Formalization Notes

* In Section 3 (`main.tex:92`), the paper writes $[k]^+ = \{10t + k \mid t \ge 0\} = [0]^+ + \{k\}$
  for $k \in \{0, \dots, 9\}$. Both equalities fail at boundary values:
  * At $k = 0$, $0 = 10 \cdot 0 + 0 \in \{10t + 0 \mid t \ge 0\}$ whereas $0 \notin \mathbb{N}^+$
    (`zero_mem_ten_mul_and_notMem_posResidueClass_zero`).
  * For $1 \le k < 10$, $k \in [k]^+$ whereas every element of $[0]^+ + \{k\}$ is at least
    $10 + k > k$ (`notMem_add_zero_posResidueClass`); the sharp identity is
    $[k]^+ = ([0]^+ + \{k\}) \cup \{k\}$ (`posResidueClass_natCast_eq_add_zero`), while
    $[0]^+ = [0]^+ + \{0\}$ holds at $k = 0$ (`posResidueClass_zero_eq_add_zero`).
* In Remark `` (`main.tex:109`), the author writes $[k]^+ = k$ as a representative
  shorthand for residue classes modulo $10$, and states `(P0)`–`(P9)` in Remark `` as
  $\mathrm{Col}(k) \in \dots$. Literally evaluated at the single integer $k = 0$,
  $0 \notin \mathbb{N}^+$ and $\mathrm{Col}(0) = 0 \notin [5]^+ \cup [0]^+$, whereas evaluated
  on every $x \in [k]^+$, `(P0)`–`(P9)` hold as set inclusions (and set equalities on even classes).
-/

@[expose] public section

def PNat.collatzStep (n : ℕ+) : ℕ+ :=
  if h : (n : ℕ) % 2 = 0 then
    ⟨(n : ℕ) / 2, by have := n.pos; omega⟩
  else
    ⟨3 * (n : ℕ) + 1, by omega⟩

lemma PNat.collatzStep_of_even {n : ℕ+} (hn : Even (n : ℕ)) :
    ((PNat.collatzStep n : ℕ+) : ℕ) = (n : ℕ) / 2 := by
  have hmod : (n : ℕ) % 2 = 0 := Nat.even_iff.mp hn
  simp [PNat.collatzStep, hmod]

lemma PNat.collatzStep_of_odd {n : ℕ+} (hn : ¬ Even (n : ℕ)) :
    ((PNat.collatzStep n : ℕ+) : ℕ) = 3 * (n : ℕ) + 1 := by
  have hmod : (n : ℕ) % 2 ≠ 0 := fun h ↦ hn (Nat.even_iff.mpr h)
  simp [PNat.collatzStep, hmod]

lemma PNat.collatzStep_one : PNat.collatzStep 1 = 4 := rfl

lemma PNat.collatzStep_two : PNat.collatzStep 2 = 1 := rfl

lemma PNat.collatzStep_four : PNat.collatzStep 4 = 2 := rfl

lemma PNat.collatzStep_iterate_three_one : (PNat.collatzStep^[3]) 1 = 1 := rfl

def NumberTheory.CollatzConjecture : Prop :=
  ∀ x : ℕ+, ∃ k : ℕ, (PNat.collatzStep^[k]) x = 1

lemma NumberTheory.collatzConjecture_iff :
    NumberTheory.CollatzConjecture ↔ ∀ x : ℕ+, ∃ k : ℕ, (PNat.collatzStep^[k]) x = 1 :=
  Iff.rfl

namespace Papers.arxiv_2102_02650

/-! ### 1. Positive Residue Classes Modulo $10$ -/

/-- The positive residue class `[r]⁺ = [r] ∩ ℕ⁺` for `r : ZMod 10`. -/
def posResidueClass (r : ZMod 10) : Set ℕ+ :=
  {x : ℕ+ | ((x : ℕ) : ZMod 10) = r}

/-- Definitional unfolding of `posResidueClass`. -/
lemma posResidueClass_def (r : ZMod 10) :
    posResidueClass r = {x : ℕ+ | ((x : ℕ) : ZMod 10) = r} :=
  rfl

/-- Membership characterization for `posResidueClass`. -/
@[simp, grind =]
theorem mem_posResidueClass {r : ZMod 10} {x : ℕ+} :
    x ∈ posResidueClass r ↔ ((x : ℕ) : ZMod 10) = r :=
  Iff.rfl

/-- The positive residue classes `[0]⁺, ..., [9]⁺` cover `ℕ⁺`. -/
theorem iUnion_posResidueClass :
    (⋃ r : ZMod 10, posResidueClass r) = Set.univ := by
  ext x
  simp

/-- Distinct residue classes modulo `10` are pairwise disjoint in `ℕ⁺`. -/
theorem pairwise_disjoint_posResidueClass :
    Pairwise fun r s : ZMod 10 ↦ Disjoint (posResidueClass r) (posResidueClass s) := by
  intro r s hrs
  rw [Set.disjoint_left]
  intro x hxr hxs
  exact hrs (hxr.symm.trans hxs)

/-- For `0 ≤ k < 10`, `x ∈ [k]⁺` if and only if `x = 10 * t + k` for some `t : ℕ`. -/
theorem mem_posResidueClass_natCast_iff {k : ℕ} (hk : k < 10) (x : ℕ+) :
    x ∈ posResidueClass (k : ZMod 10) ↔ ∃ t : ℕ, (x : ℕ) = 10 * t + k := by
  rw [mem_posResidueClass, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hk]
  constructor
  · intro hmod
    exact ⟨(x : ℕ) / 10, by omega⟩
  · rintro ⟨t, ht⟩
    omega

/-- For `1 ≤ k < 10`, `[k]⁺ = ([0]⁺ + {k}) ∪ {k}`. -/
theorem posResidueClass_natCast_eq_add_zero {k : ℕ} (hk1 : 1 ≤ k) (hk10 : k < 10) :
    posResidueClass (k : ZMod 10) =
      (fun x : ℕ+ ↦ (⟨(x : ℕ) + k, by have := x.pos; omega⟩ : ℕ+)) '' posResidueClass 0 ∪
        {(⟨k, hk1⟩ : ℕ+)} := by
  ext x
  rw [mem_posResidueClass_natCast_iff hk10]
  constructor
  · rintro ⟨t, ht⟩
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · right
      change x = (⟨k, hk1⟩ : ℕ+)
      apply Subtype.ext
      change (x : ℕ) = k
      omega
    · left
      let y : ℕ+ := ⟨10 * t, by omega⟩
      refine ⟨y, ?_, ?_⟩
      · rw [mem_posResidueClass]
        have h0 : ((0 : ℕ) : ZMod 10) = 0 := rfl
        rw [← h0, ZMod.natCast_eq_natCast_iff']
        change (10 * t) % 10 = 0 % 10
        omega
      · apply Subtype.ext
        change (10 * t) + k = (x : ℕ)
        omega
  · intro hx
    rcases hx with ⟨y, hy, rfl⟩ | hx1
    · have hy0 : (y : ℕ) % 10 = 0 := by
        rw [mem_posResidueClass] at hy
        have h0 : ((0 : ℕ) : ZMod 10) = 0 := rfl
        rw [← h0, ZMod.natCast_eq_natCast_iff'] at hy
        omega
      refine ⟨(y : ℕ) / 10, ?_⟩
      change (y : ℕ) + k = 10 * ((y : ℕ) / 10) + k
      omega
    · have hxeq : x = (⟨k, hk1⟩ : ℕ+) := hx1
      subst hxeq
      exact ⟨0, by change k = 10 * 0 + k; omega⟩

/-- At `k = 0`, `0` lies in `{10 * t + 0 | t : ℕ}` but not in the image of `[0]⁺` in `ℕ`. -/
theorem zero_mem_ten_mul_and_notMem_posResidueClass_zero :
    (0 : ℕ) ∈ {m : ℕ | ∃ t : ℕ, m = 10 * t + 0} ∧
      (0 : ℕ) ∉ Subtype.val '' posResidueClass 0 := by
  refine ⟨⟨0, rfl⟩, ?_⟩
  rintro ⟨x, _, hx0⟩
  have hxpos : 0 < x.val := x.2
  omega

/-- For `1 ≤ k < 10`, `k` lies in `[k]⁺` but not in the shifted class `[0]⁺ + {k}`, since every
element of `[0]⁺` is positive (in fact at least `10`). -/
theorem notMem_add_zero_posResidueClass {k : ℕ} (hk1 : 1 ≤ k) (hk10 : k < 10) :
    (⟨k, hk1⟩ : ℕ+) ∈ posResidueClass (k : ZMod 10) ∧
      (⟨k, hk1⟩ : ℕ+) ∉
        (fun x : ℕ+ ↦ (⟨(x : ℕ) + k, by have := x.pos; omega⟩ : ℕ+)) '' posResidueClass 0 := by
  refine ⟨(mem_posResidueClass_natCast_iff hk10 ⟨k, hk1⟩).mpr ⟨0, by simp⟩, ?_⟩
  rintro ⟨x, _, hx⟩
  have hxval : (x : ℕ) + k = k := congrArg Subtype.val hx
  have hxpos : 0 < (x : ℕ) := x.pos
  omega

/-- At the boundary `k = 0`, the shift identity `[0]⁺ = [0]⁺ + {0}` holds. -/
theorem posResidueClass_zero_eq_add_zero :
    posResidueClass 0 =
      (fun x : ℕ+ ↦ (⟨(x : ℕ) + 0, by have := x.pos; omega⟩ : ℕ+)) '' posResidueClass 0 := by
  ext x
  constructor
  · intro hx
    exact ⟨x, hx, Subtype.ext rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact hy

/-! ### 2. Base-$10$ Expansion Characterization (Equation ``) -/

private lemma exists_base_ten_digits (t : ℕ) :
    ∃ (n : ℕ) (a : Fin n → ℕ),
      1 ≤ n ∧ (∀ i, a i ≤ 9) ∧ ∑ i, a i * 10 ^ i.1 = t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases Nat.lt_or_ge t 10 with ht10 | htge
    · refine ⟨1, fun _ ↦ t, le_rfl, fun _ ↦ by dsimp; omega, ?_⟩
      simp
    · obtain ⟨m, b, hm1, hb9, hsum⟩ := ih (t / 10) (Nat.div_lt_self (by omega) (by norm_num))
      refine ⟨m + 1, Fin.cons (t % 10) b, by omega, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · simp; omega
        · intro j; simpa using hb9 j
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
        have hmul : ∑ j : Fin m, b j * 10 ^ (j.1 + 1) = 10 * ∑ j : Fin m, b j * 10 ^ j.1 := by
          calc ∑ j : Fin m, b j * 10 ^ (j.1 + 1)
              = ∑ j : Fin m, 10 * (b j * 10 ^ j.1) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [pow_succ']
                ring
            _ = 10 * ∑ j : Fin m, b j * 10 ^ j.1 := by rw [← Finset.mul_sum]
        rw [hmul, hsum]
        omega

/-- Base-$10$ expansion characterization of `[k]⁺` for `0 ≤ k < 10`: `x ∈ [k]⁺` if and only if
`x = k + ∑ i : Fin n, a i * 10 ^ (i + 1)` with `1 ≤ n`, `0 ≤ a i ≤ 9`, and `1 ≤ k + ∑ i, a i`. -/
theorem mem_posResidueClass_iff_decimal {k : ℕ} (hk : k < 10) (x : ℕ+) :
    x ∈ posResidueClass (k : ZMod 10) ↔
      ∃ (n : ℕ) (a : Fin n → ℕ),
        1 ≤ n ∧ (∀ i, a i ≤ 9) ∧ 1 ≤ k + ∑ i, a i ∧
          (x : ℕ) = k + ∑ i, a i * 10 ^ (i.1 + 1) := by
  rw [mem_posResidueClass_natCast_iff hk]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨n, a, hn1, ha9, hsum_t⟩ := exists_base_ten_digits t
    refine ⟨n, a, hn1, ha9, ?_, ?_⟩
    · by_cases hk0 : k = 0
      · subst hk0
        have htpos : 1 ≤ t := by
          have hxpos : 1 ≤ (x : ℕ) := x.pos
          omega
        by_contra hsum0
        have hall0 : ∀ i ∈ (Finset.univ : Finset (Fin n)), a i = 0 :=
          (Finset.sum_eq_zero_iff).mp (by omega)
        have ht0 : t = 0 := by
          rw [← hsum_t]
          exact Finset.sum_eq_zero fun i hi ↦ by simp [hall0 i hi]
        omega
      · omega
    · have hmul : ∑ i : Fin n, a i * 10 ^ (i.1 + 1) = 10 * t := by
        calc ∑ i : Fin n, a i * 10 ^ (i.1 + 1)
            = ∑ i : Fin n, 10 * (a i * 10 ^ i.1) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [pow_succ']
              ring
          _ = 10 * ∑ i : Fin n, a i * 10 ^ i.1 := by rw [← Finset.mul_sum]
          _ = 10 * t := by rw [hsum_t]
      omega
  · rintro ⟨n, a, _, _, _, hxeq⟩
    refine ⟨∑ i : Fin n, a i * 10 ^ i.1, ?_⟩
    have hmul : ∑ i : Fin n, a i * 10 ^ (i.1 + 1) = 10 * ∑ i : Fin n, a i * 10 ^ i.1 := by
      calc ∑ i : Fin n, a i * 10 ^ (i.1 + 1)
          = ∑ i : Fin n, 10 * (a i * 10 ^ i.1) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [pow_succ']
            ring
        _ = 10 * ∑ i : Fin n, a i * 10 ^ i.1 := by rw [← Finset.mul_sum]
    omega

/-! ### 3. Parity-Class Transition Rules (Lemma `` and Remark ``) -/

/-- If `x ∈ [2 * k + 1]⁺`, then `PNat.collatzStep x ∈ [6 * k + 4]⁺`. -/
theorem collatzStep_mem_of_mem_two_mul_add_one (k : ℕ) {x : ℕ+}
    (hx : x ∈ posResidueClass ((2 * k + 1 : ℕ) : ZMod 10)) :
    PNat.collatzStep x ∈ posResidueClass ((6 * k + 4 : ℕ) : ZMod 10) := by
  set n : ℕ := (x : ℕ)
  rw [mem_posResidueClass] at hx ⊢
  have hmod : n % 10 = (2 * k + 1) % 10 :=
    (ZMod.natCast_eq_natCast_iff' n (2 * k + 1) 10).mp hx
  have ho : ¬ Even n := by rw [Nat.even_iff]; omega
  rw [PNat.collatzStep_of_odd ho, ZMod.natCast_eq_natCast_iff']
  have hn10 : n % 10 < 10 := Nat.mod_lt n (by omega)
  have hk10 : (2 * k + 1) % 10 < 10 := Nat.mod_lt _ (by omega)
  have hndiv : n = 10 * (n / 10) + n % 10 := (Nat.div_add_mod n 10).symm
  have hkdiv : 2 * k + 1 = 10 * ((2 * k + 1) / 10) + (2 * k + 1) % 10 :=
    (Nat.div_add_mod _ 10).symm
  omega

/-- If `x ∈ [2 * k]⁺`, then `PNat.collatzStep x ∈ [k]⁺ ∪ [k + 5]⁺`. -/
theorem collatzStep_mem_of_mem_two_mul (k : ℕ) {x : ℕ+}
    (hx : x ∈ posResidueClass ((2 * k : ℕ) : ZMod 10)) :
    PNat.collatzStep x ∈
      posResidueClass (k : ZMod 10) ∪ posResidueClass ((k + 5 : ℕ) : ZMod 10) := by
  set n : ℕ := (x : ℕ)
  rw [mem_posResidueClass] at hx
  have hmod : n % 10 = (2 * k) % 10 :=
    (ZMod.natCast_eq_natCast_iff' n (2 * k) 10).mp hx
  have he : Even n := by rw [Nat.even_iff]; omega
  simp only [Set.mem_union, mem_posResidueClass, PNat.collatzStep_of_even he,
    ZMod.natCast_eq_natCast_iff']
  have hn10 : n % 10 < 10 := Nat.mod_lt n (by omega)
  have hk10 : (2 * k) % 10 < 10 := Nat.mod_lt _ (by omega)
  have hndiv : n = 10 * (n / 10) + n % 10 := (Nat.div_add_mod n 10).symm
  have hkdiv : 2 * k = 10 * ((2 * k) / 10) + (2 * k) % 10 :=
    (Nat.div_add_mod _ 10).symm
  omega

/-- Exact image of `[2 * k]⁺` under `PNat.collatzStep`: it equals `[k]⁺ ∪ [k + 5]⁺`. -/
theorem collatzStep_image_two_mul (k : ℕ) :
    PNat.collatzStep '' posResidueClass ((2 * k : ℕ) : ZMod 10) =
      posResidueClass (k : ZMod 10) ∪ posResidueClass ((k + 5 : ℕ) : ZMod 10) := by
  ext y
  have hypos : 0 < (y : ℕ) := y.pos
  simp only [Set.mem_image, Set.mem_union]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact collatzStep_mem_of_mem_two_mul k hx
  · intro hy
    let z : ℕ+ := ⟨2 * (y : ℕ), by omega⟩
    have he : Even (z : ℕ) := ⟨(y : ℕ), by dsimp [z]; omega⟩
    refine ⟨z, ?_, ?_⟩
    · rw [mem_posResidueClass, ZMod.natCast_eq_natCast_iff']
      dsimp [z]
      rcases hy with hy1 | hy2
      · rw [mem_posResidueClass, ZMod.natCast_eq_natCast_iff'] at hy1
        omega
      · rw [mem_posResidueClass, ZMod.natCast_eq_natCast_iff'] at hy2
        omega
    · apply Subtype.ext
      change ((PNat.collatzStep z : ℕ+) : ℕ) = (y : ℕ)
      rw [PNat.collatzStep_of_even he]
      dsimp [z]
      omega

/-- `(P0)`: `PNat.collatzStep '' [0]⁺ = [5]⁺ ∪ [0]⁺`. -/
theorem collatzStep_image_zero :
    PNat.collatzStep '' posResidueClass 0 = posResidueClass 5 ∪ posResidueClass 0 := by
  simpa [Set.union_comm] using collatzStep_image_two_mul 0

/-- `(P1)`: `PNat.collatzStep '' [1]⁺ ⊆ [4]⁺`. -/
theorem collatzStep_image_one_subset :
    PNat.collatzStep '' posResidueClass 1 ⊆ posResidueClass 4 := by
  rintro _ ⟨x, hx, rfl⟩
  simpa using collatzStep_mem_of_mem_two_mul_add_one 0 hx

/-- `(P2)`: `PNat.collatzStep '' [2]⁺ = [1]⁺ ∪ [6]⁺`. -/
theorem collatzStep_image_two :
    PNat.collatzStep '' posResidueClass 2 = posResidueClass 1 ∪ posResidueClass 6 := by
  simpa using collatzStep_image_two_mul 1

/-- `(P3)`: `PNat.collatzStep '' [3]⁺ ⊆ [0]⁺`. -/
theorem collatzStep_image_three_subset :
    PNat.collatzStep '' posResidueClass 3 ⊆ posResidueClass 0 := by
  rintro _ ⟨x, hx, rfl⟩
  have h := collatzStep_mem_of_mem_two_mul_add_one 1 hx
  rw [mem_posResidueClass] at h ⊢
  exact h

/-- `(P4)`: `PNat.collatzStep '' [4]⁺ = [2]⁺ ∪ [7]⁺`. -/
theorem collatzStep_image_four :
    PNat.collatzStep '' posResidueClass 4 = posResidueClass 2 ∪ posResidueClass 7 := by
  simpa using collatzStep_image_two_mul 2

/-- `(P5)`: `PNat.collatzStep '' [5]⁺ ⊆ [6]⁺`. -/
theorem collatzStep_image_five_subset :
    PNat.collatzStep '' posResidueClass 5 ⊆ posResidueClass 6 := by
  rintro _ ⟨x, hx, rfl⟩
  have h := collatzStep_mem_of_mem_two_mul_add_one 2 hx
  rw [mem_posResidueClass] at h ⊢
  exact h

/-- `(P6)`: `PNat.collatzStep '' [6]⁺ = [8]⁺ ∪ [3]⁺`. -/
theorem collatzStep_image_six :
    PNat.collatzStep '' posResidueClass 6 = posResidueClass 8 ∪ posResidueClass 3 := by
  simpa [Set.union_comm] using collatzStep_image_two_mul 3

/-- `(P7)`: `PNat.collatzStep '' [7]⁺ ⊆ [2]⁺`. -/
theorem collatzStep_image_seven_subset :
    PNat.collatzStep '' posResidueClass 7 ⊆ posResidueClass 2 := by
  rintro _ ⟨x, hx, rfl⟩
  have h := collatzStep_mem_of_mem_two_mul_add_one 3 hx
  rw [mem_posResidueClass] at h ⊢
  exact h

/-- `(P8)`: `PNat.collatzStep '' [8]⁺ = [4]⁺ ∪ [9]⁺`. -/
theorem collatzStep_image_eight :
    PNat.collatzStep '' posResidueClass 8 = posResidueClass 4 ∪ posResidueClass 9 := by
  simpa using collatzStep_image_two_mul 4

/-- `(P9)`: `PNat.collatzStep '' [9]⁺ ⊆ [8]⁺`. -/
theorem collatzStep_image_nine_subset :
    PNat.collatzStep '' posResidueClass 9 ⊆ posResidueClass 8 := by
  rintro _ ⟨x, hx, rfl⟩
  have h := collatzStep_mem_of_mem_two_mul_add_one 4 hx
  rw [mem_posResidueClass] at h ⊢
  exact h

end Papers.arxiv_2102_02650
