/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phanjoubam Chinglensana, Sainkupar Mn
   Mawiong, "On Sombor coindex of graphs", arXiv:2109.03108, https://arxiv.org/abs/2109.03108,
   DOI: https://doi.org/10.22049/CCO.2022.27751.1343. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.Coindex
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Positivity

/-!
# Relations Between Sombor Coindex and Other Topological Coindices

Formalization of Section 4 (`main.tex` L228–270) of Phanjoubam Chinglensana and Sainkupar Mn
Mawiong, *On Sombor coindex of graphs* (`arXiv:2109.03108v2`):

1. **Pólya–Szegő inequality and equality characterization** (``):
   - `polyaSzego_ineq`: upper bound on
     $\left(\sum x_k^2\right)\left(\sum y_k^2\right) / \left(\sum x_k y_k\right)^2$.
   - `polyaSzego_const_one_witness` & `polyaSzego_literal_iff_false`: disproof of the literal
     equality characterization for constant sequences (`m = 1, x = y = 1, a = A = b = B = 1`,
     where equality holds while $p = 1/2 \notin \mathbb{N}$).
   - `polyaSzego_eq_iff`: exact repaired equality characterization splitting `a = A ∧ b = B`
     from `(a, b) ≠ (A, B)`.
2. **Forgotten coindex upper bound** (Remark 4.2):
   `somborCoindex_le_sqrt_card_compl_mul_forgottenCoindex` and regular equality
   `IsRegular.somborCoindex_eq_sqrt_card_compl_mul_forgottenCoindex`.
3. **Forgotten coindex lower bound** (Theorem 4.3):
   `sqrt_card_compl_mul_forgottenCoindex_le_somborCoindex` and regular equality
   `IsRegular.sqrt_card_compl_mul_forgottenCoindex_eq_somborCoindex`.
4. **First Zagreb coindex lower bound** (Theorem 4.4):
   `two_mul_sqrt_card_compl_mul_maxDegree_mul_firstZagrebCoindex_le` and regular equality
   `IsRegular.two_mul_sqrt_card_compl_mul_maxDegree_mul_firstZagrebCoindex_eq`.
5. **Second Zagreb coindex upper bound** (Theorem 4.5):
   `somborCoindex_le_sqrt_secondZagrebCoindex` and regular equality
   `IsRegular.somborCoindex_eq_sqrt_secondZagrebCoindex`.
6. **Non-vacuity witness**: `nonRegular_posMinDegree_witness` on `SimpleGraph.pathGraph 4`.
-/

public section

open scoped BigOperators Finset

namespace Papers.arxiv_2109_03108

/-! ### 1. Pólya–Szegő Inequality and Equality Characterization -/

section PolyaSzego

private lemma polyaSzego_term_nonneg {x y a A b B : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : a ≤ x ∧ x ≤ A) (hy : b ≤ y ∧ y ≤ B) :
    0 ≤ (B * x - a * y) * (A * y - b * x) := by
  have h1 : 0 ≤ B * x - a * y := by
    have hB : 0 ≤ B := le_trans hb.le (le_trans hy.1 hy.2)
    have : B * x - a * y = B * (x - a) + a * (B - y) := by ring
    rw [this]
    exact add_nonneg (mul_nonneg hB (sub_nonneg.mpr hx.1))
      (mul_nonneg ha.le (sub_nonneg.mpr hy.2))
  have h2 : 0 ≤ A * y - b * x := by
    have hA : 0 ≤ A := le_trans ha.le (le_trans hx.1 hx.2)
    have : A * y - b * x = A * (y - b) + b * (A - x) := by ring
    rw [this]
    exact add_nonneg (mul_nonneg hA (sub_nonneg.mpr hy.1))
      (mul_nonneg hb.le (sub_nonneg.mpr hx.2))
  exact mul_nonneg h1 h2

private lemma polyaSzego_factor_left_eq_zero_iff {x y a B : ℝ} (ha : 0 < a) (hB : 0 < B)
    (hax : a ≤ x) (hyB : y ≤ B) :
    B * x - a * y = 0 ↔ x = a ∧ y = B := by
  have hid : B * x - a * y = B * (x - a) + a * (B - y) := by ring
  rw [hid]
  have h1 : 0 ≤ B * (x - a) := mul_nonneg hB.le (sub_nonneg.mpr hax)
  have h2 : 0 ≤ a * (B - y) := mul_nonneg ha.le (sub_nonneg.mpr hyB)
  constructor
  · intro h
    have hz1 : B * (x - a) = 0 := by linarith
    have hz2 : a * (B - y) = 0 := by linarith
    rcases mul_eq_zero.mp hz1 with hB0 | hx0
    · linarith
    · rcases mul_eq_zero.mp hz2 with ha0 | hy0
      · linarith
      · exact ⟨sub_eq_zero.mp hx0, (sub_eq_zero.mp hy0).symm⟩
  · rintro ⟨rfl, rfl⟩
    ring

private lemma polyaSzego_factor_right_eq_zero_iff {x y A b : ℝ} (hb : 0 < b) (hA : 0 < A)
    (hxA : x ≤ A) (hby : b ≤ y) :
    A * y - b * x = 0 ↔ x = A ∧ y = b := by
  have hid : A * y - b * x = A * (y - b) + b * (A - x) := by ring
  rw [hid]
  have h1 : 0 ≤ A * (y - b) := mul_nonneg hA.le (sub_nonneg.mpr hby)
  have h2 : 0 ≤ b * (A - x) := mul_nonneg hb.le (sub_nonneg.mpr hxA)
  constructor
  · intro h
    have hz1 : A * (y - b) = 0 := by linarith
    have hz2 : b * (A - x) = 0 := by linarith
    rcases mul_eq_zero.mp hz1 with hA0 | hy0
    · linarith
    · rcases mul_eq_zero.mp hz2 with hb0 | hx0
      · linarith
      · exact ⟨(sub_eq_zero.mp hx0).symm, sub_eq_zero.mp hy0⟩
  · rintro ⟨rfl, rfl⟩
    ring

private lemma polyaSzego_sum_identity {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (a A b B : ℝ) :
    ∑ k ∈ s, (B * x k - a * y k) * (A * y k - b * x k) =
      (a * b + A * B) * (∑ k ∈ s, x k * y k) -
        (b * B * (∑ k ∈ s, x k ^ 2) + a * A * (∑ k ∈ s, y k ^ 2)) := by
  have hcongr : ∑ k ∈ s, (B * x k - a * y k) * (A * y k - b * x k) =
      ∑ k ∈ s, ((a * b + A * B) * (x k * y k) -
        (b * B * x k ^ 2 + a * A * y k ^ 2)) :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hcongr, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum]

private lemma polyaSzego_ineq_finset {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (x y : ι → ℝ) {a A b B : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : ∀ k ∈ s, a ≤ x k ∧ x k ≤ A) (hy : ∀ k ∈ s, b ≤ y k ∧ y k ≤ B) :
    (∑ k ∈ s, x k ^ 2) * (∑ k ∈ s, y k ^ 2) / (∑ k ∈ s, x k * y k) ^ 2 ≤
      (a * b + A * B) ^ 2 / (4 * a * b * A * B) := by
  obtain ⟨k₀, hk₀⟩ := hs
  have hA : 0 < A := lt_of_lt_of_le ha (le_trans (hx k₀ hk₀).1 (hx k₀ hk₀).2)
  have hB : 0 < B := lt_of_lt_of_le hb (le_trans (hy k₀ hk₀).1 (hy k₀ hk₀).2)
  set X2 := ∑ k ∈ s, x k ^ 2
  set Y2 := ∑ k ∈ s, y k ^ 2
  set S := ∑ k ∈ s, x k * y k
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun k hk ↦ mul_pos (lt_of_lt_of_le ha (hx k hk).1)
      (lt_of_lt_of_le hb (hy k hk).1)) ⟨k₀, hk₀⟩
  have hsum_nn : 0 ≤ ∑ k ∈ s, (B * x k - a * y k) * (A * y k - b * x k) :=
    Finset.sum_nonneg fun k hk ↦ polyaSzego_term_nonneg ha hb (hx k hk) (hy k hk)
  rw [polyaSzego_sum_identity] at hsum_nn
  have hmid : b * B * X2 + a * A * Y2 ≤ (a * b + A * B) * S := sub_nonneg.mp hsum_nn
  have hmid_nn : 0 ≤ b * B * X2 + a * A * Y2 := by
    have hX2 : 0 ≤ X2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hY2 : 0 ≤ Y2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    positivity
  have hsq1 : 4 * a * b * A * B * X2 * Y2 ≤ (b * B * X2 + a * A * Y2) ^ 2 := by
    have hdiff : (b * B * X2 + a * A * Y2) ^ 2 - 4 * a * b * A * B * X2 * Y2 =
        (b * B * X2 - a * A * Y2) ^ 2 := by ring
    nlinarith [sq_nonneg (b * B * X2 - a * A * Y2)]
  have hsq2 : (b * B * X2 + a * A * Y2) ^ 2 ≤ ((a * b + A * B) * S) ^ 2 :=
    pow_le_pow_left₀ hmid_nn hmid 2
  have hmain : 4 * a * b * A * B * (X2 * Y2) ≤ (a * b + A * B) ^ 2 * S ^ 2 := by
    have h12 : 4 * a * b * A * B * X2 * Y2 ≤ ((a * b + A * B) * S) ^ 2 := le_trans hsq1 hsq2
    linarith [show ((a * b + A * B) * S) ^ 2 = (a * b + A * B) ^ 2 * S ^ 2 by ring,
      show 4 * a * b * A * B * (X2 * Y2) = 4 * a * b * A * B * X2 * Y2 by ring]
  rw [div_le_div_iff₀ (sq_pos_of_pos hS_pos) (by positivity)]
  linarith

/-- **Pólya–Szegő inequality** for positive finite sequences bounded in $[a, A]$ and $[b, B]$. -/
theorem polyaSzego_ineq {m : ℕ} (hm : 0 < m) (x y : Fin m → ℝ) {a A b B : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : ∀ k, a ≤ x k ∧ x k ≤ A) (hy : ∀ k, b ≤ y k ∧ y k ≤ B) :
    (∑ k, x k ^ 2) * (∑ k, y k ^ 2) / (∑ k, x k * y k) ^ 2 ≤
      (a * b + A * B) ^ 2 / (4 * a * b * A * B) :=
  polyaSzego_ineq_finset Finset.univ ⟨⟨0, hm⟩, Finset.mem_univ _⟩ x y ha hb
    (fun k _ ↦ hx k) (fun k _ ↦ hy k)

/-- Explicit constant-sequence counterexample to the literal equality characterization of the
Pólya–Szegő inequality: for $m = 1$ and $x = y = a = A = b = B = 1$, equality holds while
$p = m (A/a) / (A/a + B/b) = 1/2$ is neither a natural number nor an integer. -/
theorem polyaSzego_const_one_witness :
    let x : Fin 1 → ℝ := fun _ ↦ 1
    let y : Fin 1 → ℝ := fun _ ↦ 1
    (∑ k, x k ^ 2) * (∑ k, y k ^ 2) / (∑ k, x k * y k) ^ 2 = 1 ∧
      ((1 : ℝ) * 1 + 1 * 1) ^ 2 / (4 * 1 * 1 * 1 * 1) = 1 ∧
      (¬ ∃ p : ℕ, (p : ℝ) = (1 : ℝ) * (1 / 1) / (1 / 1 + 1 / 1)) ∧
      (¬ ∃ p : ℤ, (p : ℝ) = (1 : ℝ) * (1 / 1) / (1 / 1 + 1 / 1)) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rintro ⟨p, hp⟩
    have hpval : (p : ℝ) = 1 / 2 := by norm_num at hp; exact hp
    have h0 : 0 < p := Nat.cast_pos.mp (by rw [hpval]; norm_num)
    have h1 : p < 1 := Nat.cast_lt.mp (by rw [hpval]; norm_num : (p : ℝ) < ((1 : ℕ) : ℝ))
    omega
  · rintro ⟨p, hp⟩
    have hpval : (p : ℝ) = 1 / 2 := by norm_num at hp; exact hp
    have h0 : (0 : ℤ) < p := Int.cast_pos.mp (by rw [hpval]; norm_num)
    have h1 : p < 1 := (Int.cast_lt (R := ℝ)).mp (by rw [hpval]; norm_num : (p : ℝ) < ((1 : ℤ) : ℝ))
    omega

/-- Disproof of the literal `iff` equality clause in the Pólya–Szegő inequality when the
degenerate constant-bound case `a = A ∧ b = B` is omitted. -/
theorem polyaSzego_literal_iff_false :
    ¬ (∀ (m : ℕ), 0 < m → ∀ (x y : Fin m → ℝ) (a A b B : ℝ),
      0 < a → 0 < b → (∀ k, a ≤ x k ∧ x k ≤ A) → (∀ k, b ≤ y k ∧ y k ≤ B) →
      (((∑ k, x k ^ 2) * (∑ k, y k ^ 2) / (∑ k, x k * y k) ^ 2 =
          (a * b + A * B) ^ 2 / (4 * a * b * A * B)) ↔
        ∃ (p q : ℕ) (P Q : Finset (Fin m)), Disjoint P Q ∧ P ∪ Q = Finset.univ ∧
          P.card = p ∧ Q.card = q ∧
          (p : ℝ) = (m : ℝ) * (A / a) / (A / a + B / b) ∧
          (q : ℝ) = (m : ℝ) * (B / b) / (A / a + B / b) ∧
          (∀ k ∈ P, x k = a ∧ y k = B) ∧ (∀ k ∈ Q, x k = A ∧ y k = b))) := by
  intro h
  have hiff := h 1 Nat.one_pos (fun _ ↦ 1) (fun _ ↦ 1) 1 1 1 1
    zero_lt_one zero_lt_one (fun _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
  have heq : (∑ _k : Fin 1, (1 : ℝ) ^ 2) * (∑ _k : Fin 1, (1 : ℝ) ^ 2) /
      (∑ _k : Fin 1, (1 : ℝ) * 1) ^ 2 =
      ((1 : ℝ) * 1 + 1 * 1) ^ 2 / (4 * 1 * 1 * 1 * 1) := by norm_num
  obtain ⟨p, _, _, _, _, _, _, _, hp, -⟩ := hiff.mp heq
  exact polyaSzego_const_one_witness.2.2.1 ⟨p, by simpa using hp⟩

/-- Repaired exact equality characterization for the Pólya–Szegő inequality, splitting the
constant-bound case `a = A ∧ b = B` from the two-point partition case. -/
theorem polyaSzego_eq_iff {m : ℕ} (hm : 0 < m) (x y : Fin m → ℝ) {a A b B : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : ∀ k, a ≤ x k ∧ x k ≤ A) (hy : ∀ k, b ≤ y k ∧ y k ≤ B) :
    (∑ k, x k ^ 2) * (∑ k, y k ^ 2) / (∑ k, x k * y k) ^ 2 =
        (a * b + A * B) ^ 2 / (4 * a * b * A * B) ↔
      (a = A ∧ b = B) ∨
        ∃ (p q : ℕ) (P Q : Finset (Fin m)), Disjoint P Q ∧ P ∪ Q = Finset.univ ∧
          P.card = p ∧ Q.card = q ∧
          (p : ℝ) = (m : ℝ) * (A / a) / (A / a + B / b) ∧
          (q : ℝ) = (m : ℝ) * (B / b) / (A / a + B / b) ∧
          (∀ k ∈ P, x k = a ∧ y k = B) ∧ (∀ k ∈ Q, x k = A ∧ y k = b) := by
  let k₀ : Fin m := ⟨0, hm⟩
  have haA : a ≤ A := le_trans (hx k₀).1 (hx k₀).2
  have hbB : b ≤ B := le_trans (hy k₀).1 (hy k₀).2
  have hA : 0 < A := lt_of_lt_of_le ha haA
  have hB : 0 < B := lt_of_lt_of_le hb hbB
  set X2 := ∑ k : Fin m, x k ^ 2
  set Y2 := ∑ k : Fin m, y k ^ 2
  set S := ∑ k : Fin m, x k * y k
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun k _ ↦ mul_pos (lt_of_lt_of_le ha (hx k).1)
      (lt_of_lt_of_le hb (hy k).1)) ⟨k₀, Finset.mem_univ _⟩
  have hden1 : S ^ 2 ≠ 0 := (sq_pos_of_pos hS_pos).ne'
  have hden2 : 4 * a * b * A * B ≠ 0 := by positivity
  constructor
  · intro heq
    by_cases hconst : a = A ∧ b = B
    · exact Or.inl hconst
    · refine Or.inr ?_
      have hcross : 4 * a * b * A * B * X2 * Y2 = (a * b + A * B) ^ 2 * S ^ 2 := by
        have := (div_eq_div_iff hden1 hden2).mp heq
        linarith
      have hsum_nn : 0 ≤ ∑ k : Fin m, (B * x k - a * y k) * (A * y k - b * x k) :=
        Finset.sum_nonneg fun k _ ↦ polyaSzego_term_nonneg ha hb (hx k) (hy k)
      have hid := polyaSzego_sum_identity Finset.univ x y a A b B
      have hmid : b * B * X2 + a * A * Y2 ≤ (a * b + A * B) * S := by linarith
      have hmid_nn : 0 ≤ b * B * X2 + a * A * Y2 := by
        have hX2 : 0 ≤ X2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hY2 : 0 ≤ Y2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        positivity
      have hsq1 : 4 * a * b * A * B * X2 * Y2 ≤ (b * B * X2 + a * A * Y2) ^ 2 := by
        have hdiff : (b * B * X2 + a * A * Y2) ^ 2 - 4 * a * b * A * B * X2 * Y2 =
            (b * B * X2 - a * A * Y2) ^ 2 := by ring
        nlinarith [sq_nonneg (b * B * X2 - a * A * Y2)]
      have hsq2 : (b * B * X2 + a * A * Y2) ^ 2 ≤ ((a * b + A * B) * S) ^ 2 :=
        pow_le_pow_left₀ hmid_nn hmid 2
      have hsq_top : ((a * b + A * B) * S) ^ 2 = 4 * a * b * A * B * X2 * Y2 := by
        rw [mul_pow, ← hcross]
      have hsq_eq1 : (b * B * X2 + a * A * Y2) ^ 2 = 4 * a * b * A * B * X2 * Y2 :=
        le_antisymm (hsq_top ▸ hsq2) hsq1
      have hbal : b * B * X2 = a * A * Y2 := by
        have hdiff : (b * B * X2 - a * A * Y2) ^ 2 =
            (b * B * X2 + a * A * Y2) ^ 2 - 4 * a * b * A * B * X2 * Y2 := by ring
        rw [hsq_eq1, sub_self] at hdiff
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
      have hsq_eq2 : (b * B * X2 + a * A * Y2) ^ 2 = ((a * b + A * B) * S) ^ 2 :=
        hsq_eq1.trans hsq_top.symm
      have hmid_eq : b * B * X2 + a * A * Y2 = (a * b + A * B) * S :=
        (sq_eq_sq₀ hmid_nn (by positivity)).mp hsq_eq2
      have hsum_zero : ∑ k : Fin m, (B * x k - a * y k) * (A * y k - b * x k) = 0 := by
        rw [hid, hmid_eq, sub_self]
      have hterm_zero : ∀ k ∈ (Finset.univ : Finset (Fin m)),
          (B * x k - a * y k) * (A * y k - b * x k) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
          polyaSzego_term_nonneg ha hb (hx k) (hy k)).mp hsum_zero
      have hcases : ∀ k : Fin m, (x k = a ∧ y k = B) ∨ (x k = A ∧ y k = b) := fun k ↦ by
        rcases mul_eq_zero.mp (hterm_zero k (Finset.mem_univ k)) with hL | hR
        · exact Or.inl ((polyaSzego_factor_left_eq_zero_iff ha hB (hx k).1 (hy k).2).mp hL)
        · exact Or.inr ((polyaSzego_factor_right_eq_zero_iff hb hA (hx k).2 (hy k).1).mp hR)
      let P : Finset (Fin m) := Finset.univ.filter fun k ↦ x k = a ∧ y k = B
      let Q : Finset (Fin m) := Finset.univ.filter fun k ↦ x k = A ∧ y k = b
      have hdisj : Disjoint P Q := Finset.disjoint_left.mpr fun k hkP hkQ ↦ by
        simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hkP hkQ
        exact hconst ⟨hkP.1.symm.trans hkQ.1, hkQ.2.symm.trans hkP.2⟩
      have hunion : P ∪ Q = Finset.univ := by
        ext k
        simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact hcases k
      have hcard_sum : (P.card : ℝ) + (Q.card : ℝ) = (m : ℝ) := by
        have hc : P.card + Q.card = m := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
        exact_mod_cast hc
      have hX2_eq : X2 = (P.card : ℝ) * a ^ 2 + (Q.card : ℝ) * A ^ 2 := by
        have hP : ∑ k ∈ P, x k ^ 2 = (P.card : ℝ) * a ^ 2 := by
          rw [Finset.sum_congr rfl fun k hk ↦ by
            simp only [P, Finset.mem_filter] at hk; rw [hk.2.1],
            Finset.sum_const, nsmul_eq_mul]
        have hQ : ∑ k ∈ Q, x k ^ 2 = (Q.card : ℝ) * A ^ 2 := by
          rw [Finset.sum_congr rfl fun k hk ↦ by
            simp only [Q, Finset.mem_filter] at hk; rw [hk.2.1],
            Finset.sum_const, nsmul_eq_mul]
        rw [show X2 = ∑ k ∈ P ∪ Q, x k ^ 2 by rw [hunion], Finset.sum_union hdisj, hP, hQ]
      have hY2_eq : Y2 = (P.card : ℝ) * B ^ 2 + (Q.card : ℝ) * b ^ 2 := by
        have hP : ∑ k ∈ P, y k ^ 2 = (P.card : ℝ) * B ^ 2 := by
          rw [Finset.sum_congr rfl fun k hk ↦ by
            simp only [P, Finset.mem_filter] at hk; rw [hk.2.2],
            Finset.sum_const, nsmul_eq_mul]
        have hQ : ∑ k ∈ Q, y k ^ 2 = (Q.card : ℝ) * b ^ 2 := by
          rw [Finset.sum_congr rfl fun k hk ↦ by
            simp only [Q, Finset.mem_filter] at hk; rw [hk.2.2],
            Finset.sum_const, nsmul_eq_mul]
        rw [show Y2 = ∑ k ∈ P ∪ Q, y k ^ 2 by rw [hunion], Finset.sum_union hdisj, hP, hQ]
      have hAB_ab : 0 < A * B - a * b := by
        rcases lt_or_eq_of_le haA with ha_lt | ha_eq
        · nlinarith
        · have hb_lt : b < B := lt_of_le_of_ne hbB fun h ↦ hconst ⟨ha_eq, h⟩
          nlinarith
      have hrel_prod : (P.card : ℝ) * a * B = (Q.card : ℝ) * A * b := by
        have hdiff : (A * B - a * b) * ((Q.card : ℝ) * A * b - (P.card : ℝ) * a * B) =
            b * B * ((P.card : ℝ) * a ^ 2 + (Q.card : ℝ) * A ^ 2) -
              a * A * ((P.card : ℝ) * B ^ 2 + (Q.card : ℝ) * b ^ 2) := by ring
        rw [← hX2_eq, ← hY2_eq, hbal, sub_self] at hdiff
        rcases mul_eq_zero.mp hdiff with hz | hz
        · linarith
        · linarith
      have hden_ratio : 0 < A / a + B / b := by positivity
      have ha0 : a ≠ 0 := ha.ne'
      have hb0 : b ≠ 0 := hb.ne'
      have hp_eq : (P.card : ℝ) = (m : ℝ) * (A / a) / (A / a + B / b) := by
        apply eq_div_of_mul_eq hden_ratio.ne'
        have h1 : (P.card : ℝ) * (A * b + a * B) = (m : ℝ) * (A * b) := by
          calc (P.card : ℝ) * (A * b + a * B)
              = (P.card : ℝ) * A * b + (P.card : ℝ) * a * B := by ring
            _ = (P.card : ℝ) * A * b + (Q.card : ℝ) * A * b := by rw [hrel_prod]
            _ = ((P.card : ℝ) + (Q.card : ℝ)) * (A * b) := by ring
            _ = (m : ℝ) * (A * b) := by rw [hcard_sum]
        field_simp
        linarith
      have hq_eq : (Q.card : ℝ) = (m : ℝ) * (B / b) / (A / a + B / b) := by
        apply eq_div_of_mul_eq hden_ratio.ne'
        have h1 : (Q.card : ℝ) * (A * b + a * B) = (m : ℝ) * (a * B) := by
          calc (Q.card : ℝ) * (A * b + a * B)
              = (Q.card : ℝ) * A * b + (Q.card : ℝ) * a * B := by ring
            _ = (P.card : ℝ) * a * B + (Q.card : ℝ) * a * B := by rw [hrel_prod]
            _ = ((P.card : ℝ) + (Q.card : ℝ)) * (a * B) := by ring
            _ = (m : ℝ) * (a * B) := by rw [hcard_sum]
        field_simp
        linarith
      refine ⟨P.card, Q.card, P, Q, hdisj, hunion, rfl, rfl, hp_eq, hq_eq, ?_, ?_⟩
      · intro k hk; simp only [P, Finset.mem_filter] at hk; exact hk.2
      · intro k hk; simp only [Q, Finset.mem_filter] at hk; exact hk.2
  · rintro (⟨rfl, rfl⟩ | ⟨p, q, P, Q, hdisj, hunion, hp_c, hq_c, hp, hq, hP, hQ⟩)
    · have hX2 : X2 = (m : ℝ) * a ^ 2 := by
        have : ∀ k : Fin m, x k ^ 2 = a ^ 2 := fun k ↦ by
          rw [le_antisymm (hx k).2 (hx k).1]
        simp [X2, this]
      have hY2 : Y2 = (m : ℝ) * b ^ 2 := by
        have : ∀ k : Fin m, y k ^ 2 = b ^ 2 := fun k ↦ by
          rw [le_antisymm (hy k).2 (hy k).1]
        simp [Y2, this]
      have hS : S = (m : ℝ) * (a * b) := by
        have : ∀ k : Fin m, x k * y k = a * b := fun k ↦ by
          rw [le_antisymm (hx k).2 (hx k).1, le_antisymm (hy k).2 (hy k).1]
        simp [S, this]
      rw [hX2, hY2, hS]
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have ha0 : a ≠ 0 := ha.ne'
      have hb0 : b ≠ 0 := hb.ne'
      field_simp
      ring
    · have hX2_eq : X2 = (p : ℝ) * a ^ 2 + (q : ℝ) * A ^ 2 := by
        have hPsum : ∑ k ∈ P, x k ^ 2 = (p : ℝ) * a ^ 2 := by
          rw [Finset.sum_congr rfl fun k hk ↦ by rw [(hP k hk).1], Finset.sum_const, hp_c,
            nsmul_eq_mul]
        have hQsum : ∑ k ∈ Q, x k ^ 2 = (q : ℝ) * A ^ 2 := by
          rw [Finset.sum_congr rfl fun k hk ↦ by rw [(hQ k hk).1], Finset.sum_const, hq_c,
            nsmul_eq_mul]
        rw [show X2 = ∑ k ∈ P ∪ Q, x k ^ 2 by rw [hunion], Finset.sum_union hdisj, hPsum, hQsum]
      have hY2_eq : Y2 = (p : ℝ) * B ^ 2 + (q : ℝ) * b ^ 2 := by
        have hPsum : ∑ k ∈ P, y k ^ 2 = (p : ℝ) * B ^ 2 := by
          rw [Finset.sum_congr rfl fun k hk ↦ by rw [(hP k hk).2], Finset.sum_const, hp_c,
            nsmul_eq_mul]
        have hQsum : ∑ k ∈ Q, y k ^ 2 = (q : ℝ) * b ^ 2 := by
          rw [Finset.sum_congr rfl fun k hk ↦ by rw [(hQ k hk).2], Finset.sum_const, hq_c,
            nsmul_eq_mul]
        rw [show Y2 = ∑ k ∈ P ∪ Q, y k ^ 2 by rw [hunion], Finset.sum_union hdisj, hPsum, hQsum]
      have hS_eq : S = (p : ℝ) * a * B + (q : ℝ) * A * b := by
        have hPsum : ∑ k ∈ P, x k * y k = (p : ℝ) * a * B := by
          rw [Finset.sum_congr rfl fun k hk ↦ by rw [(hP k hk).1, (hP k hk).2],
            Finset.sum_const, hp_c, nsmul_eq_mul, mul_assoc]
        have hQsum : ∑ k ∈ Q, x k * y k = (q : ℝ) * A * b := by
          rw [Finset.sum_congr rfl fun k hk ↦ by rw [(hQ k hk).1, (hQ k hk).2],
            Finset.sum_const, hq_c, nsmul_eq_mul, mul_assoc]
        rw [show S = ∑ k ∈ P ∪ Q, x k * y k by rw [hunion], Finset.sum_union hdisj, hPsum, hQsum]
      have hrel_prod : (p : ℝ) * a * B = (q : ℝ) * A * b := by
        have hden_ratio : (A / a + B / b) ≠ 0 := by positivity
        have hp' : (p : ℝ) * (A / a + B / b) = (m : ℝ) * (A / a) := by
          rw [hp, div_mul_cancel₀ _ hden_ratio]
        have hq' : (q : ℝ) * (A / a + B / b) = (m : ℝ) * (B / b) := by
          rw [hq, div_mul_cancel₀ _ hden_ratio]
        have ha0 : a ≠ 0 := ha.ne'
        have hb0 : b ≠ 0 := hb.ne'
        have hmul : (p : ℝ) * (B / b) * (A / a + B / b) =
            (q : ℝ) * (A / a) * (A / a + B / b) := by
          calc (p : ℝ) * (B / b) * (A / a + B / b)
              = (B / b) * ((p : ℝ) * (A / a + B / b)) := by ring
            _ = (B / b) * ((m : ℝ) * (A / a)) := by rw [hp']
            _ = (A / a) * ((m : ℝ) * (B / b)) := by ring
            _ = (A / a) * ((q : ℝ) * (A / a + B / b)) := by rw [hq']
            _ = (q : ℝ) * (A / a) * (A / a + B / b) := by ring
        have hrat : (p : ℝ) * (B / b) = (q : ℝ) * (A / a) := mul_right_cancel₀ hden_ratio hmul
        field_simp at hrat
        linarith
      have hbal : b * B * X2 = a * A * Y2 := by
        rw [hX2_eq, hY2_eq]
        have hdiff : b * B * ((p : ℝ) * a ^ 2 + (q : ℝ) * A ^ 2) -
            a * A * ((p : ℝ) * B ^ 2 + (q : ℝ) * b ^ 2) =
            (A * B - a * b) * ((q : ℝ) * A * b - (p : ℝ) * a * B) := by ring
        rw [sub_eq_zero.mpr hrel_prod.symm, mul_zero] at hdiff
        linarith
      have hsum_eq : b * B * X2 + a * A * Y2 = (a * b + A * B) * S := by
        rw [hX2_eq, hY2_eq, hS_eq]
        ring
      have hcross : 4 * a * b * A * B * X2 * Y2 = (a * b + A * B) ^ 2 * S ^ 2 := by
        have h1 : 4 * a * b * A * B * X2 * Y2 = (b * B * X2 + a * A * Y2) ^ 2 := by
          have : (b * B * X2 - a * A * Y2) ^ 2 = 0 := by rw [hbal, sub_self, zero_pow two_ne_zero]
          linarith
        rw [h1, hsum_eq]
        ring
      rw [div_eq_div_iff hden1 hden2]
      linarith

end PolyaSzego

/-! ### 2. Cauchy–Schwarz Upper Bound via Forgotten Coindex -/

section ForgottenUpperBound

/-- Cauchy–Schwarz upper bound on the Sombor coindex in terms of the complement edge count and
the forgotten coindex: $\overline{SO}(G) \le \sqrt{\overline{m}\,\overline{F}(G)}$. -/
theorem somborCoindex_le_sqrt_card_compl_mul_forgottenCoindex
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.somborCoindex ≤ Real.sqrt ((#Gᶜ.edgeFinset : ℝ) * G.forgottenCoindex) := by
  let f : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u v ↦ Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2),
      fun _ _ ↦ by dsimp only; rw [add_comm]⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Gᶜ.edgeFinset f (fun _ ↦ (1 : ℝ))
  have hsum_f : ∑ e ∈ Gᶜ.edgeFinset, f e * 1 = G.somborCoindex := by
    rw [G.somborCoindex_def, G.edgeDegreeCoindexSum_eq_sum_compl_edgeFinset]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_one _
  have hsum_f2 : ∑ e ∈ Gᶜ.edgeFinset, f e ^ 2 = G.forgottenCoindex := by
    rw [G.forgottenCoindex_eq_edgeDegreeCoindexSum, G.edgeDegreeCoindexSum_eq_sum_compl_edgeFinset]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v => simp only [f, Sym2.lift_mk]; exact Real.sq_sqrt (by positivity)
  have hsum_one : ∑ _e ∈ Gᶜ.edgeFinset, (1 : ℝ) ^ 2 = (#Gᶜ.edgeFinset : ℝ) := by simp
  rw [hsum_f, hsum_f2, hsum_one] at hcs
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- Equality in the Cauchy–Schwarz forgotten-coindex bound holds for every regular graph. -/
theorem IsRegular.somborCoindex_eq_sqrt_card_compl_mul_forgottenCoindex
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegular) :
    G.somborCoindex = Real.sqrt ((#Gᶜ.edgeFinset : ℝ) * G.forgottenCoindex) := by
  rw [hreg.somborCoindex_eq_minDegree, hreg.forgottenCoindex_eq_minDegree]
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hprod : (#Gᶜ.edgeFinset : ℝ) * ((#Gᶜ.edgeFinset : ℝ) * (2 * (G.minDegree : ℝ) ^ 2)) =
      ((#Gᶜ.edgeFinset : ℝ) * (Real.sqrt 2 * (G.minDegree : ℝ))) ^ 2 := by
    calc (#Gᶜ.edgeFinset : ℝ) * ((#Gᶜ.edgeFinset : ℝ) * (2 * (G.minDegree : ℝ) ^ 2))
        = (#Gᶜ.edgeFinset : ℝ) ^ 2 * ((Real.sqrt 2) ^ 2 * (G.minDegree : ℝ) ^ 2) := by
          rw [h2]; ring
      _ = ((#Gᶜ.edgeFinset : ℝ) * (Real.sqrt 2 * (G.minDegree : ℝ))) ^ 2 := by ring
  rw [hprod, Real.sqrt_sq (by positivity)]

end ForgottenUpperBound

/-! ### 3. Pólya–Szegő Lower Bound via Forgotten Coindex -/

section ForgottenLowerBound

/-- Pólya–Szegő lower bound on the Sombor coindex via the forgotten coindex:
$\sqrt{\overline{m}\,\overline{F}(G)} \le \frac{1}{2}\left(\frac{\delta}{\Delta} +
\frac{\Delta}{\delta}\right)\overline{SO}(G)$ for nonempty finite graphs with positive minimum
degree. -/
theorem sqrt_card_compl_mul_forgottenCoindex_le_somborCoindex
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hδ : 0 < G.minDegree) :
    Real.sqrt ((#Gᶜ.edgeFinset : ℝ) * G.forgottenCoindex) ≤
      (1 / 2 : ℝ) * ((G.minDegree : ℝ) / G.maxDegree + (G.maxDegree : ℝ) / G.minDegree) *
        G.somborCoindex := by
  by_cases hne : Gᶜ.edgeFinset.Nonempty
  · have hδ_pos : (0 : ℝ) < G.minDegree := Nat.cast_pos.mpr hδ
    have hΔ_pos : (0 : ℝ) < G.maxDegree :=
      lt_of_lt_of_le hδ_pos (Nat.cast_le.mpr G.minDegree_le_maxDegree)
    let fx : Sym2 V → ℝ :=
      Sym2.lift ⟨fun u v ↦ Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2),
        fun _ _ ↦ by dsimp only; rw [add_comm]⟩
    let fy : Sym2 V → ℝ := fun _ ↦ (G.minDegree : ℝ)
    have hps := polyaSzego_ineq_finset Gᶜ.edgeFinset hne fx fy
      (a := Real.sqrt 2 * (G.minDegree : ℝ)) (A := Real.sqrt 2 * (G.maxDegree : ℝ))
      (b := (G.minDegree : ℝ)) (B := (G.maxDegree : ℝ))
      (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hδ_pos) hδ_pos
      (fun e _ ↦ by
        induction e using Sym2.ind with
        | _ u v =>
          simp only [fx, Sym2.lift_mk]
          have hdu_lo : (G.minDegree : ℝ) ≤ G.degree u := Nat.cast_le.mpr (G.minDegree_le_degree u)
          have hdv_lo : (G.minDegree : ℝ) ≤ G.degree v := Nat.cast_le.mpr (G.minDegree_le_degree v)
          have hdu_hi : (G.degree u : ℝ) ≤ G.maxDegree := Nat.cast_le.mpr (G.degree_le_maxDegree u)
          have hdv_hi : (G.degree v : ℝ) ≤ G.maxDegree := Nat.cast_le.mpr (G.degree_le_maxDegree v)
          constructor
          · rw [← Real.sqrt_sq hδ_pos.le, ← Real.sqrt_mul zero_le_two]
            exact Real.sqrt_le_sqrt (by nlinarith)
          · rw [← Real.sqrt_sq hΔ_pos.le, ← Real.sqrt_mul zero_le_two]
            exact Real.sqrt_le_sqrt (by nlinarith))
      (fun _ _ ↦ ⟨le_rfl, Nat.cast_le.mpr G.minDegree_le_maxDegree⟩)
    have hX2 : ∑ e ∈ Gᶜ.edgeFinset, fx e ^ 2 = G.forgottenCoindex := by
      rw [G.forgottenCoindex_eq_edgeDegreeCoindexSum,
        G.edgeDegreeCoindexSum_eq_sum_compl_edgeFinset]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ u v => simp only [fx, Sym2.lift_mk]; exact Real.sq_sqrt (by positivity)
    have hY2 : ∑ e ∈ Gᶜ.edgeFinset, fy e ^ 2 = (#Gᶜ.edgeFinset : ℝ) * (G.minDegree : ℝ) ^ 2 := by
      simp [fy]
    have hS : ∑ e ∈ Gᶜ.edgeFinset, fx e * fy e = (G.minDegree : ℝ) * G.somborCoindex := by
      rw [G.somborCoindex_def, G.edgeDegreeCoindexSum_eq_sum_compl_edgeFinset, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hX2, hY2, hS] at hps
    have hSO_nn : 0 ≤ G.somborCoindex := G.somborCoindex_nonneg
    have hcoeff_nn : 0 ≤ (1 / 2 : ℝ) * ((G.minDegree : ℝ) / G.maxDegree +
        (G.maxDegree : ℝ) / G.minDegree) := by positivity
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hcoeff_nn hSO_nn, ?_⟩
    have hrhs_eq :
        (Real.sqrt 2 * (G.minDegree : ℝ) * (G.minDegree : ℝ) +
          Real.sqrt 2 * (G.maxDegree : ℝ) * (G.maxDegree : ℝ)) ^ 2 /
          (4 * (Real.sqrt 2 * (G.minDegree : ℝ)) * (G.minDegree : ℝ) *
            (Real.sqrt 2 * (G.maxDegree : ℝ)) * (G.maxDegree : ℝ)) =
        ((1 / 2 : ℝ) * ((G.minDegree : ℝ) / G.maxDegree +
          (G.maxDegree : ℝ) / G.minDegree)) ^ 2 := by
      have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
      have hnum :
          (Real.sqrt 2 * (G.minDegree : ℝ) * (G.minDegree : ℝ) +
            Real.sqrt 2 * (G.maxDegree : ℝ) * (G.maxDegree : ℝ)) ^ 2 =
          2 * ((G.minDegree : ℝ) ^ 2 + (G.maxDegree : ℝ) ^ 2) ^ 2 := by
        calc _ = (Real.sqrt 2) ^ 2 * ((G.minDegree : ℝ) ^ 2 + (G.maxDegree : ℝ) ^ 2) ^ 2 := by
              ring
          _ = 2 * ((G.minDegree : ℝ) ^ 2 + (G.maxDegree : ℝ) ^ 2) ^ 2 := by rw [h2]
      have hden :
          4 * (Real.sqrt 2 * (G.minDegree : ℝ)) * (G.minDegree : ℝ) *
            (Real.sqrt 2 * (G.maxDegree : ℝ)) * (G.maxDegree : ℝ) =
          8 * (G.minDegree : ℝ) ^ 2 * (G.maxDegree : ℝ) ^ 2 := by
        calc _ = 4 * (Real.sqrt 2) ^ 2 * (G.minDegree : ℝ) ^ 2 * (G.maxDegree : ℝ) ^ 2 := by ring
          _ = _ := by rw [h2]; ring
      rw [hnum, hden]
      have hδ0 : (G.minDegree : ℝ) ≠ 0 := hδ_pos.ne'
      have hΔ0 : (G.maxDegree : ℝ) ≠ 0 := hΔ_pos.ne'
      field_simp
      ring
    have hps' : (G.forgottenCoindex * ((#Gᶜ.edgeFinset : ℝ) * (G.minDegree : ℝ) ^ 2)) /
        ((G.minDegree : ℝ) * G.somborCoindex) ^ 2 ≤
        ((1 / 2 : ℝ) * ((G.minDegree : ℝ) / G.maxDegree +
          (G.maxDegree : ℝ) / G.minDegree)) ^ 2 := hrhs_eq ▸ hps
    have hSO_pos : 0 < G.somborCoindex := by
      rw [G.somborCoindex_def]
      exact G.edgeDegreeCoindexSum_pos _ hne fun u _ _ ↦ Real.sqrt_pos.mpr <| by
        have hdu : (0 : ℝ) < G.degree u :=
          lt_of_lt_of_le hδ_pos (Nat.cast_le.mpr (G.minDegree_le_degree u))
        positivity
    have hmul :=
      (div_le_iff₀ (by positivity : 0 < ((G.minDegree : ℝ) * G.somborCoindex) ^ 2)).mp hps'
    have hδ2_pos : 0 < (G.minDegree : ℝ) ^ 2 := sq_pos_of_pos hδ_pos
    nlinarith [show ((G.minDegree : ℝ) * G.somborCoindex) ^ 2 =
      (G.minDegree : ℝ) ^ 2 * G.somborCoindex ^ 2 by ring]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hSO0 : G.somborCoindex = 0 := by
      rw [G.somborCoindex_def, G.edgeDegreeCoindexSum_eq_sum_compl_edgeFinset, hne,
        Finset.sum_empty]
    simp [hne, hSO0]

/-- Equality in the Pólya–Szegő forgotten-coindex lower bound holds for every regular graph with
positive minimum degree. -/
theorem IsRegular.sqrt_card_compl_mul_forgottenCoindex_eq_somborCoindex
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegular) (hδ : 0 < G.minDegree) :
    Real.sqrt ((#Gᶜ.edgeFinset : ℝ) * G.forgottenCoindex) =
      (1 / 2 : ℝ) * ((G.minDegree : ℝ) / G.maxDegree + (G.maxDegree : ℝ) / G.minDegree) *
        G.somborCoindex := by
  have hdeg : G.minDegree = G.maxDegree := G.isRegular_iff_minDegree_eq_maxDegree.mp hreg
  have hδ0 : (G.minDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hδ.ne'
  rw [← IsRegular.somborCoindex_eq_sqrt_card_compl_mul_forgottenCoindex hreg, ← hdeg, div_self hδ0]
  ring

end ForgottenLowerBound

/-! ### 4. Pólya–Szegő Lower Bound via First Zagreb Coindex -/

section FirstZagrebLowerBound

/-- Pólya–Szegő lower bound relating the Sombor coindex and the first Zagreb coindex:
$2\sqrt{\overline{m}\,\Delta\,\overline{M}_1(G)} \le \left(1 + \frac{\Delta}{\delta}\right)
\overline{SO}(G)$ for finite graphs with positive minimum degree. -/
theorem two_mul_sqrt_card_compl_mul_maxDegree_mul_firstZagrebCoindex_le
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hδ : 0 < G.minDegree) :
    2 * Real.sqrt ((#Gᶜ.edgeFinset : ℝ) * (G.maxDegree : ℝ) * G.firstZagrebCoindex) ≤
      (1 + (G.maxDegree : ℝ) / G.minDegree) * G.somborCoindex := by
  by_cases hne : Gᶜ.edgeFinset.Nonempty
  · have hδ_pos : (0 : ℝ) < G.minDegree := Nat.cast_pos.mpr hδ
    have hΔ_pos : (0 : ℝ) < G.maxDegree :=
      lt_of_lt_of_le hδ_pos (Nat.cast_le.mpr G.minDegree_le_maxDegree)
    let fx : Sym2 V → ℝ :=
      Sym2.lift ⟨fun u v ↦ Real.sqrt ((G.degree u : ℝ) + (G.degree v : ℝ)),
        fun _ _ ↦ by dsimp only; rw [add_comm]⟩
    let fy : Sym2 V → ℝ :=
      Sym2.lift ⟨fun u v ↦
        Real.sqrt (((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) /
          ((G.degree u : ℝ) + (G.degree v : ℝ))),
        fun _ _ ↦ by simp only [add_comm]⟩
    have hps := polyaSzego_ineq_finset Gᶜ.edgeFinset hne fx fy
      (a := Real.sqrt (2 * (G.minDegree : ℝ))) (A := Real.sqrt (2 * (G.maxDegree : ℝ)))
      (b := Real.sqrt (G.minDegree : ℝ)) (B := Real.sqrt (G.maxDegree : ℝ))
      (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr hδ_pos)
      (fun e _ ↦ by
        induction e using Sym2.ind with
        | _ u v =>
          simp only [fx, Sym2.lift_mk]
          have hdu_lo : (G.minDegree : ℝ) ≤ G.degree u := Nat.cast_le.mpr (G.minDegree_le_degree u)
          have hdv_lo : (G.minDegree : ℝ) ≤ G.degree v := Nat.cast_le.mpr (G.minDegree_le_degree v)
          have hdu_hi : (G.degree u : ℝ) ≤ G.maxDegree := Nat.cast_le.mpr (G.degree_le_maxDegree u)
          have hdv_hi : (G.degree v : ℝ) ≤ G.maxDegree := Nat.cast_le.mpr (G.degree_le_maxDegree v)
          exact ⟨Real.sqrt_le_sqrt (by linarith), Real.sqrt_le_sqrt (by linarith)⟩)
      (fun e _ ↦ by
        induction e using Sym2.ind with
        | _ u v =>
          simp only [fy, Sym2.lift_mk]
          have hdu_lo : (G.minDegree : ℝ) ≤ G.degree u := Nat.cast_le.mpr (G.minDegree_le_degree u)
          have hdv_lo : (G.minDegree : ℝ) ≤ G.degree v := Nat.cast_le.mpr (G.minDegree_le_degree v)
          have hdu_hi : (G.degree u : ℝ) ≤ G.maxDegree := Nat.cast_le.mpr (G.degree_le_maxDegree u)
          have hdv_hi : (G.degree v : ℝ) ≤ G.maxDegree := Nat.cast_le.mpr (G.degree_le_maxDegree v)
          have hsum_pos : 0 < (G.degree u : ℝ) + (G.degree v : ℝ) := by linarith
          refine ⟨Real.sqrt_le_sqrt ?_, Real.sqrt_le_sqrt ?_⟩
          · rw [le_div_iff₀ hsum_pos]; nlinarith
          · rw [div_le_iff₀ hsum_pos]; nlinarith)
    have hX2 : ∑ e ∈ Gᶜ.edgeFinset, fx e ^ 2 = G.firstZagrebCoindex := by
      rw [G.firstZagrebCoindex_def, G.edgeDegreeCoindexSum_eq_sum_compl_edgeFinset]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ u v => simp only [fx, Sym2.lift_mk]; exact Real.sq_sqrt (by positivity)
    have hY2_ge : (#Gᶜ.edgeFinset : ℝ) * (G.minDegree : ℝ) ≤ ∑ e ∈ Gᶜ.edgeFinset, fy e ^ 2 := by
      calc (#Gᶜ.edgeFinset : ℝ) * (G.minDegree : ℝ)
          = ∑ _e ∈ Gᶜ.edgeFinset, (G.minDegree : ℝ) := by simp
        _ ≤ ∑ e ∈ Gᶜ.edgeFinset, fy e ^ 2 := Finset.sum_le_sum fun e _ ↦ by
          induction e using Sym2.ind with
          | _ u v =>
            simp only [fy, Sym2.lift_mk]
            have hdu_lo : (G.minDegree : ℝ) ≤ G.degree u :=
              Nat.cast_le.mpr (G.minDegree_le_degree u)
            have hdv_lo : (G.minDegree : ℝ) ≤ G.degree v :=
              Nat.cast_le.mpr (G.minDegree_le_degree v)
            have hsum_pos : 0 < (G.degree u : ℝ) + (G.degree v : ℝ) := by linarith
            rw [Real.sq_sqrt (by positivity), le_div_iff₀ hsum_pos]
            nlinarith
    have hS : ∑ e ∈ Gᶜ.edgeFinset, fx e * fy e = G.somborCoindex := by
      rw [G.somborCoindex_def, G.edgeDegreeCoindexSum_eq_sum_compl_edgeFinset]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ u v =>
        simp only [fx, fy, Sym2.lift_mk]
        have hdu_lo : (G.minDegree : ℝ) ≤ G.degree u := Nat.cast_le.mpr (G.minDegree_le_degree u)
        have hdv_lo : (G.minDegree : ℝ) ≤ G.degree v := Nat.cast_le.mpr (G.minDegree_le_degree v)
        have hsum_pos : 0 < (G.degree u : ℝ) + (G.degree v : ℝ) := by linarith
        rw [← Real.sqrt_mul hsum_pos.le, mul_div_cancel₀ _ hsum_pos.ne']
    have hrhs_eq :
        (Real.sqrt (2 * (G.minDegree : ℝ)) * Real.sqrt (G.minDegree : ℝ) +
          Real.sqrt (2 * (G.maxDegree : ℝ)) * Real.sqrt (G.maxDegree : ℝ)) ^ 2 /
          (4 * Real.sqrt (2 * (G.minDegree : ℝ)) * Real.sqrt (G.minDegree : ℝ) *
            Real.sqrt (2 * (G.maxDegree : ℝ)) * Real.sqrt (G.maxDegree : ℝ)) =
        ((G.maxDegree : ℝ) + (G.minDegree : ℝ)) ^ 2 /
          (4 * (G.minDegree : ℝ) * (G.maxDegree : ℝ)) := by
      have h1 : Real.sqrt (2 * (G.minDegree : ℝ)) * Real.sqrt (G.minDegree : ℝ) =
          Real.sqrt 2 * (G.minDegree : ℝ) := by
        rw [Real.sqrt_mul zero_le_two, mul_assoc, Real.mul_self_sqrt hδ_pos.le]
      have h2 : Real.sqrt (2 * (G.maxDegree : ℝ)) * Real.sqrt (G.maxDegree : ℝ) =
          Real.sqrt 2 * (G.maxDegree : ℝ) := by
        rw [Real.sqrt_mul zero_le_two, mul_assoc, Real.mul_self_sqrt hΔ_pos.le]
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
      have hnum : (Real.sqrt 2 * (G.minDegree : ℝ) + Real.sqrt 2 * (G.maxDegree : ℝ)) ^ 2 =
          2 * ((G.maxDegree : ℝ) + (G.minDegree : ℝ)) ^ 2 := by
        calc _ = (Real.sqrt 2) ^ 2 * ((G.maxDegree : ℝ) + (G.minDegree : ℝ)) ^ 2 := by ring
          _ = 2 * ((G.maxDegree : ℝ) + (G.minDegree : ℝ)) ^ 2 := by rw [hsq2]
      have hden :
          4 * Real.sqrt (2 * (G.minDegree : ℝ)) * Real.sqrt (G.minDegree : ℝ) *
            Real.sqrt (2 * (G.maxDegree : ℝ)) * Real.sqrt (G.maxDegree : ℝ) =
          8 * (G.minDegree : ℝ) * (G.maxDegree : ℝ) := by
        calc _ = 4 * (Real.sqrt (2 * (G.minDegree : ℝ)) * Real.sqrt (G.minDegree : ℝ)) *
              (Real.sqrt (2 * (G.maxDegree : ℝ)) * Real.sqrt (G.maxDegree : ℝ)) := by ring
          _ = 4 * (Real.sqrt 2) ^ 2 * (G.minDegree : ℝ) * (G.maxDegree : ℝ) := by
              rw [h1, h2]; ring
          _ = _ := by rw [hsq2]; ring
      rw [hden, h1, h2, hnum]
      have hδ0 : (G.minDegree : ℝ) ≠ 0 := hδ_pos.ne'
      have hΔ0 : (G.maxDegree : ℝ) ≠ 0 := hΔ_pos.ne'
      field_simp
      ring
    rw [hX2, hS, hrhs_eq] at hps
    have hM1_nn : 0 ≤ G.firstZagrebCoindex := G.firstZagrebCoindex_nonneg
    have hSO_pos : 0 < G.somborCoindex := by
      rw [G.somborCoindex_def]
      exact G.edgeDegreeCoindexSum_pos _ hne fun u _ _ ↦ Real.sqrt_pos.mpr <| by
        have hdu : (0 : ℝ) < G.degree u :=
          lt_of_lt_of_le hδ_pos (Nat.cast_le.mpr (G.minDegree_le_degree u))
        positivity
    have hdiv_le :
        G.firstZagrebCoindex * ((#Gᶜ.edgeFinset : ℝ) * (G.minDegree : ℝ)) /
          G.somborCoindex ^ 2 ≤
        ((G.maxDegree : ℝ) + (G.minDegree : ℝ)) ^ 2 /
          (4 * (G.minDegree : ℝ) * (G.maxDegree : ℝ)) :=
      le_trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hY2_ge hM1_nn) (sq_nonneg _)) hps
    have hcross := (div_le_div_iff₀ (sq_pos_of_pos hSO_pos) (by positivity)).mp hdiv_le
    have hbound_sq :
        4 * ((#Gᶜ.edgeFinset : ℝ) * (G.maxDegree : ℝ) * G.firstZagrebCoindex) ≤
          ((1 + (G.maxDegree : ℝ) / (G.minDegree : ℝ)) * G.somborCoindex) ^ 2 := by
      have hδ0 : (G.minDegree : ℝ) ≠ 0 := hδ_pos.ne'
      have h1 : (1 + (G.maxDegree : ℝ) / (G.minDegree : ℝ)) =
          ((G.maxDegree : ℝ) + (G.minDegree : ℝ)) / (G.minDegree : ℝ) := by
        field_simp; ring
      rw [h1, mul_pow, div_pow, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hδ_pos)]
      nlinarith [show 4 * ((#Gᶜ.edgeFinset : ℝ) * (G.maxDegree : ℝ) * G.firstZagrebCoindex) *
        (G.minDegree : ℝ) ^ 2 = G.firstZagrebCoindex * ((#Gᶜ.edgeFinset : ℝ) *
        (G.minDegree : ℝ)) * (4 * (G.minDegree : ℝ) * (G.maxDegree : ℝ)) by ring]
    have hle_half : Real.sqrt ((#Gᶜ.edgeFinset : ℝ) * (G.maxDegree : ℝ) * G.firstZagrebCoindex) ≤
        ((1 + (G.maxDegree : ℝ) / (G.minDegree : ℝ)) * G.somborCoindex) / 2 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [div_pow]
      linarith
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hSO0 : G.somborCoindex = 0 := by
      rw [G.somborCoindex_def, G.edgeDegreeCoindexSum_eq_sum_compl_edgeFinset, hne,
        Finset.sum_empty]
    simp [hne, hSO0]

/-- Equality in the Pólya–Szegő first-Zagreb-coindex lower bound holds for every regular graph
with positive minimum degree. -/
theorem IsRegular.two_mul_sqrt_card_compl_mul_maxDegree_mul_firstZagrebCoindex_eq
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegular) (hδ : 0 < G.minDegree) :
    2 * Real.sqrt ((#Gᶜ.edgeFinset : ℝ) * (G.maxDegree : ℝ) * G.firstZagrebCoindex) =
      (1 + (G.maxDegree : ℝ) / G.minDegree) * G.somborCoindex := by
  have hdeg : G.minDegree = G.maxDegree := G.isRegular_iff_minDegree_eq_maxDegree.mp hreg
  have hδ0 : (G.minDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hδ.ne'
  rw [hreg.firstZagrebCoindex_eq_minDegree, hreg.somborCoindex_eq_minDegree, ← hdeg, div_self hδ0]
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hprod :
      (#Gᶜ.edgeFinset : ℝ) * (G.minDegree : ℝ) * ((#Gᶜ.edgeFinset : ℝ) * (2 * (G.minDegree : ℝ)))
        = ((#Gᶜ.edgeFinset : ℝ) * (Real.sqrt 2 * (G.minDegree : ℝ))) ^ 2 := by
    calc (#Gᶜ.edgeFinset : ℝ) * (G.minDegree : ℝ) *
            ((#Gᶜ.edgeFinset : ℝ) * (2 * (G.minDegree : ℝ)))
        = (#Gᶜ.edgeFinset : ℝ) ^ 2 * ((Real.sqrt 2) ^ 2 * (G.minDegree : ℝ) ^ 2) := by
          rw [h2]; ring
      _ = ((#Gᶜ.edgeFinset : ℝ) * (Real.sqrt 2 * (G.minDegree : ℝ))) ^ 2 := by ring
  rw [hprod, Real.sqrt_sq (by positivity)]
  ring

end FirstZagrebLowerBound

/-! ### 5. Cauchy–Schwarz Upper Bound via Second Zagreb Coindex -/

section SecondZagrebUpperBound

/-- Cauchy–Schwarz upper bound on the Sombor coindex via the second Zagreb coindex:
$\overline{SO}(G) \le \sqrt{\left(\frac{\delta}{\Delta} + \frac{\Delta}{\delta}\right)
\overline{m}\,\overline{M}_2(G)}$ for finite graphs with positive minimum degree. -/
theorem somborCoindex_le_sqrt_secondZagrebCoindex
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hδ : 0 < G.minDegree) :
    G.somborCoindex ≤
      Real.sqrt
        (((G.minDegree : ℝ) / G.maxDegree + (G.maxDegree : ℝ) / G.minDegree) *
          (#Gᶜ.edgeFinset : ℝ) * G.secondZagrebCoindex) := by
  have hδ_pos : (0 : ℝ) < G.minDegree := Nat.cast_pos.mpr hδ
  have hΔ_pos : (0 : ℝ) < G.maxDegree :=
    lt_of_lt_of_le hδ_pos (Nat.cast_le.mpr G.minDegree_le_maxDegree)
  let fx : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u v ↦ Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)),
      fun _ _ ↦ by dsimp only; rw [mul_comm]⟩
  let fy : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u v ↦
      Real.sqrt (((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) /
        ((G.degree u : ℝ) * (G.degree v : ℝ))),
      fun _ _ ↦ by simp only [add_comm, mul_comm]⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Gᶜ.edgeFinset fx fy
  have hsum_xy : ∑ e ∈ Gᶜ.edgeFinset, fx e * fy e = G.somborCoindex := by
    rw [G.somborCoindex_def, G.edgeDegreeCoindexSum_eq_sum_compl_edgeFinset]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      simp only [fx, fy, Sym2.lift_mk]
      have hdu : (0 : ℝ) < G.degree u :=
        lt_of_lt_of_le hδ_pos (Nat.cast_le.mpr (G.minDegree_le_degree u))
      have hdv : (0 : ℝ) < G.degree v :=
        lt_of_lt_of_le hδ_pos (Nat.cast_le.mpr (G.minDegree_le_degree v))
      have hmul_pos : 0 < (G.degree u : ℝ) * (G.degree v : ℝ) := mul_pos hdu hdv
      rw [← Real.sqrt_mul hmul_pos.le, mul_div_cancel₀ _ hmul_pos.ne']
  have hsum_x2 : ∑ e ∈ Gᶜ.edgeFinset, fx e ^ 2 = G.secondZagrebCoindex := by
    rw [G.secondZagrebCoindex_def, G.edgeDegreeCoindexSum_eq_sum_compl_edgeFinset]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v => simp only [fx, Sym2.lift_mk]; exact Real.sq_sqrt (by positivity)
  have hsum_y2_le : ∑ e ∈ Gᶜ.edgeFinset, fy e ^ 2 ≤
      (#Gᶜ.edgeFinset : ℝ) *
        ((G.minDegree : ℝ) / G.maxDegree + (G.maxDegree : ℝ) / G.minDegree) := by
    calc ∑ e ∈ Gᶜ.edgeFinset, fy e ^ 2
        ≤ ∑ _e ∈ Gᶜ.edgeFinset,
            ((G.minDegree : ℝ) / G.maxDegree + (G.maxDegree : ℝ) / G.minDegree) := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          induction e using Sym2.ind with
          | _ u v =>
            simp only [fy, Sym2.lift_mk]
            have hdu_lo : (G.minDegree : ℝ) ≤ G.degree u :=
              Nat.cast_le.mpr (G.minDegree_le_degree u)
            have hdv_lo : (G.minDegree : ℝ) ≤ G.degree v :=
              Nat.cast_le.mpr (G.minDegree_le_degree v)
            have hdu_hi : (G.degree u : ℝ) ≤ G.maxDegree :=
              Nat.cast_le.mpr (G.degree_le_maxDegree u)
            have hdv_hi : (G.degree v : ℝ) ≤ G.maxDegree :=
              Nat.cast_le.mpr (G.degree_le_maxDegree v)
            have hdu : (0 : ℝ) < G.degree u := lt_of_lt_of_le hδ_pos hdu_lo
            have hdv : (0 : ℝ) < G.degree v := lt_of_lt_of_le hδ_pos hdv_lo
            have hmul_pos : 0 < (G.degree u : ℝ) * (G.degree v : ℝ) := mul_pos hdu hdv
            rw [Real.sq_sqrt (by positivity)]
            have hgap : 0 ≤ ((G.maxDegree : ℝ) * G.degree u - (G.minDegree : ℝ) * G.degree v) *
                ((G.maxDegree : ℝ) * G.degree v - (G.minDegree : ℝ) * G.degree u) :=
              mul_nonneg (sub_nonneg.mpr (by nlinarith)) (sub_nonneg.mpr (by nlinarith))
            have hden_pos : 0 < (G.minDegree : ℝ) * (G.maxDegree : ℝ) *
                ((G.degree u : ℝ) * (G.degree v : ℝ)) := mul_pos (mul_pos hδ_pos hΔ_pos) hmul_pos
            have hid : ((G.minDegree : ℝ) / G.maxDegree + (G.maxDegree : ℝ) / G.minDegree) -
                ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) /
                ((G.degree u : ℝ) * (G.degree v : ℝ)) =
                ((G.maxDegree : ℝ) * G.degree u - (G.minDegree : ℝ) * G.degree v) *
                ((G.maxDegree : ℝ) * G.degree v - (G.minDegree : ℝ) * G.degree u) /
                ((G.minDegree : ℝ) * (G.maxDegree : ℝ) *
                  ((G.degree u : ℝ) * (G.degree v : ℝ))) := by
              have hδ0 : (G.minDegree : ℝ) ≠ 0 := hδ_pos.ne'
              have hΔ0 : (G.maxDegree : ℝ) ≠ 0 := hΔ_pos.ne'
              have hdu0 : (G.degree u : ℝ) ≠ 0 := hdu.ne'
              have hdv0 : (G.degree v : ℝ) ≠ 0 := hdv.ne'
              field_simp
              ring
            have hdiv_nn := hid ▸ div_nonneg hgap hden_pos.le
            linarith
      _ = (#Gᶜ.edgeFinset : ℝ) *
            ((G.minDegree : ℝ) / G.maxDegree + (G.maxDegree : ℝ) / G.minDegree) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum_xy, hsum_x2] at hcs
  have hM2_nn : 0 ≤ G.secondZagrebCoindex := G.secondZagrebCoindex_nonneg
  exact Real.le_sqrt_of_sq_le <| by
    have := le_trans hcs (mul_le_mul_of_nonneg_left hsum_y2_le hM2_nn)
    linarith [show G.secondZagrebCoindex * ((#Gᶜ.edgeFinset : ℝ) *
      ((G.minDegree : ℝ) / G.maxDegree + (G.maxDegree : ℝ) / G.minDegree)) =
      ((G.minDegree : ℝ) / G.maxDegree + (G.maxDegree : ℝ) / G.minDegree) *
        (#Gᶜ.edgeFinset : ℝ) * G.secondZagrebCoindex by ring]

/-- Equality in the second-Zagreb-coindex upper bound holds for every regular graph with positive
minimum degree. -/
theorem IsRegular.somborCoindex_eq_sqrt_secondZagrebCoindex
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegular) (hδ : 0 < G.minDegree) :
    G.somborCoindex =
      Real.sqrt
        (((G.minDegree : ℝ) / G.maxDegree + (G.maxDegree : ℝ) / G.minDegree) *
          (#Gᶜ.edgeFinset : ℝ) * G.secondZagrebCoindex) := by
  have hdeg : G.minDegree = G.maxDegree := G.isRegular_iff_minDegree_eq_maxDegree.mp hreg
  have hδ0 : (G.minDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hδ.ne'
  rw [hreg.somborCoindex_eq_minDegree, hreg.secondZagrebCoindex_eq_minDegree, ← hdeg, div_self hδ0]
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hprod :
      (1 + 1) * (#Gᶜ.edgeFinset : ℝ) * ((#Gᶜ.edgeFinset : ℝ) * (G.minDegree : ℝ) ^ 2) =
        ((#Gᶜ.edgeFinset : ℝ) * (Real.sqrt 2 * (G.minDegree : ℝ))) ^ 2 := by
    calc (1 + 1) * (#Gᶜ.edgeFinset : ℝ) * ((#Gᶜ.edgeFinset : ℝ) * (G.minDegree : ℝ) ^ 2)
        = (#Gᶜ.edgeFinset : ℝ) ^ 2 * ((Real.sqrt 2) ^ 2 * (G.minDegree : ℝ) ^ 2) := by
          rw [h2]; ring
      _ = ((#Gᶜ.edgeFinset : ℝ) * (Real.sqrt 2 * (G.minDegree : ℝ))) ^ 2 := by ring
  rw [hprod, Real.sqrt_sq (by positivity)]

end SecondZagrebUpperBound

/-! ### 6. Non-Vacuity Witness -/

section NonVacuity

/-- Non-vacuity witness on `SimpleGraph.pathGraph 4`: it is non-regular, has positive minimum
degree, and has a nonempty complement edge set. -/
theorem nonRegular_posMinDegree_witness :
    ¬ (SimpleGraph.pathGraph 4).IsRegular ∧
      0 < (SimpleGraph.pathGraph 4).minDegree ∧
      0 < #(SimpleGraph.pathGraph 4)ᶜ.edgeFinset := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨d, hd⟩
    have h0 : (SimpleGraph.pathGraph 4).degree 0 = 1 := by decide
    have h1 : (SimpleGraph.pathGraph 4).degree 1 = 2 := by decide
    have hd0 := hd 0
    have hd1 := hd 1
    omega
  · exact SimpleGraph.le_minDegree_of_forall_le_degree _ 1 fun v ↦ by fin_cases v <;> decide
  · refine Finset.card_pos.mpr ⟨s((0 : Fin 4), 2), ?_⟩
    rw [SimpleGraph.mem_edgeFinset]
    change (SimpleGraph.pathGraph 4)ᶜ.Adj 0 2
    rw [SimpleGraph.compl_adj, SimpleGraph.pathGraph_adj]
    decide

end NonVacuity

end Papers.arxiv_2109_03108
