module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel A. Espinosa-García, Amanda
   Montejano, Edgardo Roldán-Pensado, J. David Suárez, "Sidon-Ramsey and $B_{h}$-Ramsey
   numbers", arXiv:2111.08076, https://arxiv.org/abs/2111.08076. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.DifferenceSet
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2111_08076.Defs
public import Papers.arxiv_2111_08076.TwoWindowSidon

import PaperLib.Combinatorics.DifferenceSet.Singer
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HeathBrownPrimes
import PaperLib.NumberTheory.Sieve.ShortIntervalPrimes
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Interval Sidon-Ramsey and $B_h$-Ramsey Theorems

This module formalizes Sections 1 and 2 of `arXiv:2111.08076v2`, proving the one-dimensional
extremal density bounds and Ramsey asymptotics for Sidon sets and $B_h$-sets in
`namespace Papers.arxiv_2111_08076` (building on the two-window upper bound in
`TwoWindowSidon`). The sharp Baker–Harman–Pintz asymptotics `sidonRamseyNumber_bounds` (at
exponent $1 + 21 / 40 = 1.525$) and `bhRamseyNumber_bounds` (at exponent $21 / 40 = 0.525$) use
the registered published short-interval prime theorem
`PaperLib.Nat.baker_harman_pintz_short_interval_primes` (via
`PaperLib.Nat.exists_prime_Ioc_sub_rpow`);
all other declarations in this module—including all density bounds (`F_2(n)` and `F_h(n)`),
pigeonhole upper transfers, Singer $(q + 1)$-partitions, Ruzsa and Gómez–Trujillo modular $B_h$
constructions, upper bounds on $\mathrm{SR}(k)$ and $\mathrm{BR}_h(k)$, and the lower bounds
`sidonRamseyNumber_bounds_standard` and `bhRamseyNumber_bounds_standard` for every Heath–Brown
exponent $\theta \in (7 / 12, 1]$—are proved under standard Lean axioms.

## Main declarations

* `bhRamseyNumber_le_mul_add_one`, `sidonRamseyNumber_le_mul_add_one`,
  `not_exists_chinos_literal_condition`, `maxSidonCardIcc_nine_le_four`,
  `chinos_repaired_witness_two_five`: pigeonhole upper bounds
  $\mathrm{BR}_h(k) \le (t - 1) k + 1$ and $\mathrm{SR}(k) \le (t - 1) k + 1$, literal-condition
  disproof, and $(k, t) = (2, 5)$ non-vacuity witness.
* `isAddSidon_of_isDifferenceSet_one`, `iUnion_vadd_eq_univ_of_isDifferenceSet_one`,
  `hasSidonPartition_of_isDifferenceSet_one`, `hasSidonPartition_zmod_singer`,
  `hasSidonPartition_Icc_singer`, `singer_sidonRamseyNumber_lower`,
  `sidonRamseyNumber_bounds_standard`, `sidonRamseyNumber_bounds`: Singer $(q + 1)$-partitions of
  $[1, q^2 + q + 1]$, Heath–Brown $\theta \in (7 / 12, 1]$ asymptotics, and sharp
  Baker–Harman–Pintz $1.525$ asymptotics for $\mathrm{SR}(k)$.
* `hasBhPartition_prod_of_graph`, `hasBhPartition_Icc_mul_of_graph`,
  `isAddSidon_graph_ruzsa`, `ruzsa_hasSidonPartition_Icc`, `ruzsa_sidonRamseyNumber_lower`,
  `isAddSidonOfOrder_graph_gomezTrujillo`, `gomezTrujillo_hasBhPartition_Icc`,
  `gomezTrujillo_bhRamseyNumber_lower`, `gomezTrujillo_maxBhCardIcc_lower`: modular graph
  partitions via Ruzsa ($h = 2$) and Gómez–Trujillo ($h \ge 3$).
* `maxBhCardIcc_le_const_mul_rpow`, `exists_maxBhCardIcc_ge_sub_rpow`,
  `exists_maxBhCardIcc_ge_one_sub_mul_rpow`, `pred_bhRamseyNumber_le_of_maxBhCardIcc_le`,
  `eventually_pred_bhRamseyNumber_le_of_maxBhCardIcc_le`, `bhRamseyNumber_upper_bound`,
  `bhRamseyNumber_bounds_standard`, `bhRamseyNumber_bounds`: one-dimensional $F_h(n)$ density
  bounds, global and eventual pigeonhole transfers, Heath–Brown $\theta \in (7 / 12, 1]$
  asymptotics, and sharp Baker–Harman–Pintz $0.525$ asymptotics for $\mathrm{BR}_h(k)$ ($h \ge 2$).

## Source correspondence

In `elbueno3107.tex` (`arXiv:2111.08076v2`, Sections 1 and 2, lines 69–205):
* Equation (2) (lines 87–89): `bhRamseyNumber_le_mul_add_one`,
  `sidonRamseyNumber_le_mul_add_one` (repaired pigeonhole condition),
  `not_exists_chinos_literal_condition` (literal-condition disproof),
  `maxSidonCardIcc_nine_le_four`, `chinos_repaired_witness_two_five`.
* Theorem 1 (lines 93–97, 171–175): `hasSidonPartition_zmod_singer`,
  `hasSidonPartition_Icc_singer`, `singer_sidonRamseyNumber_lower`,
  `sidonRamseyNumber_bounds_standard`, `sidonRamseyNumber_bounds` (with the upper bound in
  `TwoWindowSidon`).
* Equation (3) (lines 146–150): `maxBhCardIcc_le_const_mul_rpow`,
  `exists_maxBhCardIcc_ge_sub_rpow`, `exists_maxBhCardIcc_ge_one_sub_mul_rpow`.
* Theorem 2 (lines 178–204): `hasBhPartition_prod_of_graph`,
  `ruzsa_hasSidonPartition_Icc`, `ruzsa_sidonRamseyNumber_lower`,
  `gomezTrujillo_hasBhPartition_Icc`, `gomezTrujillo_bhRamseyNumber_lower`,
  `pred_bhRamseyNumber_le_of_maxBhCardIcc_le`,
  `eventually_pred_bhRamseyNumber_le_of_maxBhCardIcc_le`, `bhRamseyNumber_upper_bound`,
  `bhRamseyNumber_bounds_standard`, `bhRamseyNumber_bounds`.

## Formalization notes

* Equation (2) (`elbueno3107.tex:88`, `arXiv:2111.08076v2`): the source states
  $\mathrm{SR}(k) \le (t - 1)k + 1$ for integers $k, t \ge 2$ satisfying
  $(F_2(t) - 1)/(t - 1) > k$. Because $F_2(t) \le t$ (`PaperLib.Int.maxSidonCardIcc_le`), the ratio
  $(F_2(t) - 1)/(t - 1)$ is at most $1$ for all $t \ge 2$, so the literal condition
  $(F_2(t) - 1)/(t - 1) > k$ is unsatisfiable for every $k, t \ge 2$
  (`not_exists_chinos_literal_condition`). Replacing the condition by $F_2((t - 1)k + 1) \le t - 1$
  (and generally $F_h((t - 1)k + 1) \le t - 1$ for $k, t \ge 1$) yields the valid pigeonhole bounds
  `sidonRamseyNumber_le_mul_add_one` and `bhRamseyNumber_le_mul_add_one`, verified to be
  non-vacuous at $(k, t) = (2, 5)$ via `maxSidonCardIcc_nine_le_four` and
  `chinos_repaired_witness_two_five` ($\mathrm{SR}(2) \le 9$).
-/

public section

open Finset Function
open scoped Pointwise

namespace Papers.arxiv_2111_08076

section RpowHelpers

private lemma rpow_one_add {x : ℝ} (hx : 0 < x) (a : ℝ) : x * x ^ a = x ^ (1 + a) := by
  conv_lhs => arg 1; rw [← Real.rpow_one x]
  exact (Real.rpow_add hx 1 a).symm

private lemma rpow_nat_mul_one_div {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : d ≠ 0) :
    (x ^ d) ^ (1 / (d : ℝ)) = x := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_one_div_cancel hd0, Real.rpow_one]

private lemma le_rpow_one_add {x a : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a) : x ≤ x ^ (1 + a) := by
  calc
    x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
    _ ≤ x ^ (1 + a) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)

end RpowHelpers

/-! ### 1. Heath–Brown Backward Prime-Gap Helpers -/

section PrimeGapHelpers

private lemma heathBrown_exists_prime_lt_and_ge_sub {θ : ℝ} (hθ_gt : 7 / 12 < θ) (hθ_le : θ ≤ 1) :
    ∃ C : ℝ, 3 ≤ C ∧ ∀ y : ℝ, 3 ≤ y →
      ∃ p : ℕ, p.Prime ∧ (p : ℝ) < y ∧ y - C * y ^ θ ≤ (p : ℝ) := by
  rcases eq_or_lt_of_le hθ_le with rfl | hθ_lt
  · refine ⟨3, le_rfl, fun y hy ↦ ⟨2, Nat.prime_two, by norm_num; linarith, ?_⟩⟩
    rw [Real.rpow_one]; norm_num; linarith
  · obtain ⟨U₀, hU₀, hHB⟩ := Nat.exists_prime_gt_and_le_add_rpow hθ_gt hθ_le
    let X₀ : ℝ := max (2 * U₀) ((2 : ℝ) ^ (1 / (1 - θ)))
    have hX₀_ge4 : 4 ≤ X₀ := le_trans (by linarith) (le_max_left _ _)
    refine ⟨X₀ + 1, by linarith, fun y hy ↦ ?_⟩
    have hθ_pos : 0 < θ := by linarith
    have hy_rpow_ge1 : 1 ≤ y ^ θ := Real.one_le_rpow (by linarith) hθ_pos.le
    rcases le_or_gt (X₀ + 1) y with hy_ge | hy_lt
    · let u : ℝ := y - 1
      have hu_ge_X₀ : X₀ ≤ u := by dsimp [u]; linarith
      have hu_ge_pow : (2 : ℝ) ^ (1 / (1 - θ)) ≤ u := (le_max_right _ _).trans hu_ge_X₀
      have hu_pos : 0 < u := by linarith
      have h1sub_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
      have hrpow_ge2 : 2 ≤ u ^ (1 - θ) := by
        have h2 : (2 : ℝ) = ((2 : ℝ) ^ (1 / (1 - θ))) ^ (1 - θ) := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel h1sub_pos.ne', Real.rpow_one]
        exact h2 ▸ Real.rpow_le_rpow (by positivity) hu_ge_pow h1sub_pos.le
      have hurpow_pos : 0 < u ^ θ := Real.rpow_pos_of_pos hu_pos θ
      have h2u_le : 2 * u ^ θ ≤ u := calc
        2 * u ^ θ ≤ u ^ (1 - θ) * u ^ θ := mul_le_mul_of_nonneg_right hrpow_ge2 hurpow_pos.le
        _ = u := by rw [← Real.rpow_add hu_pos, sub_add_cancel, Real.rpow_one]
      let x : ℝ := u - u ^ θ
      have hx_ge_U₀ : U₀ ≤ x := by dsimp [x]; linarith [(le_max_left _ _).trans hu_ge_X₀]
      have hx_pos : 0 < x := by linarith
      obtain ⟨p, hp, hp_gt, hp_le⟩ := hHB x hx_ge_U₀
      have hx_rpow_le : x ^ θ ≤ u ^ θ :=
        Real.rpow_le_rpow hx_pos.le (by dsimp [x]; linarith) hθ_pos.le
      have hu_rpow_le : u ^ θ ≤ y ^ θ :=
        Real.rpow_le_rpow hu_pos.le (by dsimp [u]; linarith) hθ_pos.le
      have hmul : 2 * y ^ θ ≤ (X₀ + 1) * y ^ θ :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact ⟨p, hp, by dsimp [u] at *; linarith, by dsimp [x, u] at *; linarith⟩
    · refine ⟨2, Nat.prime_two, by norm_num; linarith, ?_⟩
      have hmul := le_mul_of_one_le_right (by linarith : 0 ≤ X₀ + 1) hy_rpow_ge1
      norm_num; linarith

private lemma heathBrown_exists_prime_le_and_ge_sub {θ : ℝ} (hθ_gt : 7 / 12 < θ) (hθ_le : θ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 2 ≤ y →
      ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ y ∧ y - C * y ^ θ ≤ (p : ℝ) := by
  obtain ⟨C, hC3, hprime⟩ := heathBrown_exists_prime_lt_and_ge_sub hθ_gt hθ_le
  refine ⟨C, by linarith, fun y hy ↦ ?_⟩
  rcases le_or_gt 3 y with hy3 | hy3
  · obtain ⟨p, hp, hpy, hp_ge⟩ := hprime y hy3
    exact ⟨p, hp, hpy.le, hp_ge⟩
  · refine ⟨2, Nat.prime_two, by norm_num; linarith, ?_⟩
    have hy1 : 1 ≤ y ^ θ := Real.one_le_rpow (by linarith) (by linarith)
    have hmul : 3 ≤ C * y ^ θ := by nlinarith
    norm_num; linarith

private lemma bhp_exists_prime_lt_and_ge_sub_nat :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 3 ≤ k →
      ∃ p : ℕ, p.Prime ∧ p < k ∧ (k : ℝ) - C * (k : ℝ) ^ ((21 : ℝ) / 40) ≤ (p : ℝ) := by
  obtain ⟨X₀, hX₀, hbhp⟩ := PaperLib.Nat.exists_prime_Ioc_sub_rpow
  refine ⟨X₀ + 1, by linarith, fun k hk ↦ ?_⟩
  have hk_rpow_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ ((21 : ℝ) / 40) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ k)) (by norm_num)
  rcases le_or_gt (X₀ + 1) (k : ℝ) with hk_ge | hk_lt
  · let x : ℝ := (k : ℝ) - 1
    have hx_ge : X₀ ≤ x := by dsimp [x]; linarith
    obtain ⟨p, hp, hpx_lo, hpx_hi⟩ := hbhp x hx_ge
    have hp_lt : p < k := by
      have : (p : ℝ) < (k : ℝ) := by dsimp [x] at hpx_hi; linarith
      exact_mod_cast this
    have hx_rpow_le : x ^ ((21 : ℝ) / 40) ≤ (k : ℝ) ^ ((21 : ℝ) / 40) :=
      Real.rpow_le_rpow (by linarith) (by dsimp [x]; linarith) (by norm_num)
    have hC_ge2 : (2 : ℝ) ≤ X₀ + 1 := by linarith
    have hmul : 2 * (k : ℝ) ^ ((21 : ℝ) / 40) ≤ (X₀ + 1) * (k : ℝ) ^ ((21 : ℝ) / 40) :=
      mul_le_mul_of_nonneg_right hC_ge2 (by positivity)
    refine ⟨p, hp, hp_lt, ?_⟩
    dsimp [x] at hpx_lo
    linarith
  · refine ⟨2, Nat.prime_two, by omega, ?_⟩
    have hmul := le_mul_of_one_le_right (by linarith : 0 ≤ X₀ + 1) hk_rpow_ge1
    norm_num; linarith

private lemma bhp_exists_prime_le_and_ge_sub :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 2 ≤ y →
      ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ y ∧ y - C * y ^ ((21 : ℝ) / 40) ≤ (p : ℝ) := by
  obtain ⟨X₀, hX₀, hbhp⟩ := PaperLib.Nat.exists_prime_Ioc_sub_rpow
  refine ⟨X₀, by linarith, fun y hy ↦ ?_⟩
  have hy_rpow_ge1 : 1 ≤ y ^ ((21 : ℝ) / 40) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  rcases le_or_gt X₀ y with hy_ge | hy_lt
  · obtain ⟨p, hp, hpy_lo, hpy_hi⟩ := hbhp y hy_ge
    have hmul : y ^ ((21 : ℝ) / 40) ≤ X₀ * y ^ ((21 : ℝ) / 40) :=
      le_mul_of_one_le_left (by positivity) (by linarith)
    exact ⟨p, hp, hpy_hi, by linarith⟩
  · refine ⟨2, Nat.prime_two, by norm_num; linarith, ?_⟩
    have hmul := le_mul_of_one_le_right (by linarith : 0 ≤ X₀) hy_rpow_ge1
    norm_num; linarith

end PrimeGapHelpers

/-! ### 2. Pigeonhole Upper Bounds, Singer $(q + 1)$-Partitions, and Sidon-Ramsey Asymptotics -/

section SingerPartitionAndTheorem1

/-- Pigeonhole upper bound on $\mathrm{BR}_h(k)$: for positive integers `k` and `t`, if every
additive $B_h$-subset of `{1, ..., (t - 1) * k + 1}` has cardinality at most `t - 1`, then
$\mathrm{BR}_h(k) \le (t - 1) k + 1$. -/
theorem bhRamseyNumber_le_mul_add_one {h k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hF : maxBhCardIcc h ((t - 1) * k + 1) ≤ t - 1) :
    bhRamseyNumber h k ≤ (t - 1) * k + 1 := by
  refine bhRamseyNumber_le_of_mul_maxBhCardIcc_lt (Nat.succ_pos _) ?_
  have hmul : k * maxBhCardIcc h ((t - 1) * k + 1) ≤ k * (t - 1) :=
    (Nat.mul_le_mul_left_iff hk).mpr hF
  refine lt_of_le_of_lt hmul ?_
  zify [ht]
  linarith

/-- Pigeonhole upper bound on $\mathrm{SR}(k)$: for positive integers `k` and `t`, if every
Sidon subset of `{1, ..., (t - 1) * k + 1}` has cardinality at most `t - 1`, then
$\mathrm{SR}(k) \le (t - 1) k + 1$. -/
theorem sidonRamseyNumber_le_mul_add_one {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hF : PaperLib.Int.maxSidonCardIcc ((t - 1) * k + 1) ≤ t - 1) :
    sidonRamseyNumber k ≤ (t - 1) * k + 1 := by
  rw [← bhRamseyNumber_two_eq]
  exact bhRamseyNumber_le_mul_add_one hk ht (by rwa [maxBhCardIcc_two_eq])

/-- Disproof of satisfiability of the literal side condition in Equation (2)
(`elbueno3107.tex:88`, `arXiv:2111.08076v2`): no integers `k, t ≥ 2` satisfy
`(F_2(t) - 1) / (t - 1) > k`, since `F_2(t) ≤ t` forces `(F_2(t) - 1) / (t - 1) ≤ 1 < 2 ≤ k`. -/
theorem not_exists_chinos_literal_condition :
    ¬ ∃ k t : ℕ, 2 ≤ k ∧ 2 ≤ t ∧
      (k : ℝ) < ((PaperLib.Int.maxSidonCardIcc t : ℝ) - 1) / ((t : ℝ) - 1) := by
  rintro ⟨k, t, hk, ht, hlt⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have hle : (PaperLib.Int.maxSidonCardIcc t : ℝ) - 1 ≤ (t : ℝ) - 1 := by
    have : (PaperLib.Int.maxSidonCardIcc t : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast PaperLib.Int.maxSidonCardIcc_le t
    linarith
  have hratio : ((PaperLib.Int.maxSidonCardIcc t : ℝ) - 1) / ((t : ℝ) - 1) ≤ 1 :=
    (div_le_one ht_pos).mpr hle
  have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

/-- Elementary difference-counting upper bound $F_2(9) \le 4$: any additive Sidon subset of
`{1, ..., 9}` has cardinality at most `4`. -/
theorem maxSidonCardIcc_nine_le_four : PaperLib.Int.maxSidonCardIcc 9 ≤ 4 := by
  obtain ⟨S, hSn, hS, hcard⟩ := PaperLib.Int.exists_isAddSidon_card_eq_maxSidonCardIcc 9
  rw [← hcard]
  let P := (S ×ˢ S).filter fun p : ℤ × ℤ ↦ p.2 < p.1
  let Q := (S ×ˢ S).filter fun p : ℤ × ℤ ↦ p.1 < p.2
  let D := (S ×ˢ S).filter fun p : ℤ × ℤ ↦ p.1 = p.2
  have hPQ_card : #P = #Q := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      (fun q hq ↦ ⟨(q.2, q.1), ?_, rfl⟩)
    · simp only [P, Q, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · simp only [P, Q, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
  have hdisj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro p hp hq
    simp only [P, Q, Finset.mem_filter] at hp hq
    omega
  have hD_card : #D = #S := by
    refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun a ha ↦ ⟨(a, a), ?_, rfl⟩)
    · simp only [D, Finset.mem_filter, Finset.mem_product] at hp; exact hp.1.1
    · simp only [D, Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext h (hp₁.2.symm.trans (h.trans hp₂.2))
    · simp only [D, Finset.mem_filter, Finset.mem_product]; exact ⟨⟨ha, ha⟩, trivial⟩
  have hpart : S ×ˢ S = (P ∪ Q) ∪ D := by
    ext ⟨a, b⟩
    simp only [P, Q, D, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · intro h
      rcases lt_trichotomy b a with hba | rfl | hab
      · exact Or.inl (Or.inl ⟨h, hba⟩)
      · exact Or.inr ⟨h, rfl⟩
      · exact Or.inl (Or.inr ⟨h, hab⟩)
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hdisj_PQD : Disjoint (P ∪ Q) D := by
    rw [Finset.disjoint_left]
    intro p hp hq
    simp only [P, Q, D, Finset.mem_union, Finset.mem_filter] at hp hq
    rcases hp with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hcard_sq : #S * #S = 2 * #P + #S := by
    calc
      #S * #S = #(S ×ˢ S) := (Finset.card_product S S).symm
      _ = #((P ∪ Q) ∪ D) := by rw [hpart]
      _ = #(P ∪ Q) + #D := Finset.card_union_of_disjoint hdisj_PQD
      _ = #P + #Q + #D := by rw [Finset.card_union_of_disjoint hdisj]
      _ = 2 * #P + #S := by rw [hPQ_card, hD_card]; ring
  have hP_le : #P ≤ 8 := by
    have hsub : P.image (fun p : ℤ × ℤ ↦ p.1 - p.2) ⊆ Finset.Icc 1 8 := by
      intro z hz
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hz
      simp only [P, Finset.mem_filter, Finset.mem_product] at hab
      have ha := Finset.mem_Icc.mp (hSn hab.1.1)
      have hb := Finset.mem_Icc.mp (hSn hab.1.2)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hinj : (P : Set (ℤ × ℤ)).InjOn (fun p : ℤ × ℤ ↦ p.1 - p.2) := by
      intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hdiff
      simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product] at h₁ h₂
      have hsum : a₁ + b₂ = a₂ + b₁ := by linarith
      rcases hS h₁.1.1 h₂.1.2 h₂.1.1 h₁.1.2 hsum with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
      · rfl
      · omega
    calc
      #P = #(P.image fun p : ℤ × ℤ ↦ p.1 - p.2) := (Finset.card_image_of_injOn hinj).symm
      _ ≤ #(Finset.Icc (1 : ℤ) 8) := Finset.card_le_card hsub
      _ = 8 := by simp only [Int.card_Icc]; norm_num
  by_contra hlt
  have h5 : 5 ≤ #S := by omega
  nlinarith

/-- Non-vacuity witness at `(k, t) = (2, 5)` for the repaired pigeonhole bound
`sidonRamseyNumber_le_mul_add_one`: `(5 - 1) * 2 + 1 = 9`, $F_2(9) \le 4$, and hence
$\mathrm{SR}(2) \le 9$. -/
theorem chinos_repaired_witness_two_five :
    2 ≤ 2 ∧ 2 ≤ 5 ∧ PaperLib.Int.maxSidonCardIcc ((5 - 1) * 2 + 1) ≤ 5 - 1 ∧
      sidonRamseyNumber 2 ≤ 9 := by
  refine ⟨le_rfl, by omega, maxSidonCardIcc_nine_le_four, ?_⟩
  simpa using sidonRamseyNumber_le_mul_add_one (k := 2) (t := 5) (by omega) (by omega)
    maxSidonCardIcc_nine_le_four

/-- Every $(v, m, 1)$-difference set in a finite additive commutative group is an additive Sidon
set. -/
theorem isAddSidon_of_isDifferenceSet_one {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {v m : ℕ} {D : Finset G} (hD : D.IsDifferenceSet v m 1) : Set.IsAddSidon (D : Set G) := by
  intro a ha b hb c hc d hd habcd
  by_cases had : a = d
  · subst had; exact Or.inr ⟨rfl, add_left_cancel (habcd.trans (add_comm c a))⟩
  · have hne : a - d ≠ 0 := sub_ne_zero.mpr had
    have hdiff : a - d = c - b := by
      calc
        a - d = (a + b) - b - d := by abel
        _ = (c + d) - b - d := by rw [habcd]
        _ = c - b := by abel
    have hcard := hD.card_filter_sub_eq hne
    have hmem₁ : (a, d) ∈ (D ×ˢ D).filter fun p : G × G ↦ p.1 - p.2 = a - d :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hd⟩, rfl⟩
    have hmem₂ : (c, b) ∈ (D ×ˢ D).filter fun p : G × G ↦ p.1 - p.2 = a - d :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc, hb⟩, hdiff.symm⟩
    have heq := Finset.card_le_one.mp hcard.le (a, d) hmem₁ (c, b) hmem₂
    exact Or.inl ⟨(Prod.mk.inj heq).1, (Prod.mk.inj heq).2.symm⟩

/-- For any nonempty $(v, m, 1)$-difference set `D` in a finite additive commutative group `G`,
the negated-element translates `(-s) +ᵥ D` (`s ∈ D`) cover `G`. -/
theorem iUnion_vadd_eq_univ_of_isDifferenceSet_one {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {v m : ℕ} {D : Finset G} (hD : D.IsDifferenceSet v m 1) (hDne : D.Nonempty) :
    (⋃ s ∈ (D : Set G), (-s) +ᵥ (D : Set G)) = Set.univ := by
  ext g
  simp only [Set.mem_iUnion, Set.mem_vadd_set, vadd_eq_add, Finset.mem_coe, Set.mem_univ,
    iff_true]
  rcases eq_or_ne g 0 with rfl | hg
  · obtain ⟨a, ha⟩ := hDne; exact ⟨a, ha, a, ha, neg_add_cancel a⟩
  · have hpos : 0 < #((D ×ˢ D).filter fun p : G × G ↦ p.1 - p.2 = g) := by
      rw [hD.card_filter_sub_eq hg]; decide
    obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter, Finset.mem_product] at hab
    refine ⟨b, hab.1.2, a, hab.1.1, ?_⟩
    rw [← hab.2]; abel

/-- Any $(v, m, 1)$-difference set with `1 ≤ m` induces a Sidon `m`-partition of `G`. -/
theorem hasSidonPartition_of_isDifferenceSet_one {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {v m : ℕ} {D : Finset G} (hD : D.IsDifferenceSet v m 1) (hm : 1 ≤ m) :
    HasSidonPartition m (Set.univ : Set G) := by
  have hDne : D.Nonempty := Finset.card_pos.mp (hD.card ▸ hm)
  have hcov := iUnion_vadd_eq_univ_of_isDifferenceSet_one hD hDne
  have hS := isAddSidon_of_isDifferenceSet_one hD
  let e : Fin m ≃ D := (Equiv.cast (congrArg Fin hD.card.symm)).trans D.equivFin.symm
  rw [← hasBhPartition_two_iff]
  refine hasBhPartition_of_cover (S := fun i : Fin m ↦ (-(e i : G)) +ᵥ (D : Set G))
    (fun g hg ↦ ?_) (fun i ↦ ?_)
  · have hg' : g ∈ ⋃ s ∈ (D : Set G), (-s) +ᵥ (D : Set G) := hcov.symm ▸ hg
    simp only [Set.mem_iUnion, Finset.mem_coe] at hg'
    obtain ⟨s, hs, hgs⟩ := hg'
    exact Set.mem_iUnion.mpr ⟨e.symm ⟨s, hs⟩, by simpa using hgs⟩
  · rw [Set.isAddSidonOfOrder_two_one_iff_isAddSidon, Set.isAddSidon_vadd_set]; exact hS

/-- Singer's $(q + 1)$-partition of $\mathbb{Z}_{q^2 + q + 1}$ for every prime power `q`. -/
theorem hasSidonPartition_zmod_singer {q : ℕ} (hq : IsPrimePow q) :
    HasSidonPartition (q + 1) (Set.univ : Set (ZMod (q ^ 2 + q + 1))) := by
  classical
  exact hasSidonPartition_of_isDifferenceSet_one (Finset.isDifferenceSet_singerDifferenceSet hq)
    (Nat.succ_pos q)

/-- Lifting Singer's $(q + 1)$-partition from $\mathbb{Z}_{q^2 + q + 1}$ to
$\{1, \dots, q^2 + q + 1\} \subseteq \mathbb{Z}$. -/
theorem hasSidonPartition_Icc_singer {q : ℕ} (hq : IsPrimePow q) :
    HasSidonPartition (q + 1) (Finset.Icc 1 ((q ^ 2 + q + 1 : ℕ) : ℤ) : Set ℤ) := by
  rw [← hasBhPartition_two_iff]
  exact hasBhPartition_Icc_of_zmod (hasBhPartition_two_iff.mpr (hasSidonPartition_zmod_singer hq))

/-- Singer's Sidon-Ramsey lower bound: for every prime power `q`,
$q^2 + q + 2 \le \mathrm{SR}(q + 1)$. -/
theorem singer_sidonRamseyNumber_lower {q : ℕ} (hq : IsPrimePow q) :
    q ^ 2 + q + 2 ≤ sidonRamseyNumber (q + 1) :=
  lt_sidonRamseyNumber_of_hasSidonPartition (hasSidonPartition_Icc_singer hq)

private lemma sidonRamseyNumber_lower_of_prime_gap {θ C : ℝ} (hθ : 0 ≤ θ) (hC : 0 < C)
    (hprime : ∀ k : ℕ, 3 ≤ k →
      ∃ p : ℕ, p.Prime ∧ p < k ∧ (k : ℝ) - C * (k : ℝ) ^ θ ≤ (p : ℝ)) :
    ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) ^ 2 - (2 * C) * (k : ℝ) ^ (1 + θ) ≤ (sidonRamseyNumber k : ℝ) := by
  intro k hk
  rcases le_or_gt 3 k with hk3 | hk3
  · obtain ⟨p, hp, hpk, hp_ge⟩ := hprime k hk3
    have hp2_le : (p : ℝ) ^ 2 ≤ (sidonRamseyNumber k : ℝ) := by
      exact_mod_cast (by omega : p ^ 2 ≤ p ^ 2 + p + 2).trans
        ((singer_sidonRamseyNumber_lower hp.isPrimePow).trans
          (sidonRamseyNumber_mono (Nat.succ_le_of_lt hpk)))
    have hk_pow : (k : ℝ) * (k : ℝ) ^ θ = (k : ℝ) ^ (1 + θ) :=
      rpow_one_add (by exact_mod_cast hk) θ
    by_cases hneg : 0 ≤ (k : ℝ) - C * (k : ℝ) ^ θ
    · have hsq : ((k : ℝ) - C * (k : ℝ) ^ θ) ^ 2 ≤ (p : ℝ) ^ 2 := by nlinarith
      have h_id : ((k : ℝ) - C * (k : ℝ) ^ θ) ^ 2 =
          (k : ℝ) ^ 2 - 2 * C * (k : ℝ) ^ (1 + θ) + C ^ 2 * ((k : ℝ) ^ θ) ^ 2 := by
        rw [← hk_pow]; ring
      linarith [h_id, hsq, hp2_le, show 0 ≤ C ^ 2 * ((k : ℝ) ^ θ) ^ 2 by positivity]
    · push Not at hneg
      have hmul : (k : ℝ) ^ 2 ≤ C * (k : ℝ) ^ (1 + θ) := by
        rw [← hk_pow]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      exact (by nlinarith [show 0 ≤ (k : ℝ) ^ (1 + θ) by positivity] :
        (k : ℝ) ^ 2 - (2 * C) * (k : ℝ) ^ (1 + θ) ≤ 0).trans (Nat.cast_nonneg _)
  · have hpow_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ (1 + θ) :=
      Real.one_le_rpow (by exact_mod_cast hk) (by linarith)
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · rw [sidonRamseyNumber_one]; norm_num; linarith
    · have h4 : 4 ≤ sidonRamseyNumber 2 := by
        have hlt := sidonRamseyNumber_strictMono (by decide : 1 < 2)
        rw [sidonRamseyNumber_one] at hlt; omega
      have h4r : (4 : ℝ) ≤ (sidonRamseyNumber 2 : ℝ) := by exact_mod_cast h4
      have hnn : 0 ≤ (2 * C) * ((2 : ℕ) : ℝ) ^ (1 + θ) := by positivity
      rw [show ((2 : ℕ) : ℝ) ^ 2 = 4 by norm_num]; linarith only [h4r, hnn]

/-- Sidon-Ramsey asymptotic bounds proved under standard Lean axioms for any Heath–Brown exponent
$\theta \in (7 / 12, 1]$:
$k^2 - O(k^{1 + \theta}) \le \mathrm{SR}(k) \le k^2 + 1.996 \, k^{3 / 2} + O(k)$ for all
$k \ge 1$. -/
theorem sidonRamseyNumber_bounds_standard {θ : ℝ} (hθ_gt : 7 / 12 < θ) (hθ_le : θ ≤ 1) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) ^ 2 - A * (k : ℝ) ^ (1 + θ) ≤ (sidonRamseyNumber k : ℝ) ∧
        (sidonRamseyNumber k : ℝ) ≤
          (k : ℝ) ^ 2 + (1996 / 1000 : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) + B * (k : ℝ) := by
  obtain ⟨C, hC3, hprime⟩ := heathBrown_exists_prime_lt_and_ge_sub hθ_gt hθ_le
  obtain ⟨B, hB, hub⟩ := sidonRamseyNumber_upper_bound
  have hprime_nat : ∀ k : ℕ, 3 ≤ k →
      ∃ p : ℕ, p.Prime ∧ p < k ∧ (k : ℝ) - C * (k : ℝ) ^ θ ≤ (p : ℝ) := fun k hk ↦ by
    obtain ⟨p, hp, hpk, hp_ge⟩ := hprime (k : ℝ) (by exact_mod_cast hk)
    exact ⟨p, hp, by exact_mod_cast hpk, hp_ge⟩
  exact ⟨2 * C, B, by linarith, hB, fun k hk ↦
    ⟨sidonRamseyNumber_lower_of_prime_gap (by linarith) (by linarith) hprime_nat k hk, hub k hk⟩⟩

/-- Sharp Sidon-Ramsey asymptotic bounds at the Baker–Harman–Pintz prime-gap exponent
$1 + 21 / 40 = 1.525$:
$k^2 - O(k^{1.525}) \le \mathrm{SR}(k) \le k^2 + 1.996 \, k^{3 / 2} + O(k)$ for all $k \ge 1$. -/
theorem sidonRamseyNumber_bounds :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) ^ 2 - A * (k : ℝ) ^ (1525 / 1000 : ℝ) ≤ (sidonRamseyNumber k : ℝ) ∧
        (sidonRamseyNumber k : ℝ) ≤
          (k : ℝ) ^ 2 + (1996 / 1000 : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) + B * (k : ℝ) := by
  obtain ⟨C, hC, hprime⟩ := bhp_exists_prime_lt_and_ge_sub_nat
  obtain ⟨B, hB, hub⟩ := sidonRamseyNumber_upper_bound
  have hlo := sidonRamseyNumber_lower_of_prime_gap (by norm_num : (0 : ℝ) ≤ 21 / 40) hC hprime
  refine ⟨2 * C, B, by linarith, hB, fun k hk ↦ ⟨?_, hub k hk⟩⟩
  rw [show (1525 / 1000 : ℝ) = 1 + (21 / 40 : ℝ) by norm_num]
  exact hlo k hk

end SingerPartitionAndTheorem1

/-! ### 3. Modular $B_h$ Graph Constructions and $F_h(n)$ Density Bounds -/

section ModularBhGraphs

/-- Vertical translates of a $B_h$-graph `{(a, f a) | a : A} ⊆ A × B` form a $B_h$
`|B|`-partition of `A × B`. -/
theorem hasBhPartition_prod_of_graph {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype B]
    {h : ℕ} (f : A → B)
    (hC : Set.IsAddSidonOfOrder {p : A × B | p.2 = f p.1} h 1) :
    HasBhPartition h (Fintype.card B) (Set.univ : Set (A × B)) := by
  let C : Set (A × B) := {p : A × B | p.2 = f p.1}
  let e : Fin (Fintype.card B) ≃ B := (Fintype.equivFin B).symm
  refine hasBhPartition_of_cover (S := fun i ↦ ((0 : A), e i) +ᵥ C) (fun p _ ↦ ?_) (fun i ↦ ?_)
  · refine Set.mem_iUnion.mpr ⟨e.symm (p.2 - f p.1), ?_⟩
    refine ⟨(p.1, f p.1), rfl, ?_⟩; ext <;> simp [e]
  · exact isAddSidonOfOrder_vadd_set hC ((0 : A), e i)

/-- Lifting a modular $B_h$-graph `{(a, f a) | a : ZMod a} ⊆ ZMod a × ZMod b` with
`Nat.Coprime a b` (`1 ≤ a`, `1 ≤ b`) to a $B_h$ `b`-partition of `{1, ..., a * b} ⊆ ℤ`. -/
theorem hasBhPartition_Icc_mul_of_graph {a b h : ℕ} (_ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) (f : ZMod a → ZMod b)
    (hC : Set.IsAddSidonOfOrder {p : ZMod a × ZMod b | p.2 = f p.1} h 1) :
    HasBhPartition h b (Finset.Icc 1 ((a * b : ℕ) : ℤ) : Set ℤ) := by
  have : NeZero b := ⟨by omega⟩
  let e : ZMod (a * b) ≃+ ZMod a × ZMod b := (ZMod.chineseRemainder hcop).toAddEquiv
  have hprod : HasBhPartition h b (Set.univ : Set (ZMod a × ZMod b)) := by
    simpa only [ZMod.card] using hasBhPartition_prod_of_graph f hC
  have hzmod : HasBhPartition h b (Set.univ : Set (ZMod (a * b))) := by
    rw [← hasBhPartition_addEquiv_image_iff e, Set.image_univ_of_surjective e.surjective]
    exact hprod
  exact hasBhPartition_Icc_of_zmod hzmod

private lemma pow_mod_eq_pow_of_orderOf {M : Type*} [Monoid M] (g : M) (n : ℕ) :
    g ^ (n % orderOf g) = g ^ n := by
  rcases eq_or_ne (orderOf g) 0 with h0 | h0
  · simp [h0]
  · have hdiv := (Nat.div_add_mod n (orderOf g)).symm
    conv_rhs => rw [hdiv, pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]

/-- Ruzsa's exponential graph `{(t, g ^ t.val) | t ∈ ZMod (p - 1)} ⊆ ZMod (p - 1) × ZMod p`
for a prime `p` and primitive root `g : (ZMod p)ˣ` is an additive Sidon set. -/
theorem isAddSidon_graph_ruzsa {p : ℕ} [hp : Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g) :
    Set.IsAddSidon {q : ZMod (p - 1) × ZMod p | q.2 = ((g ^ q.1.val : (ZMod p)ˣ) : ZMod p)} := by
  have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt hp.out.one_lt⟩
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, ← Fintype.card_eq_nat_card, Fintype.card_units,
      ZMod.card p]
  let f : ZMod (p - 1) → ZMod p := fun t ↦ ((g ^ t.val : (ZMod p)ˣ) : ZMod p)
  have hf_inj : Function.Injective f := fun t₁ t₂ h ↦ by
    have hpow : g ^ t₁.val = g ^ t₂.val := Units.ext h
    have ht₁ : t₁.val < orderOf g := lt_of_lt_of_eq (ZMod.val_lt t₁) hord.symm
    have ht₂ : t₂.val < orderOf g := lt_of_lt_of_eq (ZMod.val_lt t₂) hord.symm
    exact ZMod.val_injective (p - 1) (pow_injOn_Iio_orderOf ht₁ ht₂ hpow)
  have hf_mul : ∀ t₁ t₂ : ZMod (p - 1), f t₁ * f t₂ = f (t₁ + t₂) := fun t₁ t₂ ↦ by
    change ((g ^ t₁.val : (ZMod p)ˣ) : ZMod p) * ((g ^ t₂.val : (ZMod p)ˣ) : ZMod p) =
      ((g ^ (t₁ + t₂).val : (ZMod p)ˣ) : ZMod p)
    have hpow : g ^ ((t₁.val + t₂.val) % (p - 1)) = g ^ (t₁.val + t₂.val) := by
      simpa [hord] using pow_mod_eq_pow_of_orderOf g (t₁.val + t₂.val)
    rw [← Units.val_mul, ← pow_add, ZMod.val_add, hpow]
  rintro ⟨t₁, y₁⟩ (rfl : y₁ = f t₁) ⟨t₂, y₂⟩ (rfl : y₂ = f t₂)
    ⟨t₃, y₃⟩ (rfl : y₃ = f t₃) ⟨t₄, y₄⟩ (rfl : y₄ = f t₄) hsum
  simp only [Prod.mk_add_mk, Prod.mk.injEq] at hsum
  have hprod : f t₁ * f t₂ = f t₃ * f t₄ := by rw [hf_mul, hf_mul, hsum.1]
  have hfac : (f t₁ - f t₃) * (f t₁ - f t₄) = 0 := by
    calc
      (f t₁ - f t₃) * (f t₁ - f t₄)
          = f t₁ * f t₁ - (f t₃ + f t₄) * f t₁ + f t₃ * f t₄ := by ring
      _ = f t₁ * f t₁ - (f t₁ + f t₂) * f t₁ + f t₁ * f t₂ := by rw [← hsum.2, ← hprod]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hfac with h13 | h14
  · have ht13 : t₁ = t₃ := hf_inj (sub_eq_zero.mp h13); subst ht13
    have ht24 : t₂ = t₄ := add_left_cancel hsum.1; subst ht24
    exact Or.inl ⟨rfl, rfl⟩
  · have ht14 : t₁ = t₄ := hf_inj (sub_eq_zero.mp h14); subst ht14
    have ht23 : t₂ = t₃ := add_left_cancel (hsum.1.trans (add_comm t₃ t₁)); subst ht23
    exact Or.inr ⟨rfl, rfl⟩

/-- Ruzsa's Sidon `p`-partition of $\{1, \dots, p^2 - p\}$ for every prime `p`. -/
theorem ruzsa_hasSidonPartition_Icc {p : ℕ} (hp : p.Prime) :
    HasSidonPartition p (Finset.Icc 1 ((p ^ 2 - p : ℕ) : ℤ) : Set ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  let f : ZMod (p - 1) → ZMod p := fun t ↦ ((g ^ t.val : (ZMod p)ˣ) : ZMod p)
  have hC : Set.IsAddSidonOfOrder {q : ZMod (p - 1) × ZMod p | q.2 = f q.1} 2 1 :=
    Set.isAddSidonOfOrder_two_one_iff_isAddSidon.mpr (isAddSidon_graph_ruzsa hg)
  have hcop : Nat.Coprime (p - 1) p := by
    refine Nat.coprime_of_dvd' fun q _ hqm hqp ↦ ?_
    have h1 := Nat.dvd_sub hqp hqm; rwa [Nat.sub_sub_self hp.pos] at h1
  have hprod : (p - 1) * p = p ^ 2 - p := by
    have hp2 : p ≤ p ^ 2 := Nat.le_self_pow (by decide) p
    zify [hp.pos, hp2]; ring
  rw [← hasBhPartition_two_iff, ← hprod]
  exact hasBhPartition_Icc_mul_of_graph (Nat.sub_pos_of_lt hp.one_lt) hp.pos hcop f hC

/-- Ruzsa's Sidon-Ramsey lower bound: for every prime `p`, $p^2 - p + 1 \le \mathrm{SR}(p)$. -/
theorem ruzsa_sidonRamseyNumber_lower {p : ℕ} (hp : p.Prime) :
    p ^ 2 - p + 1 ≤ sidonRamseyNumber p :=
  lt_sidonRamseyNumber_of_hasSidonPartition (ruzsa_hasSidonPartition_Icc hp)

private lemma poly_prod_X_add_C_props {R : Type*} [CommRing R] [Nontrivial R] :
    ∀ (n : ℕ) (w : Fin (n + 1) → R),
      let P : Polynomial R := ∏ i : Fin (n + 1), (Polynomial.X + Polynomial.C (w i))
      P.Monic ∧ P.natDegree = n + 1 ∧ P.coeff n = ∑ i : Fin (n + 1), w i := by
  intro n
  induction n with
  | zero =>
    intro w
    rw [Fin.prod_univ_one]
    refine ⟨Polynomial.monic_X_add_C (w 0), Polynomial.natDegree_X_add_C (w 0), ?_⟩
    simp
  | succ m ih =>
    intro w
    let w' : Fin (m + 1) → R := fun i ↦ w i.succ
    obtain ⟨hmon', hdeg', hcoeff'⟩ := ih w'
    let Q : Polynomial R := ∏ i : Fin (m + 1), (Polynomial.X + Polynomial.C (w' i))
    rw [Fin.prod_univ_succ]
    change ((Polynomial.X + Polynomial.C (w 0)) * Q).Monic ∧
      ((Polynomial.X + Polynomial.C (w 0)) * Q).natDegree = m + 2 ∧
      ((Polynomial.X + Polynomial.C (w 0)) * Q).coeff (m + 1) = ∑ i : Fin (m + 2), w i
    have hmon : ((Polynomial.X + Polynomial.C (w 0)) * Q).Monic :=
      (Polynomial.monic_X_add_C (w 0)).mul hmon'
    have hdeg : ((Polynomial.X + Polynomial.C (w 0)) * Q).natDegree = m + 2 := by
      rw [Polynomial.Monic.natDegree_mul' (Polynomial.monic_X_add_C (w 0)) hmon'.ne_zero,
        Polynomial.natDegree_X_add_C, hdeg']; ring
    have hQ_lead : Q.coeff (m + 1) = 1 := hdeg' ▸ hmon'.coeff_natDegree
    have hcoeff : ((Polynomial.X + Polynomial.C (w 0)) * Q).coeff (m + 1) =
        ∑ i : Fin (m + 2), w i := by
      rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
        hcoeff', hQ_lead, mul_one, add_comm, ← Fin.sum_univ_succ (f := w)]
    exact ⟨hmon, hdeg, hcoeff⟩

private lemma poly_prod_X_add_C_sub_eq_zero_of_minpoly {p h : ℕ} [Fact p.Prime] (_hh : 3 ≤ h)
    {L : Type*} [Field L] [Algebra (ZMod p) L] {θ : L}
    (hdeg : (minpoly (ZMod p) θ).natDegree = h - 1)
    {u v : Fin h → ZMod p} (hsum : ∑ i, u i = ∑ i, v i)
    (heval : ∏ i : Fin h, (θ + algebraMap (ZMod p) L (u i)) =
      ∏ i : Fin h, (θ + algebraMap (ZMod p) L (v i))) :
    (∏ i : Fin h, (Polynomial.X + Polynomial.C (u i))) =
      (∏ i : Fin h, (Polynomial.X + Polynomial.C (v i))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  obtain ⟨hPmon, hPdeg, hPcoeff⟩ := poly_prod_X_add_C_props n u
  obtain ⟨hQmon, hQdeg, hQcoeff⟩ := poly_prod_X_add_C_props n v
  let P : Polynomial (ZMod p) := ∏ i : Fin (n + 1), (Polynomial.X + Polynomial.C (u i))
  let Q : Polynomial (ZMod p) := ∏ i : Fin (n + 1), (Polynomial.X + Polynomial.C (v i))
  have haeval : Polynomial.aeval θ (P - Q) = 0 := by
    have hPev : Polynomial.aeval θ P = ∏ i : Fin (n + 1), (θ + algebraMap (ZMod p) L (u i)) := by
      simp [P, map_prod]
    have hQev : Polynomial.aeval θ Q = ∏ i : Fin (n + 1), (θ + algebraMap (ZMod p) L (v i)) := by
      simp [Q, map_prod]
    rw [map_sub, hPev, hQev, heval, sub_self]
  have hdvd : minpoly (ZMod p) θ ∣ P - Q := minpoly.dvd (ZMod p) θ haeval
  by_contra hne
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg_le : n ≤ (P - Q).natDegree := by
    simpa [hdeg] using Polynomial.natDegree_le_of_dvd hdvd hsub_ne
  have hP_lead : P.coeff (n + 1) = 1 := hPdeg ▸ hPmon.coeff_natDegree
  have hQ_lead : Q.coeff (n + 1) = 1 := hQdeg ▸ hQmon.coeff_natDegree
  have hcoeff_zero : ∀ k : ℕ, n ≤ k → (P - Q).coeff k = 0 := fun k hk ↦ by
    rw [Polynomial.coeff_sub, sub_eq_zero]
    rcases eq_or_lt_of_le hk with rfl | hk_gt
    · exact (hPcoeff.trans hsum).trans hQcoeff.symm
    · rcases lt_trichotomy k (n + 1) with hk_lt | rfl | hk_gt2
      · omega
      · exact hP_lead.trans hQ_lead.symm
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hPdeg ▸ hk_gt2),
          Polynomial.coeff_eq_zero_of_natDegree_lt (hQdeg ▸ hk_gt2)]
  exact Polynomial.leadingCoeff_ne_zero.mpr hsub_ne (hcoeff_zero _ hdeg_le)

/-- Gómez–Trujillo's modular $B_h$-graph in $\mathbb{Z}_p \times \mathbb{Z}_{p^{h - 1} - 1}$
for every $h \ge 3$ and every prime $p$. -/
theorem isAddSidonOfOrder_graph_gomezTrujillo {p h : ℕ} (hp : p.Prime) (hh : 3 ≤ h) :
    ∃ f : ZMod p → ZMod (p ^ (h - 1) - 1),
      Set.IsAddSidonOfOrder
        {q : ZMod p × ZMod (p ^ (h - 1) - 1) | q.2 = f q.1} h 1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let d : ℕ := h - 1
  have hd2 : 2 ≤ d := by omega
  have hd0 : d ≠ 0 := by omega
  let m : ℕ := p ^ d - 1
  have hpd_ge : 4 ≤ p ^ d :=
    (by norm_num : 4 = 2 ^ 2).le.trans
      ((Nat.pow_le_pow_left hp.two_le 2).trans (Nat.pow_le_pow_right hp.pos hd2))
  have hm_pos : 0 < m := by omega
  have : NeZero m := ⟨hm_pos.ne'⟩
  let L := GaloisField p d
  have : Fintype L := Fintype.ofFinite L
  have hcard_L : Fintype.card L = p ^ d := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p d hd0]
  have hfinrank_L : Module.finrank (ZMod p) L = d := GaloisField.finrank p hd0
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Lˣ)
  have hord : orderOf g = m := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, ← Fintype.card_eq_nat_card,
      Fintype.card_units, hcard_L]
  let θ : L := (g : L)
  have hadj_top : IntermediateField.adjoin (ZMod p) {θ} = ⊤ := by
    rw [eq_top_iff]; intro x _
    by_cases hx0 : x = 0
    · subst hx0; exact zero_mem _
    · obtain ⟨n, hn⟩ := hg (Units.mk0 x hx0)
      have hxn : x = θ ^ n := by simpa [θ] using (congrArg Units.val hn).symm
      rw [hxn]; exact zpow_mem (IntermediateField.mem_adjoin_simple_self (ZMod p) θ) n
  have hminpoly_deg : (minpoly (ZMod p) θ).natDegree = d := by
    have hint : IsIntegral (ZMod p) θ := Algebra.IsIntegral.isIntegral θ
    rw [← IntermediateField.adjoin.finrank hint, hadj_top, IntermediateField.finrank_top',
      hfinrank_L]
  have hadd_ne : ∀ a : ZMod p, θ + algebraMap (ZMod p) L a ≠ 0 := fun a ha ↦ by
    have hdvd : minpoly (ZMod p) θ ∣ Polynomial.X + Polynomial.C a :=
      minpoly.dvd (ZMod p) θ (by simpa using ha)
    have hle := Polynomial.natDegree_le_of_dvd hdvd (Polynomial.X_add_C_ne_zero a)
    rw [hminpoly_deg, Polynomial.natDegree_X_add_C] at hle; omega
  have hex_k : ∀ a : ZMod p,
      ∃ k : ZMod m, ((g ^ k.val : Lˣ) : L) = θ + algebraMap (ZMod p) L a := fun a ↦ by
    obtain ⟨n, hn⟩ := hg (Units.mk0 (θ + algebraMap (ZMod p) L a) (hadd_ne a))
    have hm_int : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm_pos
    let r : ℤ := n % (m : ℤ)
    have hr_nn : 0 ≤ r := Int.emod_nonneg n hm_int.ne'
    let k : ℕ := r.toNat
    have hk_lt : k < m := by
      have : (k : ℤ) < (m : ℤ) := by
        dsimp [k]; rw [Int.toNat_of_nonneg hr_nn]; exact Int.emod_lt_of_pos n hm_int
      exact_mod_cast this
    have hk_zpow : g ^ (k : ℤ) = g ^ n := by
      have hmod : (m : ℤ) ∣ n - (k : ℤ) := by
        rw [show (k : ℤ) = r from Int.toNat_of_nonneg hr_nn]
        exact ⟨n / (m : ℤ), by linarith [Int.mul_ediv_add_emod n (m : ℤ)]⟩
      have heq1 : g ^ (n - (k : ℤ)) = 1 := by
        rw [← orderOf_dvd_iff_zpow_eq_one, hord]; exact hmod
      calc
        g ^ (k : ℤ) = g ^ (n - (n - (k : ℤ))) := by ring_nf
        _ = g ^ n * (g ^ (n - (k : ℤ)))⁻¹ := zpow_sub g n (n - (k : ℤ))
        _ = g ^ n := by rw [heq1, inv_one, mul_one]
    refine ⟨(k : ZMod m), ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt, ← zpow_natCast g k, hk_zpow]
    exact congrArg Units.val hn
  let f : ZMod p → ZMod m := fun a ↦ Classical.choose (hex_k a)
  have hf_spec : ∀ a : ZMod p, ((g ^ (f a).val : Lˣ) : L) = θ + algebraMap (ZMod p) L a :=
    fun a ↦ Classical.choose_spec (hex_k a)
  refine ⟨f, ?_⟩
  rw [isAddSidonOfOrder_one_iff_multiset_ofFn]
  intro w₁ w₂ hw₁ hw₂ hsum
  let u : Fin h → ZMod p := fun i ↦ (w₁ i).1
  let v : Fin h → ZMod p := fun i ↦ (w₂ i).1
  have hw₁_eq : ∀ i, w₁ i = (u i, f (u i)) := fun i ↦ Prod.ext rfl (hw₁ i)
  have hw₂_eq : ∀ i, w₂ i = (v i, f (v i)) := fun i ↦ Prod.ext rfl (hw₂ i)
  have hsum₁ : ∑ i, u i = ∑ i, v i := by
    have h := congrArg Prod.fst hsum
    rw [Prod.fst_sum, Prod.fst_sum] at h; exact h
  have hsum₂ : ∑ i, f (u i) = ∑ i, f (v i) := by
    have h := congrArg Prod.snd hsum
    rw [Prod.snd_sum, Prod.snd_sum] at h
    calc
      ∑ i, f (u i) = ∑ i, (w₁ i).2 := Finset.sum_congr rfl fun i _ ↦ (hw₁ i).symm
      _ = ∑ i, (w₂ i).2 := h
      _ = ∑ i, f (v i) := Finset.sum_congr rfl fun i _ ↦ hw₂ i
  have hpow_eval : ∀ (w : Fin h → ZMod p),
      ∏ i : Fin h, (θ + algebraMap (ZMod p) L (w i)) =
        ((g ^ (∑ i : Fin h, f (w i)).val : Lˣ) : L) := fun w ↦ by
    have hval_sum : (∑ i : Fin h, f (w i)).val = (∑ i : Fin h, (f (w i)).val) % m := by
      have hcast : ((∑ i : Fin h, (f (w i)).val : ℕ) : ZMod m) = ∑ i : Fin h, f (w i) := by
        rw [Nat.cast_sum]; simp_rw [ZMod.natCast_zmod_val]
      rw [← hcast, ZMod.val_natCast]
    calc
      ∏ i : Fin h, (θ + algebraMap (ZMod p) L (w i))
          = ∏ i : Fin h, ((g ^ (f (w i)).val : Lˣ) : L) :=
            Finset.prod_congr rfl fun i _ ↦ (hf_spec (w i)).symm
      _ = ((∏ i : Fin h, g ^ (f (w i)).val : Lˣ) : L) := by rw [Units.coe_prod]
      _ = ((g ^ (∑ i : Fin h, (f (w i)).val) : Lˣ) : L) := by rw [Finset.prod_pow_eq_pow_sum]
      _ = ((g ^ ((∑ i : Fin h, (f (w i)).val) % orderOf g) : Lˣ) : L) := by
          rw [pow_mod_eq_pow_of_orderOf]
      _ = ((g ^ (∑ i : Fin h, f (w i)).val : Lˣ) : L) := by rw [hord, hval_sum]
  have heval : ∏ i : Fin h, (θ + algebraMap (ZMod p) L (u i)) =
      ∏ i : Fin h, (θ + algebraMap (ZMod p) L (v i)) := by
    rw [hpow_eval u, hpow_eval v, hsum₂]
  have hpoly_eq := poly_prod_X_add_C_sub_eq_zero_of_minpoly hh hminpoly_deg hsum₁ heval
  have hroots_eq : (∏ i : Fin h, (Polynomial.X + Polynomial.C (u i))).roots =
      (∏ i : Fin h, (Polynomial.X + Polynomial.C (v i))).roots := congrArg Polynomial.roots hpoly_eq
  have hroots_val : ∀ w : Fin h → ZMod p,
      (∏ i : Fin h, (Polynomial.X + Polynomial.C (w i))).roots =
        Finset.univ.val.map (fun i : Fin h ↦ -w i) := fun w ↦ by
    have hne : (∏ i : Fin h, (Polynomial.X + Polynomial.C (w i))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_add_C_ne_zero (w i)
    rw [Polynomial.roots_prod _ _ hne]
    simp_rw [Polynomial.roots_X_add_C]
    exact Multiset.bind_singleton Finset.univ.val (fun i : Fin h ↦ -w i)
  rw [hroots_val u, hroots_val v] at hroots_eq
  have hmap_uv : Finset.univ.val.map u = Finset.univ.val.map v := by
    have hneg := congrArg (Multiset.map Neg.neg) hroots_eq
    simpa [Multiset.map_map, Function.comp_def] using hneg
  have hmap_pair : Finset.univ.val.map w₁ = Finset.univ.val.map w₂ := by
    have hpair := congrArg (Multiset.map fun a : ZMod p ↦ (a, f a)) hmap_uv
    simp only [Multiset.map_map, Function.comp_def] at hpair
    simpa [hw₁_eq, hw₂_eq] using hpair
  have hlist_eq : ∀ g : Fin h → ZMod p × ZMod m,
      (List.ofFn g : Multiset (ZMod p × ZMod m)) = Finset.univ.val.map g := fun g ↦ by
    rw [List.ofFn_eq_map, ← Multiset.map_coe]; rfl
  rw [hlist_eq w₁, hlist_eq w₂, hmap_pair]

private lemma four_le_prime_pow_sub_one {p h : ℕ} (hp : p.Prime) (hh : 3 ≤ h) :
    4 ≤ p ^ (h - 1) :=
  (by norm_num : 4 = 2 ^ 2).le.trans
    ((Nat.pow_le_pow_left hp.two_le 2).trans (Nat.pow_le_pow_right hp.pos (by omega)))

/-- Gómez–Trujillo's $B_h$ $(p^{h - 1} - 1)$-partition of $\{1, \dots, p^h - p\}$ for every
`3 ≤ h` and every prime `p`. -/
theorem gomezTrujillo_hasBhPartition_Icc {p h : ℕ} (hp : p.Prime) (hh : 3 ≤ h) :
    HasBhPartition h (p ^ (h - 1) - 1) (Finset.Icc 1 ((p ^ h - p : ℕ) : ℤ) : Set ℤ) := by
  obtain ⟨f, hf⟩ := isAddSidonOfOrder_graph_gomezTrujillo hp hh
  have h4 := four_le_prime_pow_sub_one hp hh
  have hpow1 : 1 ≤ p ^ (h - 1) := by omega
  have hm1 : 1 ≤ p ^ (h - 1) - 1 := by omega
  have hcop : Nat.Coprime p (p ^ (h - 1) - 1) := by
    refine Nat.coprime_of_dvd' fun q _ hqp hqm ↦ ?_
    have h1 := Nat.dvd_sub (hqp.trans (dvd_pow_self p (by omega : h - 1 ≠ 0))) hqm
    rwa [Nat.sub_sub_self hpow1] at h1
  have hprod : p * (p ^ (h - 1) - 1) = p ^ h - p := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [← hprod]
  exact hasBhPartition_Icc_mul_of_graph hp.pos hm1 hcop f hf

/-- Gómez–Trujillo's $B_h$-Ramsey lower bound: for every `3 ≤ h` and every prime `p`,
$p^h - p + 1 \le \mathrm{BR}_h(p^{h - 1} - 1)$. -/
theorem gomezTrujillo_bhRamseyNumber_lower {p h : ℕ} (hp : p.Prime) (hh : 3 ≤ h) :
    p ^ h - p + 1 ≤ bhRamseyNumber h (p ^ (h - 1) - 1) := by
  have h4 := four_le_prime_pow_sub_one hp hh
  exact lt_bhRamseyNumber_of_hasBhPartition (by omega) (gomezTrujillo_hasBhPartition_Icc hp hh)

/-- Density lower bound from Gómez–Trujillo's partition: for every `3 ≤ h` and every prime `p`,
$p \le F_h(p^h - p) \le F_h(p^h)$. -/
theorem gomezTrujillo_maxBhCardIcc_lower {p h : ℕ} (hp : p.Prime) (hh : 3 ≤ h) :
    p ≤ maxBhCardIcc h (p ^ h - p) ∧ p ≤ maxBhCardIcc h (p ^ h) := by
  have h4 := four_le_prime_pow_sub_one hp hh
  have hpig := le_mul_maxBhCardIcc_of_hasBhPartition (gomezTrujillo_hasBhPartition_Icc hp hh)
  have hprod : p * (p ^ (h - 1) - 1) = p ^ h - p := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega)]
  conv_lhs at hpig => rw [← hprod]
  rw [mul_comm (p ^ (h - 1) - 1)] at hpig
  have h1 : p ≤ maxBhCardIcc h (p ^ h - p) := Nat.le_of_mul_le_mul_right hpig (by omega)
  exact ⟨h1, h1.trans (maxBhCardIcc_mono (Nat.sub_le _ _))⟩

/-- Elementary counting upper bound for $F_h(n)$: for `1 ≤ h` and all `n : ℕ`,
$F_h(n) \le (h! \cdot h)^{1 / h} \, n^{1 / h}$. -/
theorem maxBhCardIcc_le_const_mul_rpow {h : ℕ} (hh : 1 ≤ h) (n : ℕ) :
    (maxBhCardIcc h n : ℝ) ≤
      ((h.factorial * h : ℕ) : ℝ) ^ (1 / (h : ℝ)) * (n : ℝ) ^ (1 / (h : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [maxBhCardIcc_zero, Nat.cast_zero]; positivity
  · have hpow : ((maxBhCardIcc h n : ℝ) ^ h) ≤ (((h.factorial * h : ℕ) : ℝ) * (n : ℝ)) := by
      have hnat : maxBhCardIcc h n ^ h ≤ h.factorial * h * n := by
        simpa [mul_assoc] using maxBhCardIcc_pow_le hh hn
      exact_mod_cast hnat
    have hrpow := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / (h : ℝ))
    have hrhs : (((h.factorial * h : ℕ) : ℝ) * (n : ℝ)) ^ (1 / (h : ℝ)) =
        ((h.factorial * h : ℕ) : ℝ) ^ (1 / (h : ℝ)) * (n : ℝ) ^ (1 / (h : ℝ)) :=
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rwa [rpow_nat_mul_one_div (Nat.cast_nonneg _) (by omega), hrhs] at hrpow

/-- Quantitative lower bound for $F_h(n)$ proved under standard Lean axioms: for every `2 ≤ h`,
there exists `C > 0` such that $n^{1 / h} - C \, n^{(2 / 3) / h} \le F_h(n)$ for all `1 ≤ n`. -/
theorem exists_maxBhCardIcc_ge_sub_rpow {h : ℕ} (hh : 2 ≤ h) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (1 / (h : ℝ)) - C * (n : ℝ) ^ ((2 / 3 : ℝ) / (h : ℝ)) ≤
        (maxBhCardIcc h n : ℝ) := by
  rcases eq_or_lt_of_le hh with rfl | hh3
  · obtain ⟨C, hC, hlo⟩ := exists_maxSidonCardIcc_ge_sqrt_sub
    refine ⟨C, hC, fun n hn ↦ ?_⟩
    rw [maxBhCardIcc_two_eq]
    have h13 : ((2 / 3 : ℝ) / ((2 : ℕ) : ℝ)) = (1 / 3 : ℝ) := by norm_num
    rw [h13]; exact hlo n hn
  · obtain ⟨C, hC, hprime⟩ := heathBrown_exists_prime_le_and_ge_sub (θ := 2 / 3)
      (by norm_num) (by norm_num)
    refine ⟨max C 2, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun n hn ↦ ?_⟩
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    let y : ℝ := (n : ℝ) ^ (1 / (h : ℝ))
    have hy_pow : y ^ h = (n : ℝ) := by
      dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
        one_div_mul_cancel hh_pos.ne', Real.rpow_one]
    have hy_rpow : y ^ (2 / 3 : ℝ) = (n : ℝ) ^ ((2 / 3 : ℝ) / (h : ℝ)) := by
      dsimp [y]; rw [← Real.rpow_mul hn_pos.le, one_div_mul_eq_div]
    rcases le_or_gt (2 ^ h) n with hbig | hsmall
    · have hy2 : 2 ≤ y := by
        have h2h : (2 : ℝ) ^ h ≤ (n : ℝ) := by exact_mod_cast hbig
        have hr := Real.rpow_le_rpow (by positivity) h2h (by positivity : (0 : ℝ) ≤ 1 / (h : ℝ))
        rwa [rpow_nat_mul_one_div (by norm_num) (by omega)] at hr
      obtain ⟨p, hp, hpy, hp_ge⟩ := hprime y hy2
      have hph_le : p ^ h ≤ n := by
        have hp_pow : ((p ^ h : ℕ) : ℝ) ≤ (n : ℝ) := by
          push_cast; exact (pow_le_pow_left₀ (Nat.cast_nonneg p) hpy h).trans_eq hy_pow
        exact_mod_cast hp_pow
      have hcard_ge : (p : ℝ) ≤ (maxBhCardIcc h n : ℝ) := by
        exact_mod_cast (gomezTrujillo_maxBhCardIcc_lower hp hh3).2.trans (maxBhCardIcc_mono hph_le)
      have hC_le := mul_le_mul_of_nonneg_right (le_max_left C 2)
        (by positivity : 0 ≤ (n : ℝ) ^ ((2 / 3 : ℝ) / (h : ℝ)))
      rw [hy_rpow] at hp_ge; linarith
    · have hy_lt2 : y < 2 := by
        have hlt : (n : ℝ) < (2 : ℝ) ^ h := by exact_mod_cast hsmall
        have hr := Real.rpow_lt_rpow hn_pos.le hlt (by positivity : (0 : ℝ) < 1 / (h : ℝ))
        rwa [rpow_nat_mul_one_div (by norm_num) (by omega)] at hr
      have hpow_ge1 : 1 ≤ (n : ℝ) ^ ((2 / 3 : ℝ) / (h : ℝ)) :=
        Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
      have hmul : 2 ≤ max C 2 * (n : ℝ) ^ ((2 / 3 : ℝ) / (h : ℝ)) := by
        nlinarith [le_max_right C 2]
      exact (by linarith : y - max C 2 * (n : ℝ) ^ ((2 / 3 : ℝ) / (h : ℝ)) ≤ 0).trans
        (Nat.cast_nonneg _)

/-- Asymptotic lower bound $(1 - \varepsilon) n^{1 / h} \le F_h(n)$ proved under standard Lean
axioms for every `2 ≤ h`. -/
theorem exists_maxBhCardIcc_ge_one_sub_mul_rpow {h : ℕ} (hh : 2 ≤ h) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (1 - ε) * (n : ℝ) ^ (1 / (h : ℝ)) ≤ (maxBhCardIcc h n : ℝ) := by
  intro ε hε
  obtain ⟨C, hC, hsub⟩ := exists_maxBhCardIcc_ge_sub_rpow hh
  let M : ℕ := ⌈(C / ε) ^ (3 * h)⌉₊ + 1
  refine ⟨M, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (by omega : 1 ≤ M).trans hn
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hN_gt : (C / ε) ^ (3 * h) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈(C / ε) ^ (3 * h)⌉₊ ≤ n))
  have h_rpow : C / ε ≤ (n : ℝ) ^ (1 / ((3 * h : ℕ) : ℝ)) := by
    have hr := Real.rpow_le_rpow (by positivity) hN_gt
      (by positivity : (0 : ℝ) ≤ 1 / ((3 * h : ℕ) : ℝ))
    rwa [rpow_nat_mul_one_div (by positivity) (by omega)] at hr
  have hCε : C ≤ ε * (n : ℝ) ^ (1 / ((3 * h : ℕ) : ℝ)) :=
    ((div_le_iff₀ hε).mp h_rpow).trans_eq (mul_comm _ _)
  have hexp : 1 / ((3 * h : ℕ) : ℝ) + (2 / 3 : ℝ) / (h : ℝ) = 1 / (h : ℝ) := by
    push_cast; field_simp [hh_pos.ne']; ring
  have hmul : C * (n : ℝ) ^ ((2 / 3 : ℝ) / (h : ℝ)) ≤ ε * (n : ℝ) ^ (1 / (h : ℝ)) := by
    calc
      C * (n : ℝ) ^ ((2 / 3 : ℝ) / (h : ℝ))
          ≤ (ε * (n : ℝ) ^ (1 / ((3 * h : ℕ) : ℝ))) * (n : ℝ) ^ ((2 / 3 : ℝ) / (h : ℝ)) :=
            mul_le_mul_of_nonneg_right hCε (by positivity)
      _ = ε * (n : ℝ) ^ (1 / (h : ℝ)) := by rw [mul_assoc, ← Real.rpow_add hn_pos, hexp]
  linarith [hsub n hn1]

end ModularBhGraphs

/-! ### 4. $B_h$-Ramsey Pigeonhole Transfers and Asymptotics -/

section Theorem2

private lemma add_one_le_bhRamseyNumber {h : ℕ} (hh : 2 ≤ h) :
    ∀ k : ℕ, k + 1 ≤ bhRamseyNumber h k
  | 0 => by rw [zero_add, bhRamseyNumber_zero hh]
  | m + 1 => by
    have ih := add_one_le_bhRamseyNumber hh m
    have hlt := bhRamseyNumber_strictMono hh (by omega : m < m + 1)
    omega

private lemma pred_bhRamseyNumber_le_of_maxBhCardIcc_at_pred {h k : ℕ} (hh : 2 ≤ h) {c : ℝ}
    (hc : 0 < c) (hk : 1 ≤ k)
    (hFn : (maxBhCardIcc h (bhRamseyNumber h k - 1) : ℝ) ≤
      c * ((bhRamseyNumber h k - 1 : ℕ) : ℝ) ^ (1 / (h : ℝ))) :
    ((bhRamseyNumber h k - 1 : ℕ) : ℝ) ≤
        c ^ ((h : ℝ) / ((h : ℝ) - 1)) * (k : ℝ) ^ ((h : ℝ) / ((h : ℝ) - 1)) ∧
      (bhRamseyNumber h k : ℝ) ≤
        (c ^ ((h : ℝ) / ((h : ℝ) - 1)) + 1) * (k : ℝ) ^ ((h : ℝ) / ((h : ℝ) - 1)) := by
  let n : ℕ := bhRamseyNumber h k - 1
  have hBR3 : 3 ≤ bhRamseyNumber h k := three_le_bhRamseyNumber hh hk
  have hn1 : 1 ≤ n := by dsimp [n]; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hh2 : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hh1_pos : (0 : ℝ) < (h : ℝ) - 1 := by linarith
  have hpig : (n : ℝ) ≤ (k : ℝ) * (maxBhCardIcc h n : ℝ) := by
    exact_mod_cast pred_bhRamseyNumber_le_mul_maxBhCardIcc hh (k := k)
  have hmul : (n : ℝ) ≤ (c * (k : ℝ)) * (n : ℝ) ^ (1 / (h : ℝ)) := by
    linarith [mul_le_mul_of_nonneg_left hFn (Nat.cast_nonneg (α := ℝ) k)]
  have hn_split :
      (n : ℝ) = (n : ℝ) ^ (((h : ℝ) - 1) / (h : ℝ)) * (n : ℝ) ^ (1 / (h : ℝ)) := by
    rw [← Real.rpow_add hn_pos, show ((h : ℝ) - 1) / (h : ℝ) + 1 / (h : ℝ) = 1 by
      field_simp [hh_pos.ne']; ring, Real.rpow_one]
  have hred : (n : ℝ) ^ (((h : ℝ) - 1) / (h : ℝ)) ≤ c * (k : ℝ) := by
    conv_lhs at hmul => rw [hn_split]
    exact le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hn_pos _)
  have hexp_pos : 0 < (h : ℝ) / ((h : ℝ) - 1) := div_pos hh_pos hh1_pos
  have hrpow_raise := Real.rpow_le_rpow (by positivity) hred hexp_pos.le
  have hlhs :
      ((n : ℝ) ^ (((h : ℝ) - 1) / (h : ℝ))) ^ ((h : ℝ) / ((h : ℝ) - 1)) = (n : ℝ) := by
    rw [← Real.rpow_mul hn_pos.le,
      show (((h : ℝ) - 1) / (h : ℝ)) * ((h : ℝ) / ((h : ℝ) - 1)) = 1 by
        field_simp [hh_pos.ne', hh1_pos.ne'], Real.rpow_one]
  rw [hlhs, Real.mul_rpow hc.le (Nat.cast_nonneg k)] at hrpow_raise
  have hk_rpow_ge1 : 1 ≤ (k : ℝ) ^ ((h : ℝ) / ((h : ℝ) - 1)) :=
    Real.one_le_rpow (by exact_mod_cast hk) hexp_pos.le
  have hBR_eq : (bhRamseyNumber h k : ℝ) = (n : ℝ) + 1 := by
    exact_mod_cast (by dsimp [n]; omega : bhRamseyNumber h k = n + 1)
  exact ⟨hrpow_raise, by linarith⟩

/-- General pigeonhole transfer from $F_h(n) \le c \, n^{1 / h}$ to
$\mathrm{BR}_h(k) - 1 \le c^{h / (h - 1)} \, k^{h / (h - 1)}$ and
$\mathrm{BR}_h(k) \le (c^{h / (h - 1)} + 1) \, k^{h / (h - 1)}$. -/
theorem pred_bhRamseyNumber_le_of_maxBhCardIcc_le {h : ℕ} (hh : 2 ≤ h) {c : ℝ} (hc : 0 < c)
    (hF : ∀ n : ℕ, 1 ≤ n → (maxBhCardIcc h n : ℝ) ≤ c * (n : ℝ) ^ (1 / (h : ℝ)))
    {k : ℕ} (hk : 1 ≤ k) :
    ((bhRamseyNumber h k - 1 : ℕ) : ℝ) ≤
        c ^ ((h : ℝ) / ((h : ℝ) - 1)) * (k : ℝ) ^ ((h : ℝ) / ((h : ℝ) - 1)) ∧
      (bhRamseyNumber h k : ℝ) ≤
        (c ^ ((h : ℝ) / ((h : ℝ) - 1)) + 1) * (k : ℝ) ^ ((h : ℝ) / ((h : ℝ) - 1)) := by
  have hBR3 := three_le_bhRamseyNumber hh hk
  exact pred_bhRamseyNumber_le_of_maxBhCardIcc_at_pred hh hc hk (hF _ (by omega))

/-- Eventual pigeonhole transfer: if $F_h(n) \le c \, n^{1 / h}$ holds for all $n \ge N_0$ with
$c > 0$ and $h \ge 2$, then $\mathrm{BR}_h(k) - 1 \le c^{h / (h - 1)} \, k^{h / (h - 1)}$ for
all $k \ge \max(1, N_0)$. -/
theorem eventually_pred_bhRamseyNumber_le_of_maxBhCardIcc_le {h N₀ : ℕ} (hh : 2 ≤ h) {c : ℝ}
    (hc : 0 < c)
    (hF : ∀ n : ℕ, N₀ ≤ n → (maxBhCardIcc h n : ℝ) ≤ c * (n : ℝ) ^ (1 / (h : ℝ)))
    {k : ℕ} (hk : max 1 N₀ ≤ k) :
    ((bhRamseyNumber h k - 1 : ℕ) : ℝ) ≤
      c ^ ((h : ℝ) / ((h : ℝ) - 1)) * (k : ℝ) ^ ((h : ℝ) / ((h : ℝ) - 1)) := by
  have hk1 : 1 ≤ k := (le_max_left 1 N₀).trans hk
  have hkN₀ : N₀ ≤ k := (le_max_right 1 N₀).trans hk
  have hk_le_pred : k ≤ bhRamseyNumber h k - 1 := by
    have := add_one_le_bhRamseyNumber hh k; omega
  exact (pred_bhRamseyNumber_le_of_maxBhCardIcc_at_pred hh hc hk1
    (hF _ (hkN₀.trans hk_le_pred))).1

/-- Upper bound for $\mathrm{BR}_h(k)$ proved under standard Lean axioms: for every `2 ≤ h`,
there exists `C > 0` such that $\mathrm{BR}_h(k) \le C \, k^{h / (h - 1)}$ for all `k ≥ 1`. -/
theorem bhRamseyNumber_upper_bound {h : ℕ} (hh : 2 ≤ h) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      (bhRamseyNumber h k : ℝ) ≤ C * (k : ℝ) ^ ((h : ℝ) / ((h : ℝ) - 1)) := by
  let c : ℝ := ((h.factorial * h : ℕ) : ℝ) ^ (1 / (h : ℝ))
  have hc_pos : 0 < c :=
    Real.rpow_pos_of_pos (by exact_mod_cast mul_pos (Nat.factorial_pos h) (by omega)) _
  refine ⟨c ^ ((h : ℝ) / ((h : ℝ) - 1)) + 1, by positivity, fun k hk ↦ ?_⟩
  exact (pred_bhRamseyNumber_le_of_maxBhCardIcc_le hh hc_pos
    (fun n _ ↦ maxBhCardIcc_le_const_mul_rpow (by omega) n) hk).2

private lemma rpow_sub_mul_le_pow_sub {y δ : ℝ} (hδ0 : 0 ≤ δ) (hδy : δ ≤ y) :
    ∀ n : ℕ, y ^ n - (n : ℝ) * y ^ (n - 1) * δ ≤ (y - δ) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hmul : (y ^ m - (m : ℝ) * y ^ (m - 1) * δ) * (y - δ) ≤ (y - δ) ^ m * (y - δ) :=
        mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hδy)
      have hy_nn : 0 ≤ y := hδ0.trans hδy
      have hpow_m : y ^ m = y * y ^ (m - 1) := by
        cases m with | zero => omega | succ k => simp [pow_succ']
      have hterm_nn : 0 ≤ (m : ℝ) * y ^ (m - 1) * δ ^ 2 := by positivity
      have hexp : (y ^ m - (m : ℝ) * y ^ (m - 1) * δ) * (y - δ) =
          y ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * y ^ m * δ + (m : ℝ) * y ^ (m - 1) * δ ^ 2 := by
        rw [pow_succ y m, hpow_m]; push_cast; ring
      rw [pow_succ (y - δ) m, Nat.succ_sub_one]; linarith

private lemma bhRamseyNumber_lower_of_prime_gaps {θ C_lt C_le : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hC_lt : 0 < C_lt) (hC_le : 0 < C_le)
    (hprime_lt : ∀ k : ℕ, 3 ≤ k →
      ∃ p : ℕ, p.Prime ∧ p < k ∧ (k : ℝ) - C_lt * (k : ℝ) ^ θ ≤ (p : ℝ))
    (hprime_le : ∀ y : ℝ, 2 ≤ y →
      ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ y ∧ y - C_le * y ^ θ ≤ (p : ℝ))
    {h : ℕ} (hh : 2 ≤ h) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) ^ ((h : ℝ) / ((h : ℝ) - 1)) -
          A * (k : ℝ) ^ (1 + θ / ((h : ℝ) - 1)) ≤
        (bhRamseyNumber h k : ℝ) := by
  rcases eq_or_lt_of_le hh with rfl | hh3
  · refine ⟨2 * C_lt + 1, by linarith, fun k hk ↦ ?_⟩
    rw [bhRamseyNumber_two_eq, show ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) = 2 by norm_num,
      show 1 + θ / (((2 : ℕ) : ℝ) - 1) = 1 + θ by norm_num, Real.rpow_two]
    rcases le_or_gt 3 k with hk3 | hk3
    · obtain ⟨p, hp, hpk, hp_ge⟩ := hprime_lt k hk3
      have hp_le_sq : (p : ℝ) ^ 2 - (p : ℝ) ≤ (sidonRamseyNumber k : ℝ) := by
        have h1 : p ^ 2 - p ≤ sidonRamseyNumber k :=
          (by omega : p ^ 2 - p ≤ p ^ 2 - p + 1).trans
            ((ruzsa_sidonRamseyNumber_lower hp).trans (sidonRamseyNumber_mono hpk.le))
        have hp_cast : ((p ^ 2 - p : ℕ) : ℝ) = (p : ℝ) ^ 2 - (p : ℝ) := by
          rw [Nat.cast_sub (Nat.le_self_pow (by decide) p)]; push_cast; ring
        rw [← hp_cast]; exact_mod_cast h1
      have hk_pow : (k : ℝ) * (k : ℝ) ^ θ = (k : ℝ) ^ (1 + θ) :=
        rpow_one_add (by exact_mod_cast hk) θ
      have hk_le_pow : (k : ℝ) ≤ (k : ℝ) ^ (1 + θ) :=
        le_rpow_one_add (by exact_mod_cast hk) hθ0
      by_cases hneg : 0 ≤ (k : ℝ) - C_lt * (k : ℝ) ^ θ
      · have hsq : ((k : ℝ) - C_lt * (k : ℝ) ^ θ) ^ 2 ≤ (p : ℝ) ^ 2 := by nlinarith
        have hpk_r : (p : ℝ) ≤ (k : ℝ) := by exact_mod_cast hpk.le
        have h_id : ((k : ℝ) - C_lt * (k : ℝ) ^ θ) ^ 2 =
            (k : ℝ) ^ 2 - 2 * C_lt * (k : ℝ) ^ (1 + θ) + C_lt ^ 2 * ((k : ℝ) ^ θ) ^ 2 := by
          rw [← hk_pow]; ring
        linarith [h_id, hsq, hp_le_sq, hpk_r, hk_le_pow, show 0 ≤ C_lt ^ 2 * ((k : ℝ) ^ θ) ^ 2 by
          positivity]
      · push Not at hneg
        have hmul : (k : ℝ) ^ 2 ≤ C_lt * (k : ℝ) ^ (1 + θ) := by
          rw [← hk_pow]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
        exact (by nlinarith [show 0 ≤ (k : ℝ) ^ (1 + θ) by positivity] :
          (k : ℝ) ^ 2 - (2 * C_lt + 1) * (k : ℝ) ^ (1 + θ) ≤ 0).trans (Nat.cast_nonneg _)
    · have hpow_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ (1 + θ) :=
        Real.one_le_rpow (by exact_mod_cast hk) (by linarith)
      rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
      · rw [sidonRamseyNumber_one]; norm_num; linarith
      · have h4 : 4 ≤ sidonRamseyNumber 2 := by
          have hlt := sidonRamseyNumber_strictMono (by decide : 1 < 2)
          rw [sidonRamseyNumber_one] at hlt; omega
        have h4r : (4 : ℝ) ≤ (sidonRamseyNumber 2 : ℝ) := by exact_mod_cast h4
        have hnn : 0 ≤ (2 * C_lt + 1) * ((2 : ℕ) : ℝ) ^ (1 + θ) := by positivity
        rw [show ((2 : ℕ) : ℝ) ^ 2 = 4 by norm_num]; linarith only [h4r, hnn]
  · let d : ℕ := h - 1
    have hd2 : 2 ≤ d := by omega
    have hd_real : (d : ℝ) = (h : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    let A : ℝ := 4 * (h : ℝ) * C_le + 2
    refine ⟨A, by positivity, fun k hk ↦ ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [← hd_real]
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    have hexp_le2 : 1 + θ / (d : ℝ) ≤ 2 := by
      have : θ / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr (hθ1.trans hd_ge1)
      linarith
    have hk_le_pow : (k : ℝ) ≤ (k : ℝ) ^ (1 + θ / (d : ℝ)) :=
      le_rpow_one_add hk1 (div_nonneg hθ0 hd_pos.le)
    rcases lt_or_ge (k + 1) (2 ^ d) with hsmall | hbig
    · have hk_lt_2d : (k : ℝ) < (2 : ℝ) ^ d := by exact_mod_cast (by omega : k < 2 ^ d)
      have hk_hd_lt : (k : ℝ) ^ ((h : ℝ) / (d : ℝ)) < 2 * (k : ℝ) := by
        have hsplit : (h : ℝ) / (d : ℝ) = 1 + 1 / (d : ℝ) := by
          rw [show (h : ℝ) = (d : ℝ) + 1 by linarith [hd_real]]; field_simp [hd_pos.ne']
        have hpow_lt : (k : ℝ) ^ (1 / (d : ℝ)) < 2 := by
          have hr := Real.rpow_lt_rpow hk_pos.le hk_lt_2d (by positivity : (0 : ℝ) < 1 / (d : ℝ))
          rwa [rpow_nat_mul_one_div (by norm_num) (by omega)] at hr
        rw [hsplit, Real.rpow_add hk_pos, Real.rpow_one]; nlinarith
      have hnonneg : (k : ℝ) ^ ((h : ℝ) / (d : ℝ)) - A * (k : ℝ) ^ (1 + θ / (d : ℝ)) ≤ 0 := by
        have h2A : 2 ≤ A := by dsimp [A]; linarith [show 0 ≤ 4 * (h : ℝ) * C_le by positivity]
        have hkr : 0 ≤ (k : ℝ) ^ (1 + θ / (d : ℝ)) := by positivity
        nlinarith
      exact hnonneg.trans (Nat.cast_nonneg _)
    · let y : ℝ := (k + 1 : ℝ) ^ (1 / (d : ℝ))
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hy_ge2 : 2 ≤ y := by
        have h2d : (2 : ℝ) ^ d ≤ (k : ℝ) + 1 := by exact_mod_cast hbig
        have hr := Real.rpow_le_rpow (by positivity) h2d (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
        rwa [rpow_nat_mul_one_div (by norm_num) (by omega)] at hr
      obtain ⟨p, hp, hpy, hp_ge⟩ := hprime_le y hy_ge2
      have hy_d : y ^ d = (k : ℝ) + 1 := by
        dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hk1_pos.le,
          one_div_mul_cancel hd_pos.ne', Real.rpow_one]
      have hpd_le : p ^ d - 1 ≤ k := by
        have hp_pow : ((p ^ d : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by
          push_cast; exact (pow_le_pow_left₀ (Nat.cast_nonneg p) hpy d).trans_eq hy_d
        have hpd : p ^ d ≤ k + 1 := by exact_mod_cast hp_pow
        omega
      have hBR_ge_r : (p : ℝ) ^ h - (p : ℝ) ≤ (bhRamseyNumber h k : ℝ) := by
        have h1 : p ^ h - p ≤ bhRamseyNumber h k :=
          (by omega : p ^ h - p ≤ p ^ h - p + 1).trans
            ((gomezTrujillo_bhRamseyNumber_lower hp hh3).trans
              (bhRamseyNumber_mono (by omega : 2 ≤ h) hpd_le))
        have h_sub : ((p ^ h - p : ℕ) : ℝ) = (p : ℝ) ^ h - (p : ℝ) := by
          rw [Nat.cast_sub (Nat.le_self_pow (by omega) p)]; push_cast; ring
        rw [← h_sub]; exact_mod_cast h1
      have hy_h : y ^ h = ((k : ℝ) + 1) ^ ((h : ℝ) / (d : ℝ)) := by
        dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hk1_pos.le, one_div_mul_eq_div]
      have hk_hd_le : (k : ℝ) ^ ((h : ℝ) / (d : ℝ)) ≤ y ^ h := by
        rw [hy_h]; exact Real.rpow_le_rpow hk_pos.le (by linarith) (by positivity)
      have hk1_pow_le : ((k : ℝ) + 1) ^ (1 + θ / (d : ℝ)) ≤ 4 * (k : ℝ) ^ (1 + θ / (d : ℝ)) := by
        have h1 := Real.rpow_le_rpow hk1_pos.le (by linarith : (k : ℝ) + 1 ≤ 2 * (k : ℝ))
          (by positivity : 0 ≤ 1 + θ / (d : ℝ))
        have h2 := Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hk_pos.le (z := 1 + θ / (d : ℝ))
        have h3 : (2 : ℝ) ^ (1 + θ / (d : ℝ)) ≤ 4 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le2).trans_eq (by norm_num)
        nlinarith [show 0 ≤ (k : ℝ) ^ (1 + θ / (d : ℝ)) by positivity]
      have hy_θ : y ^ θ = ((k : ℝ) + 1) ^ (θ / (d : ℝ)) := by
        dsimp [y]; rw [← Real.rpow_mul hk1_pos.le, one_div_mul_eq_div]
      let δ : ℝ := C_le * y ^ θ
      by_cases hneg : 0 ≤ y - δ
      · have hbern := rpow_sub_mul_le_pow_sub (by positivity : 0 ≤ δ) (sub_nonneg.mp hneg) h
        have hph_ge : (y - δ) ^ h ≤ (p : ℝ) ^ h := pow_le_pow_left₀ hneg hp_ge h
        have hy_h1δ : (h : ℝ) * y ^ (h - 1) * δ =
            (h : ℝ) * C_le * ((k : ℝ) + 1) ^ (1 + θ / (d : ℝ)) := by
          have hy_hm1 : y ^ (h - 1) = (k : ℝ) + 1 := by simpa [d] using hy_d
          rw [hy_hm1]; dsimp [δ]; rw [hy_θ]
          rw [show (h : ℝ) * ((k : ℝ) + 1) * (C_le * ((k : ℝ) + 1) ^ (θ / (d : ℝ))) =
            (h : ℝ) * C_le * (((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (θ / (d : ℝ))) by ring]
          rw [rpow_one_add hk1_pos]
        have hterm1 : (h : ℝ) * y ^ (h - 1) * δ ≤
            4 * (h : ℝ) * C_le * (k : ℝ) ^ (1 + θ / (d : ℝ)) := by
          rw [hy_h1δ]
          linarith [mul_le_mul_of_nonneg_left hk1_pow_le (by positivity : 0 ≤ (h : ℝ) * C_le)]
        have hy_le_2k : y ≤ 2 * (k : ℝ) ^ (1 + θ / (d : ℝ)) := by
          have h1 : y ≤ 2 * (k : ℝ) ^ (1 / (d : ℝ)) := by
            have hr := Real.rpow_le_rpow hk1_pos.le (by linarith : (k : ℝ) + 1 ≤ 2 * (k : ℝ))
              (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
            have hmul := Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hk_pos.le (z := 1 / (d : ℝ))
            have h2pow : (2 : ℝ) ^ (1 / (d : ℝ)) ≤ 2 := by
              simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
                (by norm_num : (1 : ℝ) ≤ 2) ((div_le_one hd_pos).mpr hd_ge1)
            nlinarith [show 0 ≤ (k : ℝ) ^ (1 / (d : ℝ)) by positivity]
          have h2 : (k : ℝ) ^ (1 / (d : ℝ)) ≤ (k : ℝ) ^ (1 + θ / (d : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le hk1 ?_
            linarith [(div_le_one hd_pos).mpr hd_ge1, div_nonneg hθ0 hd_pos.le]
          linarith
        dsimp [A]; linarith
      · push Not at hneg
        have hy_lt : y < C_le * y ^ θ := by dsimp [δ] at hneg; linarith
        have hy_h_le : y ^ h ≤ C_le * ((k : ℝ) + 1) ^ (1 + θ / (d : ℝ)) := by
          have hy_split : y ^ h = y ^ d * y := by rw [show h = d + 1 by omega, pow_succ]
          calc
            y ^ h = y ^ d * y := hy_split
            _ ≤ y ^ d * (C_le * y ^ θ) := mul_le_mul_of_nonneg_left hy_lt.le (by positivity)
            _ = C_le * (((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (θ / (d : ℝ))) := by
                rw [hy_d, hy_θ]; ring
            _ = C_le * ((k : ℝ) + 1) ^ (1 + θ / (d : ℝ)) := by rw [rpow_one_add hk1_pos]
        have h4C_le_A : 4 * C_le ≤ A := by
          dsimp [A]; have : (3 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh3
          nlinarith [show 0 ≤ C_le by positivity]
        have h1 : (k : ℝ) ^ ((h : ℝ) / (d : ℝ)) ≤ 4 * C_le * (k : ℝ) ^ (1 + θ / (d : ℝ)) := by
          linarith [mul_le_mul_of_nonneg_left hk1_pow_le hC_le.le, hk_hd_le, hy_h_le]
        have h2 := mul_le_mul_of_nonneg_right h4C_le_A
          (by positivity : 0 ≤ (k : ℝ) ^ (1 + θ / (d : ℝ)))
        exact (by linarith : (k : ℝ) ^ ((h : ℝ) / (d : ℝ)) -
          A * (k : ℝ) ^ (1 + θ / (d : ℝ)) ≤ 0).trans (Nat.cast_nonneg _)

/-- $B_h$-Ramsey asymptotic bounds proved under standard Lean axioms for any Heath–Brown exponent
$\theta \in (7 / 12, 1]$:
$k^{h / (h - 1)} - O(k^{1 + \theta / (h - 1)}) \le \mathrm{BR}_h(k) \le C_h k^{h / (h - 1)}$. -/
theorem bhRamseyNumber_bounds_standard {h : ℕ} (hh : 2 ≤ h) {θ : ℝ} (hθ_gt : 7 / 12 < θ)
    (hθ_le : θ ≤ 1) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) ^ ((h : ℝ) / ((h : ℝ) - 1)) -
          A * (k : ℝ) ^ (1 + θ / ((h : ℝ) - 1)) ≤
        (bhRamseyNumber h k : ℝ) ∧
      (bhRamseyNumber h k : ℝ) ≤ C * (k : ℝ) ^ ((h : ℝ) / ((h : ℝ) - 1)) := by
  obtain ⟨C_lt, hC_lt3, hprime_lt⟩ := heathBrown_exists_prime_lt_and_ge_sub hθ_gt hθ_le
  obtain ⟨C_le, hC_le, hprime_le⟩ := heathBrown_exists_prime_le_and_ge_sub hθ_gt hθ_le
  obtain ⟨C, hC, hub⟩ := bhRamseyNumber_upper_bound hh
  have hprime_lt_nat : ∀ k : ℕ, 3 ≤ k →
      ∃ p : ℕ, p.Prime ∧ p < k ∧ (k : ℝ) - C_lt * (k : ℝ) ^ θ ≤ (p : ℝ) := fun k hk ↦ by
    obtain ⟨p, hp, hpk, hp_ge⟩ := hprime_lt (k : ℝ) (by exact_mod_cast hk)
    exact ⟨p, hp, by exact_mod_cast hpk, hp_ge⟩
  obtain ⟨A, hA, hlo⟩ := bhRamseyNumber_lower_of_prime_gaps (by linarith) hθ_le
    (by linarith) hC_le hprime_lt_nat hprime_le hh
  exact ⟨A, C, hA, hC, fun k hk ↦ ⟨hlo k hk, hub k hk⟩⟩

/-- Sharp $B_h$-Ramsey asymptotic bounds at the Baker–Harman–Pintz prime-gap exponent
$21 / 40 = 0.525$: for every $h \ge 2$,
$k^{h / (h - 1)} - O(k^{1 + 0.525 / (h - 1)}) \le \mathrm{BR}_h(k) \le C_h k^{h / (h - 1)}$
for all $k \ge 1$. -/
theorem bhRamseyNumber_bounds {h : ℕ} (hh : 2 ≤ h) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) ^ ((h : ℝ) / ((h : ℝ) - 1)) -
          A * (k : ℝ) ^ (1 + (525 / 1000 : ℝ) / ((h : ℝ) - 1)) ≤
        (bhRamseyNumber h k : ℝ) ∧
      (bhRamseyNumber h k : ℝ) ≤ C * (k : ℝ) ^ ((h : ℝ) / ((h : ℝ) - 1)) := by
  obtain ⟨C_lt, hC_lt, hprime_lt⟩ := bhp_exists_prime_lt_and_ge_sub_nat
  obtain ⟨C_le, hC_le, hprime_le⟩ := bhp_exists_prime_le_and_ge_sub
  obtain ⟨C, hC, hub⟩ := bhRamseyNumber_upper_bound hh
  obtain ⟨A, hA, hlo⟩ := bhRamseyNumber_lower_of_prime_gaps (by norm_num) (by norm_num)
    hC_lt hC_le hprime_lt hprime_le hh
  refine ⟨A, C, hA, hC, fun k hk ↦ ⟨?_, hub k hk⟩⟩
  rw [show (525 / 1000 : ℝ) = (21 / 40 : ℝ) by norm_num]
  exact hlo k hk

end Theorem2

end Papers.arxiv_2111_08076
