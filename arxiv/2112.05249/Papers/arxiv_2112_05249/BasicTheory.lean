module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Luca Ferrarini, Stefano
   Gualandi, Greta Lanzarotto, Ludovico Pernazza, "A SAT Encoding to Compute Aperiodic Tiling
   Rhythmic Canons", arXiv:2112.05249 (v1), https://arxiv.org/abs/2112.05249. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_05249.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basic Theory of Tiling Rhythmic Canons, Periodicity, and Vuza Canons

This module formalizes all mathematical propositions, remarks, examples, and figure verifications
of Section 2 of Auricchio, Ferrarini, Gualandi, Lanzarotto, and Pernazza (`arXiv:2112.05249v1`):
symmetry, cardinality laws, and translation invariance of tiling rhythmic canons, normalization
so that `0 ∈ B`, voice-onset grid bijectivity, Example 1 and the exact `3 × 9` occupancy grids of
Figures 1–2, periodicity reduction to maximal proper divisors `𝒟_n`, the characteristic polynomial
equivalence modulo `X ^ n - 1`, and a concrete Vuza canon in `ZMod 72` establishing non-vacuity.

## Main declarations

- `Papers.arxiv_2112_05249.isTilingRhythmicCanon_translate_left`,
  `isTilingRhythmicCanon_translate_right`, `exists_zero_mem_complement`,
  `isTilingRhythmicCanon_neg_left_iff`: translation and negation invariance and normalization of
  tiling rhythmic canons (Remark 1).
- `Papers.arxiv_2112_05249.isTilingRhythmicCanon_iff_unique_voiceOnsetGrid`, `example1A`,
  `example1B`, `example1_isTilingRhythmicCanon`, `example1_figA_grid`, `example1_figB_grid`:
  Example 1 and verification of the voice-onset occupancy grids in Figures 1 and 2.
- `Papers.arxiv_2112_05249.primeFactorCount_eq_card_primeFactors`,
  `isPeriodicMod_exists_strict_divisor`, `isPeriodicMod_nsmul`,
  `isPeriodicRhythm_iff_exists_maximalDivisors`,
  `isAperiodicRhythm_iff_forall_maximalDivisors`: reduction of periodicity and aperiodicity to
  maximal proper divisors `𝒟_n` (Definition 2 and Remark 2).
- `Papers.arxiv_2112_05249.charPoly_mul_modEq_iff`: polynomial factorization characterization
  `(p_A * p_B) %ₘ (X ^ n - 1) = ∑ k < n, X ^ k` (Lemma 1).
- `Papers.arxiv_2112_05249.vuza72A`, `vuza72B`, `vuza72_isVuzaCanon`, `maximalDivisors_72`:
  non-vacuity of Vuza canons in `ZMod 72` and maximal divisor sets for benchmark periods.

## Source correspondence

- Section 2, Remark 1, Example 1, Figures 1–2
  (`inner-outer-image.tex`, , ), Definition 2,
  Lemma 1 (), Definition 3, Remark 2, and Table 1 of `paper_v2.tex`.
-/

public section

open scoped Pointwise Polynomial

namespace Papers.arxiv_2112_05249

/-! ### Symmetry, Cardinality, Voice-Onset Grids, and Translation Invariance -/

/-- Symmetry of tiling rhythmic canons: `(A, B)` is a tiling canon iff `(B, A)` is. -/
theorem isTilingRhythmicCanon_symm {n : ℕ} {A B : Rhythm n}
    (h : IsTilingRhythmicCanon n A B) : IsTilingRhythmicCanon n B A :=
  Finset.IsDirectSumTiling.symm h

/-- Commutativity equivalence for tiling rhythmic canons in `ℤ_n`. -/
theorem isTilingRhythmicCanon_comm {n : ℕ} (A B : Rhythm n) :
    IsTilingRhythmicCanon n A B ↔ IsTilingRhythmicCanon n B A :=
  Finset.isDirectSumTiling_comm A B

/-- Cardinality law: in any tiling rhythmic canon `(A, B)` of period `n`, `|A| * |B| = n`. -/
theorem isTilingRhythmicCanon_card_mul_card {n : ℕ} [NeZero n] {A B : Rhythm n}
    (h : IsTilingRhythmicCanon n A B) : A.card * B.card = n := by
  simpa [ZMod.card] using Finset.IsDirectSumTiling.card_mul_card h

/-- Musical grid characterization: `(A, B)` is a tiling rhythmic canon iff at every instant
`t ∈ ℤ_n`, there is a unique voice onset `b ∈ B` playing at `t`. -/
theorem isTilingRhythmicCanon_iff_unique_voiceOnsetGrid {n : ℕ} {A B : Rhythm n} :
    IsTilingRhythmicCanon n A B ↔
      ∀ t : ZMod n, ∃! b ∈ B, voiceOnsetGrid n A b t = true := by
  rw [isTilingRhythmicCanon_iff, Function.bijective_iff_existsUnique]
  constructor
  · intro h t
    rcases h t with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, huniq⟩
    dsimp only [sumMap_apply] at hab
    have htb : t - b = a := (eq_sub_of_add_eq hab).symm
    refine ⟨b, ⟨hb, voiceOnsetGrid_eq_true_iff.mpr (htb ▸ ha)⟩, ?_⟩
    rintro b' ⟨hb', hgrid'⟩
    have ha' : t - b' ∈ A := voiceOnsetGrid_eq_true_iff.mp hgrid'
    have hpair := huniq (⟨t - b', ha'⟩, ⟨b', hb'⟩) (sub_add_cancel t b')
    exact congrArg Subtype.val (Prod.mk.inj hpair).2
  · intro h t
    rcases h t with ⟨b, ⟨hb, hgrid⟩, hbuniq⟩
    have ha : t - b ∈ A := voiceOnsetGrid_eq_true_iff.mp hgrid
    refine ⟨(⟨t - b, ha⟩, ⟨b, hb⟩), sub_add_cancel t b, ?_⟩
    rintro ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ hab'
    dsimp only [sumMap_apply] at hab'
    have hdiff : t - b' = a' := sub_eq_of_eq_add hab'.symm
    have hgrid' : voiceOnsetGrid n A b' t = true :=
      voiceOnsetGrid_eq_true_iff.mpr (hdiff ▸ ha')
    have hb_eq : b' = b := hbuniq b' ⟨hb', hgrid'⟩
    subst hb_eq
    exact Prod.ext (Subtype.ext hdiff.symm) rfl

/-- Left translation invariance (Remark 1): if `(A, B)` is a tiling rhythmic canon of period `n`,
then `(A + z, B)` is also a tiling rhythmic canon for every `z ∈ ℤ_n`. -/
theorem isTilingRhythmicCanon_translate_left {n : ℕ} {A B : Rhythm n}
    (h : IsTilingRhythmicCanon n A B) (z : ZMod n) :
    IsTilingRhythmicCanon n (A.image (· + z)) B :=
  Finset.IsDirectSumTiling.image_add_left h z

/-- Right translation invariance (Remark 1): if `(A, B)` is a tiling rhythmic canon of period `n`,
then `(A, B + z)` is also a tiling rhythmic canon for every `z ∈ ℤ_n`. -/
theorem isTilingRhythmicCanon_translate_right {n : ℕ} {A B : Rhythm n}
    (h : IsTilingRhythmicCanon n A B) (z : ZMod n) :
    IsTilingRhythmicCanon n A (B.image (· + z)) :=
  Finset.IsDirectSumTiling.image_add_right h z

/-- Translation normalization on the complement (Remark 1): every tiling complement `B` of `A`
can be translated to a tiling complement `B' = B + z` containing `0`. -/
theorem exists_zero_mem_complement {n : ℕ} {A B : Rhythm n}
    (h : IsTilingRhythmicCanon n A B) :
    ∃ B' : Rhythm n, (0 : ZMod n) ∈ B' ∧ IsTilingRhythmicCanon n A B' ∧
      ∃ z : ZMod n, B' = B.image (· + z) := by
  rcases h.2 (0 : ZMod n) with ⟨⟨_, ⟨b, hb⟩⟩, _⟩
  refine ⟨B.image (· + (-b)), ?_, isTilingRhythmicCanon_translate_right h (-b), -b, rfl⟩
  exact Finset.mem_image.mpr ⟨b, hb, add_neg_cancel b⟩

/-- Translation normalization on the inner voice (Remark 1): every inner rhythm `A` of a tiling
canon `(A, B)` can be translated to an inner rhythm `A' = A + z` containing `0`. -/
theorem exists_zero_mem_inner {n : ℕ} {A B : Rhythm n}
    (h : IsTilingRhythmicCanon n A B) :
    ∃ A' : Rhythm n, (0 : ZMod n) ∈ A' ∧ IsTilingRhythmicCanon n A' B ∧
      ∃ z : ZMod n, A' = A.image (· + z) := by
  rcases h.2 (0 : ZMod n) with ⟨⟨⟨a, ha⟩, _⟩, _⟩
  refine ⟨A.image (· + (-a)), ?_, isTilingRhythmicCanon_translate_left h (-a), -a, rfl⟩
  exact Finset.mem_image.mpr ⟨a, ha, add_neg_cancel a⟩

/-- Left negation invariance: `(-A, B)` is a tiling rhythmic canon of period `n ≥ 1` iff `(A, B)`
is. -/
theorem isTilingRhythmicCanon_neg_left_iff {n : ℕ} [NeZero n] (A B : Rhythm n) :
    IsTilingRhythmicCanon n (A.image (- ·)) B ↔ IsTilingRhythmicCanon n A B :=
  Finset.isDirectSumTiling_neg_left_iff A B

/-- Right negation invariance: `(A, -B)` is a tiling rhythmic canon of period `n ≥ 1` iff `(A, B)`
is. -/
theorem isTilingRhythmicCanon_neg_right_iff {n : ℕ} [NeZero n] (A B : Rhythm n) :
    IsTilingRhythmicCanon n A (B.image (- ·)) ↔ IsTilingRhythmicCanon n A B :=
  Finset.isDirectSumTiling_neg_right_iff A B

/-! ### Periodicity, Aperiodicity, and Maximal Proper Divisors (Definition 2 & Remark 2) -/

/-- The number `k_n = |𝒟_n|` of maximal proper divisors equals the number of distinct prime
factors of `n` (Remark 2, ). -/
theorem primeFactorCount_eq_card_primeFactors (n : ℕ) :
    primeFactorCount n = (Nat.primeFactors n).card := by
  rw [primeFactorCount_def, maximalDivisors_def, Nat.maximalDivisors_def]
  by_cases hn : n = 0
  · subst hn
    simp
  · refine Finset.card_image_of_injOn fun p hp q hq hdiv ↦ ?_
    have hp_pr : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hp_dvd : p ∣ n := (Nat.mem_primeFactors.mp hp).2.1
    have hq_dvd : q ∣ n := (Nat.mem_primeFactors.mp hq).2.1
    have hpos : 0 < n / p :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hp_dvd) hp_pr.pos
    have hmul : p * (n / p) = q * (n / q) :=
      (Nat.mul_div_cancel' hp_dvd).trans (Nat.mul_div_cancel' hq_dvd).symm
    rw [hdiv] at hmul
    exact Nat.mul_right_cancel (hdiv ▸ hpos) hmul

/-- If `A` is periodic modulo `z`, then `A` is periodic modulo every non-zero natural multiple
`k • z` (Remark 2). -/
theorem isPeriodicMod_nsmul {n : ℕ} {A : Rhythm n} {z : ZMod n}
    (hz : IsPeriodicMod n A z) {k : ℕ} (hk : k • z ≠ 0) :
    IsPeriodicMod n A (k • z) :=
  Finset.IsPeriodicAt.nsmul hz hk

/-- If `A` is periodic modulo `z`, then `A` is periodic modulo every non-zero integer multiple
`k • z`. -/
theorem isPeriodicMod_zsmul {n : ℕ} {A : Rhythm n} {z : ZMod n}
    (hz : IsPeriodicMod n A z) {k : ℤ} (hk : k • z ≠ 0) :
    IsPeriodicMod n A (k • z) :=
  Finset.IsPeriodicAt.zsmul hz hk

/-- Every non-zero period `z ∈ ℤ_n` of `A` yields a strict divisor `d` of `n` (`0 < d < n`,
`d ∣ n`) such that `A` is periodic modulo `d` (Definition 2). -/
theorem isPeriodicMod_exists_strict_divisor {n : ℕ} [NeZero n] {A : Rhythm n} {z : ZMod n}
    (hz : IsPeriodicMod n A z) :
    ∃ d : ℕ, 0 < d ∧ d < n ∧ d ∣ n ∧ IsPeriodicMod n A (d : ZMod n) :=
  Finset.IsPeriodicAt.exists_strict_divisor hz

/-- Coset constancy for periodicity modulo a positive divisor `d ∣ n`: `A + d = A` in `ℤ_n` iff
on each residue class `i < d`, the elements `i + k * d` (`k < n / d`) are either all in `A` or
all outside `A`. -/
theorem isPeriodicMod_natCast_iff_coset_const {n : ℕ} [NeZero n] {A : Rhythm n} {d : ℕ}
    (hd0 : 0 < d) (hdvd : d ∣ n) :
    A.image (· + (d : ZMod n)) = A ↔
      ∀ i < d, (∀ k < n / d, ((i + k * d : ℕ) : ZMod n) ∈ A) ∨
        (∀ k < n / d, ((i + k * d : ℕ) : ZMod n) ∉ A) :=
  Finset.isPeriodicAt_natCast_iff_coset_const hd0 hdvd

/-- Reduction of periodicity to maximal proper divisors `𝒟_n` (Remark 2): `A ⊆ ℤ_n` is periodic
iff it is periodic modulo at least one `d ∈ 𝒟_n`. -/
theorem isPeriodicRhythm_iff_exists_maximalDivisors {n : ℕ} [NeZero n] {A : Rhythm n} :
    IsPeriodicRhythm n A ↔ ∃ d ∈ maximalDivisors n, IsPeriodicMod n A (d : ZMod n) :=
  Finset.isPeriodicSet_zmod_iff_exists_maximalDivisors

/-- Reduction of aperiodicity to maximal proper divisors `𝒟_n` (Remark 2): `A ⊆ ℤ_n` is
aperiodic iff `A + d ≠ A` for every `d ∈ 𝒟_n`. -/
theorem isAperiodicRhythm_iff_forall_maximalDivisors {n : ℕ} [NeZero n] {A : Rhythm n} :
    IsAperiodicRhythm n A ↔ ∀ d ∈ maximalDivisors n, A.image (· + (d : ZMod n)) ≠ A :=
  Finset.isAperiodicSet_zmod_iff_forall_maximalDivisors

/-- Translation invariance of periodicity modulo `w`: `A + z` is periodic modulo `w` iff `A` is. -/
theorem isPeriodicMod_image_add {n : ℕ} {A : Rhythm n} {z w : ZMod n} :
    IsPeriodicMod n (A.image (· + z)) w ↔ IsPeriodicMod n A w := by
  simp only [isPeriodicMod_iff, and_congr_right_iff]
  intro _
  constructor
  · intro h
    ext a
    constructor
    · intro ha
      rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
      have hmem : (x + z) + w ∈ (A.image (· + z)).image (· + w) :=
        Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hx)
      rw [h] at hmem
      rcases Finset.mem_image.mp hmem with ⟨y, hy, hy_eq⟩
      have hyx : y = x + w := by
        apply add_right_cancel (b := z)
        calc
          y + z = x + z + w := hy_eq
          _ = (x + w) + z := by ring
      rwa [hyx] at hy
    · intro ha
      have ha_mem : a + z ∈ (A.image (· + z)).image (· + w) := by
        rw [h]
        exact Finset.mem_image_of_mem _ ha
      rcases Finset.mem_image.mp ha_mem with ⟨y, hy, hy_eq⟩
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have hxw : x + w = a := by
        apply add_right_cancel (b := z)
        calc
          (x + w) + z = (x + z) + w := by ring
          _ = a + z := hy_eq
      exact Finset.mem_image.mpr ⟨x, hx, hxw⟩
  · intro h
    calc
      (A.image (· + z)).image (· + w) = (A.image (· + w)).image (· + z) := by
        ext x
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
          exact ⟨a + w, ⟨a, ha, rfl⟩, by ring⟩
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
          exact ⟨a + z, ⟨a, ha, rfl⟩, by ring⟩
      _ = A.image (· + z) := by rw [h]

/-- Translation invariance of aperiodicity: `A + z` is aperiodic iff `A` is aperiodic. -/
theorem isAperiodicRhythm_image_add {n : ℕ} {A : Rhythm n} {z : ZMod n} :
    IsAperiodicRhythm n (A.image (· + z)) ↔ IsAperiodicRhythm n A := by
  simp only [isAperiodicRhythm_iff, isPeriodicRhythm_iff, isPeriodicMod_image_add]

/-! ### Characteristic Polynomial Equivalence (Lemma 1) -/

/-- Every coefficient of the characteristic polynomial `p_A(x) = ∑ k ∈ A, x ^ k` belongs to
`{0, 1}`. -/
theorem charPoly_coeff_mem_zero_one {n : ℕ} [NeZero n] (A : Rhythm n) (k : ℕ) :
    (charPoly n A).coeff k ∈ ({0, 1} : Set ℤ) := by
  simpa [charPoly_def] using Finset.coeff_zmodCharPoly_mem_zero_one A k

/-- Characteristic polynomial equivalence (Lemma 1): in `ℤ[X]`,
`(p_A(x) * p_B(x)) %ₘ (x ^ n - 1) = ∑ k ∈ range n, x ^ k` holds iff `p_A` and `p_B` have
`{0, 1}` coefficients and `(A, B)` is a tiling rhythmic canon of period `n`. -/
theorem charPoly_mul_modEq_iff {n : ℕ} [NeZero n] {A B : Rhythm n} :
    (charPoly n A * charPoly n B) %ₘ (Polynomial.X ^ n - 1) =
        ∑ k ∈ Finset.range n, Polynomial.X ^ k ↔
      (∀ k, (charPoly n A).coeff k ∈ ({0, 1} : Set ℤ)) ∧
      (∀ k, (charPoly n B).coeff k ∈ ({0, 1} : Set ℤ)) ∧
      IsTilingRhythmicCanon n A B := by
  constructor
  · intro h
    refine ⟨charPoly_coeff_mem_zero_one A, charPoly_coeff_mem_zero_one B, ?_⟩
    exact Finset.isDirectSumTiling_iff_zmodCharPoly_modEq.mp h
  · rintro ⟨_, _, htiling⟩
    exact Finset.isDirectSumTiling_iff_zmodCharPoly_modEq.mpr htiling

/-! ### Example 1 and Voice-Onset Grids (Figures 1 and 2) -/

/-- The inner voice `A = {0, 1, 5} ⊆ ℤ_9` of Example 1. -/
@[expose] def example1A : Rhythm 9 := {0, 1, 5}

theorem example1A_def : example1A = {0, 1, 5} := rfl

/-- The outer voice `B = {0, 3, 6} ⊆ ℤ_9` of Example 1. -/
@[expose] def example1B : Rhythm 9 := {0, 3, 6}

theorem example1B_def : example1B = {0, 3, 6} := rfl

/-- Example 1: `(A, B) = ({0, 1, 5}, {0, 3, 6})` is a tiling rhythmic canon of period `9`. -/
theorem example1_isTilingRhythmicCanon : IsTilingRhythmicCanon 9 example1A example1B := by
  rw [isTilingRhythmicCanon_iff]
  decide

/-- Example 1: `B = {0, 3, 6}` is periodic modulo `z = 3` in `ℤ_9`. -/
theorem example1_B_periodic : IsPeriodicMod 9 example1B 3 := by
  rw [isPeriodicMod_iff]
  decide

/-- Maximal proper divisors `𝒟_9 = {3}`. -/
theorem maximalDivisors_9 : maximalDivisors 9 = {3} := by
  ext d
  simp only [mem_maximalDivisors, Nat.mem_maximalDivisors, Finset.mem_singleton]
  constructor
  · rintro ⟨p, hp, hdvd, _, rfl⟩
    have hp9 : p ∣ 3 ^ 2 := by simpa using hdvd
    have hp3 : p = 3 :=
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow hp9)
    subst hp3
    norm_num
  · rintro rfl
    exact ⟨3, Nat.prime_three, ⟨3, by norm_num⟩, by norm_num, by norm_num⟩

/-- Example 1: `A = {0, 1, 5}` is aperiodic in `ℤ_9`. -/
theorem example1_A_aperiodic : IsAperiodicRhythm 9 example1A := by
  rw [isAperiodicRhythm_iff_forall_maximalDivisors, maximalDivisors_9]
  decide

/-- Example 1 is not a Vuza canon because `B = {0, 3, 6}` is periodic modulo `3`. -/
theorem example1_not_vuzaCanon : ¬ IsVuzaCanon 9 example1A example1B := by
  intro h
  exact h.2.2 ⟨3, example1_B_periodic⟩

/-- Figure 1: exact `3 × 9` voice-onset occupancy grid when `A = {0, 1, 5}` is
the inner voice and `B = {0, 3, 6}` is the outer voice. The 9 shaded squares are
`(0, 0), (0, 1), (0, 5)` (row `b = 0`), `(3, 3), (3, 4), (3, 8)` (row `b = 3`), and
`(6, 6), (6, 7), (6, 2)` (row `b = 6`). -/
theorem example1_figA_grid (b : ZMod 9) (hb : b ∈ example1B) (t : ZMod 9) :
    voiceOnsetGrid 9 example1A b t = true ↔
      (b, t) ∈ ({(0, 0), (0, 1), (0, 5), (3, 3), (3, 4), (3, 8),
        (6, 6), (6, 7), (6, 2)} : Finset (ZMod 9 × ZMod 9)) := by
  revert b hb t
  decide

/-- Figure 1 column property: at every beat `t ∈ ℤ_9`, there is a unique voice `b ∈ {0, 3, 6}`
active in `voiceOnsetGrid 9 example1A b t`. -/
theorem example1_figA_unique_voice :
    ∀ t : ZMod 9, ∃! b ∈ example1B, voiceOnsetGrid 9 example1A b t = true :=
  isTilingRhythmicCanon_iff_unique_voiceOnsetGrid.mp example1_isTilingRhythmicCanon

/-- Figure 2: exact `3 × 9` voice-onset occupancy grid when `B = {0, 3, 6}` is
the inner voice and `A = {0, 1, 5}` is the outer voice. The 9 shaded squares are
`(0, 0), (0, 3), (0, 6)` (row `a = 0`), `(1, 1), (1, 4), (1, 7)` (row `a = 1`), and
`(5, 5), (5, 8), (5, 2)` (row `a = 5`). -/
theorem example1_figB_grid (a : ZMod 9) (ha : a ∈ example1A) (t : ZMod 9) :
    voiceOnsetGrid 9 example1B a t = true ↔
      (a, t) ∈ ({(0, 0), (0, 3), (0, 6), (1, 1), (1, 4), (1, 7),
        (5, 5), (5, 8), (5, 2)} : Finset (ZMod 9 × ZMod 9)) := by
  revert a ha t
  decide

/-- Figure 2 column property: at every beat `t ∈ ℤ_9`, there is a unique voice `a ∈ {0, 1, 5}`
active in `voiceOnsetGrid 9 example1B a t`. -/
theorem example1_figB_unique_voice :
    ∀ t : ZMod 9, ∃! a ∈ example1A, voiceOnsetGrid 9 example1B a t = true :=
  isTilingRhythmicCanon_iff_unique_voiceOnsetGrid.mp example1_isTilingRhythmicCanon.symm

/-! ### Maximal Proper Divisors and Vuza Canon Non-Vacuity (Definition 3 & Table 1) -/

private lemma prime_dvd_two_or_three {p : ℕ} (hp : p.Prime) {a b : ℕ}
    (hdvd : p ∣ 2 ^ a * 3 ^ b) : p = 2 ∨ p = 3 := by
  rcases hp.dvd_mul.mp hdvd with h2 | h3
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3))

private lemma prime_dvd_two_three_five {p : ℕ} (hp : p.Prime) {a b c : ℕ}
    (hdvd : p ∣ 2 ^ a * 3 ^ b * 5 ^ c) : p = 2 ∨ p = 3 ∨ p = 5 := by
  rcases hp.dvd_mul.mp hdvd with h23 | h5
  · rcases prime_dvd_two_or_three hp h23 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr
      ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp (hp.dvd_of_dvd_pow h5)))

private lemma prime_dvd_two_three_seven {p : ℕ} (hp : p.Prime) {a b c : ℕ}
    (hdvd : p ∣ 2 ^ a * 3 ^ b * 7 ^ c) : p = 2 ∨ p = 3 ∨ p = 7 := by
  have h7 : Nat.Prime 7 := by decide
  rcases hp.dvd_mul.mp hdvd with h23 | h7dvd
  · rcases prime_dvd_two_or_three hp h23 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp h7).mp (hp.dvd_of_dvd_pow h7dvd)))

/-- Maximal proper divisors `𝒟_72 = {24, 36}` (Table 1, row 1). -/
theorem maximalDivisors_72 : maximalDivisors 72 = {24, 36} := by
  ext d
  simp only [mem_maximalDivisors, Nat.mem_maximalDivisors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, hp, hdvd, _, rfl⟩
    have hfac : p ∣ 2 ^ 3 * 3 ^ 2 := by simpa using hdvd
    rcases prime_dvd_two_or_three hp hfac with rfl | rfl <;> norm_num
  · rintro (rfl | rfl)
    · exact ⟨3, Nat.prime_three, ⟨24, by norm_num⟩, by norm_num, by norm_num⟩
    · exact ⟨2, Nat.prime_two, ⟨36, by norm_num⟩, by norm_num, by norm_num⟩

/-- Maximal proper divisors `𝒟_108 = {36, 54}` (Table 1, row 2). -/
theorem maximalDivisors_108 : maximalDivisors 108 = {36, 54} := by
  ext d
  simp only [mem_maximalDivisors, Nat.mem_maximalDivisors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, hp, hdvd, _, rfl⟩
    have hfac : p ∣ 2 ^ 2 * 3 ^ 3 := by simpa using hdvd
    rcases prime_dvd_two_or_three hp hfac with rfl | rfl <;> norm_num
  · rintro (rfl | rfl)
    · exact ⟨3, Nat.prime_three, ⟨36, by norm_num⟩, by norm_num, by norm_num⟩
    · exact ⟨2, Nat.prime_two, ⟨54, by norm_num⟩, by norm_num, by norm_num⟩

/-- Maximal proper divisors `𝒟_120 = {24, 40, 60}` (Table 1, rows 3–4). -/
theorem maximalDivisors_120 : maximalDivisors 120 = {24, 40, 60} := by
  ext d
  simp only [mem_maximalDivisors, Nat.mem_maximalDivisors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, hp, hdvd, _, rfl⟩
    have hfac : p ∣ 2 ^ 3 * 3 ^ 1 * 5 ^ 1 := by simpa using hdvd
    rcases prime_dvd_two_three_five hp hfac with rfl | rfl | rfl <;> norm_num
  · rintro (rfl | rfl | rfl)
    · exact ⟨5, Nat.prime_five, ⟨24, by norm_num⟩, by norm_num, by norm_num⟩
    · exact ⟨3, Nat.prime_three, ⟨40, by norm_num⟩, by norm_num, by norm_num⟩
    · exact ⟨2, Nat.prime_two, ⟨60, by norm_num⟩, by norm_num, by norm_num⟩

/-- Maximal proper divisors `𝒟_144 = {48, 72}` (Table 1, rows 5–8). -/
theorem maximalDivisors_144 : maximalDivisors 144 = {48, 72} := by
  ext d
  simp only [mem_maximalDivisors, Nat.mem_maximalDivisors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, hp, hdvd, _, rfl⟩
    have hfac : p ∣ 2 ^ 4 * 3 ^ 2 := by simpa using hdvd
    rcases prime_dvd_two_or_three hp hfac with rfl | rfl <;> norm_num
  · rintro (rfl | rfl)
    · exact ⟨3, Nat.prime_three, ⟨48, by norm_num⟩, by norm_num, by norm_num⟩
    · exact ⟨2, Nat.prime_two, ⟨72, by norm_num⟩, by norm_num, by norm_num⟩

/-- Maximal proper divisors `𝒟_168 = {24, 56, 84}` (Table 1, rows 9–10). -/
theorem maximalDivisors_168 : maximalDivisors 168 = {24, 56, 84} := by
  ext d
  simp only [mem_maximalDivisors, Nat.mem_maximalDivisors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, hp, hdvd, _, rfl⟩
    have hfac : p ∣ 2 ^ 3 * 3 ^ 1 * 7 ^ 1 := by simpa using hdvd
    rcases prime_dvd_two_three_seven hp hfac with rfl | rfl | rfl <;> norm_num
  · rintro (rfl | rfl | rfl)
    · exact ⟨7, by decide, ⟨24, by norm_num⟩, by norm_num, by norm_num⟩
    · exact ⟨3, Nat.prime_three, ⟨56, by norm_num⟩, by norm_num, by norm_num⟩
    · exact ⟨2, Nat.prime_two, ⟨84, by norm_num⟩, by norm_num, by norm_num⟩

/-- Maximal proper divisors `𝒟_180 = {36, 60, 90}` (Table 2, rows 1–5). -/
theorem maximalDivisors_180 : maximalDivisors 180 = {36, 60, 90} := by
  ext d
  simp only [mem_maximalDivisors, Nat.mem_maximalDivisors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, hp, hdvd, _, rfl⟩
    have hfac : p ∣ 2 ^ 2 * 3 ^ 2 * 5 ^ 1 := by simpa using hdvd
    rcases prime_dvd_two_three_five hp hfac with rfl | rfl | rfl <;> norm_num
  · rintro (rfl | rfl | rfl)
    · exact ⟨5, Nat.prime_five, ⟨36, by norm_num⟩, by norm_num, by norm_num⟩
    · exact ⟨3, Nat.prime_three, ⟨60, by norm_num⟩, by norm_num, by norm_num⟩
    · exact ⟨2, Nat.prime_two, ⟨90, by norm_num⟩, by norm_num, by norm_num⟩

/-- The Vuza inner rhythm `A = {0, 8, 16, 18, 26, 34} ⊆ ℤ_72` for parameters
`(p_1, n_1, p_2, n_2, n_3) = (2, 2, 3, 3, 2)` (Table 1, row 1). -/
@[expose] def vuza72A : Rhythm 72 := {0, 8, 16, 18, 26, 34}

theorem vuza72A_def : vuza72A = {0, 8, 16, 18, 26, 34} := rfl

/-- An aperiodic tiling complement `B ⊆ ℤ_72` of `vuza72A` obtained by Vuza's construction
`({0, 24, 66} ⊕ {0, 36}) ∪ (({0, 24, 48} ⊕ {0, 44}) + 1)`, i.e.
`{0, 1, 21, 24, 25, 30, 36, 45, 49, 60, 66, 69}`. -/
@[expose] def vuza72B : Rhythm 72 := {0, 1, 21, 24, 25, 30, 36, 45, 49, 60, 66, 69}

theorem vuza72B_def : vuza72B = {0, 1, 21, 24, 25, 30, 36, 45, 49, 60, 66, 69} := rfl

/-- `(vuza72A, vuza72B)` is a tiling rhythmic canon of period `72`. -/
theorem vuza72_isTilingRhythmicCanon : IsTilingRhythmicCanon 72 vuza72A vuza72B := by
  rw [isTilingRhythmicCanon_iff_directSum_eq_univ]
  have hcov : ∀ k ∈ Finset.range 72, ∃ a ∈ vuza72A, (k : ZMod 72) - a ∈ vuza72B := by decide
  have hsum : vuza72A + vuza72B = Finset.univ := by
    refine Finset.eq_univ_of_forall fun x ↦ ?_
    rcases hcov x.val (Finset.mem_range.mpr (ZMod.val_lt x)) with ⟨a, ha, hb⟩
    rw [ZMod.natCast_zmod_val] at hb
    exact Finset.mem_add.mpr ⟨a, ha, x - a, hb, add_sub_cancel a x⟩
  have hcardA : vuza72A.card = 6 := by decide
  have hcardB : vuza72B.card = 12 := by decide
  have himg_eq :
      (vuza72A ×ˢ vuza72B).image (fun p : ZMod 72 × ZMod 72 ↦ p.1 + p.2) = vuza72A + vuza72B := by
    ext x
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists, Finset.mem_add]
    exact ⟨fun ⟨a, b, ⟨ha, hb⟩, hab⟩ ↦ ⟨a, ha, b, hb, hab⟩,
      fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨a, b, ⟨ha, hb⟩, hab⟩⟩
  have hinj_on :
      Set.InjOn (fun p : ZMod 72 × ZMod 72 ↦ p.1 + p.2) (vuza72A ×ˢ vuza72B : Finset _) := by
    apply Finset.card_image_iff.mp
    rw [himg_eq, hsum, Finset.card_univ, ZMod.card, Finset.card_product, hcardA, hcardB]
  refine ⟨fun p q hpq ↦ ?_, hsum⟩
  have hpair := @hinj_on (p.1.1, p.2.1) (Finset.mem_product.mpr ⟨p.1.2, p.2.2⟩)
    (q.1.1, q.2.1) (Finset.mem_product.mpr ⟨q.1.2, q.2.2⟩) hpq
  exact Prod.ext (Subtype.ext (Prod.mk.inj hpair).1) (Subtype.ext (Prod.mk.inj hpair).2)

/-- `vuza72A` is aperiodic in `ℤ_72`. -/
theorem vuza72A_aperiodic : IsAperiodicRhythm 72 vuza72A := by
  rw [isAperiodicRhythm_iff_forall_maximalDivisors, maximalDivisors_72]
  decide

/-- `vuza72B` is aperiodic in `ℤ_72`. -/
theorem vuza72B_aperiodic : IsAperiodicRhythm 72 vuza72B := by
  rw [isAperiodicRhythm_iff_forall_maximalDivisors, maximalDivisors_72]
  decide

/-- Non-vacuity of Definition 3: `(vuza72A, vuza72B)` is a Vuza canon of period `72`. -/
theorem vuza72_isVuzaCanon : IsVuzaCanon 72 vuza72A vuza72B :=
  ⟨vuza72_isTilingRhythmicCanon, vuza72A_aperiodic, vuza72B_aperiodic⟩

end Papers.arxiv_2112_05249
