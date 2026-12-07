/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edmund Weitz, "Hausdorff's forgotten proof
   that almost all numbers are normal", arXiv:2102.00493v5, https://arxiv.org/abs/2102.00493v5,
   DOI: https://doi.org/10.1007/s00591-021-00303-w. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.NormalNumber.Basic
public import PaperLib.NumberTheory.NormalNumber.Cylinders

import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Base-`r` Expansions, Digit Counts, Word Frequencies, and Normality Characterizations

Formalization of the general definitions and lemmas of Section 3 ("Normal numbers") of Edmund
Weitz, *Hausdorff's forgotten proof that almost all numbers are normal*
(`main.tex`, `arXiv:2102.00493v5`), bridging Weitz's 1-based positional
notation, uniqueness conditions, finite-word counts, bounded-shift reduction, word-equidistribution
lemma, and rational non-normality directly to `PaperLib.NumberTheory.NormalNumber`.

## Main declarations

* `Papers.«arxiv-2102.00493».paperDigit`, `Papers.«arxiv-2102.00493».radixDigitAt`,
  `Papers.«arxiv-2102.00493».existsUnique_radixExpansion_nonneg`: 1-based fractional base-`r`
  digit $\alpha_{j,r}$, full integer/fractional digit sequence `radixDigitAt`, and existence and
  uniqueness of base-`r` expansions on $[0, \infty)$ under the paper's leading-nonzero and
  no-trailing-`r - 1` conditions.
* `Papers.«arxiv-2102.00493».paperDigitCount`,
  `Papers.«arxiv-2102.00493».paperDigitCount_eq_digitCount`,
  `Papers.«arxiv-2102.00493».paperDigitCount_top_eq_zero`,
  `Papers.«arxiv-2102.00493».isSimplyNormal_iff_tendsto_paperDigitCount`: 1-based digit count
  $p_{b,n,\alpha,r}$ for $b \in \{0, \dots, r\}$ and characterization of simple normality.
* `Papers.«arxiv-2102.00493».IsSimplyNormalInt`, `Papers.«arxiv-2102.00493».IsNormalInBaseInt`,
  `Papers.«arxiv-2102.00493».isNormalInBase_iff_bounded_shifts`,
  `Papers.«arxiv-2102.00493».isNormalInBaseInt_iff_bounded_shifts`: bounded-shift characterization
  ($0 \le m < n$) for natural and integer bases $r > 1$.
* `Papers.«arxiv-2102.00493».paperSubword`, `Papers.«arxiv-2102.00493».paperWordCount`,
  `Papers.«arxiv-2102.00493».paperWordCount_finOne`,
  `Papers.«arxiv-2102.00493».paperWordCount_eq_wordCount`,
  `Papers.«arxiv-2102.00493».paperWordCount_eq_card_paperSubword`,
  `Papers.«arxiv-2102.00493».IsNormalInBase.tendsto_paperWordCount_div`,
  `Papers.«arxiv-2102.00493».IsNormalInBaseInt.tendsto_paperWordCount_div`: 1-based word count
  $p_{w,n,\alpha,r}$, exact agreement with `paperDigitCount` for 1-letter words, subword-equality
  characterization, and word equidistribution.
* `Papers.«arxiv-2102.00493».isAbsolutelyNormal_iff_int`,
  `Papers.«arxiv-2102.00493».not_isNormalInBaseInt_of_rat`: absolute normality over integer bases
  $r > 1$ and rational non-normality.

## Source correspondence

* `main.tex`, Section 3 ("Normal numbers", lines 131–306):
  - lines 133–142: `Papers.«arxiv-2102.00493».paperDigit`,
    `Papers.«arxiv-2102.00493».radixDigitAt`,
    `Papers.«arxiv-2102.00493».existsUnique_radixExpansion_nonneg`.
  - Equation (1) (`\label{eq-p}`, lines 158–166): `Papers.«arxiv-2102.00493».paperDigitCount`,
    `Papers.«arxiv-2102.00493».paperDigitCount_eq_digitCount`,
    `Papers.«arxiv-2102.00493».paperDigitCount_top_eq_zero`.
  - Equation (2) (`\label{eq-lim}`, lines 172–177):
    `Papers.«arxiv-2102.00493».isSimplyNormal_iff_tendsto_paperDigitCount`.
  - Lemma 3.1 (lines 191–194): `Papers.«arxiv-2102.00493».isNormalInBase_iff_bounded_shifts`,
    `Papers.«arxiv-2102.00493».isNormalInBaseInt_iff_bounded_shifts`.
  - lines 223–233: `Papers.«arxiv-2102.00493».paperSubword`,
    `Papers.«arxiv-2102.00493».paperWordCount`, `Papers.«arxiv-2102.00493».paperWordCount_finOne`,
    `Papers.«arxiv-2102.00493».paperWordCount_eq_wordCount`,
    `Papers.«arxiv-2102.00493».paperWordCount_eq_card_paperSubword`.
  - Lemma 3.2 (`\label{lem-freq}`, lines 239–242):
    `Papers.«arxiv-2102.00493».IsNormalInBase.tendsto_paperWordCount_div`,
    `Papers.«arxiv-2102.00493».IsNormalInBaseInt.tendsto_paperWordCount_div`.
  - lines 258–259, 304–305: `Papers.«arxiv-2102.00493».not_isNormalInBaseInt_of_rat`,
    `Papers.«arxiv-2102.00493».isAbsolutelyNormal_iff_int`.
-/

@[expose] public section

namespace Papers.arxiv_2102_00493

open Real

section PositionalRepresentation

/-- The `j`-th post-radix base-`r` digit of `Int.fract α` in 1-based indexing (`j ≥ 1`);
takes value `0` at `j = 0`. -/
noncomputable def paperDigit (r : ℕ) (α : ℝ) (j : ℕ) : ℕ :=
  if j = 0 then 0 else ⌊Int.fract α * (r : ℝ) ^ j⌋₊ % r

/-- Definitional expansion of `paperDigit`. -/
theorem paperDigit_def (r : ℕ) (α : ℝ) (j : ℕ) :
    paperDigit r α j = if j = 0 then 0 else ⌊Int.fract α * (r : ℝ) ^ j⌋₊ % r :=
  rfl

/-- At `j = 0`, `paperDigit r α 0 = 0`. -/
@[simp, grind =]
theorem paperDigit_zero (r : ℕ) (α : ℝ) : paperDigit r α 0 = 0 :=
  rfl

/-- For `1 ≤ j` and `[NeZero r]`, `paperDigit r α j` equals
`(Real.digits (Int.fract α) r (j - 1) : ℕ)`. -/
theorem paperDigit_eq_digits {r : ℕ} [NeZero r] (α : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    paperDigit r α j = (digits (Int.fract α) r (j - 1) : ℕ) := by
  have hj0 : j ≠ 0 := by omega
  have hsub : j - 1 + 1 = j := Nat.sub_add_cancel hj
  simp [paperDigit_def, hj0, digits, hsub]

/-- Every `paperDigit` is strictly less than `r` whenever `0 < r`. -/
theorem paperDigit_lt {r : ℕ} (hr : 0 < r) (α : ℝ) (j : ℕ) : paperDigit r α j < r := by
  by_cases hj : j = 0
  · simp [hj, hr]
  · simp only [paperDigit_def, hj, ↓reduceIte]
    exact Nat.mod_lt _ hr

/-- Full signed-index base-`r` digit sequence `(α_{j, r})_{j ∈ ℤ}` for non-negative `α`: for
`j ≤ 0`, yields the `(-j)`-th base-`r` digit of `⌊α⌋₊`; for `j ≥ 1`, yields `paperDigit r α j`. -/
noncomputable def radixDigitAt (r : ℕ) (α : ℝ) (j : ℤ) : ℕ :=
  if 0 < j then paperDigit r α j.toNat else (⌊α⌋₊ / r ^ (-j).toNat) % r

/-- Definitional expansion of `radixDigitAt`. -/
theorem radixDigitAt_def (r : ℕ) (α : ℝ) (j : ℤ) :
    radixDigitAt r α j =
      if 0 < j then paperDigit r α j.toNat else (⌊α⌋₊ / r ^ (-j).toNat) % r :=
  rfl

/-- For `j ≥ 1`, `radixDigitAt r α j` agrees with `paperDigit r α j.toNat`. -/
@[simp]
theorem radixDigitAt_of_pos (r : ℕ) (α : ℝ) {j : ℤ} (hj : 0 < j) :
    radixDigitAt r α j = paperDigit r α j.toNat := by
  simp [radixDigitAt_def, hj]

/-- For `j ≤ 0`, `radixDigitAt r α j` equals `(⌊α⌋₊ / r ^ (-j).toNat) % r`. -/
@[simp]
theorem radixDigitAt_of_nonpos (r : ℕ) (α : ℝ) {j : ℤ} (hj : j ≤ 0) :
    radixDigitAt r α j = (⌊α⌋₊ / r ^ (-j).toNat) % r := by
  simp [radixDigitAt_def, hj.not_gt]

/-- Every `radixDigitAt` value lies in `{0, ..., r - 1}` whenever `0 < r`. -/
theorem radixDigitAt_lt {r : ℕ} (hr : 0 < r) (α : ℝ) (j : ℤ) : radixDigitAt r α j < r := by
  by_cases hj : 0 < j
  · rw [radixDigitAt_of_pos r α hj]
    exact paperDigit_lt hr α j.toNat
  · rw [radixDigitAt_of_nonpos r α (le_of_not_gt hj)]
    exact Nat.mod_lt _ hr

private lemma nat_eq_sum_div_pow_mod {r k m : ℕ} (hr : 1 < r) (hk : m < r ^ k) :
    m = ∑ t ∈ Finset.range k, (m / r ^ t % r) * r ^ t := by
  induction k generalizing m with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hk
    simp [hk]
  | succ k ih =>
    have hq_lt : m / r < r ^ k :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [pow_succ] using hk)
    have hih := ih hq_lt
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one, mul_one]
    have hshift : ∑ t ∈ Finset.range k, (m / r ^ (t + 1) % r) * r ^ (t + 1) =
        r * ∑ t ∈ Finset.range k, ((m / r) / r ^ t % r) * r ^ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [pow_succ', Nat.div_div_eq_div_mul]
      ring
    rw [hshift, ← hih, Nat.div_add_mod]

private lemma sum_nat_digits_eq_floor {r N : ℕ} (hr : 1 < r) {α : ℝ}
    (hN : ⌊α⌋₊ < r ^ (N + 1)) :
    (∑ j ∈ Finset.Icc (-(N : ℤ)) 0, (radixDigitAt r α j : ℝ) * (r : ℝ) ^ (-j)) = (⌊α⌋₊ : ℝ) := by
  have hsum_nat := nat_eq_sum_div_pow_mod hr hN
  have hreindex :
      (∑ j ∈ Finset.Icc (-(N : ℤ)) 0, (radixDigitAt r α j : ℝ) * (r : ℝ) ^ (-j)) =
        ∑ t ∈ Finset.range (N + 1), ((⌊α⌋₊ / r ^ t % r : ℕ) : ℝ) * (r : ℝ) ^ t := by
    refine Finset.sum_bij (fun j _ ↦ (-j).toNat) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
      (fun t ht ↦ ?_) (fun j hj ↦ ?_)
    · rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · rw [Finset.mem_Icc] at hj₁ hj₂; omega
    · rw [Finset.mem_range] at ht
      exact ⟨-(t : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
    · rw [Finset.mem_Icc] at hj
      have hneg : -j = ((-j).toNat : ℤ) := by omega
      rw [radixDigitAt_of_nonpos r α hj.2, hneg, zpow_natCast, Int.toNat_natCast]
  rw [hreindex]
  exact_mod_cast hsum_nat.symm

private lemma tsum_paperDigit_eq_fract {r : ℕ} [NeZero r] (hr : 1 < r) (α : ℝ) :
    (∑' j : ℕ, if 1 ≤ j then (paperDigit r α j : ℝ) * (r : ℝ) ^ (-(j : ℤ)) else 0) =
      Int.fract α := by
  have hdig : ofDigits (digits (Int.fract α) r) = Int.fract α :=
    ofDigits_digits hr ⟨Int.fract_nonneg α, Int.fract_lt_one α⟩
  have hsumm_of : Summable fun i : ℕ ↦ ofDigitsTerm (digits (Int.fract α) r) i :=
    summable_ofDigitsTerm
  have hterm : ∀ i : ℕ,
      (if 1 ≤ i + 1 then (paperDigit r α (i + 1) : ℝ) * (r : ℝ) ^ (-((i + 1 : ℕ) : ℤ)) else 0) =
        ofDigitsTerm (digits (Int.fract α) r) i := fun i ↦ by
    have h1 : 1 ≤ i + 1 := Nat.succ_pos i
    have hp : paperDigit r α (i + 1) = (digits (Int.fract α) r i : ℕ) := by
      simpa [Nat.add_sub_cancel] using paperDigit_eq_digits α h1
    simp only [h1, ↓reduceIte, hp, zpow_neg, zpow_natCast, ofDigitsTerm]
  have hsumm_i : Summable fun j : ℕ ↦
      if 1 ≤ j then (paperDigit r α j : ℝ) * (r : ℝ) ^ (-(j : ℤ)) else 0 := by
    rw [← summable_nat_add_iff 1]
    exact hsumm_of.congr fun i ↦ (hterm i).symm
  have hsplit := hsumm_i.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, not_le.mpr Nat.zero_lt_one, ↓reduceIte, zero_add] at hsplit
  rw [← hsplit, ← hdig]
  exact tsum_congr hterm

private lemma summable_radix_tail {r : ℕ} (hr : 1 < r) (a : ℤ → ℕ) (d₀ : ℤ)
    (ha_lt : ∀ j : ℤ, a j < r) :
    Summable (fun n : ℕ ↦ (a (n - d₀ : ℤ) : ℝ) * (r : ℝ) ^ (-(n - d₀ : ℤ))) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hpow : Summable fun n : ℕ ↦ ((r : ℝ) ^ d₀ * (r : ℝ)) * ((r : ℝ)⁻¹) ^ n :=
    (summable_geometric_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hr))).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hpow
  have hcast : (a (n - d₀ : ℤ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (ha_lt _).le
  have hz : (r : ℝ) ^ (-(n - d₀ : ℤ)) = (r : ℝ) ^ d₀ * ((r : ℝ)⁻¹) ^ n := by
    rw [neg_sub, zpow_sub₀ hr_pos.ne', zpow_natCast, div_eq_mul_inv, inv_pow]
  rw [hz]
  have hnn : 0 ≤ (r : ℝ) ^ d₀ * ((r : ℝ)⁻¹) ^ n := by positivity
  nlinarith

private lemma radixDigitAt_proper {r : ℕ} [NeZero r] (hr : 1 < r) (α : ℝ) (k : ℤ) :
    ∃ j : ℤ, k ≤ j ∧ radixDigitAt r α j < r - 1 := by
  have hprop_f := isProperDigits_digits hr ⟨Int.fract_nonneg α, Int.fract_lt_one α⟩
  obtain ⟨n, hn, hlt⟩ := hprop_f (k.toNat + 1)
  refine ⟨((n + 1 : ℕ) : ℤ), by omega, ?_⟩
  rw [radixDigitAt_of_pos r α (by exact_mod_cast Nat.succ_pos n), Int.toNat_natCast,
    paperDigit_eq_digits α (by omega), Nat.add_sub_cancel]
  omega

private def IsCanonRadixRep (r : ℕ) (α : ℝ) (d : ℤ) (a : ℤ → ℕ) : Prop :=
  (∀ j : ℤ, j < -d → a j = 0) ∧ (∀ j : ℤ, a j < r) ∧
  ((α = 0 ∧ d = -1 ∧ ∀ j : ℤ, a j = 0) ∨ (α ≠ 0 ∧ a (-d) ≠ 0)) ∧
  (∀ k : ℤ, ∃ j : ℤ, k ≤ j ∧ a j < r - 1) ∧
  Summable (fun n : ℕ ↦ (a (n - d : ℤ) : ℝ) * (r : ℝ) ^ (-(n - d : ℤ))) ∧
  (∑' n : ℕ, (a (n - d : ℤ) : ℝ) * (r : ℝ) ^ (-(n - d : ℤ))) = α

private lemma radixExpansion_exists_of_floor_zero {r : ℕ} [NeZero r] (hr : 1 < r) {α : ℝ}
    (hα : 0 ≤ α) (hα0 : α ≠ 0) (hfl0 : ⌊α⌋₊ = 0) :
    ∃ p : ℤ × (ℤ → ℕ), IsCanonRadixRep r α p.1 p.2 := by
  have hfract_eq : Int.fract α = α := by
    have hfl : ⌊α⌋ = 0 := by rw [← Int.natCast_floor_eq_floor hα, hfl0, Nat.cast_zero]
    rw [Int.fract, hfl, Int.cast_zero, sub_zero]
  have hnz : ∃ i : ℕ, (digits α r i : ℕ) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hdig0 : ofDigits (digits α r) = 0 := ofDigits_eq_zero_iff.mpr hall
    rw [ofDigits_digits hr ⟨hα, hfract_eq ▸ Int.fract_lt_one α⟩] at hdig0
    exact hα0 hdig0
  classical
  let i₀ : ℕ := Nat.find hnz
  let d : ℤ := -((i₀ + 1 : ℕ) : ℤ)
  let a : ℤ → ℕ := fun j ↦ if j < -d then 0 else radixDigitAt r α j
  have ha_lt : ∀ j : ℤ, a j < r := fun j ↦ by
    by_cases hj : j < -d
    · simp only [a, hj, ↓reduceIte]; omega
    · simp only [a, hj, ↓reduceIte]; exact radixDigitAt_lt (by omega) α j
  have hlead : a (-d) ≠ 0 := by
    have h1 : -d = ((i₀ + 1 : ℕ) : ℤ) := by dsimp [d]; ring
    have hpos1 : (0 : ℤ) < ((i₀ + 1 : ℕ) : ℤ) := Nat.cast_pos.mpr (Nat.succ_pos i₀)
    have hsub : i₀ + 1 - 1 = i₀ := Nat.add_sub_cancel i₀ 1
    have hp : paperDigit r α (i₀ + 1) = (digits α r i₀ : ℕ) := by
      rw [paperDigit_eq_digits α (Nat.succ_pos i₀), hfract_eq, hsub]
    have hdig_eq : a (-d) = (digits α r i₀ : ℕ) := by
      dsimp only [a]
      rw [h1]
      simp only [lt_irrefl, ↓reduceIte, radixDigitAt_of_pos r α hpos1, Int.toNat_natCast, hp]
    exact hdig_eq ▸ Nat.find_spec hnz
  have ha_proper : ∀ k : ℤ, ∃ j : ℤ, k ≤ j ∧ a j < r - 1 := fun k ↦ by
    obtain ⟨j, hkj, hj⟩ := radixDigitAt_proper hr α (max k (-d))
    refine ⟨j, (le_max_left _ _).trans hkj, ?_⟩
    have hjnot : ¬ j < -d := not_lt.mpr ((le_max_right _ _).trans hkj)
    simpa [a, hjnot] using hj
  have hsum_eq : (∑' n : ℕ, (a (n - d : ℤ) : ℝ) * (r : ℝ) ^ (-(n - d : ℤ))) = α := by
    have htsum_1 :
        (∑' j : ℕ, if 1 ≤ j then (paperDigit r α j : ℝ) * (r : ℝ) ^ (-(j : ℤ)) else 0) = α :=
      (tsum_paperDigit_eq_fract hr α).trans hfract_eq
    have hterm_eq : ∀ n : ℕ,
        (a (n - d : ℤ) : ℝ) * (r : ℝ) ^ (-(n - d : ℤ)) =
          (if 1 ≤ n + (i₀ + 1) then
            (paperDigit r α (n + (i₀ + 1)) : ℝ) * (r : ℝ) ^ (-((n + (i₀ + 1) : ℕ) : ℤ))
          else 0) := fun n ↦ by
      have hidx : (n : ℤ) - d = ((n + (i₀ + 1) : ℕ) : ℤ) := by dsimp [d]; omega
      have hpos : (0 : ℤ) < ((n + (i₀ + 1) : ℕ) : ℤ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      have hnot : ¬ ((n + (i₀ + 1) : ℕ) : ℤ) < -d := by dsimp [d]; omega
      have ha_eq : a (n - d : ℤ) = paperDigit r α (n + (i₀ + 1)) := by
        dsimp only [a]
        rw [hidx]
        simp only [hnot, ↓reduceIte, radixDigitAt_of_pos r α hpos, Int.toNat_natCast]
      have h1le : 1 ≤ n + (i₀ + 1) := Nat.succ_pos _
      rw [ha_eq, hidx]
      simp [h1le]
    have hzero_prefix : ∀ m < i₀ + 1,
        (if 1 ≤ m then (paperDigit r α m : ℝ) * (r : ℝ) ^ (-(m : ℤ)) else 0) = 0 := fun m hm ↦ by
      by_cases hm0 : m = 0
      · simp [hm0]
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hdigm : (digits α r (m - 1) : ℕ) = 0 := by
          by_contra hne
          exact Nat.find_min hnz (by omega : m - 1 < i₀) hne
        simp only [hm1, ↓reduceIte, paperDigit_eq_digits α hm1, hfract_eq, hdigm,
          Nat.cast_zero, zero_mul]
    have hsumm_g : Summable fun m : ℕ ↦
        if 1 ≤ m then (paperDigit r α m : ℝ) * (r : ℝ) ^ (-(m : ℤ)) else 0 :=
      (summable_nat_add_iff (i₀ + 1)).mp ((summable_radix_tail hr a d ha_lt).congr hterm_eq)
    have hdrop := hsumm_g.sum_add_tsum_nat_add (i₀ + 1)
    have hpref_zero : ∑ m ∈ Finset.range (i₀ + 1),
        (if 1 ≤ m then (paperDigit r α m : ℝ) * (r : ℝ) ^ (-(m : ℤ)) else 0) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ hzero_prefix m (Finset.mem_range.mp hm)
    rw [hpref_zero, zero_add, htsum_1] at hdrop
    rw [← hdrop]
    exact tsum_congr hterm_eq
  exact ⟨(d, a), fun j hj ↦ by simp only [a, hj, ↓reduceIte], ha_lt, Or.inr ⟨hα0, hlead⟩,
    ha_proper, summable_radix_tail hr a d ha_lt, hsum_eq⟩

private lemma radixExpansion_exists_of_floor_pos {r : ℕ} [NeZero r] (hr : 1 < r) {α : ℝ}
    (hα : 0 ≤ α) (hα0 : α ≠ 0) (hfl0 : ⌊α⌋₊ ≠ 0) :
    ∃ p : ℤ × (ℤ → ℕ), IsCanonRadixRep r α p.1 p.2 := by
  have hlt_N : ⌊α⌋₊ < r ^ (⌊α⌋₊ + 1) := by
    have h : ⌊α⌋₊ + 1 < r ^ (⌊α⌋₊ + 1) := Nat.lt_pow_self hr
    omega
  let N : ℕ := ⌊α⌋₊
  let S : Set ℕ := {k : ℕ | k ≤ N ∧ radixDigitAt r α (-(k : ℤ)) ≠ 0}
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hall0 : ∀ k ≤ N, ⌊α⌋₊ / r ^ k % r = 0 := fun k hk ↦ by
      by_contra hne
      have hk0 : -(k : ℤ) ≤ 0 := by omega
      have hrad : radixDigitAt r α (-(k : ℤ)) ≠ 0 := by
        simpa [radixDigitAt_of_nonpos r α hk0] using hne
      have hmem : k ∈ S := ⟨hk, hrad⟩
      rw [hempty] at hmem
      exact hmem
    have hsum_zero : ∑ t ∈ Finset.range (N + 1), (⌊α⌋₊ / r ^ t % r) * r ^ t = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by
        rw [hall0 t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)), zero_mul]
    exact hfl0 ((nat_eq_sum_div_pow_mod hr hlt_N).trans hsum_zero)
  classical
  have hex_S : ∃ k : ℕ, N - k ∈ S :=
    let ⟨k₀, hk₀, hnz⟩ := hS_ne
    ⟨N - k₀, by rw [Nat.sub_sub_self hk₀]; exact ⟨hk₀, hnz⟩⟩
  let dN : ℕ := Nat.find hex_S
  let d_nat : ℕ := N - dN
  have hd_spec : d_nat ≤ N ∧ radixDigitAt r α (-(d_nat : ℤ)) ≠ 0 := Nat.find_spec hex_S
  have habove0 : ∀ j : ℤ, j < -(d_nat : ℤ) → radixDigitAt r α j = 0 := fun j hj ↦ by
    by_cases hjN : -(N : ℤ) ≤ j
    · let k : ℕ := (-j).toNat
      have hk_le : k ≤ N := by omega
      have hnot : ¬ (N - (N - k) ∈ S) := Nat.find_min hex_S (by omega : N - k < dN)
      rw [Nat.sub_sub_self hk_le] at hnot
      by_contra hnz
      exact hnot ⟨hk_le, (by omega : j = -(k : ℤ)) ▸ hnz⟩
    · have hj0 : j ≤ 0 := by omega
      rw [radixDigitAt_of_nonpos r α hj0]
      have hpow_gt : ⌊α⌋₊ < r ^ (-j).toNat :=
        lt_of_lt_of_le hlt_N (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.div_eq_of_lt hpow_gt, Nat.zero_mod]
  let d : ℤ := (d_nat : ℤ)
  let a : ℤ → ℕ := fun j ↦ radixDigitAt r α j
  have hsumm_a := summable_radix_tail hr a d (radixDigitAt_lt (by omega) α)
  have hsum_eq : (∑' n : ℕ, (a (n - d : ℤ) : ℝ) * (r : ℝ) ^ (-(n - d : ℤ))) = α := by
    have hsplit := hsumm_a.sum_add_tsum_nat_add (d_nat + 1)
    have hfin_eq :
        (∑ n ∈ Finset.range (d_nat + 1),
          (a (n - d : ℤ) : ℝ) * (r : ℝ) ^ (-(n - d : ℤ))) = (⌊α⌋₊ : ℝ) := by
      have hsub_sum :
          (∑ j ∈ Finset.Icc (-(N : ℤ)) 0, (radixDigitAt r α j : ℝ) * (r : ℝ) ^ (-j)) =
          ∑ j ∈ Finset.Icc (-(d_nat : ℤ)) 0, (radixDigitAt r α j : ℝ) * (r : ℝ) ^ (-j) := by
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega)) fun j hj hnot ↦ ?_
        rw [Finset.mem_Icc] at hj hnot
        simp [habove0 j (by omega)]
      have hIcc :
          (∑ n ∈ Finset.range (d_nat + 1),
            (a (n - d : ℤ) : ℝ) * (r : ℝ) ^ (-(n - d : ℤ))) =
          ∑ j ∈ Finset.Icc (-(N : ℤ)) 0, (radixDigitAt r α j : ℝ) * (r : ℝ) ^ (-j) := by
        rw [hsub_sum]
        refine Finset.sum_bij (fun n _ ↦ (n : ℤ) - d) (fun n hn ↦ ?_)
          (fun _ _ _ _ h ↦ by omega) (fun j hj ↦ ?_) (fun n _ ↦ rfl)
        · rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega
        · rw [Finset.mem_Icc] at hj
          exact ⟨(j + d).toNat, Finset.mem_range.mpr (by omega), by omega⟩
      rw [hIcc, sum_nat_digits_eq_floor hr hlt_N]
    have htail_eq :
        (∑' k : ℕ, (a ((k + (d_nat + 1) : ℕ) - d : ℤ) : ℝ) *
          (r : ℝ) ^ (-((k + (d_nat + 1) : ℕ) - d : ℤ))) = Int.fract α := by
      have h1 := tsum_paperDigit_eq_fract hr α
      have hterm_k : ∀ k : ℕ,
          (a (((k + (d_nat + 1) : ℕ) : ℤ) - d) : ℝ) *
              (r : ℝ) ^ (-(((k + (d_nat + 1) : ℕ) : ℤ) - d)) =
            (if 1 ≤ k + 1 then
              (paperDigit r α (k + 1) : ℝ) * (r : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) else 0) := fun k ↦ by
        have hidx : ((k + (d_nat + 1) : ℕ) : ℤ) - d = ((k + 1 : ℕ) : ℤ) := by dsimp [d]; ring
        have hpos : (0 : ℤ) < ((k + 1 : ℕ) : ℤ) := Nat.cast_pos.mpr (Nat.succ_pos k)
        simp only [a, hidx, radixDigitAt_of_pos r α hpos, Int.toNat_natCast,
          show 1 ≤ k + 1 by omega, ↓reduceIte]
      have hs_g : Summable fun j : ℕ ↦
          if 1 ≤ j then (paperDigit r α j : ℝ) * (r : ℝ) ^ (-(j : ℤ)) else 0 :=
        (summable_nat_add_iff 1).mp <|
          ((summable_nat_add_iff (d_nat + 1)).mpr hsumm_a).congr hterm_k
      have hd0 := hs_g.sum_add_tsum_nat_add 1
      simp only [Finset.sum_range_one, not_le.mpr Nat.zero_lt_one, ↓reduceIte, zero_add] at hd0
      rw [h1] at hd0
      rw [← hd0]
      exact tsum_congr hterm_k
    have hflR : ((⌊α⌋₊ : ℕ) : ℝ) = (⌊α⌋ : ℝ) := by exact_mod_cast Int.natCast_floor_eq_floor hα
    rw [hfin_eq, htail_eq] at hsplit
    rw [← hsplit, hflR, Int.floor_add_fract]
  exact ⟨(d, a), fun j hj ↦ habove0 j hj, radixDigitAt_lt (by omega) α, Or.inr ⟨hα0, hd_spec.2⟩,
    radixDigitAt_proper hr α, hsumm_a, hsum_eq⟩

private lemma radixExpansion_unique {r : ℕ} [NeZero r] (hr : 1 < r) {α : ℝ} {d d' : ℤ}
    {a a' : ℤ → ℕ} (hrep : IsCanonRadixRep r α d a) (hrep' : IsCanonRadixRep r α d' a') :
    (d', a') = (d, a) := by
  obtain ⟨hzero, hlt, hlead, hprop, _, hsum⟩ := hrep
  obtain ⟨hzero', hlt', hlead', hprop', _, hsum'⟩ := hrep'
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  let D : ℤ := max d' d
  have hs_shifted : ∀ {d₀ : ℤ} {a₀ : ℤ → ℕ}, d₀ ≤ D →
      (∀ j < -d₀, a₀ j = 0) → (∀ j, a₀ j < r) →
      (∑' n : ℕ, (a₀ (n - D : ℤ) : ℝ) * (r : ℝ) ^ (-(n - D : ℤ))) =
        (∑' n : ℕ, (a₀ (n - d₀ : ℤ) : ℝ) * (r : ℝ) ^ (-(n - d₀ : ℤ))) := by
    intro d₀ a₀ hdD hz₀ hl₀
    let m : ℕ := (D - d₀).toNat
    have hm : (m : ℤ) = D - d₀ := Int.toNat_of_nonneg (by omega)
    have hdrop := (summable_radix_tail hr a₀ D hl₀).sum_add_tsum_nat_add m
    have hpref : ∑ n ∈ Finset.range m, (a₀ (n - D : ℤ) : ℝ) * (r : ℝ) ^ (-(n - D : ℤ)) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        have hn_lt : n < m := Finset.mem_range.mp hn
        rw [hz₀ _ (by omega), Nat.cast_zero, zero_mul]
    rw [hpref, zero_add] at hdrop
    rw [← hdrop]
    refine tsum_congr fun k ↦ ?_
    have hidx : ((k + m : ℕ) : ℤ) - D = (k : ℤ) - d₀ := by push_cast; omega
    rw [hidx]
  have hscaled_ofDigits : ∀ (a₀ : ℤ → ℕ) (hl₀ : ∀ j, a₀ j < r),
      (r : ℝ) ^ (-D - 1 : ℤ) * (∑' n : ℕ, (a₀ (n - D : ℤ) : ℝ) * (r : ℝ) ^ (-(n - D : ℤ))) =
        ofDigits (fun n : ℕ ↦ (⟨a₀ (n - D : ℤ), hl₀ _⟩ : Fin r)) := by
    intro a₀ hl₀
    rw [← tsum_mul_left, ofDigits]
    refine tsum_congr fun n ↦ ?_
    rw [ofDigitsTerm, mul_left_comm, ← zpow_add₀ hr_pos.ne',
      show (-D - 1 : ℤ) + -(n - D : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast]
  let s₁ : ℕ → Fin r := fun n ↦ ⟨a' (n - D : ℤ), hlt' _⟩
  let s₂ : ℕ → Fin r := fun n ↦ ⟨a (n - D : ℤ), hlt _⟩
  have hprop_of : ∀ {b : ℤ → ℕ} (hb : ∀ k : ℤ, ∃ j : ℤ, k ≤ j ∧ b j < r - 1)
      (hbl : ∀ j, b j < r), IsProperDigits (fun n : ℕ ↦ (⟨b (n - D : ℤ), hbl _⟩ : Fin r)) := by
    intro b hb hbl N
    obtain ⟨j, hkj, hj⟩ := hb ((N : ℤ) - D)
    refine ⟨(j + D).toNat, by omega, ?_⟩
    have hj_eq : (((j + D).toNat : ℕ) : ℤ) - D = j := by omega
    change b (((j + D).toNat : ℕ) - D : ℤ) + 1 < r
    rw [hj_eq]
    exact Nat.add_lt_of_lt_sub hj
  have hof_eq : ofDigits s₁ = ofDigits s₂ := by
    rw [← hscaled_ofDigits a' hlt', ← hscaled_ofDigits a hlt,
      hs_shifted (le_max_left _ _) hzero' hlt', hs_shifted (le_max_right _ _) hzero hlt,
      hsum', hsum]
  have hs_eq : s₁ = s₂ :=
    (digits_ofDigits_of_isProperDigits hr (hprop_of hprop' hlt')).symm.trans
      ((congrArg (digits · r) hof_eq).trans
        (digits_ofDigits_of_isProperDigits hr (hprop_of hprop hlt)))
  have ha_eq : a' = a := by
    ext j
    by_cases hj : j < -D
    · rw [hzero' j (by omega), hzero j (by omega)]
    · have hj_ge : -D ≤ j := le_of_not_gt hj
      let n : ℕ := (j + D).toNat
      have hn : ((n : ℕ) : ℤ) - D = j := by omega
      simpa [s₁, s₂, hn] using congrArg Fin.val (congrFun hs_eq n)
  have hd_eq : d' = d := by
    rcases hlead with ⟨rfl, hp1, _⟩ | ⟨hne0, hp_nz⟩
    · rcases hlead' with ⟨_, hd', _⟩ | ⟨h0, _⟩
      · exact hd'.trans hp1.symm
      · exact False.elim (h0 rfl)
    · rcases hlead' with ⟨h0, _⟩ | ⟨_, hd'_nz⟩
      · exact False.elim (hne0 h0)
      · by_contra hne_d
        rcases lt_or_gt_of_ne hne_d with hlt_d | hgt_d
        · exact hp_nz (ha_eq ▸ hzero' (-d) (by omega))
        · exact hd'_nz (ha_eq.symm ▸ hzero (-d') (by omega))
  exact Prod.ext hd_eq ha_eq

/-- Existence and uniqueness of the canonical base-`r` positional representation
`α = ∑_{j = -d}^∞ a j * r ^ (-j)` on `0 ≤ α` (`1 < r`) satisfying leading-digit condition (i)
(`d = -1` and `a j = 0` for `α = 0`; `a (-d) ≠ 0` for `α > 0`) and properness condition (ii)
(no `k` with `a j = r - 1` for all `j ≥ k`). -/
theorem existsUnique_radixExpansion_nonneg {r : ℕ} (hr : 1 < r) {α : ℝ} (hα : 0 ≤ α) :
    ∃! p : ℤ × (ℤ → ℕ),
      (∀ j : ℤ, j < -p.1 → p.2 j = 0) ∧
      (∀ j : ℤ, p.2 j < r) ∧
      ((α = 0 ∧ p.1 = -1 ∧ ∀ j : ℤ, p.2 j = 0) ∨ (α ≠ 0 ∧ p.2 (-p.1) ≠ 0)) ∧
      (∀ k : ℤ, ∃ j : ℤ, k ≤ j ∧ p.2 j < r - 1) ∧
      Summable (fun n : ℕ ↦ (p.2 (n - p.1 : ℤ) : ℝ) * (r : ℝ) ^ (-(n - p.1 : ℤ))) ∧
      (∑' n : ℕ, (p.2 (n - p.1 : ℤ) : ℝ) * (r : ℝ) ^ (-(n - p.1 : ℤ))) = α := by
  have : NeZero r := ⟨by omega⟩
  have hcanon_ex : ∃ p : ℤ × (ℤ → ℕ), IsCanonRadixRep r α p.1 p.2 := by
    by_cases hα0 : α = 0
    · refine ⟨(-1, fun _ ↦ 0), fun _ _ ↦ rfl, fun _ ↦ by dsimp; omega,
        Or.inl ⟨hα0, rfl, fun _ ↦ rfl⟩, fun k ↦ ⟨k, le_rfl, by dsimp; omega⟩, ?_, ?_⟩
      · simp [summable_zero]
      · simp [hα0]
    · by_cases hfl0 : ⌊α⌋₊ = 0
      · exact radixExpansion_exists_of_floor_zero hr hα hα0 hfl0
      · exact radixExpansion_exists_of_floor_pos hr hα hα0 hfl0
  obtain ⟨p, hp⟩ := hcanon_ex
  exact ⟨p, hp, fun ⟨_, _⟩ h' ↦ radixExpansion_unique hr hp h'⟩

end PositionalRepresentation

section CountsAndNormality

/-- 1-based digit count $p_{b, n, \alpha, r}$ of occurrences of digit `b` among the first `n`
digits after the radix point (`1 ≤ j ≤ n`). -/
noncomputable def paperDigitCount (r : ℕ) (α : ℝ) (b n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun j ↦ ⌊Int.fract α * (r : ℝ) ^ j⌋₊ % r = b).card

/-- Definitional expansion of `paperDigitCount`. -/
theorem paperDigitCount_def (r : ℕ) (α : ℝ) (b n : ℕ) :
    paperDigitCount r α b n =
      ((Finset.Icc 1 n).filter fun j ↦ ⌊Int.fract α * (r : ℝ) ^ j⌋₊ % r = b).card :=
  rfl

/-- Exact bridge between 1-based `paperDigitCount` and 0-based `Real.digitCount`. -/
@[simp]
theorem paperDigitCount_eq_digitCount (r : ℕ) (α : ℝ) (b n : ℕ) :
    paperDigitCount r α b n = digitCount r α b n := by
  rw [paperDigitCount_def, digitCount_def]
  refine Finset.card_bij (fun j _ ↦ j - 1) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
    (fun i hi ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hj ⊢
    exact ⟨by omega, Nat.sub_add_cancel hj.1.1 ▸ hj.2⟩
  · simp only [Finset.mem_filter, Finset.mem_Icc] at hj₁ hj₂
    omega
  · simp only [Finset.mem_filter, Finset.mem_range] at hi
    refine ⟨i + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hi.2⟩,
      Nat.add_sub_cancel i 1⟩

/-- For `b = r` (`0 < r`), `paperDigitCount r α r n = 0`. -/
theorem paperDigitCount_top_eq_zero {r : ℕ} (hr : 0 < r) (α : ℝ) (n : ℕ) :
    paperDigitCount r α r n = 0 := by
  rw [paperDigitCount_eq_digitCount]
  exact digitCount_eq_zero_of_le hr α le_rfl n

/-- Characterization of `Real.IsSimplyNormal` via 1-based `paperDigitCount` limits. -/
theorem isSimplyNormal_iff_tendsto_paperDigitCount {r : ℕ} {α : ℝ} :
    IsSimplyNormal r α ↔
      1 < r ∧ ∀ b ∈ Finset.range r,
        Filter.Tendsto (fun n : ℕ ↦ (paperDigitCount r α b n : ℝ) / (n : ℝ)) Filter.atTop
          (nhds (1 / (r : ℝ))) := by
  simp only [isSimplyNormal_iff, paperDigitCount_eq_digitCount, Finset.mem_range]

/-- Integer-base wrapper for simple normality (`1 < r` for `r : ℤ`). -/
def IsSimplyNormalInt (r : ℤ) (α : ℝ) : Prop :=
  1 < r ∧ IsSimplyNormal r.toNat α

/-- Definitional expansion of `IsSimplyNormalInt`. -/
theorem isSimplyNormalInt_def (r : ℤ) (α : ℝ) :
    IsSimplyNormalInt r α = (1 < r ∧ IsSimplyNormal r.toNat α) :=
  rfl

/-- Characterization of `IsSimplyNormalInt` via `1 < r` and digit-frequency limits. -/
theorem isSimplyNormalInt_iff {r : ℤ} {α : ℝ} :
    IsSimplyNormalInt r α ↔
      1 < r ∧ ∀ b : ℕ, (b : ℤ) < r →
        Filter.Tendsto (fun n : ℕ ↦ (paperDigitCount r.toNat α b n : ℝ) / (n : ℝ)) Filter.atTop
          (nhds (1 / (r : ℝ))) := by
  rw [isSimplyNormalInt_def, isSimplyNormal_iff_tendsto_paperDigitCount]
  constructor
  · rintro ⟨hr, _, h⟩
    have hr0 : (r.toNat : ℝ) = (r : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    exact ⟨hr, fun b hb ↦ by simpa [hr0] using h b (Finset.mem_range.mpr (by omega))⟩
  · rintro ⟨hr, h⟩
    have hr0 : (r.toNat : ℝ) = (r : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    exact ⟨hr, by omega, fun b hb ↦ by
      rw [Finset.mem_range] at hb
      simpa [hr0] using h b (by omega)⟩

/-- Integer-base wrapper for normality in base `r : ℤ` (`1 < r`). -/
def IsNormalInBaseInt (r : ℤ) (α : ℝ) : Prop :=
  1 < r ∧ IsNormalInBase r.toNat α

/-- Definitional expansion of `IsNormalInBaseInt`. -/
theorem isNormalInBaseInt_def (r : ℤ) (α : ℝ) :
    IsNormalInBaseInt r α = (1 < r ∧ IsNormalInBase r.toNat α) :=
  rfl

/-- Characterization of `IsNormalInBaseInt` via natural-base `Real.IsNormalInBase`. -/
theorem isNormalInBaseInt_iff {r : ℤ} {α : ℝ} :
    IsNormalInBaseInt r α ↔ 1 < r ∧ IsNormalInBase r.toNat α :=
  Iff.rfl

/-- Natural-base `Real.IsNormalInBase` agrees with `IsNormalInBaseInt` at `(r : ℤ)`. -/
@[simp]
theorem isNormalInBaseInt_natCast_iff {r : ℕ} {α : ℝ} :
    IsNormalInBaseInt (r : ℤ) α ↔ IsNormalInBase r α := by
  rw [isNormalInBaseInt_iff, Int.toNat_natCast]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by exact_mod_cast h.one_lt, h⟩⟩

/-- Bounded-shift criterion for normality in base `r`: `α` is normal in base `r` if and only if
`1 < r` and `(r : ℝ) ^ m * α` is simply normal in base `r ^ n` for all `n ≥ 1` and `m < n`. -/
theorem isNormalInBase_iff_bounded_shifts {r : ℕ} {α : ℝ} :
    IsNormalInBase r α ↔
      1 < r ∧ ∀ n : ℕ, 0 < n → ∀ m : ℕ, m < n → IsSimplyNormal (r ^ n) ((r : ℝ) ^ m * α) :=
  isNormalInBase_iff_lt

/-- Integer-base bounded-shift criterion for normality in base `r > 1`. -/
theorem isNormalInBaseInt_iff_bounded_shifts {r : ℤ} {α : ℝ} :
    IsNormalInBaseInt r α ↔
      1 < r ∧ ∀ n : ℕ, 0 < n → ∀ m : ℕ, m < n → IsSimplyNormal (r.toNat ^ n) ((r : ℝ) ^ m * α) := by
  rw [isNormalInBaseInt_iff, isNormalInBase_iff_bounded_shifts]
  constructor <;> rintro ⟨hr, h⟩
  · have hr0 : (r.toNat : ℝ) = (r : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    exact ⟨hr, fun n hn m hm ↦ by simpa [hr0] using h.2 n hn m hm⟩
  · have hr0 : (r.toNat : ℝ) = (r : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    exact ⟨hr, by omega, fun n hn m hm ↦ by simpa [hr0] using h n hn m hm⟩

end CountsAndNormality

section WordCountsAndEquidistribution

/-- Subword $\alpha_{[n_1, n_2], r}$ extracted from 1-based positions `n₁` through `n₂` of the
post-radix base-`r` digits of `Int.fract α`. -/
noncomputable def paperSubword (r : ℕ) [NeZero r] (α : ℝ) (n₁ n₂ : ℕ) :
    Fin (n₂ + 1 - n₁) → Fin r :=
  fun t : Fin (n₂ + 1 - n₁) ↦ digits (Int.fract α) r (n₁ - 1 + (t : ℕ))

/-- Definitional expansion of `paperSubword`. -/
theorem paperSubword_def (r : ℕ) [NeZero r] (α : ℝ) (n₁ n₂ : ℕ) :
    paperSubword r α n₁ n₂ =
      fun t : Fin (n₂ + 1 - n₁) ↦ digits (Int.fract α) r (n₁ - 1 + (t : ℕ)) :=
  rfl

/-- 1-based word count $p_{w, n, \alpha, r}$ of occurrences of `w : Fin k → Fin r` as a
contiguous subword of the first `n` post-radix digits of `Int.fract α`. -/
noncomputable def paperWordCount (r : ℕ) (α : ℝ) {k : ℕ} (w : Fin k → Fin r) (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun j ↦
    j + k - 1 ≤ n ∧ ∀ t : Fin k, ⌊Int.fract α * (r : ℝ) ^ (j + (t : ℕ))⌋₊ % r = (w t : ℕ)).card

/-- Definitional expansion of `paperWordCount`. -/
theorem paperWordCount_def (r : ℕ) (α : ℝ) {k : ℕ} (w : Fin k → Fin r) (n : ℕ) :
    paperWordCount r α w n =
      ((Finset.Icc 1 n).filter fun j ↦
        j + k - 1 ≤ n ∧
          ∀ t : Fin k, ⌊Int.fract α * (r : ℝ) ^ (j + (t : ℕ))⌋₊ % r = (w t : ℕ)).card :=
  rfl

/-- For the empty word (`k = 0`), `paperWordCount` counts all `j ∈ [1, n]`. -/
@[simp]
theorem paperWordCount_zero_length (r : ℕ) (α : ℝ) (w : Fin 0 → Fin r) (n : ℕ) :
    paperWordCount r α w n = n := by
  have hfil :
      (Finset.Icc 1 n).filter (fun j ↦
        j + 0 - 1 ≤ n ∧ ∀ t : Fin 0, ⌊Int.fract α * (r : ℝ) ^ (j + (t : ℕ))⌋₊ % r = (w t : ℕ)) =
      Finset.Icc 1 n := by
    refine Finset.filter_true_of_mem fun j hj ↦ ⟨?_, fun t ↦ Fin.elim0 t⟩
    rw [Finset.mem_Icc] at hj
    omega
  rw [paperWordCount_def, hfil, Nat.card_Icc]
  omega

/-- For a length-`1` word `w : Fin 1 → Fin r`, `paperWordCount` coincides with
`paperDigitCount`. -/
theorem paperWordCount_finOne (r : ℕ) (α : ℝ) (w : Fin 1 → Fin r) (n : ℕ) :
    paperWordCount r α w n = paperDigitCount r α (w 0 : ℕ) n := by
  rw [paperWordCount_def, paperDigitCount_def]
  refine congrArg Finset.card (Finset.filter_congr fun j hj ↦ ?_)
  rw [Finset.mem_Icc] at hj
  simp [Fin.forall_fin_one, hj.2]

/-- Exact bridge relating 1-based `paperWordCount r α w n` (`k ≥ 1`) to 0-based
`Real.wordCount r α w (n + 1 - k)`. -/
theorem paperWordCount_eq_wordCount (r : ℕ) (α : ℝ) {k : ℕ} (hk : 1 ≤ k) (w : Fin k → Fin r)
    (n : ℕ) :
    paperWordCount r α w n = wordCount r α w (n + 1 - k) := by
  rw [paperWordCount_def, wordCount_def]
  refine Finset.card_bij (fun j _ ↦ j - 1) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
    (fun i hi ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hj ⊢
    refine ⟨by omega, fun t ↦ ?_⟩
    have hexp : j - 1 + (t : ℕ) + 1 = j + (t : ℕ) := by omega
    rw [hexp]
    exact hj.2.2 t
  · simp only [Finset.mem_filter, Finset.mem_Icc] at hj₁ hj₂
    omega
  · simp only [Finset.mem_filter, Finset.mem_range] at hi
    refine ⟨i + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega,
      fun t ↦ ?_⟩, Nat.add_sub_cancel i 1⟩
    simpa [Nat.add_right_comm] using hi.2 t

/-- Exact bridge expressing `paperWordCount` in terms of `paperSubword` equality, directly
mirroring the definition $p_{w,n,\alpha,r} = |\{j \in \mathbb{N}^+ : j + |w| - 1 \le n \land
\alpha_{[j, j+|w|-1], r} = w\}|$ in Section 3 of `main.tex`. -/
theorem paperWordCount_eq_card_paperSubword {r : ℕ} [NeZero r] (α : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (w : Fin k → Fin r) (n : ℕ) :
    paperWordCount r α w n =
      ((Finset.Icc 1 n).filter fun j ↦
        j + k - 1 ≤ n ∧ paperSubword r α j (j + k - 1) ∘ Fin.cast (by omega) = w).card := by
  rw [paperWordCount_def]
  refine congrArg Finset.card (Finset.filter_congr fun j hj ↦ ?_)
  rw [Finset.mem_Icc] at hj
  refine and_congr_right fun _ ↦ ?_
  have hterm : ∀ t : Fin k,
      (paperSubword r α j (j + k - 1) (t.cast (by omega)) : ℕ) =
        ⌊Int.fract α * (r : ℝ) ^ (j + (t : ℕ))⌋₊ % r := fun t ↦ by
    have hjt : 1 ≤ j + (t : ℕ) := by omega
    have hsub : j - 1 + (t : ℕ) = j + (t : ℕ) - 1 := by omega
    have hp := paperDigit_eq_digits (r := r) α hjt
    simp only [paperDigit_def, show j + (t : ℕ) ≠ 0 by omega, ↓reduceIte] at hp
    simp only [paperSubword_def, Fin.val_cast, hsub, ← hp]
  exact ⟨fun hall ↦ funext fun t ↦ Fin.ext ((hterm t).trans (hall t)),
    fun heq t ↦ (hterm t).symm.trans (congrArg Fin.val (congrFun heq t))⟩

private lemma tendsto_sub_add_one_div_self {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto (fun n : ℕ ↦ ((n + 1 - k : ℕ) : ℝ) / (n : ℝ)) Filter.atTop (nhds 1) := by
  have hk0 : Filter.Tendsto (fun n : ℕ ↦ ((k - 1 : ℕ) : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h1 := sub_zero (1 : ℝ) ▸ (tendsto_const_nhds (x := (1 : ℝ))).sub hk0
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (max k 1)] with n hn
  have hnk : k ≤ n := le_trans (le_max_left k 1) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right k 1) hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hcast : ((n + 1 - k : ℕ) : ℝ) = (n : ℝ) - ((k - 1 : ℕ) : ℝ) := by
    rw [show n + 1 - k = n - (k - 1) by omega, Nat.cast_sub (by omega : k - 1 ≤ n)]
  rw [hcast]
  field_simp [hn0]

/-- Asymptotic word equidistribution: if `α` is normal in base `r`, then every length-`k` word
`w : Fin k → Fin r` satisfies `paperWordCount r α w n / n → 1 / r ^ k`. -/
theorem IsNormalInBase.tendsto_paperWordCount_div {r : ℕ} {α : ℝ} (hα : IsNormalInBase r α)
    {k : ℕ} (w : Fin k → Fin r) :
    Filter.Tendsto (fun n : ℕ ↦ (paperWordCount r α w n : ℝ) / (n : ℝ)) Filter.atTop
      (nhds (1 / (r : ℝ) ^ k)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [paperWordCount_zero_length, pow_zero, div_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (div_self (by positivity)).symm
  · have hcomp : Filter.Tendsto (fun n : ℕ ↦ n + 1 - k) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨B + k, fun _ hn ↦ by omega⟩
    have hmul := one_mul (1 / (r : ℝ) ^ k) ▸
      (tendsto_sub_add_one_div_self hk).mul ((hα.tendsto_wordCount_div w).comp hcomp)
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (max k 1)] with n hn
    have hnk : k ≤ n := le_trans (le_max_left k 1) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right k 1) hn
    have hNR_ne : ((n + 1 - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnR_ne : (n : ℝ) ≠ 0 := by positivity
    dsimp only [Function.comp_def]
    rw [paperWordCount_eq_wordCount r α hk w n]
    field_simp [hNR_ne, hnR_ne]

/-- Integer-base version of `IsNormalInBase.tendsto_paperWordCount_div`. -/
theorem IsNormalInBaseInt.tendsto_paperWordCount_div {r : ℤ} {α : ℝ} (hα : IsNormalInBaseInt r α)
    {k : ℕ} (w : Fin k → Fin r.toNat) :
    Filter.Tendsto (fun n : ℕ ↦ (paperWordCount r.toNat α w n : ℝ) / (n : ℝ)) Filter.atTop
      (nhds (1 / (r : ℝ) ^ k)) := by
  have hr_nonneg : 0 ≤ r := le_trans zero_le_one hα.1.le
  have hcast : (r.toNat : ℝ) = (r : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hr_nonneg
  rw [← hcast]
  exact IsNormalInBase.tendsto_paperWordCount_div hα.2 w

/-- Integer-base characterization of absolute normality: `Real.IsAbsolutelyNormal α` holds if and
only if `α` is normal in every integer base `r > 1`. -/
theorem isAbsolutelyNormal_iff_int {α : ℝ} :
    IsAbsolutelyNormal α ↔ ∀ r : ℤ, 1 < r → IsNormalInBaseInt r α := by
  rw [isAbsolutelyNormal_iff]
  constructor
  · intro h r hr
    refine ⟨hr, h r.toNat (by omega)⟩
  · intro h r hr
    exact (isNormalInBaseInt_natCast_iff.mp (h (r : ℤ) (by exact_mod_cast hr)))

/-- No rational real number is normal in any integer base `r`. -/
theorem not_isNormalInBaseInt_of_rat (r : ℤ) {α : ℝ} (hα : ∃ q : ℚ, (q : ℝ) = α) :
    ¬ IsNormalInBaseInt r α :=
  fun h ↦ not_isNormalInBase_of_rat hα h.2

end WordCountsAndEquidistribution

end Papers.arxiv_2102_00493
