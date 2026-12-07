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

public import Papers.arxiv_2102_00493.AlmostAll
public import Papers.arxiv_2102_00493.NormalNumbers
public import Papers.arxiv_2102_00493.FourthMoment

import Mathlib.Analysis.PSeries

/-!
# Borel's Normal Number Theorem via Hausdorff's Fourth-Moment Proof

Formalization of Section 5 ("Almost all numbers are normal.") of Edmund Weitz, *Hausdorff's
forgotten proof that almost all numbers are normal* (`main.tex`,
`arXiv:2102.00493v5`), assembling the prefix-cylinder measure calculation, the fourth-moment
deviation
bound `λ(M_b(n, ε)) ≤ (D / ε⁴) · n⁻²`, Borel–Cantelli convergence of `∑ n⁻²`, simple normality
almost everywhere (first on `[0, 1)`, then on every `[m, m + 1)` and on `ℝ`), countable unions over
shifted power bases for full base-`r` normality, and countable union over bases `r > 1` for
absolute normality.

## Main declarations

* `Papers.«arxiv-2102.00493».pi_sub_three_mem_radixCylinder_dec`,
  `Papers.«arxiv-2102.00493».pi_sub_three_mem_Ico_141`: Section 5 prefix cylinder witness showing
  `π - 3 ∈ radixCylinder 10 ![1, 4, 1] = [0.141, 0.142)` (of measure `1 / 1000` by
  `Real.volume_radixCylinder_benchmark_dec`).
* `Papers.«arxiv-2102.00493».measurableSet_Ico_paperDigitCount_eq`,
  `Papers.«arxiv-2102.00493».volume_Ico_paperDigitCount_eq`: measurability and exact binomial
  measure `n.choose p * (r - 1) ^ (n - p) / r ^ n` for `[0, 1)` numbers having exact digit count `p`
  among the first `n` digits.
* `Papers.«arxiv-2102.00493».badDigitFreqSet`,
  `Papers.«arxiv-2102.00493».badDigitFreqSet_eq_biUnion`,
  `Papers.«arxiv-2102.00493».volume_badDigitFreqSet_eq`,
  `Papers.«arxiv-2102.00493».volume_badDigitFreqSet_le_hausdorffFourthMomentConst`,
  `Papers.«arxiv-2102.00493».exists_fourthMomentConst_volume_badDigitFreqSet_le`: deviation set
  `M_b(n, ε)` on `[0, 1)` and its `O(n⁻²)` Lebesgue measure bound via Hausdorff's fourth-moment
  inequality.
* `Papers.«arxiv-2102.00493».tailBadDigitFreqSet`, `Papers.«arxiv-2102.00493».ioBadDigitFreqSet`,
  `Papers.«arxiv-2102.00493».mem_ioBadDigitFreqSet_iff_forall`,
  `Papers.«arxiv-2102.00493».volume_tailBadDigitFreqSet_le`,
  `Papers.«arxiv-2102.00493».isIntervalCoverNull_ioBadDigitFreqSet`,
  `Papers.«arxiv-2102.00493».badDigitSet`,
  `Papers.«arxiv-2102.00493».badDigitSet_eq_iUnion_ioBadDigitFreqSet`,
  `Papers.«arxiv-2102.00493».isIntervalCoverNull_badDigitSet`: tail sets `S_b(m, ε)`, limsup set
  `M_b(ε)`, and non-simply-normal locus `M_b`.
* `Papers.«arxiv-2102.00493».almostAllOn_Ico_isSimplyNormal`,
  `Papers.«arxiv-2102.00493».almostAllOn_Ico_intCast_isSimplyNormal`,
  `Papers.«arxiv-2102.00493».almostAll_isSimplyNormal`,
  `Papers.«arxiv-2102.00493».ae_isSimplyNormal`,
  `Papers.«arxiv-2102.00493».almostAllOn_Ico_isSimplyNormalInt`,
  `Papers.«arxiv-2102.00493».almostAll_isSimplyNormalInt`,
  `Papers.«arxiv-2102.00493».ae_isSimplyNormalInt`: almost all numbers are simply normal in every
  base `r > 1`.
* `Papers.«arxiv-2102.00493».pow_mul_image_Ico_eq_biUnion`,
  `Papers.«arxiv-2102.00493».almostAllOn_Ico_isNormalInBase`,
  `Papers.«arxiv-2102.00493».almostAll_isNormalInBase`,
  `Papers.«arxiv-2102.00493».ae_isNormalInBase`,
  `Papers.«arxiv-2102.00493».almostAllOn_Ico_isNormalInBaseInt`,
  `Papers.«arxiv-2102.00493».almostAll_isNormalInBaseInt`,
  `Papers.«arxiv-2102.00493».ae_isNormalInBaseInt`: almost all numbers are normal in every base
  `r > 1`.
* `Papers.«arxiv-2102.00493».almostAllOn_Ico_isAbsolutelyNormal`,
  `Papers.«arxiv-2102.00493».almostAll_isAbsolutelyNormal`,
  `Papers.«arxiv-2102.00493».ae_isAbsolutelyNormal`,
  `Papers.«arxiv-2102.00493».volume_Ico_isAbsolutelyNormal_eq_one`,
  `Papers.«arxiv-2102.00493».exists_isAbsolutelyNormal_Ico`,
  `Papers.«arxiv-2102.00493».exists_isAbsolutelyNormal`: Borel's normal number theorem and
  non-vacuous existence of absolutely normal numbers on `[0, 1)`.

## Source correspondence

* `main.tex`, Section 5 ("Almost all numbers are normal.",
  lines 352–444):
  - lines 354–360: `Real.volume_radixCylinder`, `Real.radixCylinder_benchmark_dec`,
    `Real.volume_radixCylinder_benchmark_dec`,
    `Papers.«arxiv-2102.00493».pi_sub_three_mem_radixCylinder_dec`,
    `Papers.«arxiv-2102.00493».pi_sub_three_mem_Ico_141`.
  - Equation (4) (`\label{eq-meas1}`, lines 361–371):
    `Papers.«arxiv-2102.00493».measurableSet_Ico_paperDigitCount_eq`,
    `Papers.«arxiv-2102.00493».volume_Ico_paperDigitCount_eq`.
  - lines 373–385, Equation (5) (`\label{eq-const}`): `Papers.«arxiv-2102.00493».badDigitFreqSet`,
    `Papers.«arxiv-2102.00493».badDigitFreqSet_eq_biUnion`,
    `Papers.«arxiv-2102.00493».volume_badDigitFreqSet_eq`,
    `Papers.«arxiv-2102.00493».volume_badDigitFreqSet_le_hausdorffFourthMomentConst`,
    `Papers.«arxiv-2102.00493».exists_fourthMomentConst_volume_badDigitFreqSet_le`.
  - lines 387–409: `Papers.«arxiv-2102.00493».tailBadDigitFreqSet`,
    `Papers.«arxiv-2102.00493».ioBadDigitFreqSet`,
    `Papers.«arxiv-2102.00493».mem_ioBadDigitFreqSet_iff_forall`,
    `Papers.«arxiv-2102.00493».volume_tailBadDigitFreqSet_le`,
    `Papers.«arxiv-2102.00493».volume_ioBadDigitFreqSet_eq_zero`,
    `Papers.«arxiv-2102.00493».isIntervalCoverNull_ioBadDigitFreqSet`,
    `Papers.«arxiv-2102.00493».badDigitSet`,
    `Papers.«arxiv-2102.00493».badDigitSet_eq_iUnion_ioBadDigitFreqSet`,
    `Papers.«arxiv-2102.00493».isIntervalCoverNull_badDigitSet`,
    `Papers.«arxiv-2102.00493».Ico_not_isSimplyNormal_eq_biUnion`.
  - Theorem 5.1 (lines 411–417, including footnote 9):
    `Papers.«arxiv-2102.00493».almostAllOn_Ico_isSimplyNormal`,
    `Papers.«arxiv-2102.00493».almostAllOn_Ico_intCast_isSimplyNormal`,
    `Papers.«arxiv-2102.00493».almostAll_isSimplyNormal`,
    `Papers.«arxiv-2102.00493».ae_isSimplyNormal`,
    `Papers.«arxiv-2102.00493».almostAllOn_Ico_isSimplyNormalInt`,
    `Papers.«arxiv-2102.00493».almostAll_isSimplyNormalInt`,
    `Papers.«arxiv-2102.00493».ae_isSimplyNormalInt`.
  - lines 419–436, Corollary 5.2: `Papers.«arxiv-2102.00493».pow_mul_image_Ico_eq_biUnion`,
    `Papers.«arxiv-2102.00493».isIntervalCoverNull_Ico_not_isSimplyNormal_pow_mul`,
    `Papers.«arxiv-2102.00493».almostAllOn_Ico_isNormalInBase`,
    `Papers.«arxiv-2102.00493».almostAll_isNormalInBase`,
    `Papers.«arxiv-2102.00493».ae_isNormalInBase`,
    `Papers.«arxiv-2102.00493».almostAllOn_Ico_isNormalInBaseInt`,
    `Papers.«arxiv-2102.00493».almostAll_isNormalInBaseInt`,
    `Papers.«arxiv-2102.00493».ae_isNormalInBaseInt`.
  - lines 438–443, Corollary 5.3: `Papers.«arxiv-2102.00493».almostAllOn_Ico_isAbsolutelyNormal`,
    `Papers.«arxiv-2102.00493».almostAll_isAbsolutelyNormal`,
    `Papers.«arxiv-2102.00493».ae_isAbsolutelyNormal`,
    `Papers.«arxiv-2102.00493».volume_Ico_isAbsolutelyNormal_eq_one`,
    `Papers.«arxiv-2102.00493».exists_isAbsolutelyNormal_Ico`,
    `Papers.«arxiv-2102.00493».exists_isAbsolutelyNormal`.
-/

@[expose] public section

namespace Papers.arxiv_2102_00493

open Real

section PrefixCylindersAndLevelSets

private lemma cos_two_mul_bounds {y a b : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ Real.cos y)
    (hb : Real.cos y ≤ b) :
    2 * a ^ 2 - 1 ≤ Real.cos (2 * y) ∧ Real.cos (2 * y) ≤ 2 * b ^ 2 - 1 := by
  have hy0 : 0 ≤ Real.cos y := ha0.trans ha
  rw [Real.cos_two_mul]
  refine ⟨?_, ?_⟩ <;> nlinarith

private lemma cos_sixteen_mul_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    let a0 : ℝ := 1 - x ^ 2 / 2 - x ^ 4 * (5 / 96)
    let b0 : ℝ := 1 - x ^ 2 / 2 + x ^ 4 * (5 / 96)
    let a1 : ℝ := 2 * a0 ^ 2 - 1
    let b1 : ℝ := 2 * b0 ^ 2 - 1
    let a2 : ℝ := 2 * a1 ^ 2 - 1
    let b2 : ℝ := 2 * b1 ^ 2 - 1
    let a3 : ℝ := 2 * a2 ^ 2 - 1
    let b3 : ℝ := 2 * b2 ^ 2 - 1
    0 ≤ a0 → 0 ≤ a1 → 0 ≤ a2 → 0 ≤ a3 →
      2 * a3 ^ 2 - 1 ≤ Real.cos (16 * x) ∧ Real.cos (16 * x) ≤ 2 * b3 ^ 2 - 1 := by
  intro a0 b0 a1 b1 a2 b2 a3 b3 ha0 ha1 ha2 ha3
  have habs : |x| ≤ 1 := by rwa [abs_of_nonneg hx0]
  have hbnd := Real.cos_bound habs
  rw [abs_of_nonneg hx0, abs_le] at hbnd
  have h0 : a0 ≤ Real.cos x ∧ Real.cos x ≤ b0 := by
    dsimp only [a0, b0]
    exact ⟨by linarith [hbnd.1], by linarith [hbnd.2]⟩
  have h1 := cos_two_mul_bounds ha0 h0.1 h0.2
  have h2 := cos_two_mul_bounds ha1 h1.1 h1.2
  have h3 := cos_two_mul_bounds ha2 h2.1 h2.2
  have h4 := cos_two_mul_bounds ha3 h3.1 h3.2
  have h16 : (16 : ℝ) * x = 2 * (2 * (2 * (2 * x))) := by ring
  rwa [h16]

/-- Benchmark witness: `π - 3` lies in `[141 / 1000, 142 / 1000)`. -/
theorem pi_sub_three_mem_Ico_141 : Real.pi - 3 ∈ Set.Ico (141 / 1000 : ℝ) (142 / 1000) := by
  have hcos_pos : 0 < Real.cos (3141 / 2000 : ℝ) := by
    have hbnd := Real.cos_bound (x := 3141 / 128000) (by norm_num)
    norm_num [abs_le] at hbnd
    have h0 : (99969889 / 100000000 : ℝ) ≤ Real.cos (3141 / 128000) := by linarith [hbnd.1]
    have h1 : (99879574 / 100000000 : ℝ) ≤ Real.cos (3141 / 64000) := by
      have h := (cos_two_mul_bounds (by norm_num) h0 (le_refl _)).1
      rw [show (2 : ℝ) * (3141 / 128000) = 3141 / 64000 by norm_num] at h
      exact le_trans (by norm_num) h
    have h2 : (99518586 / 100000000 : ℝ) ≤ Real.cos (3141 / 32000) := by
      have h := (cos_two_mul_bounds (by norm_num) h1 (le_refl _)).1
      rw [show (2 : ℝ) * (3141 / 64000) = 3141 / 32000 by norm_num] at h
      exact le_trans (by norm_num) h
    have h3 : (98078979 / 100000000 : ℝ) ≤ Real.cos (3141 / 16000) := by
      have h := (cos_two_mul_bounds (by norm_num) h2 (le_refl _)).1
      rw [show (2 : ℝ) * (3141 / 32000) = 3141 / 16000 by norm_num] at h
      exact le_trans (by norm_num) h
    have h4 : (92389722 / 100000000 : ℝ) ≤ Real.cos (3141 / 8000) := by
      have h := (cos_two_mul_bounds (by norm_num) h3 (le_refl _)).1
      rw [show (2 : ℝ) * (3141 / 16000) = 3141 / 8000 by norm_num] at h
      exact le_trans (by norm_num) h
    have h5 : (70717214 / 100000000 : ℝ) ≤ Real.cos (3141 / 4000) := by
      have h := (cos_two_mul_bounds (by norm_num) h4 (le_refl _)).1
      rw [show (2 : ℝ) * (3141 / 8000) = 3141 / 4000 by norm_num] at h
      exact le_trans (by norm_num) h
    have h6 := (cos_two_mul_bounds (by norm_num) h5 (le_refl _)).1
    rw [show (2 : ℝ) * (3141 / 4000) = 3141 / 2000 by norm_num] at h6
    exact lt_of_lt_of_le (by norm_num) h6
  have hcos_neg : Real.cos (3142 / 2000 : ℝ) < 0 := by
    have hb := (cos_sixteen_mul_bounds (x := 3142 / 32000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    have hmul : (16 : ℝ) * (3142 / 32000) = 3142 / 2000 := by norm_num
    rw [hmul] at hb
    exact lt_of_le_of_lt hb (by norm_num)
  have hlow : 3141 / 2000 < Real.pi / 2 := by
    by_contra hle
    push Not at hle
    have hmem1 : Real.pi / 2 ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hmem2 : (3141 / 2000 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by norm_num, by linarith [Real.two_le_pi]⟩
    have hanti := Real.strictAntiOn_cos.antitoneOn hmem1 hmem2 hle
    rw [Real.cos_pi_div_two] at hanti
    linarith
  have hhigh : Real.pi / 2 < 3142 / 2000 := by
    have hle : Real.pi / 2 ≤ 3142 / 2000 := by
      by_contra hlt
      push Not at hlt
      have hpos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
      linarith
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    rw [← heq, Real.cos_pi_div_two] at hcos_neg
    exact lt_irrefl 0 hcos_neg
  exact ⟨by linarith, by linarith⟩

/-- Benchmark witness: `π - 3` belongs to the decimal prefix cylinder `141` (whose interval form
is `[0.141, 0.142)` and measure is `1 / 1000`). -/
theorem pi_sub_three_mem_radixCylinder_dec :
    Real.pi - 3 ∈ radixCylinder 10 (![1, 4, 1] : Fin 3 → Fin 10) := by
  rw [radixCylinder_benchmark_dec]
  exact pi_sub_three_mem_Ico_141

private lemma Ico_paperDigitCount_eq_Ico_digit_count {r b : ℕ} [NeZero r] (hb : b < r)
    (n p : ℕ) :
    {α ∈ Set.Ico (0 : ℝ) 1 | paperDigitCount r α b n = p} =
      {α ∈ Set.Ico (0 : ℝ) 1 |
        ((Finset.range n).filter (fun i ↦ digits α r i = (⟨b, hb⟩ : Fin r))).card = p} := by
  ext α
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun hα ↦ ?_
  rw [paperDigitCount_eq_digitCount, digitCount_Ico_eq hα (⟨b, hb⟩ : Fin r) n]

/-- For `1 < r` and `b < r`, the level set `{α ∈ [0, 1) | paperDigitCount r α b n = p}` is Borel
measurable. -/
theorem measurableSet_Ico_paperDigitCount_eq {r b : ℕ} (hr : 1 < r) (hb : b < r) (n p : ℕ) :
    MeasurableSet {α ∈ Set.Ico (0 : ℝ) 1 | paperDigitCount r α b n = p} := by
  rw [@Ico_paperDigitCount_eq_Ico_digit_count r b ⟨by omega⟩ hb]
  exact @measurableSet_Ico_digit_count_eq r ⟨by omega⟩ (⟨b, hb⟩ : Fin r) n p

/-- For `1 < r` and `b < r`, the Lebesgue measure of `{α ∈ [0, 1) | paperDigitCount r α b n = p}`
is `n.choose p * (r - 1) ^ (n - p) / r ^ n`. -/
theorem volume_Ico_paperDigitCount_eq {r b : ℕ} (hr : 1 < r) (hb : b < r) (n p : ℕ) :
    MeasureTheory.volume {α ∈ Set.Ico (0 : ℝ) 1 | paperDigitCount r α b n = p} =
      ENNReal.ofReal ((n.choose p : ℝ) * ((r : ℝ) - 1) ^ (n - p) / (r : ℝ) ^ n) := by
  rw [@Ico_paperDigitCount_eq_Ico_digit_count r b ⟨by omega⟩ hb]
  exact @volume_Ico_digit_count_eq r ⟨by omega⟩ hr (⟨b, hb⟩ : Fin r) n p

/-- The deviation set $M_b(n, \epsilon)$ of numbers $\alpha \in [0, 1)$ whose relative frequency of
digit `b` among the first `n` digits deviates from `1 / r` by at least `ε`. -/
def badDigitFreqSet (r b n : ℕ) (ε : ℝ) : Set ℝ :=
  {α ∈ Set.Ico (0 : ℝ) 1 | ε ≤ |(paperDigitCount r α b n : ℝ) / (n : ℝ) - 1 / (r : ℝ)|}

/-- Definitional expansion of `Papers.«arxiv-2102.00493».badDigitFreqSet`. -/
theorem badDigitFreqSet_def (r b n : ℕ) (ε : ℝ) :
    badDigitFreqSet r b n ε =
      {α ∈ Set.Ico (0 : ℝ) 1 | ε ≤ |(paperDigitCount r α b n : ℝ) / (n : ℝ) - 1 / (r : ℝ)|} :=
  rfl

/-- Membership characterization for `Papers.«arxiv-2102.00493».badDigitFreqSet`. -/
@[simp]
theorem mem_badDigitFreqSet_iff {r b n : ℕ} {ε α : ℝ} :
    α ∈ badDigitFreqSet r b n ε ↔
      α ∈ Set.Ico (0 : ℝ) 1 ∧ ε ≤ |(paperDigitCount r α b n : ℝ) / (n : ℝ) - 1 / (r : ℝ)| :=
  Iff.rfl

/-- Decomposition of `Papers.«arxiv-2102.00493».badDigitFreqSet r b n ε` as a disjoint finite
union of digit-count level sets over `0 ≤ p ≤ n` with `ε ≤ |p / n - 1 / r|`. -/
theorem badDigitFreqSet_eq_biUnion (r b n : ℕ) (ε : ℝ) :
    badDigitFreqSet r b n ε =
      ⋃ p ∈ (Finset.range (n + 1)).filter (fun p : ℕ ↦ ε ≤ |(p : ℝ) / (n : ℝ) - 1 / (r : ℝ)|),
        {α ∈ Set.Ico (0 : ℝ) 1 | paperDigitCount r α b n = p} := by
  ext α
  simp only [mem_badDigitFreqSet_iff, Set.mem_iUnion, Finset.mem_filter,
    Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨hα, hdev⟩
    refine ⟨paperDigitCount r α b n, ⟨Finset.mem_range.mpr ?_, hdev⟩, hα, rfl⟩
    rw [paperDigitCount_eq_digitCount]
    exact Nat.lt_succ_of_le (digitCount_le r α b n)
  · rintro ⟨p, ⟨_, hdev⟩, hα, rfl⟩
    exact ⟨hα, hdev⟩

/-- For `1 < r` and `b < r`, `Papers.«arxiv-2102.00493».badDigitFreqSet r b n ε` is Borel
measurable. -/
theorem measurableSet_badDigitFreqSet {r b : ℕ} (hr : 1 < r) (hb : b < r) (n : ℕ) (ε : ℝ) :
    MeasurableSet (badDigitFreqSet r b n ε) := by
  rw [badDigitFreqSet_eq_biUnion]
  exact MeasurableSet.biUnion (Set.to_countable _) fun p _ ↦
    measurableSet_Ico_paperDigitCount_eq hr hb n p

/-- Exact binomial formula for the Lebesgue measure of
`Papers.«arxiv-2102.00493».badDigitFreqSet r b n ε`. -/
theorem volume_badDigitFreqSet_eq {r b : ℕ} (hr : 1 < r) (hb : b < r) (n : ℕ) (ε : ℝ) :
    MeasureTheory.volume (badDigitFreqSet r b n ε) =
      ENNReal.ofReal
        (∑ p ∈ (Finset.range (n + 1)).filter
            (fun p : ℕ ↦ ε ≤ |(p : ℝ) / (n : ℝ) - 1 / (r : ℝ)|),
          (n.choose p : ℝ) * ((r : ℝ) - 1) ^ (n - p) / (r : ℝ) ^ n) := by
  let P : Finset ℕ :=
    (Finset.range (n + 1)).filter fun p : ℕ ↦ ε ≤ |(p : ℝ) / (n : ℝ) - 1 / (r : ℝ)|
  have hdisj : (P : Set ℕ).PairwiseDisjoint
      fun p ↦ {α ∈ Set.Ico (0 : ℝ) 1 | paperDigitCount r α b n = p} := by
    intro p₁ _ p₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro α ⟨_, hp₁⟩ ⟨_, hp₂⟩
    exact hne (hp₁.symm.trans hp₂)
  rw [badDigitFreqSet_eq_biUnion,
    MeasureTheory.measure_biUnion_finset hdisj
      (fun p _ ↦ measurableSet_Ico_paperDigitCount_eq hr hb n p)]
  simp only [volume_Ico_paperDigitCount_eq hr hb n]
  have hnonneg : ∀ p ∈ P,
      0 ≤ (n.choose p : ℝ) * ((r : ℝ) - 1) ^ (n - p) / (r : ℝ) ^ n := fun p _ ↦ by
    have hr1 : (0 : ℝ) ≤ (r : ℝ) - 1 := by
      have : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      linarith
    positivity
  exact (ENNReal.ofReal_sum_of_nonneg hnonneg).symm

/-- Hausdorff fourth-moment deviation bound: for `1 < r`, `b < r`, `0 < n`, and `0 < ε`, the
measure of `badDigitFreqSet r b n ε` is at most `(hausdorffFourthMomentConst r / ε ^ 4) / n ^ 2`.
-/
theorem volume_badDigitFreqSet_le_hausdorffFourthMomentConst {r b n : ℕ} (hr : 1 < r)
    (hb : b < r) (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    MeasureTheory.volume (badDigitFreqSet r b n ε) ≤
      ENNReal.ofReal ((hausdorffFourthMomentConst r / ε ^ 4) * (1 / (n : ℝ) ^ 2)) := by
  let P : Finset ℕ :=
    (Finset.range (n + 1)).filter fun p : ℕ ↦ ε ≤ |(p : ℝ) / (n : ℝ) - 1 / (r : ℝ)|
  let s : ℕ → ℝ := fun p ↦ (n.choose p : ℝ) * ((r : ℝ) - 1) ^ (n - p) / (r : ℝ) ^ n
  have hs_nonneg : ∀ p : ℕ, 0 ≤ s p := fun p ↦ by
    have hr1 : (0 : ℝ) ≤ (r : ℝ) - 1 := by
      have : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      linarith
    dsimp [s]
    positivity
  have hterm : ∀ p ∈ P,
      s p * ε ^ 4 ≤ s p * ((p : ℝ) / (n : ℝ) - 1 / (r : ℝ)) ^ 4 := fun p hp ↦ by
    have hdev : ε ≤ |(p : ℝ) / (n : ℝ) - 1 / (r : ℝ)| := (Finset.mem_filter.mp hp).2
    have hpow : ε ^ 4 ≤ ((p : ℝ) / (n : ℝ) - 1 / (r : ℝ)) ^ 4 := by
      have hpow_abs : ε ^ 4 ≤ |(p : ℝ) / (n : ℝ) - 1 / (r : ℝ)| ^ 4 :=
        pow_le_pow_left₀ hε.le hdev 4
      rwa [Even.pow_abs (by decide : Even 4)] at hpow_abs
    exact mul_le_mul_of_nonneg_left hpow (hs_nonneg p)
  have heps_sum :
      ε ^ 4 * (∑ p ∈ P, s p) ≤
        ∑ p ∈ Finset.range (n + 1), s p * ((p : ℝ) / (n : ℝ) - 1 / (r : ℝ)) ^ 4 := by
    calc
      ε ^ 4 * (∑ p ∈ P, s p) = ∑ p ∈ P, s p * ε ^ 4 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
      _ ≤ ∑ p ∈ P, s p * ((p : ℝ) / (n : ℝ) - 1 / (r : ℝ)) ^ 4 := Finset.sum_le_sum hterm
      _ ≤ ∑ p ∈ Finset.range (n + 1), s p * ((p : ℝ) / (n : ℝ) - 1 / (r : ℝ)) ^ 4 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ ↦ ?_
          have h4 : 0 ≤ ((p : ℝ) / (n : ℝ) - 1 / (r : ℝ)) ^ 4 := by positivity
          exact mul_nonneg (hs_nonneg p) h4
  have hmoment :
      ∑ p ∈ Finset.range (n + 1), s p * ((p : ℝ) / (n : ℝ) - 1 / (r : ℝ)) ^ 4 ≤
        hausdorffFourthMomentConst r / (n : ℝ) ^ 2 := by
    simpa [s, mul_div_assoc'] using sum_choose_fourth_moment_le_hausdorffFourthMomentConst hr hn
  have hbound :
      ∑ p ∈ P, s p ≤ (hausdorffFourthMomentConst r / ε ^ 4) * (1 / (n : ℝ) ^ 2) := by
    have he4 : 0 < ε ^ 4 := pow_pos hε 4
    have hdiv := (le_div_iff₀' he4).mpr (heps_sum.trans hmoment)
    refine hdiv.trans_eq ?_
    ring
  rw [volume_badDigitFreqSet_eq hr hb n ε]
  exact ENNReal.ofReal_le_ofReal hbound

/-- Existential fourth-moment deviation bound for
`Papers.«arxiv-2102.00493».badDigitFreqSet r b n ε` matching Lemma 4.1: for every base `r > 1`,
there exists `D > 0` with `volume (M_b(n, ε)) ≤ (D / ε⁴) / n²`. -/
theorem exists_fourthMomentConst_volume_badDigitFreqSet_le {r : ℕ} (hr : 1 < r) :
    ∃ D : ℝ, 0 < D ∧ ∀ b < r, ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, 0 < n →
      MeasureTheory.volume (badDigitFreqSet r b n ε) ≤
        ENNReal.ofReal ((D / ε ^ 4) * (1 / (n : ℝ) ^ 2)) :=
  ⟨hausdorffFourthMomentConst r, hausdorffFourthMomentConst_pos hr,
    fun _ hb _ hε _ hn ↦ volume_badDigitFreqSet_le_hausdorffFourthMomentConst hr hb hn hε⟩

end PrefixCylindersAndLevelSets

section BorelCantelliAndSimpleNormality

/-- The tail union $S_b(m, \epsilon) = \bigcup_{n = m}^\infty M_b(n, \epsilon)$ of bad frequency
events starting at horizon `m`. -/
def tailBadDigitFreqSet (r b m : ℕ) (ε : ℝ) : Set ℝ :=
  ⋃ n ∈ Set.Ici m, badDigitFreqSet r b n ε

/-- Definitional expansion of `Papers.«arxiv-2102.00493».tailBadDigitFreqSet`. -/
theorem tailBadDigitFreqSet_def (r b m : ℕ) (ε : ℝ) :
    tailBadDigitFreqSet r b m ε = ⋃ n ∈ Set.Ici m, badDigitFreqSet r b n ε :=
  rfl

/-- Membership characterization for `Papers.«arxiv-2102.00493».tailBadDigitFreqSet`. -/
theorem mem_tailBadDigitFreqSet_iff {r b m : ℕ} {ε α : ℝ} :
    α ∈ tailBadDigitFreqSet r b m ε ↔ ∃ n : ℕ, m ≤ n ∧ α ∈ badDigitFreqSet r b n ε := by
  simp only [tailBadDigitFreqSet_def, Set.mem_iUnion, Set.mem_Ici, exists_prop]

/-- The infinitely-often bad frequency set
$M_b(\epsilon) = \bigcap_{m = 1}^\infty S_b(m, \epsilon)$. -/
def ioBadDigitFreqSet (r b : ℕ) (ε : ℝ) : Set ℝ :=
  ⋂ m ∈ Set.Ici 1, tailBadDigitFreqSet r b m ε

/-- Definitional expansion of `Papers.«arxiv-2102.00493».ioBadDigitFreqSet`. -/
theorem ioBadDigitFreqSet_def (r b : ℕ) (ε : ℝ) :
    ioBadDigitFreqSet r b ε = ⋂ m ∈ Set.Ici 1, tailBadDigitFreqSet r b m ε :=
  rfl

/-- Infinitely-often equivalence: `α ∈ ioBadDigitFreqSet r b ε` if and only if for every `m : ℕ`
there exists `n ≥ m` with `α ∈ badDigitFreqSet r b n ε`. -/
theorem mem_ioBadDigitFreqSet_iff_forall {r b : ℕ} {ε α : ℝ} :
    α ∈ ioBadDigitFreqSet r b ε ↔ ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧ α ∈ badDigitFreqSet r b n ε := by
  simp only [ioBadDigitFreqSet_def, Set.mem_iInter, Set.mem_Ici, mem_tailBadDigitFreqSet_iff]
  constructor
  · intro h m
    obtain ⟨n, hmn, hn⟩ := h (max m 1) (le_max_right m 1)
    exact ⟨n, (le_max_left m 1).trans hmn, hn⟩
  · intro h m _
    exact h m

/-- Inclusion `ioBadDigitFreqSet r b ε ⊆ tailBadDigitFreqSet r b m ε` for every `1 ≤ m`. -/
theorem ioBadDigitFreqSet_subset_tail (r b : ℕ) (ε : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ioBadDigitFreqSet r b ε ⊆ tailBadDigitFreqSet r b m ε :=
  fun _ hα ↦ Set.mem_iInter₂.mp hα m hm

/-- Tail measure bound for $S_b(m, \epsilon)$ when `1 ≤ m` and `0 < ε`. -/
theorem volume_tailBadDigitFreqSet_le {r b m : ℕ} (hr : 1 < r) (hb : b < r) (hm : 1 ≤ m)
    {ε : ℝ} (hε : 0 < ε) :
    MeasureTheory.volume (tailBadDigitFreqSet r b m ε) ≤
      ENNReal.ofReal
        ((hausdorffFourthMomentConst r / ε ^ 4) * ∑' k : ℕ, 1 / ((k + m : ℕ) : ℝ) ^ 2) := by
  have hshift :
      tailBadDigitFreqSet r b m ε = ⋃ k : ℕ, badDigitFreqSet r b (k + m) ε := by
    ext α
    simp only [mem_tailBadDigitFreqSet_iff, Set.mem_iUnion]
    exact ⟨fun ⟨n, hmn, hα⟩ ↦ ⟨n - m, by rwa [Nat.sub_add_cancel hmn]⟩,
      fun ⟨k, hα⟩ ↦ ⟨k + m, Nat.le_add_left m k, hα⟩⟩
  have hC : 0 ≤ hausdorffFourthMomentConst r / ε ^ 4 :=
    div_nonneg (hausdorffFourthMomentConst_pos hr).le (pow_nonneg hε.le 4)
  have hsumm_p : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ 2 :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have hsumm_shift : Summable fun k : ℕ ↦ 1 / ((k + m : ℕ) : ℝ) ^ 2 :=
    (summable_nat_add_iff m).mpr hsumm_p
  have hsumm_prod :
      Summable fun k : ℕ ↦ (hausdorffFourthMomentConst r / ε ^ 4) * (1 / ((k + m : ℕ) : ℝ) ^ 2) :=
    hsumm_shift.mul_left _
  calc
    MeasureTheory.volume (tailBadDigitFreqSet r b m ε)
      = MeasureTheory.volume (⋃ k : ℕ, badDigitFreqSet r b (k + m) ε) := by rw [hshift]
    _ ≤ ∑' k : ℕ, MeasureTheory.volume (badDigitFreqSet r b (k + m) ε) :=
        MeasureTheory.measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal
          ((hausdorffFourthMomentConst r / ε ^ 4) * (1 / ((k + m : ℕ) : ℝ) ^ 2)) :=
        tsum_le_tsum fun k ↦
          volume_badDigitFreqSet_le_hausdorffFourthMomentConst hr hb (by omega) hε
    _ = ENNReal.ofReal
          (∑' k : ℕ, (hausdorffFourthMomentConst r / ε ^ 4) * (1 / ((k + m : ℕ) : ℝ) ^ 2)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg hC (by positivity)) hsumm_prod).symm
    _ = ENNReal.ofReal
          ((hausdorffFourthMomentConst r / ε ^ 4) * ∑' k : ℕ, 1 / ((k + m : ℕ) : ℝ) ^ 2) := by
        rw [tsum_mul_left]

/-- Every infinitely-often bad frequency set `M_b(ε)` (`b < r`, `ε > 0`) has Lebesgue measure `0`.
-/
theorem volume_ioBadDigitFreqSet_eq_zero {r b : ℕ} (hr : 1 < r) (hb : b < r) {ε : ℝ}
    (hε : 0 < ε) :
    MeasureTheory.volume (ioBadDigitFreqSet r b ε) = 0 := by
  refine le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  rw [zero_add]
  let f : ℕ → ℝ := fun n ↦ 1 / (n : ℝ) ^ 2
  have hsumm : Summable f := Real.summable_one_div_nat_pow.mpr one_lt_two
  have hlim_pref :
      Filter.Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, f n) Filter.atTop (nhds (∑' n : ℕ, f n)) :=
    hsumm.hasSum.tendsto_sum_nat
  have hlim_tail : Filter.Tendsto (fun m : ℕ ↦ ∑' k : ℕ, f (k + m)) Filter.atTop (nhds 0) := by
    have hsub := (tendsto_const_nhds (x := ∑' n : ℕ, f n)).sub hlim_pref
    rw [sub_self] at hsub
    refine hsub.congr fun m ↦ ?_
    exact (eq_sub_of_add_eq' (hsumm.sum_add_tsum_nat_add m)).symm
  have hlim_mul :
      Filter.Tendsto
        (fun m : ℕ ↦ (hausdorffFourthMomentConst r / ε ^ 4) * ∑' k : ℕ, f (k + m))
        Filter.atTop (nhds 0) := by
    simpa using hlim_tail.const_mul (hausdorffFourthMomentConst r / ε ^ 4)
  obtain ⟨m₀, hm₀⟩ :=
    Filter.eventually_atTop.mp (hlim_mul.eventually (eventually_lt_nhds (NNReal.coe_pos.mpr hδ)))
  let m : ℕ := max m₀ 1
  have hm_ge : m₀ ≤ m := le_max_left m₀ 1
  have hm_one : 1 ≤ m := le_max_right m₀ 1
  calc
    MeasureTheory.volume (ioBadDigitFreqSet r b ε)
      ≤ MeasureTheory.volume (tailBadDigitFreqSet r b m ε) :=
        MeasureTheory.measure_mono (ioBadDigitFreqSet_subset_tail r b ε hm_one)
    _ ≤ ENNReal.ofReal
          ((hausdorffFourthMomentConst r / ε ^ 4) * ∑' k : ℕ, f (k + m)) :=
        volume_tailBadDigitFreqSet_le hr hb hm_one hε
    _ ≤ ENNReal.ofReal (δ : ℝ) := ENNReal.ofReal_le_ofReal (hm₀ m hm_ge).le
    _ = (δ : ENNReal) := ENNReal.ofReal_coe_nnreal

/-- Every infinitely-often bad frequency set `M_b(ε)` (`b < r`, `ε > 0`) is an interval-cover null
set. -/
theorem isIntervalCoverNull_ioBadDigitFreqSet {r b : ℕ} (hr : 1 < r) (hb : b < r) {ε : ℝ}
    (hε : 0 < ε) :
    IsIntervalCoverNull (ioBadDigitFreqSet r b ε) :=
  isIntervalCoverNull_iff_volume_eq_zero.mpr (volume_ioBadDigitFreqSet_eq_zero hr hb hε)

/-- The set $M_b$ of numbers $\alpha \in [0, 1)$ violating the base-`r` digit frequency limit for
digit `b`. -/
def badDigitSet (r b : ℕ) : Set ℝ :=
  {α ∈ Set.Ico (0 : ℝ) 1 |
    ¬ Filter.Tendsto (fun n : ℕ ↦ (paperDigitCount r α b n : ℝ) / (n : ℝ)) Filter.atTop
        (nhds (1 / (r : ℝ)))}

/-- Definitional expansion of `Papers.«arxiv-2102.00493».badDigitSet`. -/
theorem badDigitSet_def (r b : ℕ) :
    badDigitSet r b =
      {α ∈ Set.Ico (0 : ℝ) 1 |
        ¬ Filter.Tendsto (fun n : ℕ ↦ (paperDigitCount r α b n : ℝ) / (n : ℝ)) Filter.atTop
            (nhds (1 / (r : ℝ)))} :=
  rfl

/-- Exact representation $M_b = \bigcup_{k = 1}^\infty M_b(1 / k)$. -/
theorem badDigitSet_eq_iUnion_ioBadDigitFreqSet (r b : ℕ) :
    badDigitSet r b = ⋃ k ∈ Set.Ici (1 : ℕ), ioBadDigitFreqSet r b (1 / (k : ℝ)) := by
  ext α
  simp only [badDigitSet_def, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Ici, exists_prop,
    mem_ioBadDigitFreqSet_iff_forall, mem_badDigitFreqSet_iff, Metric.tendsto_atTop, Real.dist_eq]
  constructor
  · rintro ⟨hα, hntend⟩
    push Not at hntend
    obtain ⟨ε, hε, hfreq⟩ := hntend
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    refine ⟨j + 1, Nat.le_add_left 1 j, fun m ↦ ?_⟩
    obtain ⟨n, hmn, hdev⟩ := hfreq m
    refine ⟨n, hmn, hα, le_trans ?_ hdev⟩
    simpa [Nat.cast_add, Nat.cast_one] using hj.le
  · rintro ⟨k, hk, hfreq⟩
    obtain ⟨n₀, _, hα, _⟩ := hfreq 0
    refine ⟨hα, ?_⟩
    intro htend
    obtain ⟨m, hm⟩ := htend (1 / (k : ℝ)) (by positivity)
    obtain ⟨n, hmn, _, hdev⟩ := hfreq m
    exact (hm n hmn).not_ge hdev

/-- For `1 < r` and `b < r`, `Papers.«arxiv-2102.00493».badDigitSet r b` is an interval-cover null
set. -/
theorem isIntervalCoverNull_badDigitSet {r b : ℕ} (hr : 1 < r) (hb : b < r) :
    IsIntervalCoverNull (badDigitSet r b) := by
  rw [badDigitSet_eq_iUnion_ioBadDigitFreqSet]
  refine isIntervalCoverNull_biUnion (Set.to_countable (Set.Ici (1 : ℕ))) fun k hk ↦ ?_
  have hkpos : (0 : ℝ) < (1 : ℝ) / (k : ℝ) := by
    have : 1 ≤ k := hk
    positivity
  exact isIntervalCoverNull_ioBadDigitFreqSet hr hb hkpos

/-- Exact finite union decomposition of the non-simply-normal locus on `[0, 1)` into
`badDigitSet r b` for `0 ≤ b < r`. -/
theorem Ico_not_isSimplyNormal_eq_biUnion {r : ℕ} (hr : 1 < r) :
    {α ∈ Set.Ico (0 : ℝ) 1 | ¬ IsSimplyNormal r α} =
      ⋃ b ∈ Finset.range r, badDigitSet r b := by
  ext α
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop,
    isSimplyNormal_iff_tendsto_paperDigitCount, badDigitSet_def]
  constructor
  · rintro ⟨hα, hnsn⟩
    push Not at hnsn
    obtain ⟨b, hb, hnt⟩ := hnsn hr
    exact ⟨b, hb, hα, hnt⟩
  · rintro ⟨b, hb, hα, hnt⟩
    exact ⟨hα, fun hsn ↦ hnt (hsn.2 b hb)⟩

/-- Theorem 5.1 on `[0, 1)`: for every base `r > 1`, almost all numbers in `[0, 1)` are simply
normal in base `r`. -/
theorem almostAllOn_Ico_isSimplyNormal {r : ℕ} (hr : 1 < r) :
    AlmostAllOn (Set.Ico (0 : ℝ) 1) (IsSimplyNormal r) := by
  rw [almostAllOn_def, Ico_not_isSimplyNormal_eq_biUnion hr]
  exact isIntervalCoverNull_biUnion (Finset.countable_toSet _)
    fun b hb ↦ isIntervalCoverNull_badDigitSet hr (Finset.mem_range.mp hb)

/-- Theorem 5.1 on `[m, m + 1)` (`m : ℤ`): for every base `r > 1` and integer `m`, almost all
numbers in `[m, m + 1)` are simply normal in base `r`. -/
theorem almostAllOn_Ico_intCast_isSimplyNormal {r : ℕ} (hr : 1 < r) (m : ℤ) :
    AlmostAllOn (Set.Ico (m : ℝ) ((m : ℝ) + 1)) (IsSimplyNormal r) := by
  rw [almostAllOn_def]
  have hpre :
      {α ∈ Set.Ico (m : ℝ) ((m : ℝ) + 1) | ¬ IsSimplyNormal r α} =
        (fun x : ℝ ↦ (-m : ℝ) + x) ⁻¹' {y ∈ Set.Ico (0 : ℝ) 1 | ¬ IsSimplyNormal r y} := by
    ext α
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ico]
    have hiff : IsSimplyNormal r ((-m : ℝ) + α) ↔ IsSimplyNormal r α := by
      simpa only [Int.cast_neg] using isSimplyNormal_intCast_add_iff (r := r) (-m) (α := α)
    exact ⟨fun ⟨⟨hlo, hhi⟩, hns⟩ ↦ ⟨⟨by linarith, by linarith⟩, fun h ↦ hns (hiff.mp h)⟩,
      fun ⟨⟨hlo, hhi⟩, hns⟩ ↦ ⟨⟨by linarith, by linarith⟩, fun h ↦ hns (hiff.mpr h)⟩⟩
  rw [hpre]
  exact isIntervalCoverNull_preimage_add (almostAllOn_Ico_isSimplyNormal hr) (-m : ℝ)

/-- Theorem 5.1 on all of `ℝ`: for every base `r > 1`, almost all real numbers are simply normal in
base `r`. -/
theorem almostAll_isSimplyNormal {r : ℕ} (hr : 1 < r) :
    AlmostAllOn Set.univ (IsSimplyNormal r) := by
  rw [almostAllOn_def]
  have huniv :
      {α ∈ (Set.univ : Set ℝ) | ¬ IsSimplyNormal r α} =
        ⋃ m : ℤ, {α ∈ Set.Ico (m : ℝ) ((m : ℝ) + 1) | ¬ IsSimplyNormal r α} := by
    ext α
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_iUnion, Set.mem_Ico]
    exact ⟨fun hns ↦ ⟨⌊α⌋, ⟨Int.floor_le α, Int.lt_floor_add_one α⟩, hns⟩,
      fun ⟨_, _, hns⟩ ↦ hns⟩
  rw [huniv]
  exact isIntervalCoverNull_iUnion fun m ↦ almostAllOn_Ico_intCast_isSimplyNormal hr m

/-- Measure-theoretic formulation of Theorem 5.1: for every base `r > 1`, `IsSimplyNormal r α`
holds for Lebesgue-almost all `α : ℝ`. -/
theorem ae_isSimplyNormal {r : ℕ} (hr : 1 < r) :
    ∀ᵐ α ∂MeasureTheory.volume, IsSimplyNormal r α :=
  almostAllOn_univ_iff_ae.mp (almostAll_isSimplyNormal hr)

/-- Integer-base Theorem 5.1 on `[0, 1)`: for every integer base `r > 1`, almost all numbers in
`[0, 1)` are simply normal in base `r`. -/
theorem almostAllOn_Ico_isSimplyNormalInt {r : ℤ} (hr : 1 < r) :
    AlmostAllOn (Set.Ico (0 : ℝ) 1) (IsSimplyNormalInt r) := by
  lift r to ℕ using (by omega) with k
  have hk : 1 < k := by omega
  simpa only [almostAllOn_def, isSimplyNormalInt_def, Int.toNat_natCast, hr, true_and] using
    almostAllOn_Ico_isSimplyNormal hk

/-- Integer-base Theorem 5.1 on all of `ℝ`: for every integer base `r > 1`, almost all real numbers
are simply normal in base `r`. -/
theorem almostAll_isSimplyNormalInt {r : ℤ} (hr : 1 < r) :
    AlmostAllOn Set.univ (IsSimplyNormalInt r) := by
  lift r to ℕ using (by omega) with k
  have hk : 1 < k := by omega
  simpa only [almostAllOn_def, isSimplyNormalInt_def, Int.toNat_natCast, hr, true_and] using
    almostAll_isSimplyNormal hk

/-- Measure-theoretic integer-base formulation of Theorem 5.1 for every integer `r > 1`. -/
theorem ae_isSimplyNormalInt {r : ℤ} (hr : 1 < r) :
    ∀ᵐ α ∂MeasureTheory.volume, IsSimplyNormalInt r α :=
  almostAllOn_univ_iff_ae.mp (almostAll_isSimplyNormalInt hr)

end BorelCantelliAndSimpleNormality

section NormalityAndAbsoluteNormality

/-- Scaling `[0, 1)` by `r ^ m` (`0 < r`) spreads it exactly across the union
`[0, 1) ∪ [1, 2) ∪ ... ∪ [r ^ m - 1, r ^ m)`. -/
theorem pow_mul_image_Ico_eq_biUnion {r : ℕ} (hr : 0 < r) (m : ℕ) :
    (fun α : ℝ ↦ (r : ℝ) ^ m * α) '' Set.Ico (0 : ℝ) 1 =
      ⋃ j ∈ Finset.range (r ^ m), Set.Ico (j : ℝ) ((j : ℝ) + 1) := by
  have hP_pos : (0 : ℝ) < (r : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr hr) m
  ext y
  simp only [Set.mem_image, Set.mem_Ico, Set.mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · rintro ⟨α, ⟨h0, h1⟩, rfl⟩
    have hy0 : 0 ≤ (r : ℝ) ^ m * α := mul_nonneg hP_pos.le h0
    have hy_lt : (r : ℝ) ^ m * α < ((r ^ m : ℕ) : ℝ) := by
      simpa [Nat.cast_pow] using mul_lt_mul_of_pos_left h1 hP_pos
    refine ⟨⌊(r : ℝ) ^ m * α⌋₊, ?_, Nat.floor_le hy0, Nat.lt_floor_add_one _⟩
    exact_mod_cast (Nat.floor_lt hy0).mpr hy_lt
  · rintro ⟨j, hj, hlo, hhi⟩
    refine ⟨y / (r : ℝ) ^ m, ⟨div_nonneg ((Nat.cast_nonneg j).trans hlo) hP_pos.le,
      (div_lt_one hP_pos).mpr ?_⟩, mul_div_cancel₀ y hP_pos.ne'⟩
    have hj1 : ((j + 1 : ℕ) : ℝ) ≤ ((r ^ m : ℕ) : ℝ) := by exact_mod_cast hj
    push_cast at hj1 ⊢
    exact hhi.trans_le hj1

/-- Rescaled failure locus: for `1 < r`, `1 < R`, and `m : ℕ`, the set of `α ∈ [0, 1)` for which
`r ^ m * α` fails simple normality in base `R` is an interval-cover null set. -/
theorem isIntervalCoverNull_Ico_not_isSimplyNormal_pow_mul {r R : ℕ} (hr : 1 < r) (hR : 1 < R)
    (m : ℕ) :
    IsIntervalCoverNull {α ∈ Set.Ico (0 : ℝ) 1 | ¬ IsSimplyNormal R ((r : ℝ) ^ m * α)} := by
  have hrm_ne : (r : ℝ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (by omega))
  have hnull_spread :
      IsIntervalCoverNull
        (⋃ j ∈ Finset.range (r ^ m),
          {y ∈ Set.Ico (j : ℝ) ((j : ℝ) + 1) | ¬ IsSimplyNormal R y}) :=
    isIntervalCoverNull_biUnion (Finset.countable_toSet _)
      fun j _ ↦ almostAllOn_Ico_intCast_isSimplyNormal hR j
  have hsub :
      {α ∈ Set.Ico (0 : ℝ) 1 | ¬ IsSimplyNormal R ((r : ℝ) ^ m * α)} ⊆
        (fun α : ℝ ↦ (r : ℝ) ^ m * α) ⁻¹'
          (⋃ j ∈ Finset.range (r ^ m),
            {y ∈ Set.Ico (j : ℝ) ((j : ℝ) + 1) | ¬ IsSimplyNormal R y}) := by
    intro α ⟨hα, hns⟩
    have himg : (r : ℝ) ^ m * α ∈
        ⋃ j ∈ Finset.range (r ^ m), Set.Ico (j : ℝ) ((j : ℝ) + 1) := by
      rw [← pow_mul_image_Ico_eq_biUnion (by omega) m]
      exact ⟨α, hα, rfl⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq,
      exists_prop] at himg ⊢
    obtain ⟨j, hj, hy⟩ := himg
    exact ⟨j, hj, hy, hns⟩
  exact (isIntervalCoverNull_preimage_mul hnull_spread hrm_ne).mono hsub

/-- Corollary 5.2 on `[0, 1)`: for every base `r > 1`, almost all numbers in `[0, 1)` are normal
in base `r`. -/
theorem almostAllOn_Ico_isNormalInBase {r : ℕ} (hr : 1 < r) :
    AlmostAllOn (Set.Ico (0 : ℝ) 1) (IsNormalInBase r) := by
  rw [almostAllOn_def]
  have hunion :
      {α ∈ Set.Ico (0 : ℝ) 1 | ¬ IsNormalInBase r α} =
        ⋃ n ∈ Set.Ici (1 : ℕ), ⋃ m : ℕ,
          {α ∈ Set.Ico (0 : ℝ) 1 | ¬ IsSimplyNormal (r ^ n) ((r : ℝ) ^ m * α)} := by
    ext α
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Ici, exists_prop, isNormalInBase_iff]
    constructor
    · rintro ⟨hα, hn⟩
      push Not at hn
      obtain ⟨n, hn_pos, m, hns⟩ := hn hr
      exact ⟨n, hn_pos, m, hα, hns⟩
    · rintro ⟨n, hn1, m, hα, hns⟩
      exact ⟨hα, fun hnorm ↦ hns (hnorm.2 n hn1 m)⟩
  rw [hunion]
  refine isIntervalCoverNull_biUnion (Set.to_countable _) fun n hn ↦ ?_
  have hrn : 1 < r ^ n := Nat.one_lt_pow (Nat.ne_of_gt hn) hr
  exact isIntervalCoverNull_iUnion fun m ↦
    isIntervalCoverNull_Ico_not_isSimplyNormal_pow_mul hr hrn m

/-- Corollary 5.2 on all of `ℝ`: for every base `r > 1`, almost all real numbers are normal in base
`r`. -/
theorem almostAll_isNormalInBase {r : ℕ} (hr : 1 < r) :
    AlmostAllOn Set.univ (IsNormalInBase r) := by
  rw [almostAllOn_def]
  have huniv :
      {α ∈ (Set.univ : Set ℝ) | ¬ IsNormalInBase r α} =
        ⋃ z : ℤ, (fun x : ℝ ↦ (-z : ℝ) + x) ⁻¹'
          {y ∈ Set.Ico (0 : ℝ) 1 | ¬ IsNormalInBase r y} := by
    ext α
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_iUnion, Set.mem_preimage,
      Set.mem_Ico]
    have hiff : ∀ z : ℤ, IsNormalInBase r ((-z : ℝ) + α) ↔ IsNormalInBase r α := fun z ↦ by
      simpa only [Int.cast_neg] using isNormalInBase_intCast_add_iff (r := r) (-z) (α := α)
    constructor
    · intro hns
      refine ⟨⌊α⌋, ⟨?_, ?_⟩, fun h ↦ hns ((hiff ⌊α⌋).mp h)⟩
      · have := Int.floor_le α; linarith
      · have := Int.lt_floor_add_one α; linarith
    · rintro ⟨z, ⟨_, _⟩, hns⟩
      exact fun h ↦ hns ((hiff z).mpr h)
  rw [huniv]
  exact isIntervalCoverNull_iUnion fun z ↦
    isIntervalCoverNull_preimage_add (almostAllOn_Ico_isNormalInBase hr) (-z : ℝ)

/-- Measure-theoretic formulation of Corollary 5.2: for every base `r > 1`, `IsNormalInBase r α`
holds for Lebesgue-almost all `α : ℝ`. -/
theorem ae_isNormalInBase {r : ℕ} (hr : 1 < r) :
    ∀ᵐ α ∂MeasureTheory.volume, IsNormalInBase r α :=
  almostAllOn_univ_iff_ae.mp (almostAll_isNormalInBase hr)

/-- Integer-base Corollary 5.2 on `[0, 1)`: for every integer base `r > 1`, almost all numbers in
`[0, 1)` are normal in base `r`. -/
theorem almostAllOn_Ico_isNormalInBaseInt {r : ℤ} (hr : 1 < r) :
    AlmostAllOn (Set.Ico (0 : ℝ) 1) (IsNormalInBaseInt r) := by
  lift r to ℕ using (by omega) with k
  have hk : 1 < k := by omega
  simpa only [almostAllOn_def, isNormalInBaseInt_natCast_iff] using
    almostAllOn_Ico_isNormalInBase hk

/-- Integer-base Corollary 5.2 on all of `ℝ`: for every integer base `r > 1`, almost all real
numbers are normal in base `r`. -/
theorem almostAll_isNormalInBaseInt {r : ℤ} (hr : 1 < r) :
    AlmostAllOn Set.univ (IsNormalInBaseInt r) := by
  lift r to ℕ using (by omega) with k
  have hk : 1 < k := by omega
  simpa only [almostAllOn_def, isNormalInBaseInt_natCast_iff] using
    almostAll_isNormalInBase hk

/-- Measure-theoretic integer-base formulation of Corollary 5.2 for every integer `r > 1`. -/
theorem ae_isNormalInBaseInt {r : ℤ} (hr : 1 < r) :
    ∀ᵐ α ∂MeasureTheory.volume, IsNormalInBaseInt r α :=
  almostAllOn_univ_iff_ae.mp (almostAll_isNormalInBaseInt hr)

/-- Corollary 5.3 on `[0, 1)`: almost all numbers in `[0, 1)` are absolutely normal. -/
theorem almostAllOn_Ico_isAbsolutelyNormal :
    AlmostAllOn (Set.Ico (0 : ℝ) 1) IsAbsolutelyNormal := by
  rw [almostAllOn_def]
  have hunion :
      {α ∈ Set.Ico (0 : ℝ) 1 | ¬ IsAbsolutelyNormal α} =
        ⋃ r ∈ {r : ℕ | 1 < r}, {α ∈ Set.Ico (0 : ℝ) 1 | ¬ IsNormalInBase r α} := by
    ext α
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, isAbsolutelyNormal_iff]
    constructor
    · rintro ⟨hα, hnab⟩
      push Not at hnab
      obtain ⟨r, hr, hn⟩ := hnab
      exact ⟨r, hr, hα, hn⟩
    · rintro ⟨r, hr, hα, hn⟩
      exact ⟨hα, fun hab ↦ hn (hab r hr)⟩
  rw [hunion]
  exact isIntervalCoverNull_biUnion (Set.to_countable _)
    fun r hr ↦ almostAllOn_Ico_isNormalInBase hr

/-- Corollary 5.3 on all of `ℝ` (Borel's normal number theorem): almost all real numbers are
absolutely normal. -/
theorem almostAll_isAbsolutelyNormal :
    AlmostAllOn Set.univ IsAbsolutelyNormal := by
  rw [almostAllOn_def]
  have hunion :
      {α ∈ (Set.univ : Set ℝ) | ¬ IsAbsolutelyNormal α} =
        ⋃ r ∈ {r : ℕ | 1 < r}, {α ∈ (Set.univ : Set ℝ) | ¬ IsNormalInBase r α} := by
    ext α
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_iUnion, isAbsolutelyNormal_iff]
    push Not
    exact ⟨fun ⟨r, hr, hn⟩ ↦ ⟨r, hr, hn⟩, fun ⟨r, hr, hn⟩ ↦ ⟨r, hr, hn⟩⟩
  rw [hunion]
  exact isIntervalCoverNull_biUnion (Set.to_countable _)
    fun r hr ↦ almostAll_isNormalInBase hr

/-- Measure-theoretic formulation of Corollary 5.3 (Borel's theorem): Lebesgue-almost every real
number is absolutely normal. -/
theorem ae_isAbsolutelyNormal : ∀ᵐ α ∂MeasureTheory.volume, IsAbsolutelyNormal α :=
  almostAllOn_univ_iff_ae.mp almostAll_isAbsolutelyNormal

/-- The set of absolutely normal numbers in `[0, 1)` has full Lebesgue measure `1`. -/
theorem volume_Ico_isAbsolutelyNormal_eq_one :
    MeasureTheory.volume {α ∈ Set.Ico (0 : ℝ) 1 | IsAbsolutelyNormal α} = 1 := by
  have hle : MeasureTheory.volume {α ∈ Set.Ico (0 : ℝ) 1 | IsAbsolutelyNormal α} ≤ 1 := by
    calc
      MeasureTheory.volume {α ∈ Set.Ico (0 : ℝ) 1 | IsAbsolutelyNormal α}
        ≤ MeasureTheory.volume (Set.Ico (0 : ℝ) 1) :=
          MeasureTheory.measure_mono fun _ h ↦ h.1
      _ = 1 := by rw [Real.volume_Ico]; norm_num
  have hnull : MeasureTheory.volume {α ∈ Set.Ico (0 : ℝ) 1 | ¬ IsAbsolutelyNormal α} = 0 :=
    almostAllOn_iff_volume_eq_zero.mp almostAllOn_Ico_isAbsolutelyNormal
  have hsub :
      Set.Ico (0 : ℝ) 1 ⊆
        {α ∈ Set.Ico (0 : ℝ) 1 | IsAbsolutelyNormal α} ∪
          {α ∈ Set.Ico (0 : ℝ) 1 | ¬ IsAbsolutelyNormal α} := fun α hα ↦ by
    by_cases hab : IsAbsolutelyNormal α
    · exact Or.inl ⟨hα, hab⟩
    · exact Or.inr ⟨hα, hab⟩
  have hge : 1 ≤ MeasureTheory.volume {α ∈ Set.Ico (0 : ℝ) 1 | IsAbsolutelyNormal α} := by
    calc
      (1 : ENNReal) = MeasureTheory.volume (Set.Ico (0 : ℝ) 1) := by rw [Real.volume_Ico]; norm_num
      _ ≤ MeasureTheory.volume
            ({α ∈ Set.Ico (0 : ℝ) 1 | IsAbsolutelyNormal α} ∪
              {α ∈ Set.Ico (0 : ℝ) 1 | ¬ IsAbsolutelyNormal α}) := MeasureTheory.measure_mono hsub
      _ ≤ MeasureTheory.volume {α ∈ Set.Ico (0 : ℝ) 1 | IsAbsolutelyNormal α} +
            MeasureTheory.volume {α ∈ Set.Ico (0 : ℝ) 1 | ¬ IsAbsolutelyNormal α} :=
          MeasureTheory.measure_union_le _ _
      _ = MeasureTheory.volume {α ∈ Set.Ico (0 : ℝ) 1 | IsAbsolutelyNormal α} := by
          rw [hnull, add_zero]
  exact le_antisymm hle hge

/-- Non-vacuity witness: there exists an absolutely normal number in `[0, 1)`. -/
theorem exists_isAbsolutelyNormal_Ico : ∃ α ∈ Set.Ico (0 : ℝ) 1, IsAbsolutelyNormal α := by
  by_contra hnone
  push Not at hnone
  have hemp : {α ∈ Set.Ico (0 : ℝ) 1 | IsAbsolutelyNormal α} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun α ⟨hα, hab⟩ ↦ hnone α hα hab
  have hvol := volume_Ico_isAbsolutelyNormal_eq_one
  rw [hemp, MeasureTheory.measure_empty] at hvol
  exact zero_ne_one hvol

/-- Non-vacuity witness: there exists an absolutely normal real number. -/
theorem exists_isAbsolutelyNormal : ∃ α : ℝ, IsAbsolutelyNormal α :=
  let ⟨α, _, hab⟩ := exists_isAbsolutelyNormal_Ico
  ⟨α, hab⟩

end NormalityAndAbsoluteNormality

end Papers.arxiv_2102_00493
