module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Ling, Jinjie Liu, Chen Ouyang, Liqun
   Qi, "ST-SVD Factorization and s-Diagonal Tensors", arXiv:2104.05329 (v3),
   https://arxiv.org/abs/2104.05329. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_05329.GeneralCharacterization

/-!
# Direct Sufficient and Necessary Conditions for Low Third-Mode Dimensions (`p = 2, 3, 4`)

This module formalizes the direct algebraic characterizations of third-order s-diagonal real
tensors in the low third-mode dimensions `p = 2`, `p = 3`, and `p = 4` under standard Lean axioms,
removing the primitive root of unity `ω_p` from the general Fourier characterization. For each
dimension `p ∈ {2, 3, 4}`, we prove explicit real-part formulas for `dftDiagEntry S i k` under
third-mode symmetry, establish the equivalence between `IsSDiagonal S` and entrywise linear and
absolute-value inequalities, relate these strong conditions back to the four general necessary
conditions (`HasTubalTwoNormDecay`, `HasFirstSliceDecay`, `HasThirdModeSymmetry`,
`HasTubalLeadingMax`), and construct explicit rectangular witnesses (`2 × 3 × 2`, `2 × 3 × 3`, and
`2 × 3 × 4`) exhibiting s-diagonal tensors with strictly negative off-initial-slice entries and
genuine non-f-diagonal ST-SVD factorizations.

## Main declarations

* `Papers.arxiv_2104_05329.HasTubalLeadingMax2`,
  `Papers.arxiv_2104_05329.HasStrongFirstSliceDecay2`,
  `Papers.arxiv_2104_05329.hasTubalTwoNormDecay_and_hasFirstSliceDecay_of_p2`,
  `Papers.arxiv_2104_05329.isSDiagonal_p2_iff`,
  `Papers.arxiv_2104_05329.isSDiagonal_p2_iff_hasTubalLeadingMax`,
  `Papers.arxiv_2104_05329.sDiagonalNegWitness232`:
  direct algebraic characterization of `S(m, n, 2)` and negative-entry rectangular `2 × 3 × 2`
  witness.
* `Papers.arxiv_2104_05329.HasThirdModeSymmetry3`,
  `Papers.arxiv_2104_05329.HasStrongTubalLeadingMax3`,
  `Papers.arxiv_2104_05329.HasStrongFirstSliceDecay3`,
  `Papers.arxiv_2104_05329.hasTubalLeadingMax_of_p3`,
  `Papers.arxiv_2104_05329.hasFirstSliceDecay_of_p3`,
  `Papers.arxiv_2104_05329.isSDiagonal_p3_iff`,
  `Papers.arxiv_2104_05329.sDiagonalNegWitness233`:
  direct algebraic characterization of `S(m, n, 3)`, comparison with the general necessary
  conditions, and negative-entry rectangular `2 × 3 × 3` witness.
* `Papers.arxiv_2104_05329.HasThirdModeSymmetry4`,
  `Papers.arxiv_2104_05329.HasTubalBound4`,
  `Papers.arxiv_2104_05329.HasSliceDecay4`,
  `Papers.arxiv_2104_05329.isSDiagonal_p4_iff`,
  `Papers.arxiv_2104_05329.sDiagonalNegWitness234`,
  `Papers.arxiv_2104_05329.stsvdWitness234`,
  `Papers.arxiv_2104_05329.nonFDiagStsvdWitness234`:
  direct algebraic characterization of `S(m, n, 4)` and joint non-vacuity ST-SVD witnesses on
  rectangular `2 × 3 × 4` tensors.

## Source correspondence

Corresponds to `LLOQnew.tex` (`arXiv:2104.05329v3`), Section 7
("Direct Sufficient and Necessary Conditions In the Cases that `p=2, 3, 4`", lines 473–625):
* Subsection 7.1 (`p = 2`, lines 477–525):
  - `\label{e6.11}`: `HasTubalLeadingMax2`, `hasTubalLeadingMax2_iff_hasTubalLeadingMax`.
  - `\label{e6.12}` (Strong First Frontal Slice Decay Property): `HasStrongFirstSliceDecay2`.
  - Line 495 implication (`(6.11)` and `(6.12)` imply `(4.1)` and `(4.2)`):
    `hasTubalTwoNormDecay_and_hasFirstSliceDecay_of_p2`.
  - Theorem 7.1 (`\label{t7.1}`, lines 501–522): `re_dftDiagEntry_p2_zero`,
    `re_dftDiagEntry_p2_one`, `isSDiagonal_p2_iff`, `isSDiagonal_p2_iff_hasTubalLeadingMax`.
  - Line 524 negative-entry remark: `sDiagonalNegWitness232`, `sDiagonalNegWitness232_properties`.
* Subsection 7.2 (`p = 3`, lines 526–576):
  - `\label{e7.12}`: `HasThirdModeSymmetry3`, `hasThirdModeSymmetry3_iff_hasThirdModeSymmetry`.
  - `\label{e7.13}` (Strong Tubal Leading Entry Maximum Property) and line 540 implication:
    `HasStrongTubalLeadingMax3`, `hasTubalLeadingMax_of_p3`.
  - `\label{e7.14}` (Strong First Frontal Slice Decay Property for `p = 3`) and line 552
    implication: `HasStrongFirstSliceDecay3`, `hasFirstSliceDecay_of_p3`,
    `hasTubalLeadingMax_and_hasFirstSliceDecay_of_p3`.
  - Theorem 7.2 (lines 558–575): `re_dftDiagEntry_p3_zero`, `re_dftDiagEntry_p3_one`,
    `re_dftDiagEntry_p3_two`, `isSDiagonal_p3_iff`, `sDiagonalNegWitness233`.
* Subsection 7.3 (`p = 4`, lines 577–625):
  - `\label{e7.15}`, `\label{e7.17}`: `HasThirdModeSymmetry4`,
    `hasThirdModeSymmetry4_iff_hasThirdModeSymmetry`, `HasTubalBound4`, `HasSliceDecay4`.
  - Theorem 7.3 (lines 599–621): `re_dftDiagEntry_p4_zero`, `re_dftDiagEntry_p4_one`,
    `re_dftDiagEntry_p4_two`, `re_dftDiagEntry_p4_three`, `isSDiagonal_p4_iff`.
  - Rectangular `2 × 3 × 4` ST-SVD witnesses: `sDiagonalNegWitness234`, `stsvdWitness234`,
    `nonFDiagStsvdWitness234`, `joint_nonvacuity_p4_rectangular`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_05329

open scoped BigOperators Matrix

/-! ### Shared private helpers -/

private lemma antitone_fin_of_step {K : ℕ} {f : Fin K → ℝ}
    (hstep : ∀ (i : ℕ) (hi : i + 1 < K), f ⟨i + 1, hi⟩ ≤ f ⟨i, by omega⟩) :
    Antitone f := by
  have haux : ∀ (b a : ℕ) (hb : b < K) (ha : a ≤ b), f ⟨b, hb⟩ ≤ f ⟨a, by omega⟩ := by
    intro b
    induction b with
    | zero =>
      intro a hb ha
      have ha0 : a = 0 := Nat.eq_zero_of_le_zero ha
      subst ha0
      exact le_rfl
    | succ m ih =>
      intro a hb ha
      rcases Nat.of_le_succ ha with ham | rfl
      · exact (hstep m hb).trans (ih a (by omega) ham)
      · exact le_rfl
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab
  exact haux b a hb (Fin.mk_le_mk.mp hab)

private lemma tubalRank_eq_min_of_diagTube_zero_ne_zero {m n p : ℕ} [NeZero p]
    {S : Tensor3 m n p} (hS : IsSDiagonal S) (hne : ∀ i : Fin (min m n), diagTube S i 0 ≠ 0) :
    tubalRank S = min m n := by
  rw [tubalRank_def, hS.kilmerMartin_eq]
  have hfilt :
      (Finset.univ.filter fun i : Fin (min m n) ↦ ∃ k : Fin p, diagTube S i k ≠ 0) =
        Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨0, hne i⟩
  rw [hfilt, Finset.card_univ, Fintype.card_fin]

private lemma fin_sum_univ_two {M : Type*} [AddCommMonoid M] (f : Fin 2 → M) :
    ∑ k : Fin 2, f k = f 0 + f 1 :=
  Fin.sum_univ_two f

private lemma fin_sum_univ_three {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) :
    ∑ k : Fin 3, f k = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

private lemma fin_sum_univ_four {M : Type*} [AddCommMonoid M] (f : Fin 4 → M) :
    ∑ k : Fin 4, f k = f 0 + f 1 + f 2 + f 3 := by
  rw [Fin.sum_univ_succ, fin_sum_univ_three]
  change f 0 + (f 1 + f 2 + f 3) = f 0 + f 1 + f 2 + f 3
  abel


/-! ### 1. The Case `p = 2` -/

/-- For a third-order tensor `S : Tensor3 m n 2`, the `p = 2` tubal leading entry maximum
property asserts `|S(i, i, 1)| ≤ S(i, i, 0)` for every `i : Fin (min m n)`. -/
def HasTubalLeadingMax2 {m n : ℕ} (S : Tensor3 m n 2) : Prop :=
  ∀ i : Fin (min m n), |diagTube S i 1| ≤ diagTube S i 0

/-- Definitional characterization of `HasTubalLeadingMax2`. -/
theorem hasTubalLeadingMax2_def {m n : ℕ} (S : Tensor3 m n 2) :
    HasTubalLeadingMax2 S ↔ ∀ i : Fin (min m n), |diagTube S i 1| ≤ diagTube S i 0 :=
  Iff.rfl

@[simp, grind =]
theorem hasTubalLeadingMax2_iff {m n : ℕ} {S : Tensor3 m n 2} :
    HasTubalLeadingMax2 S ↔ ∀ i : Fin (min m n), |diagTube S i 1| ≤ diagTube S i 0 :=
  Iff.rfl

/-- Under `HasTubalLeadingMax2`, the initial frontal-slice diagonal entries `diagTube S i 0`
are nonnegative. -/
theorem HasTubalLeadingMax2.diagTube_zero_nonneg {m n : ℕ} {S : Tensor3 m n 2}
    (hS : HasTubalLeadingMax2 S) (i : Fin (min m n)) :
    0 ≤ diagTube S i 0 :=
  (abs_nonneg _).trans (hS i)

/-- For `p = 2`, `HasTubalLeadingMax2 S` is equivalent to `HasTubalLeadingMax S`. -/
theorem hasTubalLeadingMax2_iff_hasTubalLeadingMax {m n : ℕ} {S : Tensor3 m n 2} :
    HasTubalLeadingMax2 S ↔ HasTubalLeadingMax S := by
  rw [hasTubalLeadingMax2_def, hasTubalLeadingMax_def]
  constructor
  · intro h i k
    rcases k with ⟨_ | _ | k, hk⟩
    · rw [show (⟨0, hk⟩ : Fin 2) = 0 from rfl, abs_of_nonneg ((abs_nonneg _).trans (h i))]
    · exact h i
    · omega
  · exact fun h i ↦ h i 1

/-- Strong first frontal slice decay property for `p = 2`: consecutive diagonal entries satisfy
`|S(i, i, 1) - S(i + 1, i + 1, 1)| ≤ S(i, i, 0) - S(i + 1, i + 1, 0)`. -/
def HasStrongFirstSliceDecay2 {m n : ℕ} (S : Tensor3 m n 2) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < min m n),
    |diagTube S ⟨i, by omega⟩ 1 - diagTube S ⟨i + 1, hi⟩ 1| ≤
      diagTube S ⟨i, by omega⟩ 0 - diagTube S ⟨i + 1, hi⟩ 0

/-- Definitional characterization of `HasStrongFirstSliceDecay2`. -/
theorem hasStrongFirstSliceDecay2_def {m n : ℕ} (S : Tensor3 m n 2) :
    HasStrongFirstSliceDecay2 S ↔
      ∀ (i : ℕ) (hi : i + 1 < min m n),
        |diagTube S ⟨i, by omega⟩ 1 - diagTube S ⟨i + 1, hi⟩ 1| ≤
          diagTube S ⟨i, by omega⟩ 0 - diagTube S ⟨i + 1, hi⟩ 0 :=
  Iff.rfl

@[simp, grind =]
theorem hasStrongFirstSliceDecay2_iff {m n : ℕ} {S : Tensor3 m n 2} :
    HasStrongFirstSliceDecay2 S ↔
      ∀ (i : ℕ) (hi : i + 1 < min m n),
        |diagTube S ⟨i, by omega⟩ 1 - diagTube S ⟨i + 1, hi⟩ 1| ≤
          diagTube S ⟨i, by omega⟩ 0 - diagTube S ⟨i + 1, hi⟩ 0 :=
  Iff.rfl

/-- For `p = 2`, `HasTubalLeadingMax2` and `HasStrongFirstSliceDecay2` imply
`HasFirstSliceDecay`. -/
theorem hasFirstSliceDecay_of_p2 {m n : ℕ} {S : Tensor3 m n 2}
    (h11 : HasTubalLeadingMax2 S) (h12 : HasStrongFirstSliceDecay2 S) :
    HasFirstSliceDecay S := by
  rw [hasFirstSliceDecay_def]
  refine ⟨fun i ↦ h11.diagTube_zero_nonneg i, antitone_fin_of_step fun i hi ↦ ?_⟩
  have hstep := (abs_nonneg _).trans (h12 i hi)
  linarith

/-- For `p = 2`, `HasTubalLeadingMax2` and `HasStrongFirstSliceDecay2` imply
`HasTubalTwoNormDecay`. -/
theorem hasTubalTwoNormDecay_of_p2 {m n : ℕ} {S : Tensor3 m n 2}
    (h11 : HasTubalLeadingMax2 S) (h12 : HasStrongFirstSliceDecay2 S) :
    HasTubalTwoNormDecay S := by
  rw [hasTubalTwoNormDecay_def]
  refine antitone_fin_of_step fun i hi ↦ ?_
  rw [fin_sum_univ_two, fin_sum_univ_two]
  have ha := abs_le.mp (h11 ⟨i, by omega⟩)
  have hb := abs_le.mp (h11 ⟨i + 1, hi⟩)
  have hd := abs_le.mp (h12 i hi)
  have hsq1 :
      (diagTube S ⟨i + 1, hi⟩ 0 + diagTube S ⟨i + 1, hi⟩ 1) ^ 2 ≤
        (diagTube S ⟨i, by omega⟩ 0 + diagTube S ⟨i, by omega⟩ 1) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hsq2 :
      (diagTube S ⟨i + 1, hi⟩ 0 - diagTube S ⟨i + 1, hi⟩ 1) ^ 2 ≤
        (diagTube S ⟨i, by omega⟩ 0 - diagTube S ⟨i, by omega⟩ 1) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  linarith

/-- For `p = 2`, `HasTubalLeadingMax2` and `HasStrongFirstSliceDecay2` imply both
`HasTubalTwoNormDecay` and `HasFirstSliceDecay`. -/
theorem hasTubalTwoNormDecay_and_hasFirstSliceDecay_of_p2 {m n : ℕ} {S : Tensor3 m n 2}
    (h11 : HasTubalLeadingMax2 S) (h12 : HasStrongFirstSliceDecay2 S) :
    HasTubalTwoNormDecay S ∧ HasFirstSliceDecay S :=
  ⟨hasTubalTwoNormDecay_of_p2 h11 h12, hasFirstSliceDecay_of_p2 h11 h12⟩

/-- Complex-valued `k = 0` Fourier diagonal entry for `p = 2`: `Δ_{ii}^{(0)} = S_0 + S_1`. -/
theorem dftDiagEntry_p2_zero {m n : ℕ} (S : Tensor3 m n 2) (i : Fin (min m n)) :
    dftDiagEntry S i 0 = ((diagTube S i 0 + diagTube S i 1 : ℝ) : ℂ) := by
  rw [dftDiagEntry_def, fin_sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, mul_zero, pow_zero, one_mul, Complex.ofReal_add]

/-- Real-part `k = 0` Fourier diagonal formula for `p = 2`. -/
theorem re_dftDiagEntry_p2_zero {m n : ℕ} (S : Tensor3 m n 2) (i : Fin (min m n)) :
    (dftDiagEntry S i 0).re = diagTube S i 0 + diagTube S i 1 := by
  rw [dftDiagEntry_p2_zero, Complex.ofReal_re]

/-- Complex-valued `k = 1` Fourier diagonal entry for `p = 2`: `Δ_{ii}^{(1)} = S_0 - S_1`. -/
theorem dftDiagEntry_p2_one {m n : ℕ} (S : Tensor3 m n 2) (i : Fin (min m n)) :
    dftDiagEntry S i 1 = ((diagTube S i 0 - diagTube S i 1 : ℝ) : ℂ) := by
  rw [dftDiagEntry_def, fin_sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, zero_mul, one_mul, pow_zero, pow_one, omegaRoot_two,
    Complex.ofReal_sub]
  ring

/-- Real-part `k = 1` Fourier diagonal formula for `p = 2`. -/
theorem re_dftDiagEntry_p2_one {m n : ℕ} (S : Tensor3 m n 2) (i : Fin (min m n)) :
    (dftDiagEntry S i 1).re = diagTube S i 0 - diagTube S i 1 := by
  rw [dftDiagEntry_p2_one, Complex.ofReal_re]

/-- Direct algebraic characterization of s-diagonal tensors for `p = 2`: an f-diagonal tensor
`S : Tensor3 m n 2` is s-diagonal if and only if it satisfies `HasTubalLeadingMax2` and
`HasStrongFirstSliceDecay2`. -/
theorem isSDiagonal_p2_iff {m n : ℕ} {S : Tensor3 m n 2} (hF : IsFDiagonal S) :
    IsSDiagonal S ↔ HasTubalLeadingMax2 S ∧ HasStrongFirstSliceDecay2 S := by
  rw [isSDiagonal_iff_symm_and_re_dftDiagEntry hF]
  constructor
  · rintro ⟨_, hnonneg, hstep⟩
    refine ⟨fun i ↦ abs_le.mpr ⟨?_, ?_⟩, fun i hi ↦ abs_le.mpr ⟨?_, ?_⟩⟩
    · have h0 := hnonneg i 0; rw [re_dftDiagEntry_p2_zero] at h0; linarith
    · have h1 := hnonneg i 1; rw [re_dftDiagEntry_p2_one] at h1; linarith
    · have h0 := hstep i hi 0
      rw [re_dftDiagEntry_p2_zero, re_dftDiagEntry_p2_zero] at h0; linarith
    · have h1 := hstep i hi 1
      rw [re_dftDiagEntry_p2_one, re_dftDiagEntry_p2_one] at h1; linarith
  · rintro ⟨h11, h12⟩
    refine ⟨hasThirdModeSymmetry_two S, fun i k ↦ ?_, fun i hi k ↦ ?_⟩
    · have ha := abs_le.mp (h11 i)
      rcases k with ⟨_ | _ | k, hk⟩
      · rw [show (⟨0, hk⟩ : Fin 2) = 0 from rfl, re_dftDiagEntry_p2_zero]; linarith
      · rw [show (⟨1, hk⟩ : Fin 2) = 1 from rfl, re_dftDiagEntry_p2_one]; linarith
      · omega
    · have hd := abs_le.mp (h12 i hi)
      rcases k with ⟨_ | _ | k, hk⟩
      · rw [show (⟨0, hk⟩ : Fin 2) = 0 from rfl, re_dftDiagEntry_p2_zero,
          re_dftDiagEntry_p2_zero]; linarith
      · rw [show (⟨1, hk⟩ : Fin 2) = 1 from rfl, re_dftDiagEntry_p2_one,
          re_dftDiagEntry_p2_one]; linarith
      · omega

/-- Equivalent formulation of the `p = 2` characterization using `HasTubalLeadingMax S`. -/
theorem isSDiagonal_p2_iff_hasTubalLeadingMax {m n : ℕ} {S : Tensor3 m n 2} (hF : IsFDiagonal S) :
    IsSDiagonal S ↔ HasTubalLeadingMax S ∧ HasStrongFirstSliceDecay2 S := by
  rw [isSDiagonal_p2_iff hF, hasTubalLeadingMax2_iff_hasTubalLeadingMax]

/-- Explicit `2 × 3 × 2` f-diagonal tensor with tube `0 = (4, -3)` and tube `1 = (1, 0)`,
witnessing that s-diagonal tensors need not be entrywise nonnegative. -/
def sDiagonalNegWitness232 : Tensor3 2 3 2 :=
  ofDiagTube fun i k ↦
    match (i : ℕ), (k : ℕ) with
    | 0, 0 => 4
    | 0, 1 => -3
    | 1, 0 => 1
    | _, _ => 0

/-- Definitional expansion of `sDiagonalNegWitness232`. -/
theorem sDiagonalNegWitness232_def :
    sDiagonalNegWitness232 =
      ofDiagTube fun i k ↦
        match (i : ℕ), (k : ℕ) with
        | 0, 0 => 4
        | 0, 1 => -3
        | 1, 0 => 1
        | _, _ => 0 := rfl

/-- Diagonal-tube evaluation for `sDiagonalNegWitness232`. -/
theorem diagTube_sDiagonalNegWitness232 (i : Fin (min 2 3)) (k : Fin 2) :
    diagTube sDiagonalNegWitness232 i k =
      match (i : ℕ), (k : ℕ) with
      | 0, 0 => 4
      | 0, 1 => -3
      | 1, 0 => 1
      | _, _ => 0 :=
  diagTube_ofDiagTube _ i k

@[simp] theorem sDiagonalNegWitness232_000 : sDiagonalNegWitness232 0 0 0 = 4 := by
  rw [sDiagonalNegWitness232_def, ofDiagTube_apply, Matrix.rectDiagMatrix_apply]; simp

@[simp] theorem sDiagonalNegWitness232_001 : sDiagonalNegWitness232 0 0 1 = -3 := by
  rw [sDiagonalNegWitness232_def, ofDiagTube_apply, Matrix.rectDiagMatrix_apply]; simp

@[simp] theorem sDiagonalNegWitness232_110 : sDiagonalNegWitness232 1 1 0 = 1 := by
  rw [sDiagonalNegWitness232_def, ofDiagTube_apply, Matrix.rectDiagMatrix_apply]; simp

@[simp] theorem sDiagonalNegWitness232_111 : sDiagonalNegWitness232 1 1 1 = 0 := by
  rw [sDiagonalNegWitness232_def, ofDiagTube_apply, Matrix.rectDiagMatrix_apply]; simp

/-- `sDiagonalNegWitness232` is f-diagonal. -/
theorem isFDiagonal_sDiagonalNegWitness232 : IsFDiagonal sDiagonalNegWitness232 :=
  isFDiagonal_ofDiagTube _

/-- `sDiagonalNegWitness232` satisfies `HasTubalLeadingMax2`. -/
theorem hasTubalLeadingMax2_sDiagonalNegWitness232 :
    HasTubalLeadingMax2 sDiagonalNegWitness232 := by
  rw [hasTubalLeadingMax2_def]
  intro i
  rw [diagTube_sDiagonalNegWitness232, diagTube_sDiagonalNegWitness232]
  rcases i with ⟨_ | _ | ni, hi⟩ <;> dsimp only <;> first | omega | norm_num

/-- `sDiagonalNegWitness232` satisfies `HasStrongFirstSliceDecay2`. -/
theorem hasStrongFirstSliceDecay2_sDiagonalNegWitness232 :
    HasStrongFirstSliceDecay2 sDiagonalNegWitness232 := by
  rw [hasStrongFirstSliceDecay2_def]
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [diagTube_sDiagonalNegWitness232]
  norm_num

/-- `sDiagonalNegWitness232` is s-diagonal. -/
theorem isSDiagonal_sDiagonalNegWitness232 : IsSDiagonal sDiagonalNegWitness232 :=
  (isSDiagonal_p2_iff isFDiagonal_sDiagonalNegWitness232).mpr
    ⟨hasTubalLeadingMax2_sDiagonalNegWitness232, hasStrongFirstSliceDecay2_sDiagonalNegWitness232⟩

/-- `sDiagonalNegWitness232` has full tubal rank `2`. -/
theorem tubalRank_sDiagonalNegWitness232 : tubalRank sDiagonalNegWitness232 = 2 := by
  refine tubalRank_eq_min_of_diagTube_zero_ne_zero isSDiagonal_sDiagonalNegWitness232 fun i ↦ ?_
  rw [diagTube_sDiagonalNegWitness232]
  rcases i with ⟨_ | _ | ni, hi⟩ <;> dsimp only <;> first | omega | norm_num

/-- Summary witness for `p = 2`: `sDiagonalNegWitness232` is s-diagonal, has a strictly negative
entry, and has tubal rank `2`. -/
theorem sDiagonalNegWitness232_properties :
    IsSDiagonal sDiagonalNegWitness232 ∧ sDiagonalNegWitness232 0 0 1 < 0 ∧
      tubalRank sDiagonalNegWitness232 = 2 :=
  ⟨isSDiagonal_sDiagonalNegWitness232, by norm_num, tubalRank_sDiagonalNegWitness232⟩

/-! ### 2. The Case `p = 3` -/

/-- Third mode symmetry property for `p = 3`: `S(i, i, 1) = S(i, i, 2)` for every
`i : Fin (min m n)`. -/
def HasThirdModeSymmetry3 {m n : ℕ} (S : Tensor3 m n 3) : Prop :=
  ∀ i : Fin (min m n), diagTube S i 1 = diagTube S i 2

/-- Definitional characterization of `HasThirdModeSymmetry3`. -/
theorem hasThirdModeSymmetry3_def {m n : ℕ} (S : Tensor3 m n 3) :
    HasThirdModeSymmetry3 S ↔ ∀ i : Fin (min m n), diagTube S i 1 = diagTube S i 2 :=
  Iff.rfl

@[simp, grind =]
theorem hasThirdModeSymmetry3_iff {m n : ℕ} {S : Tensor3 m n 3} :
    HasThirdModeSymmetry3 S ↔ ∀ i : Fin (min m n), diagTube S i 1 = diagTube S i 2 :=
  Iff.rfl

/-- For `p = 3`, `HasThirdModeSymmetry3 S` is equivalent to `HasThirdModeSymmetry S`. -/
theorem hasThirdModeSymmetry3_iff_hasThirdModeSymmetry {m n : ℕ} {S : Tensor3 m n 3} :
    HasThirdModeSymmetry3 S ↔ HasThirdModeSymmetry S := by
  rw [hasThirdModeSymmetry3_def, hasThirdModeSymmetry_def]
  constructor
  · intro h i k hk₁ hk₂
    have hk_eq : k = 1 := by omega
    subst hk_eq
    exact h i
  · exact fun h i ↦ h i 1 le_rfl le_rfl

/-- Strong tubal leading entry maximum property for `p = 3`:
`max (-2 * S(i, i, 1)) (S(i, i, 1)) ≤ S(i, i, 0)` for every `i : Fin (min m n)`. -/
def HasStrongTubalLeadingMax3 {m n : ℕ} (S : Tensor3 m n 3) : Prop :=
  ∀ i : Fin (min m n), max (-2 * diagTube S i 1) (diagTube S i 1) ≤ diagTube S i 0

/-- Definitional characterization of `HasStrongTubalLeadingMax3`. -/
theorem hasStrongTubalLeadingMax3_def {m n : ℕ} (S : Tensor3 m n 3) :
    HasStrongTubalLeadingMax3 S ↔
      ∀ i : Fin (min m n), max (-2 * diagTube S i 1) (diagTube S i 1) ≤ diagTube S i 0 :=
  Iff.rfl

@[simp, grind =]
theorem hasStrongTubalLeadingMax3_iff {m n : ℕ} {S : Tensor3 m n 3} :
    HasStrongTubalLeadingMax3 S ↔
      ∀ i : Fin (min m n), max (-2 * diagTube S i 1) (diagTube S i 1) ≤ diagTube S i 0 :=
  Iff.rfl

/-- Strong first frontal slice decay property for `p = 3`:
`max (-2 * (S(i, i, 1) - S(i + 1, i + 1, 1))) (S(i, i, 1) - S(i + 1, i + 1, 1)) ≤
S(i, i, 0) - S(i + 1, i + 1, 0)` for consecutive diagonal tubes. -/
def HasStrongFirstSliceDecay3 {m n : ℕ} (S : Tensor3 m n 3) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < min m n),
    max (-2 * (diagTube S ⟨i, by omega⟩ 1 - diagTube S ⟨i + 1, hi⟩ 1))
        (diagTube S ⟨i, by omega⟩ 1 - diagTube S ⟨i + 1, hi⟩ 1) ≤
      diagTube S ⟨i, by omega⟩ 0 - diagTube S ⟨i + 1, hi⟩ 0

/-- Definitional characterization of `HasStrongFirstSliceDecay3`. -/
theorem hasStrongFirstSliceDecay3_def {m n : ℕ} (S : Tensor3 m n 3) :
    HasStrongFirstSliceDecay3 S ↔
      ∀ (i : ℕ) (hi : i + 1 < min m n),
        max (-2 * (diagTube S ⟨i, by omega⟩ 1 - diagTube S ⟨i + 1, hi⟩ 1))
            (diagTube S ⟨i, by omega⟩ 1 - diagTube S ⟨i + 1, hi⟩ 1) ≤
          diagTube S ⟨i, by omega⟩ 0 - diagTube S ⟨i + 1, hi⟩ 0 :=
  Iff.rfl

@[simp, grind =]
theorem hasStrongFirstSliceDecay3_iff {m n : ℕ} {S : Tensor3 m n 3} :
    HasStrongFirstSliceDecay3 S ↔
      ∀ (i : ℕ) (hi : i + 1 < min m n),
        max (-2 * (diagTube S ⟨i, by omega⟩ 1 - diagTube S ⟨i + 1, hi⟩ 1))
            (diagTube S ⟨i, by omega⟩ 1 - diagTube S ⟨i + 1, hi⟩ 1) ≤
          diagTube S ⟨i, by omega⟩ 0 - diagTube S ⟨i + 1, hi⟩ 0 :=
  Iff.rfl

private lemma abs_le_max_neg_two_mul {x y : ℝ} (h : max (-2 * x) x ≤ y) : |x| ≤ y := by
  have h1 : -2 * x ≤ y := (le_max_left _ _).trans h
  have h2 : x ≤ y := (le_max_right _ _).trans h
  exact abs_le.mpr ⟨by linarith, h2⟩

private lemma nonneg_of_max_neg_two_mul_le {x y : ℝ} (h : max (-2 * x) x ≤ y) : 0 ≤ y := by
  have h1 : -2 * x ≤ y := (le_max_left _ _).trans h
  have h2 : x ≤ y := (le_max_right _ _).trans h
  linarith

/-- Under `HasThirdModeSymmetry3`, the strong tubal leading entry maximum property
`HasStrongTubalLeadingMax3` implies `HasTubalLeadingMax`. -/
theorem hasTubalLeadingMax_of_p3 {m n : ℕ} {S : Tensor3 m n 3}
    (hSymm : HasThirdModeSymmetry3 S) (h13 : HasStrongTubalLeadingMax3 S) :
    HasTubalLeadingMax S := by
  rw [hasTubalLeadingMax_def]
  intro i k
  have h1 : |diagTube S i 1| ≤ diagTube S i 0 := abs_le_max_neg_two_mul (h13 i)
  rcases k with ⟨_ | _ | _ | k, hk⟩
  · rw [show (⟨0, hk⟩ : Fin 3) = 0 from rfl,
      abs_of_nonneg (nonneg_of_max_neg_two_mul_le (h13 i))]
  · exact h1
  · rw [show (⟨2, hk⟩ : Fin 3) = 2 from rfl, ← hSymm i]
    exact h1
  · omega

/-- For `p = 3`, `HasStrongTubalLeadingMax3` and `HasStrongFirstSliceDecay3` imply
`HasFirstSliceDecay`. -/
theorem hasFirstSliceDecay_of_p3 {m n : ℕ} {S : Tensor3 m n 3}
    (h13 : HasStrongTubalLeadingMax3 S) (h14 : HasStrongFirstSliceDecay3 S) :
    HasFirstSliceDecay S := by
  rw [hasFirstSliceDecay_def]
  refine ⟨fun i ↦ nonneg_of_max_neg_two_mul_le (h13 i), antitone_fin_of_step fun i hi ↦ ?_⟩
  have hstep := nonneg_of_max_neg_two_mul_le (h14 i hi)
  linarith

/-- Under `HasThirdModeSymmetry3`, `HasStrongTubalLeadingMax3` and `HasStrongFirstSliceDecay3`
imply both `HasTubalLeadingMax` and `HasFirstSliceDecay`. -/
theorem hasTubalLeadingMax_and_hasFirstSliceDecay_of_p3 {m n : ℕ} {S : Tensor3 m n 3}
    (hSymm : HasThirdModeSymmetry3 S) (h13 : HasStrongTubalLeadingMax3 S)
    (h14 : HasStrongFirstSliceDecay3 S) :
    HasTubalLeadingMax S ∧ HasFirstSliceDecay S :=
  ⟨hasTubalLeadingMax_of_p3 hSymm h13, hasFirstSliceDecay_of_p3 h13 h14⟩

/-- Complex-valued `k = 0` Fourier diagonal entry for `p = 3` under `HasThirdModeSymmetry3`:
`Δ_{ii}^{(0)} = S_0 + 2 S_1`. -/
theorem dftDiagEntry_p3_zero {m n : ℕ} {S : Tensor3 m n 3} (hSymm : HasThirdModeSymmetry3 S)
    (i : Fin (min m n)) :
    dftDiagEntry S i 0 = ((diagTube S i 0 + 2 * diagTube S i 1 : ℝ) : ℂ) := by
  rw [dftDiagEntry_def, fin_sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, pow_zero, one_mul, hSymm i,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- Real-part `k = 0` Fourier diagonal formula for `p = 3` under `HasThirdModeSymmetry3`. -/
theorem re_dftDiagEntry_p3_zero {m n : ℕ} {S : Tensor3 m n 3} (hSymm : HasThirdModeSymmetry3 S)
    (i : Fin (min m n)) :
    (dftDiagEntry S i 0).re = diagTube S i 0 + 2 * diagTube S i 1 := by
  rw [dftDiagEntry_p3_zero hSymm, Complex.ofReal_re]

/-- Complex-valued `k = 1` Fourier diagonal entry for `p = 3` under `HasThirdModeSymmetry3`:
`Δ_{ii}^{(1)} = S_0 - S_1`. -/
theorem dftDiagEntry_p3_one {m n : ℕ} {S : Tensor3 m n 3} (hSymm : HasThirdModeSymmetry3 S)
    (i : Fin (min m n)) :
    dftDiagEntry S i 1 = ((diagTube S i 0 - diagTube S i 1 : ℝ) : ℂ) := by
  rw [dftDiagEntry_def, fin_sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, one_mul, mul_one, pow_zero, pow_one, hSymm i]
  have hsum : omegaRoot 3 * (diagTube S i 2 : ℂ) + omegaRoot 3 ^ 2 * (diagTube S i 2 : ℂ) =
      -(diagTube S i 2 : ℂ) := by
    rw [← add_mul, omegaRoot_three_add_sq]; ring
  rw [add_assoc, hsum, Complex.ofReal_sub, sub_eq_add_neg]

/-- Real-part `k = 1` Fourier diagonal formula for `p = 3` under `HasThirdModeSymmetry3`. -/
theorem re_dftDiagEntry_p3_one {m n : ℕ} {S : Tensor3 m n 3} (hSymm : HasThirdModeSymmetry3 S)
    (i : Fin (min m n)) :
    (dftDiagEntry S i 1).re = diagTube S i 0 - diagTube S i 1 := by
  rw [dftDiagEntry_p3_one hSymm, Complex.ofReal_re]

/-- Complex-valued `k = 2` Fourier diagonal entry for `p = 3` under `HasThirdModeSymmetry3`:
`Δ_{ii}^{(2)} = S_0 - S_1`. -/
theorem dftDiagEntry_p3_two {m n : ℕ} {S : Tensor3 m n 3} (hSymm : HasThirdModeSymmetry3 S)
    (i : Fin (min m n)) :
    dftDiagEntry S i 2 = ((diagTube S i 0 - diagTube S i 1 : ℝ) : ℂ) := by
  rw [dftDiagEntry_def, fin_sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, one_mul, pow_zero, hSymm i]
  have hpow4 : omegaRoot 3 ^ (2 * 2) = omegaRoot 3 := by
    rw [← omegaRoot_pow_mod (p := 3) (2 * 2)]
    norm_num
  have hsum : omegaRoot 3 ^ 2 * (diagTube S i 2 : ℂ) + omegaRoot 3 * (diagTube S i 2 : ℂ) =
      -(diagTube S i 2 : ℂ) := by
    rw [← add_mul, add_comm (omegaRoot 3 ^ 2), omegaRoot_three_add_sq]; ring
  rw [hpow4, add_assoc, hsum, Complex.ofReal_sub, sub_eq_add_neg]

/-- Real-part `k = 2` Fourier diagonal formula for `p = 3` under `HasThirdModeSymmetry3`. -/
theorem re_dftDiagEntry_p3_two {m n : ℕ} {S : Tensor3 m n 3} (hSymm : HasThirdModeSymmetry3 S)
    (i : Fin (min m n)) :
    (dftDiagEntry S i 2).re = diagTube S i 0 - diagTube S i 1 := by
  rw [dftDiagEntry_p3_two hSymm, Complex.ofReal_re]

/-- Direct algebraic characterization of s-diagonal tensors for `p = 3`: an f-diagonal tensor
`S : Tensor3 m n 3` is s-diagonal if and only if it satisfies `HasThirdModeSymmetry3`,
`HasStrongTubalLeadingMax3`, and `HasStrongFirstSliceDecay3`. -/
theorem isSDiagonal_p3_iff {m n : ℕ} {S : Tensor3 m n 3} (hF : IsFDiagonal S) :
    IsSDiagonal S ↔
      HasThirdModeSymmetry3 S ∧ HasStrongTubalLeadingMax3 S ∧ HasStrongFirstSliceDecay3 S := by
  rw [isSDiagonal_iff_symm_and_re_dftDiagEntry hF, ← hasThirdModeSymmetry3_iff_hasThirdModeSymmetry]
  constructor
  · rintro ⟨hSymm, hnonneg, hstep⟩
    refine ⟨hSymm, fun i ↦ max_le_iff.mpr ⟨?_, ?_⟩, fun i hi ↦ max_le_iff.mpr ⟨?_, ?_⟩⟩
    · have h0 := hnonneg i 0; rw [re_dftDiagEntry_p3_zero hSymm] at h0; linarith
    · have h1 := hnonneg i 1; rw [re_dftDiagEntry_p3_one hSymm] at h1; linarith
    · have h0 := hstep i hi 0
      rw [re_dftDiagEntry_p3_zero hSymm, re_dftDiagEntry_p3_zero hSymm] at h0; linarith
    · have h1 := hstep i hi 1
      rw [re_dftDiagEntry_p3_one hSymm, re_dftDiagEntry_p3_one hSymm] at h1; linarith
  · rintro ⟨hSymm, h13, h14⟩
    refine ⟨hSymm, fun i k ↦ ?_, fun i hi k ↦ ?_⟩
    · obtain ⟨hk0, hk1⟩ := max_le_iff.mp (h13 i)
      rcases k with ⟨_ | _ | _ | k, hk⟩
      · rw [show (⟨0, hk⟩ : Fin 3) = 0 from rfl, re_dftDiagEntry_p3_zero hSymm]; linarith
      · rw [show (⟨1, hk⟩ : Fin 3) = 1 from rfl, re_dftDiagEntry_p3_one hSymm]; linarith
      · rw [show (⟨2, hk⟩ : Fin 3) = 2 from rfl, re_dftDiagEntry_p3_two hSymm]; linarith
      · omega
    · obtain ⟨hd0, hd1⟩ := max_le_iff.mp (h14 i hi)
      rcases k with ⟨_ | _ | _ | k, hk⟩
      · rw [show (⟨0, hk⟩ : Fin 3) = 0 from rfl, re_dftDiagEntry_p3_zero hSymm,
          re_dftDiagEntry_p3_zero hSymm]; linarith
      · rw [show (⟨1, hk⟩ : Fin 3) = 1 from rfl, re_dftDiagEntry_p3_one hSymm,
          re_dftDiagEntry_p3_one hSymm]; linarith
      · rw [show (⟨2, hk⟩ : Fin 3) = 2 from rfl, re_dftDiagEntry_p3_two hSymm,
          re_dftDiagEntry_p3_two hSymm]; linarith
      · omega

/-- Explicit `2 × 3 × 3` f-diagonal tensor with tube `0 = (6, -2, -2)` and tube `1 = (3, -1, -1)`,
witnessing an s-diagonal rectangular tensor with negative diagonal-tube entries for `p = 3`. -/
def sDiagonalNegWitness233 : Tensor3 2 3 3 :=
  ofDiagTube fun i k ↦
    match (i : ℕ), (k : ℕ) with
    | 0, 0 => 6
    | 0, 1 => -2
    | 0, 2 => -2
    | 1, 0 => 3
    | 1, 1 => -1
    | 1, 2 => -1
    | _, _ => 0

/-- Definitional expansion of `sDiagonalNegWitness233`. -/
theorem sDiagonalNegWitness233_def :
    sDiagonalNegWitness233 =
      ofDiagTube fun i k ↦
        match (i : ℕ), (k : ℕ) with
        | 0, 0 => 6
        | 0, 1 => -2
        | 0, 2 => -2
        | 1, 0 => 3
        | 1, 1 => -1
        | 1, 2 => -1
        | _, _ => 0 := rfl

/-- Diagonal-tube evaluation for `sDiagonalNegWitness233`. -/
theorem diagTube_sDiagonalNegWitness233 (i : Fin (min 2 3)) (k : Fin 3) :
    diagTube sDiagonalNegWitness233 i k =
      match (i : ℕ), (k : ℕ) with
      | 0, 0 => 6
      | 0, 1 => -2
      | 0, 2 => -2
      | 1, 0 => 3
      | 1, 1 => -1
      | 1, 2 => -1
      | _, _ => 0 :=
  diagTube_ofDiagTube _ i k

@[simp] theorem sDiagonalNegWitness233_000 : sDiagonalNegWitness233 0 0 0 = 6 := by
  rw [sDiagonalNegWitness233_def, ofDiagTube_apply, Matrix.rectDiagMatrix_apply]; simp

@[simp] theorem sDiagonalNegWitness233_001 : sDiagonalNegWitness233 0 0 1 = -2 := by
  rw [sDiagonalNegWitness233_def, ofDiagTube_apply, Matrix.rectDiagMatrix_apply]; simp

@[simp] theorem sDiagonalNegWitness233_002 : sDiagonalNegWitness233 0 0 2 = -2 := by
  rw [sDiagonalNegWitness233_def, ofDiagTube_apply, Matrix.rectDiagMatrix_apply]; simp

@[simp] theorem sDiagonalNegWitness233_110 : sDiagonalNegWitness233 1 1 0 = 3 := by
  rw [sDiagonalNegWitness233_def, ofDiagTube_apply, Matrix.rectDiagMatrix_apply]; simp

@[simp] theorem sDiagonalNegWitness233_111 : sDiagonalNegWitness233 1 1 1 = -1 := by
  rw [sDiagonalNegWitness233_def, ofDiagTube_apply, Matrix.rectDiagMatrix_apply]; simp

@[simp] theorem sDiagonalNegWitness233_112 : sDiagonalNegWitness233 1 1 2 = -1 := by
  rw [sDiagonalNegWitness233_def, ofDiagTube_apply, Matrix.rectDiagMatrix_apply]; simp

/-- `sDiagonalNegWitness233` is f-diagonal. -/
theorem isFDiagonal_sDiagonalNegWitness233 : IsFDiagonal sDiagonalNegWitness233 :=
  isFDiagonal_ofDiagTube _

/-- `sDiagonalNegWitness233` satisfies `HasThirdModeSymmetry3`. -/
theorem hasThirdModeSymmetry3_sDiagonalNegWitness233 :
    HasThirdModeSymmetry3 sDiagonalNegWitness233 := by
  rw [hasThirdModeSymmetry3_def]
  intro i
  rw [diagTube_sDiagonalNegWitness233, diagTube_sDiagonalNegWitness233]
  rcases i with ⟨_ | _ | ni, hi⟩ <;> dsimp only <;> first | omega | rfl

/-- `sDiagonalNegWitness233` satisfies `HasStrongTubalLeadingMax3`. -/
theorem hasStrongTubalLeadingMax3_sDiagonalNegWitness233 :
    HasStrongTubalLeadingMax3 sDiagonalNegWitness233 := by
  rw [hasStrongTubalLeadingMax3_def]
  intro i
  rw [diagTube_sDiagonalNegWitness233, diagTube_sDiagonalNegWitness233]
  rcases i with ⟨_ | _ | ni, hi⟩ <;> dsimp only <;> first | omega | norm_num

/-- `sDiagonalNegWitness233` satisfies `HasStrongFirstSliceDecay3`. -/
theorem hasStrongFirstSliceDecay3_sDiagonalNegWitness233 :
    HasStrongFirstSliceDecay3 sDiagonalNegWitness233 := by
  rw [hasStrongFirstSliceDecay3_def]
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [diagTube_sDiagonalNegWitness233]
  norm_num

/-- `sDiagonalNegWitness233` is s-diagonal. -/
theorem isSDiagonal_sDiagonalNegWitness233 : IsSDiagonal sDiagonalNegWitness233 :=
  (isSDiagonal_p3_iff isFDiagonal_sDiagonalNegWitness233).mpr
    ⟨hasThirdModeSymmetry3_sDiagonalNegWitness233,
      hasStrongTubalLeadingMax3_sDiagonalNegWitness233,
      hasStrongFirstSliceDecay3_sDiagonalNegWitness233⟩

/-- `sDiagonalNegWitness233` has full tubal rank `2`. -/
theorem tubalRank_sDiagonalNegWitness233 : tubalRank sDiagonalNegWitness233 = 2 := by
  refine tubalRank_eq_min_of_diagTube_zero_ne_zero isSDiagonal_sDiagonalNegWitness233 fun i ↦ ?_
  rw [diagTube_sDiagonalNegWitness233]
  rcases i with ⟨_ | _ | ni, hi⟩ <;> dsimp only <;> first | omega | norm_num

/-- Summary witness for `p = 3`: `sDiagonalNegWitness233` is s-diagonal, has a strictly negative
entry, and has tubal rank `2`. -/
theorem sDiagonalNegWitness233_properties :
    IsSDiagonal sDiagonalNegWitness233 ∧ sDiagonalNegWitness233 0 0 1 < 0 ∧
      tubalRank sDiagonalNegWitness233 = 2 :=
  ⟨isSDiagonal_sDiagonalNegWitness233, by norm_num, tubalRank_sDiagonalNegWitness233⟩

/-! ### 3. The Case `p = 4` -/

/-- Third mode symmetry property for `p = 4`: `S(i, i, 1) = S(i, i, 3)` for every
`i : Fin (min m n)`. -/
def HasThirdModeSymmetry4 {m n : ℕ} (S : Tensor3 m n 4) : Prop :=
  ∀ i : Fin (min m n), diagTube S i 1 = diagTube S i 3

/-- Definitional characterization of `HasThirdModeSymmetry4`. -/
theorem hasThirdModeSymmetry4_def {m n : ℕ} (S : Tensor3 m n 4) :
    HasThirdModeSymmetry4 S ↔ ∀ i : Fin (min m n), diagTube S i 1 = diagTube S i 3 :=
  Iff.rfl

@[simp, grind =]
theorem hasThirdModeSymmetry4_iff {m n : ℕ} {S : Tensor3 m n 4} :
    HasThirdModeSymmetry4 S ↔ ∀ i : Fin (min m n), diagTube S i 1 = diagTube S i 3 :=
  Iff.rfl

/-- For `p = 4`, `HasThirdModeSymmetry4 S` is equivalent to `HasThirdModeSymmetry S`. -/
theorem hasThirdModeSymmetry4_iff_hasThirdModeSymmetry {m n : ℕ} {S : Tensor3 m n 4} :
    HasThirdModeSymmetry4 S ↔ HasThirdModeSymmetry S := by
  rw [hasThirdModeSymmetry4_def, hasThirdModeSymmetry_def]
  constructor
  · intro h i k hk₁ hk₂
    have hk_eq : k = 1 := by omega
    subst hk_eq
    exact h i
  · exact fun h i ↦ h i 1 le_rfl le_rfl

/-- Entrywise tubal inequality for `p = 4`:
`max (2 * |S(i, i, 1)|) (2 * S(i, i, 2)) ≤ S(i, i, 0) + S(i, i, 2)` for every
`i : Fin (min m n)`. -/
def HasTubalBound4 {m n : ℕ} (S : Tensor3 m n 4) : Prop :=
  ∀ i : Fin (min m n),
    max (2 * |diagTube S i 1|) (2 * diagTube S i 2) ≤ diagTube S i 0 + diagTube S i 2

/-- Definitional characterization of `HasTubalBound4`. -/
theorem hasTubalBound4_def {m n : ℕ} (S : Tensor3 m n 4) :
    HasTubalBound4 S ↔
      ∀ i : Fin (min m n),
        max (2 * |diagTube S i 1|) (2 * diagTube S i 2) ≤ diagTube S i 0 + diagTube S i 2 :=
  Iff.rfl

@[simp, grind =]
theorem hasTubalBound4_iff {m n : ℕ} {S : Tensor3 m n 4} :
    HasTubalBound4 S ↔
      ∀ i : Fin (min m n),
        max (2 * |diagTube S i 1|) (2 * diagTube S i 2) ≤ diagTube S i 0 + diagTube S i 2 :=
  Iff.rfl

/-- Consecutive diagonal-slice decay inequality for `p = 4`:
`max (2 * |S(i, i, 1) - S(i + 1, i + 1, 1)|) (2 * (S(i, i, 2) - S(i + 1, i + 1, 2))) ≤
(S(i, i, 0) - S(i + 1, i + 1, 0)) + (S(i, i, 2) - S(i + 1, i + 1, 2))`. -/
def HasSliceDecay4 {m n : ℕ} (S : Tensor3 m n 4) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < min m n),
    max (2 * |diagTube S ⟨i, by omega⟩ 1 - diagTube S ⟨i + 1, hi⟩ 1|)
        (2 * (diagTube S ⟨i, by omega⟩ 2 - diagTube S ⟨i + 1, hi⟩ 2)) ≤
      (diagTube S ⟨i, by omega⟩ 0 - diagTube S ⟨i + 1, hi⟩ 0) +
        (diagTube S ⟨i, by omega⟩ 2 - diagTube S ⟨i + 1, hi⟩ 2)

/-- Definitional characterization of `HasSliceDecay4`. -/
theorem hasSliceDecay4_def {m n : ℕ} (S : Tensor3 m n 4) :
    HasSliceDecay4 S ↔
      ∀ (i : ℕ) (hi : i + 1 < min m n),
        max (2 * |diagTube S ⟨i, by omega⟩ 1 - diagTube S ⟨i + 1, hi⟩ 1|)
            (2 * (diagTube S ⟨i, by omega⟩ 2 - diagTube S ⟨i + 1, hi⟩ 2)) ≤
          (diagTube S ⟨i, by omega⟩ 0 - diagTube S ⟨i + 1, hi⟩ 0) +
            (diagTube S ⟨i, by omega⟩ 2 - diagTube S ⟨i + 1, hi⟩ 2) :=
  Iff.rfl

@[simp, grind =]
theorem hasSliceDecay4_iff {m n : ℕ} {S : Tensor3 m n 4} :
    HasSliceDecay4 S ↔
      ∀ (i : ℕ) (hi : i + 1 < min m n),
        max (2 * |diagTube S ⟨i, by omega⟩ 1 - diagTube S ⟨i + 1, hi⟩ 1|)
            (2 * (diagTube S ⟨i, by omega⟩ 2 - diagTube S ⟨i + 1, hi⟩ 2)) ≤
          (diagTube S ⟨i, by omega⟩ 0 - diagTube S ⟨i + 1, hi⟩ 0) +
            (diagTube S ⟨i, by omega⟩ 2 - diagTube S ⟨i + 1, hi⟩ 2) :=
  Iff.rfl

/-- Complex-valued `k = 0` Fourier diagonal entry for `p = 4` under `HasThirdModeSymmetry4`:
`Δ_{ii}^{(0)} = S_0 + 2 S_1 + S_2`. -/
theorem dftDiagEntry_p4_zero {m n : ℕ} {S : Tensor3 m n 4} (hSymm : HasThirdModeSymmetry4 S)
    (i : Fin (min m n)) :
    dftDiagEntry S i 0 =
      ((diagTube S i 0 + 2 * diagTube S i 1 + diagTube S i 2 : ℝ) : ℂ) := by
  rw [dftDiagEntry_def, fin_sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, pow_zero, one_mul,
    ← hSymm i, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- Real-part `k = 0` Fourier diagonal formula for `p = 4` under `HasThirdModeSymmetry4`. -/
theorem re_dftDiagEntry_p4_zero {m n : ℕ} {S : Tensor3 m n 4} (hSymm : HasThirdModeSymmetry4 S)
    (i : Fin (min m n)) :
    (dftDiagEntry S i 0).re = diagTube S i 0 + 2 * diagTube S i 1 + diagTube S i 2 := by
  rw [dftDiagEntry_p4_zero hSymm, Complex.ofReal_re]

/-- Complex-valued `k = 1` Fourier diagonal entry for `p = 4` under `HasThirdModeSymmetry4`:
`Δ_{ii}^{(1)} = S_0 - S_2`. -/
theorem dftDiagEntry_p4_one {m n : ℕ} {S : Tensor3 m n 4} (hSymm : HasThirdModeSymmetry4 S)
    (i : Fin (min m n)) :
    dftDiagEntry S i 1 = ((diagTube S i 0 - diagTube S i 2 : ℝ) : ℂ) := by
  rw [dftDiagEntry_def, fin_sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, one_mul, mul_one, pow_zero, pow_one,
    ← hSymm i]
  have hval3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [hval3, omegaRoot_four_sq, omegaRoot_four_cube, omegaRoot_four, Complex.ofReal_sub]
  ring

/-- Real-part `k = 1` Fourier diagonal formula for `p = 4` under `HasThirdModeSymmetry4`. -/
theorem re_dftDiagEntry_p4_one {m n : ℕ} {S : Tensor3 m n 4} (hSymm : HasThirdModeSymmetry4 S)
    (i : Fin (min m n)) :
    (dftDiagEntry S i 1).re = diagTube S i 0 - diagTube S i 2 := by
  rw [dftDiagEntry_p4_one hSymm, Complex.ofReal_re]

/-- Complex-valued `k = 2` Fourier diagonal entry for `p = 4` under `HasThirdModeSymmetry4`:
`Δ_{ii}^{(2)} = S_0 - 2 S_1 + S_2`. -/
theorem dftDiagEntry_p4_two {m n : ℕ} {S : Tensor3 m n 4} (hSymm : HasThirdModeSymmetry4 S)
    (i : Fin (min m n)) :
    dftDiagEntry S i 2 =
      ((diagTube S i 0 - 2 * diagTube S i 1 + diagTube S i 2 : ℝ) : ℂ) := by
  rw [dftDiagEntry_def, fin_sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, one_mul, pow_zero, ← hSymm i]
  have hval3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  have hpow4 : omegaRoot 4 ^ (2 * 2) = 1 := by
    rw [← omegaRoot_pow_mod (p := 4) (2 * 2)]; simp
  have hpow6 : omegaRoot 4 ^ (3 * 2) = -1 := by
    rw [← omegaRoot_pow_mod (p := 4) (3 * 2)]
    norm_num [omegaRoot_four_sq]
  rw [hval3, hpow4, hpow6, omegaRoot_four_sq, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- Real-part `k = 2` Fourier diagonal formula for `p = 4` under `HasThirdModeSymmetry4`. -/
theorem re_dftDiagEntry_p4_two {m n : ℕ} {S : Tensor3 m n 4} (hSymm : HasThirdModeSymmetry4 S)
    (i : Fin (min m n)) :
    (dftDiagEntry S i 2).re = diagTube S i 0 - 2 * diagTube S i 1 + diagTube S i 2 := by
  rw [dftDiagEntry_p4_two hSymm, Complex.ofReal_re]

/-- Complex-valued `k = 3` Fourier diagonal entry for `p = 4` under `HasThirdModeSymmetry4`:
`Δ_{ii}^{(3)} = S_0 - S_2`. -/
theorem dftDiagEntry_p4_three {m n : ℕ} {S : Tensor3 m n 4} (hSymm : HasThirdModeSymmetry4 S)
    (i : Fin (min m n)) :
    dftDiagEntry S i 3 = ((diagTube S i 0 - diagTube S i 2 : ℝ) : ℂ) := by
  rw [dftDiagEntry_def, fin_sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, one_mul, pow_zero, ← hSymm i]
  have hval3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  have hpow6 : omegaRoot 4 ^ (2 * 3) = -1 := by
    rw [← omegaRoot_pow_mod (p := 4) (2 * 3)]
    norm_num [omegaRoot_four_sq]
  have hpow9 : omegaRoot 4 ^ (3 * 3) = Complex.I := by
    rw [← omegaRoot_pow_mod (p := 4) (3 * 3)]
    norm_num [omegaRoot_four]
  rw [hval3, hpow6, hpow9, omegaRoot_four_cube, Complex.ofReal_sub]
  ring

/-- Real-part `k = 3` Fourier diagonal formula for `p = 4` under `HasThirdModeSymmetry4`. -/
theorem re_dftDiagEntry_p4_three {m n : ℕ} {S : Tensor3 m n 4} (hSymm : HasThirdModeSymmetry4 S)
    (i : Fin (min m n)) :
    (dftDiagEntry S i 3).re = diagTube S i 0 - diagTube S i 2 := by
  rw [dftDiagEntry_p4_three hSymm, Complex.ofReal_re]

/-- Direct algebraic characterization of s-diagonal tensors for `p = 4`: an f-diagonal tensor
`S : Tensor3 m n 4` is s-diagonal if and only if it satisfies `HasThirdModeSymmetry4`,
`HasTubalBound4`, and `HasSliceDecay4`. -/
theorem isSDiagonal_p4_iff {m n : ℕ} {S : Tensor3 m n 4} (hF : IsFDiagonal S) :
    IsSDiagonal S ↔ HasThirdModeSymmetry4 S ∧ HasTubalBound4 S ∧ HasSliceDecay4 S := by
  rw [isSDiagonal_iff_symm_and_re_dftDiagEntry hF, ← hasThirdModeSymmetry4_iff_hasThirdModeSymmetry]
  constructor
  · rintro ⟨hSymm, hnonneg, hstep⟩
    refine ⟨hSymm, fun i ↦ max_le_iff.mpr ⟨?_, ?_⟩, fun i hi ↦ max_le_iff.mpr ⟨?_, ?_⟩⟩
    · have h0 := hnonneg i 0; have h2 := hnonneg i 2
      rw [re_dftDiagEntry_p4_zero hSymm] at h0; rw [re_dftDiagEntry_p4_two hSymm] at h2
      have habs : |diagTube S i 1| ≤ (diagTube S i 0 + diagTube S i 2) / 2 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    · have h1 := hnonneg i 1; rw [re_dftDiagEntry_p4_one hSymm] at h1; linarith
    · have h0 := hstep i hi 0; have h2 := hstep i hi 2
      rw [re_dftDiagEntry_p4_zero hSymm, re_dftDiagEntry_p4_zero hSymm] at h0
      rw [re_dftDiagEntry_p4_two hSymm, re_dftDiagEntry_p4_two hSymm] at h2
      have habs :
          |diagTube S ⟨i, by omega⟩ 1 - diagTube S ⟨i + 1, hi⟩ 1| ≤
            ((diagTube S ⟨i, by omega⟩ 0 - diagTube S ⟨i + 1, hi⟩ 0) +
              (diagTube S ⟨i, by omega⟩ 2 - diagTube S ⟨i + 1, hi⟩ 2)) / 2 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    · have h1 := hstep i hi 1
      rw [re_dftDiagEntry_p4_one hSymm, re_dftDiagEntry_p4_one hSymm] at h1; linarith
  · rintro ⟨hSymm, h16, h17⟩
    refine ⟨hSymm, fun i k ↦ ?_, fun i hi k ↦ ?_⟩
    · obtain ⟨habs, h22⟩ := max_le_iff.mp (h16 i)
      have hb := abs_le.mp
        (show |diagTube S i 1| ≤ (diagTube S i 0 + diagTube S i 2) / 2 by linarith)
      rcases k with ⟨_ | _ | _ | _ | k, hk⟩
      · rw [show (⟨0, hk⟩ : Fin 4) = 0 from rfl, re_dftDiagEntry_p4_zero hSymm]; linarith
      · rw [show (⟨1, hk⟩ : Fin 4) = 1 from rfl, re_dftDiagEntry_p4_one hSymm]; linarith
      · rw [show (⟨2, hk⟩ : Fin 4) = 2 from rfl, re_dftDiagEntry_p4_two hSymm]; linarith
      · rw [show (⟨3, hk⟩ : Fin 4) = 3 from rfl, re_dftDiagEntry_p4_three hSymm]; linarith
      · omega
    · obtain ⟨habs, h22⟩ := max_le_iff.mp (h17 i hi)
      have hb := abs_le.mp
        (show |diagTube S ⟨i, by omega⟩ 1 - diagTube S ⟨i + 1, hi⟩ 1| ≤
          ((diagTube S ⟨i, by omega⟩ 0 - diagTube S ⟨i + 1, hi⟩ 0) +
            (diagTube S ⟨i, by omega⟩ 2 - diagTube S ⟨i + 1, hi⟩ 2)) / 2 by linarith)
      rcases k with ⟨_ | _ | _ | _ | k, hk⟩
      · rw [show (⟨0, hk⟩ : Fin 4) = 0 from rfl, re_dftDiagEntry_p4_zero hSymm,
          re_dftDiagEntry_p4_zero hSymm]; linarith
      · rw [show (⟨1, hk⟩ : Fin 4) = 1 from rfl, re_dftDiagEntry_p4_one hSymm,
          re_dftDiagEntry_p4_one hSymm]; linarith
      · rw [show (⟨2, hk⟩ : Fin 4) = 2 from rfl, re_dftDiagEntry_p4_two hSymm,
          re_dftDiagEntry_p4_two hSymm]; linarith
      · rw [show (⟨3, hk⟩ : Fin 4) = 3 from rfl, re_dftDiagEntry_p4_three hSymm,
          re_dftDiagEntry_p4_three hSymm]; linarith
      · omega

/-- Explicit `2 × 3 × 4` f-diagonal tensor with tube `0 = (6, -2, 1, -2)` and tube
`1 = (2, 0, -1, 0)`, witnessing a rectangular s-diagonal tensor with negative entries in both
diagonal tubes for `p = 4`. -/
def sDiagonalNegWitness234 : Tensor3 2 3 4 :=
  ofDiagTube fun i k ↦
    match (i : ℕ), (k : ℕ) with
    | 0, 0 => 6
    | 0, 1 => -2
    | 0, 2 => 1
    | 0, 3 => -2
    | 1, 0 => 2
    | 1, 1 => 0
    | 1, 2 => -1
    | _, _ => 0

/-- Definitional expansion of `sDiagonalNegWitness234`. -/
theorem sDiagonalNegWitness234_def :
    sDiagonalNegWitness234 =
      ofDiagTube fun i k ↦
        match (i : ℕ), (k : ℕ) with
        | 0, 0 => 6
        | 0, 1 => -2
        | 0, 2 => 1
        | 0, 3 => -2
        | 1, 0 => 2
        | 1, 1 => 0
        | 1, 2 => -1
        | _, _ => 0 := rfl

/-- Diagonal-tube evaluation for `sDiagonalNegWitness234`. -/
theorem diagTube_sDiagonalNegWitness234 (i : Fin (min 2 3)) (k : Fin 4) :
    diagTube sDiagonalNegWitness234 i k =
      match (i : ℕ), (k : ℕ) with
      | 0, 0 => 6
      | 0, 1 => -2
      | 0, 2 => 1
      | 0, 3 => -2
      | 1, 0 => 2
      | 1, 1 => 0
      | 1, 2 => -1
      | _, _ => 0 :=
  diagTube_ofDiagTube _ i k

@[simp] theorem sDiagonalNegWitness234_000 : sDiagonalNegWitness234 0 0 0 = 6 := by
  rw [sDiagonalNegWitness234_def, ofDiagTube_apply, Matrix.rectDiagMatrix_apply]; simp

@[simp] theorem sDiagonalNegWitness234_001 : sDiagonalNegWitness234 0 0 1 = -2 := by
  rw [sDiagonalNegWitness234_def, ofDiagTube_apply, Matrix.rectDiagMatrix_apply]; simp

@[simp] theorem sDiagonalNegWitness234_002 : sDiagonalNegWitness234 0 0 2 = 1 := by
  rw [sDiagonalNegWitness234_def, ofDiagTube_apply, Matrix.rectDiagMatrix_apply]; simp

@[simp] theorem sDiagonalNegWitness234_003 : sDiagonalNegWitness234 0 0 3 = -2 := by
  rw [sDiagonalNegWitness234_def, ofDiagTube_apply, Matrix.rectDiagMatrix_apply]; simp

@[simp] theorem sDiagonalNegWitness234_110 : sDiagonalNegWitness234 1 1 0 = 2 := by
  rw [sDiagonalNegWitness234_def, ofDiagTube_apply, Matrix.rectDiagMatrix_apply]; simp

@[simp] theorem sDiagonalNegWitness234_111 : sDiagonalNegWitness234 1 1 1 = 0 := by
  rw [sDiagonalNegWitness234_def, ofDiagTube_apply, Matrix.rectDiagMatrix_apply]; simp

@[simp] theorem sDiagonalNegWitness234_112 : sDiagonalNegWitness234 1 1 2 = -1 := by
  rw [sDiagonalNegWitness234_def, ofDiagTube_apply, Matrix.rectDiagMatrix_apply]; simp

@[simp] theorem sDiagonalNegWitness234_113 : sDiagonalNegWitness234 1 1 3 = 0 := by
  rw [sDiagonalNegWitness234_def, ofDiagTube_apply, Matrix.rectDiagMatrix_apply]; simp

/-- `sDiagonalNegWitness234` is f-diagonal. -/
theorem isFDiagonal_sDiagonalNegWitness234 : IsFDiagonal sDiagonalNegWitness234 :=
  isFDiagonal_ofDiagTube _

/-- `sDiagonalNegWitness234` satisfies `HasThirdModeSymmetry4`. -/
theorem hasThirdModeSymmetry4_sDiagonalNegWitness234 :
    HasThirdModeSymmetry4 sDiagonalNegWitness234 := by
  rw [hasThirdModeSymmetry4_def]
  intro i
  rw [diagTube_sDiagonalNegWitness234, diagTube_sDiagonalNegWitness234]
  rcases i with ⟨_ | _ | ni, hi⟩ <;> dsimp only <;> first | omega | rfl

/-- `sDiagonalNegWitness234` satisfies `HasTubalBound4`. -/
theorem hasTubalBound4_sDiagonalNegWitness234 :
    HasTubalBound4 sDiagonalNegWitness234 := by
  rw [hasTubalBound4_def]
  intro i
  rw [diagTube_sDiagonalNegWitness234, diagTube_sDiagonalNegWitness234,
    diagTube_sDiagonalNegWitness234]
  rcases i with ⟨_ | _ | ni, hi⟩ <;> dsimp only <;> first | omega | norm_num

/-- `sDiagonalNegWitness234` satisfies `HasSliceDecay4`. -/
theorem hasSliceDecay4_sDiagonalNegWitness234 :
    HasSliceDecay4 sDiagonalNegWitness234 := by
  rw [hasSliceDecay4_def]
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [diagTube_sDiagonalNegWitness234]
  norm_num

/-- `sDiagonalNegWitness234` is s-diagonal. -/
theorem isSDiagonal_sDiagonalNegWitness234 : IsSDiagonal sDiagonalNegWitness234 :=
  (isSDiagonal_p4_iff isFDiagonal_sDiagonalNegWitness234).mpr
    ⟨hasThirdModeSymmetry4_sDiagonalNegWitness234,
      hasTubalBound4_sDiagonalNegWitness234,
      hasSliceDecay4_sDiagonalNegWitness234⟩

/-- `sDiagonalNegWitness234` has full tubal rank `2`. -/
theorem tubalRank_sDiagonalNegWitness234 : tubalRank sDiagonalNegWitness234 = 2 := by
  refine tubalRank_eq_min_of_diagTube_zero_ne_zero isSDiagonal_sDiagonalNegWitness234 fun i ↦ ?_
  rw [diagTube_sDiagonalNegWitness234]
  rcases i with ⟨_ | _ | ni, hi⟩ <;> dsimp only <;> first | omega | norm_num

private lemma cyclicShiftTensor_apply {m p : ℕ} (s : Fin p) (i j : Fin m) (k : Fin p) :
    cyclicShiftTensor m p s i j k = if k = s ∧ i = j then 1 else 0 := rfl

private lemma frontalSlice_cyclicShiftTensor {m p : ℕ} (s k : Fin p) :
    frontalSlice (cyclicShiftTensor m p s) k = if k = s then 1 else 0 := by
  ext i j
  rw [frontalSlice_apply, cyclicShiftTensor_apply]
  by_cases hk : k = s
  · subst hk; simp [Matrix.one_apply]
  · simp [hk]

private lemma frontalSlice_cyclicShiftTensor_tProd {m n p : ℕ} [NeZero p] (s : Fin p)
    (B : Tensor3 m n p) (k : Fin p) :
    frontalSlice (tProd (cyclicShiftTensor m p s) B) k = frontalSlice B (k - s) := by
  rw [frontalSlice_tProd, Finset.sum_eq_single (k - s)]
  · rw [frontalSlice_cyclicShiftTensor, sub_sub_cancel, ite_eq_left rfl, Matrix.one_mul]
  · intro l _ hl
    have hne : k - l ≠ s := fun heq ↦ hl (by rw [← heq, sub_sub_self])
    rw [frontalSlice_cyclicShiftTensor, ite_eq_right hne, Matrix.zero_mul]
  · exact fun hm ↦ absurd (Finset.mem_univ (k - s)) hm

private lemma frontalSlice_tProd_tTranspose_cyclicShiftTensor {m n p : ℕ} [NeZero p]
    (A : Tensor3 m n p) (s : Fin p) (k : Fin p) :
    frontalSlice (tProd A (tTranspose (cyclicShiftTensor n p s))) k = frontalSlice A (k + s) := by
  rw [frontalSlice_tProd, Finset.sum_eq_single (-s)]
  · rw [frontalSlice_tTranspose, frontalSlice_cyclicShiftTensor, neg_neg, ite_eq_left rfl,
      Matrix.transpose_one, Matrix.mul_one, sub_neg_eq_add]
  · intro l _ hl
    have hne : -l ≠ s := fun heq ↦ hl (by rw [← heq, neg_neg])
    rw [frontalSlice_tTranspose, frontalSlice_cyclicShiftTensor, ite_eq_right hne,
      Matrix.transpose_zero, Matrix.mul_zero]
  · exact fun hm ↦ absurd (Finset.mem_univ (-s)) hm

/-- Rectangular `2 × 3 × 4` tensor obtained by conjugating `sDiagonalNegWitness234` by nontrivial
cyclic mode-3 shift orthogonal tensors `cyclicShiftTensor 2 4 1` and `cyclicShiftTensor 3 4 2`. -/
def stsvdWitness234 : Tensor3 2 3 4 :=
  tProd (tProd (cyclicShiftTensor 2 4 1) sDiagonalNegWitness234)
    (tTranspose (cyclicShiftTensor 3 4 2))

/-- Definitional expansion of `stsvdWitness234`. -/
theorem stsvdWitness234_def :
    stsvdWitness234 =
      tProd (tProd (cyclicShiftTensor 2 4 1) sDiagonalNegWitness234)
        (tTranspose (cyclicShiftTensor 3 4 2)) := rfl

/-- The `(0, 0, 0)` entry of `stsvdWitness234` equals `-2`. -/
theorem stsvdWitness234_000 : stsvdWitness234 0 0 0 = -2 := by
  change frontalSlice stsvdWitness234 0 0 0 = -2
  rw [stsvdWitness234_def, frontalSlice_tProd_tTranspose_cyclicShiftTensor,
    frontalSlice_cyclicShiftTensor_tProd, zero_add]
  have hidx : (2 : Fin 4) - 1 = 1 := rfl
  rw [hidx, frontalSlice_apply, sDiagonalNegWitness234_001]

/-- `stsvdWitness234` is strictly distinct from its s-diagonal core `sDiagonalNegWitness234`. -/
theorem stsvdWitness234_ne_sDiagonalNegWitness234 :
    stsvdWitness234 ≠ sDiagonalNegWitness234 := by
  intro h
  have h0 := congrFun (congrFun (congrFun h 0) 0) 0
  rw [stsvdWitness234_000, sDiagonalNegWitness234_000] at h0
  norm_num at h0

/-- `stsvdWitness234` is not s-diagonal, because its `(0, 0, 0)` entry is negative. -/
theorem not_isSDiagonal_stsvdWitness234 : ¬ IsSDiagonal stsvdWitness234 := by
  intro h
  have h0 : 0 ≤ diagTube stsvdWitness234 ⟨0, by decide⟩ 0 :=
    h.hasFirstSliceDecay.diagTube_zero_nonneg ⟨0, by decide⟩
  rw [diagTube_apply] at h0
  have hcast0 : Fin.castLE (Nat.min_le_left 2 3) ⟨0, by decide⟩ = 0 := rfl
  have hcast1 : Fin.castLE (Nat.min_le_right 2 3) ⟨0, by decide⟩ = 0 := rfl
  rw [hcast0, hcast1, stsvdWitness234_000] at h0
  norm_num at h0

/-- The Kilmer–Martin image of `stsvdWitness234` recovers `sDiagonalNegWitness234`. -/
theorem kilmerMartin_stsvdWitness234 :
    kilmerMartin stsvdWitness234 = sDiagonalNegWitness234 :=
  (kilmerMartin_eq_and_isSTSVD_of_tProd
    (isOrthogonalTensor_cyclicShiftTensor 2 4 1)
    (isOrthogonalTensor_cyclicShiftTensor 3 4 2)
    isSDiagonal_sDiagonalNegWitness234
    stsvdWitness234_def).1.symm

/-- `(cyclicShiftTensor 2 4 1, sDiagonalNegWitness234, cyclicShiftTensor 3 4 2)` is an ST-SVD
factorization of `stsvdWitness234`. -/
theorem isSTSVD_stsvdWitness234 :
    IsSTSVD stsvdWitness234 (cyclicShiftTensor 2 4 1) sDiagonalNegWitness234
      (cyclicShiftTensor 3 4 2) :=
  (kilmerMartin_eq_and_isSTSVD_of_tProd
    (isOrthogonalTensor_cyclicShiftTensor 2 4 1)
    (isOrthogonalTensor_cyclicShiftTensor 3 4 2)
    isSDiagonal_sDiagonalNegWitness234
    stsvdWitness234_def).2

/-- Orthogonal `2 × 2 × 4` tensor placing the `2 × 2` coordinate-swap permutation matrix in frontal
slice `0` and zeros in the remaining slices. -/
def swapOrthogonal24 : Tensor3 2 2 4 :=
  fun i j k ↦ if k = 0 ∧ i ≠ j then 1 else 0

private lemma swapOrthogonal24_apply (i j : Fin 2) (k : Fin 4) :
    swapOrthogonal24 i j k = if k = 0 ∧ i ≠ j then 1 else 0 := rfl

private lemma frontalSlice_swapOrthogonal24_zero :
    frontalSlice swapOrthogonal24 0 = Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 : ℝ) else 0 := by
  ext i j
  rw [frontalSlice_apply, swapOrthogonal24_apply]
  simp

private lemma frontalSlice_swapOrthogonal24_ne_zero {k : Fin 4} (hk : k ≠ 0) :
    frontalSlice swapOrthogonal24 k = 0 := by
  ext i j
  rw [frontalSlice_apply, swapOrthogonal24_apply, Matrix.zero_apply]
  simp [hk]

/-- `swapOrthogonal24` is an orthogonal tensor in `O(2, 2, 4)`. -/
theorem isOrthogonalTensor_swapOrthogonal24 : IsOrthogonalTensor swapOrthogonal24 := by
  rw [isOrthogonalTensor_iff]
  have hsymm : tTranspose swapOrthogonal24 = swapOrthogonal24 := by
    rw [frontalSlice_ext_iff]
    intro k
    rw [frontalSlice_tTranspose]
    by_cases hk : k = 0
    · subst hk
      rw [neg_zero, frontalSlice_swapOrthogonal24_zero]
      ext i j
      by_cases hij : i = j <;> simp [hij, eq_comm]
    · rw [frontalSlice_swapOrthogonal24_ne_zero (neg_ne_zero.mpr hk),
        frontalSlice_swapOrthogonal24_ne_zero hk, Matrix.transpose_zero]
  have hprod : tProd swapOrthogonal24 swapOrthogonal24 = identityTensor 2 4 := by
    rw [frontalSlice_ext_iff]
    intro k
    rw [frontalSlice_tProd, Finset.sum_eq_single 0]
    · by_cases hk : k = 0
      · subst hk
        rw [sub_zero, frontalSlice_swapOrthogonal24_zero, frontalSlice_identityTensor_zero]
        ext i j
        rcases i with ⟨_ | _ | _, _⟩ <;> rcases j with ⟨_ | _ | _, _⟩ <;>
          first | omega | simp [Matrix.mul_apply, Fin.sum_univ_two]
      · rw [sub_zero, frontalSlice_swapOrthogonal24_ne_zero hk, Matrix.zero_mul,
          frontalSlice_identityTensor_ne_zero 2 4 hk]
    · intro l _ hl
      rw [frontalSlice_swapOrthogonal24_ne_zero hl, Matrix.mul_zero]
    · exact fun hm ↦ absurd (Finset.mem_univ (0 : Fin 4)) hm
  rw [hsymm]
  exact ⟨hprod, hprod⟩

/-- Non-f-diagonal rectangular `2 × 3 × 4` tensor obtained from `sDiagonalNegWitness234` via left
multiplication by `swapOrthogonal24` and right multiplication by `(cyclicShiftTensor 3 4 2)ᵀ`. -/
def nonFDiagStsvdWitness234 : Tensor3 2 3 4 :=
  tProd (tProd swapOrthogonal24 sDiagonalNegWitness234) (tTranspose (cyclicShiftTensor 3 4 2))

/-- Definitional expansion of `nonFDiagStsvdWitness234`. -/
theorem nonFDiagStsvdWitness234_def :
    nonFDiagStsvdWitness234 =
      tProd (tProd swapOrthogonal24 sDiagonalNegWitness234)
        (tTranspose (cyclicShiftTensor 3 4 2)) := rfl

/-- `nonFDiagStsvdWitness234` is genuinely non-f-diagonal (`(0, 1, 0)`-entry equals `-1 ≠ 0`). -/
theorem not_isFDiagonal_nonFDiagStsvdWitness234 : ¬ IsFDiagonal nonFDiagStsvdWitness234 := by
  intro hF
  have hzero : nonFDiagStsvdWitness234 0 1 0 = 0 :=
    hF.apply_eq_zero_of_ne (i := 0) (j := 1) 0 (by decide)
  have hval : nonFDiagStsvdWitness234 0 1 0 = -1 := by
    change frontalSlice nonFDiagStsvdWitness234 0 0 1 = -1
    rw [nonFDiagStsvdWitness234_def, frontalSlice_tProd_tTranspose_cyclicShiftTensor,
      frontalSlice_tProd, Finset.sum_eq_single 2]
    · have hk : (0 : Fin 4) + 2 - 2 = 0 := rfl
      rw [hk, frontalSlice_swapOrthogonal24_zero, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.of_apply, frontalSlice_apply, ne_eq, Fin.isValue,
        not_true_eq_false, ↓reduceIte, zero_mul, zero_ne_one, not_false_eq_true,
        one_mul, zero_add]
      exact sDiagonalNegWitness234_112
    · intro l _ hl
      have hne : (0 : Fin 4) + 2 - l ≠ 0 := by
        rw [zero_add]
        exact sub_ne_zero.mpr (Ne.symm hl)
      rw [frontalSlice_swapOrthogonal24_ne_zero hne, Matrix.zero_mul]
    · exact fun hm ↦ absurd (Finset.mem_univ (2 : Fin 4)) hm
  rw [hval] at hzero
  norm_num at hzero

/-- Combined rectangular `2 × 3 × 4` non-vacuity theorem: `sDiagonalNegWitness234` is s-diagonal
of tubal rank `2` with strictly negative entries in both tubes, `stsvdWitness234` provides an
explicit shifted ST-SVD witness distinct from its core, and `nonFDiagStsvdWitness234` provides a
genuinely non-f-diagonal ST-SVD witness recovering `sDiagonalNegWitness234` under `kilmerMartin`. -/
theorem joint_nonvacuity_p4_rectangular :
    IsSDiagonal sDiagonalNegWitness234 ∧
      sDiagonalNegWitness234 0 0 1 < 0 ∧
      sDiagonalNegWitness234 0 0 3 < 0 ∧
      sDiagonalNegWitness234 1 1 2 < 0 ∧
      tubalRank sDiagonalNegWitness234 = 2 ∧
      stsvdWitness234 ≠ sDiagonalNegWitness234 ∧
      ¬ IsSDiagonal stsvdWitness234 ∧
      kilmerMartin stsvdWitness234 = sDiagonalNegWitness234 ∧
      IsSTSVD stsvdWitness234 (cyclicShiftTensor 2 4 1) sDiagonalNegWitness234
        (cyclicShiftTensor 3 4 2) ∧
      ¬ IsFDiagonal nonFDiagStsvdWitness234 ∧
      kilmerMartin nonFDiagStsvdWitness234 = sDiagonalNegWitness234 ∧
      IsSTSVD nonFDiagStsvdWitness234 swapOrthogonal24 sDiagonalNegWitness234
        (cyclicShiftTensor 3 4 2) := by
  have hnonF := kilmerMartin_eq_and_isSTSVD_of_tProd
    isOrthogonalTensor_swapOrthogonal24
    (isOrthogonalTensor_cyclicShiftTensor 3 4 2)
    isSDiagonal_sDiagonalNegWitness234
    nonFDiagStsvdWitness234_def
  exact ⟨isSDiagonal_sDiagonalNegWitness234, by norm_num, by norm_num, by norm_num,
    tubalRank_sDiagonalNegWitness234, stsvdWitness234_ne_sDiagonalNegWitness234,
    not_isSDiagonal_stsvdWitness234, kilmerMartin_stsvdWitness234, isSTSVD_stsvdWitness234,
    not_isFDiagonal_nonFDiagStsvdWitness234, hnonF.1.symm, hnonF.2⟩

end Papers.arxiv_2104_05329
