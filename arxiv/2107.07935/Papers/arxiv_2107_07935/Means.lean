module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Hansen, "A note on the parallel sum",
   arXiv:2107.07935, https://arxiv.org/abs/2107.07935, DOI:
   https://doi.org/10.1016/j.laa.2021.11.013. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07935.Inequalities

/-!
# Harmonic-Mean Power Inequalities, Open Conjecture Predicates, and Power Means

Formalization of the harmonic-mean power inequalities, open power-mean/harmonic-mean conjecture
predicates, and Bhagwat–Subramanian power-mean inequalities in Frank Hansen, *"A note on the
parallel sum"* (`arXiv:2107.07935`, revised November 16, 2021 / `arXiv:2107.07935v3`, Section 3
and Subsection 3.1, lines 345–383):

1. **Harmonic-mean inequalities and conjectures (`main.tex:345-368`)**:
   Eq. (3) `H_2(A, B) ≤ H_2(A ^ p, B ^ p) H_2(A ^ (2p - 1), B ^ (2p - 1))⁻¹ H_2(A ^ p, B ^ p)`,
   Eq. (4) `H_2(A, B) ≤ H_2(A ^ (1 / 2), B ^ (1 / 2)) ^ 2`, unnumbered `p = 1 / 2` bound
   `H_2(A, B) ^ (1 / 2) ≤ H_2(A ^ (1 / 2), B ^ (1 / 2))`, Eq. (5)
   `H_2(A, B) ^ p ≤ H_2(A ^ p, B ^ p)` for `p ∈ [0, 1]`, reverse inequalities
   `H_2(A ^ p, B ^ p) ≤ H_2(A, B) ^ p` for `p ∈ [-1, 0]` and `p ∈ [1, 2]`, and the open power
   conjectures Eq. (6) (`HarmonicMeanRpowConjectureAt`, `HarmonicMeanRpowUpperConjecture`, and
   `HarmonicMeanRpowLowerNegConjecture`, for both Hilbert-space operators and matrices) together
   with unconditionally proved endpoint cases at `p = 1 / 2` and `p = 1` under standard Lean
   axioms (`hansen_harmonicMean_rpow_at_half`, `hansen_harmonicMean_rpow_at_one`).
2. **Power means (`main.tex:372-382`)**:
   `(1 / 2 : ℝ) • (A + B) ≤ M_p(A, B)` for `0 ≤ A, B` and `1 ≤ p`, the full four-term chain
   `A : B ≤ H_2(A, B) ≤ (1 / 2 : ℝ) • (A + B) ≤ M_p(A, B)`, and the strict inequalities
   `A : B < H_2(A, B)`, `A : B < 2 • (A : B)`, and `A : B < M_p(A, B)` on nontrivial Hilbert
   spaces (`[Nontrivial E]`) and nonempty matrix index types (`[Nonempty n]`).
3. **Joint intended-domain non-vacuity witnesses**:
   concrete non-commuting `2 × 2` matrices on `EuclideanSpace ℝ (Fin 2)` and infinite-dimensional
   operators on `ℓ²(ℕ, ℂ)` together with nontrivial rank-1 orthogonal projections.

## Main declarations

* `Papers.arxiv_2107_07935.harmonicMean_le_harmonicMean_rpow_comp`,
  `Papers.arxiv_2107_07935.harmonicMean_le_harmonicMean_rpow_half_sq`,
  `Papers.arxiv_2107_07935.harmonicMean_rpow_le_harmonicMean_rpow`,
  `Papers.arxiv_2107_07935.harmonicMean_rpow_half_le`,
  `Papers.arxiv_2107_07935.harmonicMean_rpow_le_harmonicMean_rpow_of_mem_Icc_neg_one_zero`,
  `Papers.arxiv_2107_07935.harmonicMean_rpow_le_harmonicMean_rpow_of_mem_Icc_one_two`,
  and `Papers.arxiv_2107_07935.Matrices` counterparts.
* `Papers.arxiv_2107_07935.HarmonicMeanRpowConjectureAt`,
  `Papers.arxiv_2107_07935.HarmonicMeanRpowUpperConjecture`,
  `Papers.arxiv_2107_07935.HarmonicMeanRpowLowerNegConjecture`,
  `Papers.arxiv_2107_07935.hansen_harmonicMean_rpow_at_half`,
  `Papers.arxiv_2107_07935.hansen_harmonicMean_rpow_at_one`,
  `Papers.arxiv_2107_07935.Matrices.HarmonicMeanRpowConjectureAt`,
  `Papers.arxiv_2107_07935.Matrices.HarmonicMeanRpowUpperConjecture`,
  `Papers.arxiv_2107_07935.Matrices.HarmonicMeanRpowLowerNegConjecture`,
  `Papers.arxiv_2107_07935.Matrices.hansen_harmonicMean_rpow_at_half`,
  `Papers.arxiv_2107_07935.Matrices.hansen_harmonicMean_rpow_at_one`.
* `Papers.arxiv_2107_07935.half_smul_add_le_powerMean`,
  `Papers.arxiv_2107_07935.parallelSum_le_harmonicMean`,
  `Papers.arxiv_2107_07935.parallelSum_le_powerMean`,
  `Papers.arxiv_2107_07935.parallelSum_le_harmonicMean_le_arithmeticMean_le_powerMean`,
  `Papers.arxiv_2107_07935.parallelSum_lt_harmonicMean`,
  `Papers.arxiv_2107_07935.parallelSum_lt_two_smul_parallelSum`,
  `Papers.arxiv_2107_07935.parallelSum_lt_powerMean`,
  and `Papers.arxiv_2107_07935.Matrices` counterparts.
* `Papers.arxiv_2107_07935.exists_inequalities_witness_noncomm_finTwo`,
  `Papers.arxiv_2107_07935.exists_inequalities_witness_l2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.07935`, lines 345–383):
* `main.tex:345-364`: Eq. (3) `Papers.arxiv_2107_07935.harmonicMean_le_harmonicMean_rpow_comp`,
  Eq. (4) `Papers.arxiv_2107_07935.harmonicMean_le_harmonicMean_rpow_half_sq`,
  Eq. (5) & `main.tex:354-364` `Papers.arxiv_2107_07935.harmonicMean_rpow_le_harmonicMean_rpow`,
  `Papers.arxiv_2107_07935.harmonicMean_rpow_half_le`,
  `Papers.arxiv_2107_07935.harmonicMean_rpow_le_harmonicMean_rpow_of_mem_Icc_neg_one_zero`,
  `Papers.arxiv_2107_07935.harmonicMean_rpow_le_harmonicMean_rpow_of_mem_Icc_one_two`,
  and `Papers.arxiv_2107_07935.Matrices` counterparts.
* Eq. (6) / `\label{conjecture}` (`main.tex:365-368`):
  `Papers.arxiv_2107_07935.HarmonicMeanRpowConjectureAt`,
  `Papers.arxiv_2107_07935.HarmonicMeanRpowUpperConjecture`,
  `Papers.arxiv_2107_07935.HarmonicMeanRpowLowerNegConjecture`,
  `Papers.arxiv_2107_07935.hansen_harmonicMean_rpow_at_half`,
  `Papers.arxiv_2107_07935.hansen_harmonicMean_rpow_at_one`,
  and `Papers.arxiv_2107_07935.Matrices` counterparts.
* Eq. (7) / `\label{definition of the power mean}` (`main.tex:372-382`):
  `Papers.arxiv_2107_07935.half_smul_add_le_powerMean`,
  `Papers.arxiv_2107_07935.parallelSum_le_harmonicMean`,
  `Papers.arxiv_2107_07935.parallelSum_le_powerMean`,
  `Papers.arxiv_2107_07935.parallelSum_le_harmonicMean_le_arithmeticMean_le_powerMean`,
  `Papers.arxiv_2107_07935.parallelSum_lt_harmonicMean`,
  `Papers.arxiv_2107_07935.parallelSum_lt_two_smul_parallelSum`,
  `Papers.arxiv_2107_07935.parallelSum_lt_powerMean`,
  and `Papers.arxiv_2107_07935.Matrices` counterparts.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Set
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2107_07935

open ContinuousLinearMap

/-! ### Harmonic-Mean Order and Power Inequalities -/

section BasicHarmonicBounds

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- Weak parallel-sum–harmonic-mean bound `parallelSum A B ≤ harmonicMean A B` for strictly
positive `A, B`. -/
theorem parallelSum_le_harmonicMean {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    ContinuousLinearMap.parallelSum A B ≤ harmonicMean A B := by
  have h2 : ((2 : ℝ) : 𝕜) = (2 : 𝕜) := RCLike.ofReal_ofNat 2
  rw [harmonicMean_def, h2, two_smul]
  exact le_add_of_nonneg_right (parallelSum_nonneg hA hB)

/-- Strict parallel-sum–harmonic-mean inequality `parallelSum A B < harmonicMean A B` on any
nontrivial Hilbert space for strictly positive `A, B`. -/
theorem parallelSum_lt_harmonicMean [Nontrivial E] {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    ContinuousLinearMap.parallelSum A B < harmonicMean A B := by
  refine lt_of_le_of_ne (parallelSum_le_harmonicMean hA hB) fun heq ↦ ?_
  have h2 : ((2 : ℝ) : 𝕜) = (2 : 𝕜) := RCLike.ofReal_ofNat 2
  have hsum : ContinuousLinearMap.parallelSum A B =
      ContinuousLinearMap.parallelSum A B + ContinuousLinearMap.parallelSum A B := by
    simpa only [harmonicMean_def, h2, two_smul] using heq
  have hzero : ContinuousLinearMap.parallelSum A B = 0 :=
    (add_left_cancel
      (show ContinuousLinearMap.parallelSum A B + 0 =
          ContinuousLinearMap.parallelSum A B + ContinuousLinearMap.parallelSum A B by
        simpa only [add_zero] using hsum)).symm
  have hne1 : (1 : E →L[𝕜] E) ≠ 0 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    intro h10
    exact hx (DFunLike.congr_fun h10 x)
  let _ : Nontrivial (E →L[𝕜] E) := ⟨⟨1, 0, hne1⟩⟩
  exact not_isUnit_zero (hzero ▸ (isStrictlyPositive_parallelSum hA hB).isUnit)

end BasicHarmonicBounds

section HarmonicPowerInequalities

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

private lemma ringInverse_real_smul {c : ℝ} (hc : c ≠ 0) {T : E →L[𝕜] E} (hT : IsUnit T) :
    Ring.inverse (c • T) = c⁻¹ • Ring.inverse T := by
  rw [real_smul_eq_coe_smul, real_smul_eq_coe_smul]
  let u : (E →L[𝕜] E)ˣ :=
    { val := (c : 𝕜) • T
      inv := ((c⁻¹ : ℝ) : 𝕜) • Ring.inverse T
      val_inv := by
        rw [smul_mul_smul_comm, ← RCLike.ofReal_mul, mul_inv_cancel₀ hc, RCLike.ofReal_one,
          one_smul, Ring.mul_inverse_cancel T hT]
      inv_val := by
        rw [smul_mul_smul_comm, ← RCLike.ofReal_mul, inv_mul_cancel₀ hc, RCLike.ofReal_one,
          one_smul, Ring.inverse_mul_cancel T hT] }
  exact Ring.inverse_unit u

omit [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] in
private lemma real_smul_comp_assoc (a b c : ℝ) (X Y Z : E →L[𝕜] E) :
    (a • X) ∘L (b • Y) ∘L (c • Z) = (a * b * c) • (X ∘L Y ∘L Z) := by
  change (a • X) * ((b • Y) * (c • Z)) = (a * b * c) • (X * (Y * Z))
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  ring

variable [CompleteSpace E]

/-- Harmonic-mean power generator inequality: for strictly positive `A, B` and any `p : ℝ`,
`harmonicMean A B ≤ harmonicMean (A ^ p) (B ^ p) ∘L`
`Ring.inverse (harmonicMean (A ^ (2 * p - 1)) (B ^ (2 * p - 1))) ∘L`
`harmonicMean (A ^ p) (B ^ p)`. -/
theorem harmonicMean_le_harmonicMean_rpow_comp {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) (p : ℝ) :
    harmonicMean A B ≤
      harmonicMean (A ^ p) (B ^ p) ∘L
        Ring.inverse (harmonicMean (A ^ (2 * p - 1)) (B ^ (2 * p - 1))) ∘L
        harmonicMean (A ^ p) (B ^ p) := by
  have h2 := real_smul_le_real_smul (by norm_num : (0 : ℝ) ≤ 2)
    (parallelSum_le_parallelSum_rpow_comp hA hB p)
  have hP2 :
      IsStrictlyPositive (ContinuousLinearMap.parallelSum (A ^ (2 * p - 1)) (B ^ (2 * p - 1))) :=
    isStrictlyPositive_parallelSum (IsStrictlyPositive.rpow A (2 * p - 1) hA)
      (IsStrictlyPositive.rpow B (2 * p - 1) hB)
  have hinv : Ring.inverse (harmonicMean (A ^ (2 * p - 1)) (B ^ (2 * p - 1))) =
      (1 / 2 : ℝ) •
        Ring.inverse (ContinuousLinearMap.parallelSum (A ^ (2 * p - 1)) (B ^ (2 * p - 1))) := by
    rw [harmonicMean_eq_two_smul, ringInverse_real_smul (by norm_num : (2 : ℝ) ≠ 0) hP2.isUnit,
      one_div]
  rw [← harmonicMean_eq_two_smul] at h2
  refine h2.trans_eq ?_
  rw [harmonicMean_eq_two_smul (A ^ p) (B ^ p), hinv, real_smul_comp_assoc,
    show (2 : ℝ) * (1 / 2) * 2 = 2 by norm_num]

/-- Square-root harmonic-mean inequality
`harmonicMean A B ≤ harmonicMean (A ^ (1 / 2)) (B ^ (1 / 2)) ^ 2` for strictly positive `A, B`. -/
theorem harmonicMean_le_harmonicMean_rpow_half_sq {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    harmonicMean A B ≤ harmonicMean (A ^ (1 / 2 : ℝ)) (B ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
  have h := harmonicMean_le_harmonicMean_rpow_comp hA hB (1 / 2)
  have hexp : 2 * (1 / 2 : ℝ) - 1 = 0 := by norm_num
  have hH1 : harmonicMean (A ^ (0 : ℝ)) (B ^ (0 : ℝ)) = 1 := by
    rw [CFC.rpow_zero A hA.nonneg, CFC.rpow_zero B hB.nonneg,
      harmonicMean_self isStrictlyPositive_one]
  rw [hexp, hH1, Ring.inverse_one] at h
  have hsq : harmonicMean (A ^ (1 / 2 : ℝ)) (B ^ (1 / 2 : ℝ)) ∘L 1 ∘L
      harmonicMean (A ^ (1 / 2 : ℝ)) (B ^ (1 / 2 : ℝ)) =
      harmonicMean (A ^ (1 / 2 : ℝ)) (B ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
    have hHnn : 0 ≤ harmonicMean (A ^ (1 / 2 : ℝ)) (B ^ (1 / 2 : ℝ)) :=
      harmonicMean_nonneg (IsStrictlyPositive.rpow A (1 / 2) hA)
        (IsStrictlyPositive.rpow B (1 / 2) hB)
    change harmonicMean (A ^ (1 / 2 : ℝ)) (B ^ (1 / 2 : ℝ)) *
        (1 * harmonicMean (A ^ (1 / 2 : ℝ)) (B ^ (1 / 2 : ℝ))) =
      harmonicMean (A ^ (1 / 2 : ℝ)) (B ^ (1 / 2 : ℝ)) ^ ((2 : ℕ) : ℝ)
    rw [one_mul, ← sq, ← CFC.rpow_natCast _ 2 hHnn]
  rwa [hsq] at h

private lemma ringInverse_rpow_eq_ringInverse {X : E →L[𝕜] E} (hX : IsStrictlyPositive X)
    (p : ℝ) :
    (Ring.inverse X) ^ p = Ring.inverse (X ^ p) := by
  rw [CFC.inverse_eq_rpow_neg_one hX, CFC.rpow_rpow X (-1) p hX, CFC.inverse_rpow X p hX,
    neg_one_mul]

private lemma ringInverse_harmonicMean_rpow_eq {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) (p : ℝ) :
    Ring.inverse (harmonicMean A B ^ p) =
      ((1 / 2 : ℝ) • (Ring.inverse A + Ring.inverse B)) ^ p := by
  have hM : IsStrictlyPositive ((1 / 2 : ℝ) • (Ring.inverse A + Ring.inverse B)) :=
    isStrictlyPositive_real_smul (by norm_num)
      (isStrictlyPositive_ringInverse_add_ringInverse hA hB)
  have hinv : Ring.inverse (harmonicMean A B) =
      (1 / 2 : ℝ) • (Ring.inverse A + Ring.inverse B) := by
    rw [harmonicMean_eq_ringInverse_half_add hA hB, Ring.inverse_inverse hM.isUnit]
  rw [← ringInverse_rpow_eq_ringInverse (isStrictlyPositive_harmonicMean hA hB) p, hinv]

private lemma ringInverse_harmonicMean_rpow_args_eq {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) (p : ℝ) :
    Ring.inverse (harmonicMean (A ^ p) (B ^ p)) =
      (1 / 2 : ℝ) • (Ring.inverse A ^ p + Ring.inverse B ^ p) := by
  have hAp : IsStrictlyPositive (A ^ p) := IsStrictlyPositive.rpow A p hA
  have hBp : IsStrictlyPositive (B ^ p) := IsStrictlyPositive.rpow B p hB
  have hM : IsStrictlyPositive ((1 / 2 : ℝ) • (Ring.inverse (A ^ p) + Ring.inverse (B ^ p))) :=
    isStrictlyPositive_real_smul (by norm_num)
      (isStrictlyPositive_ringInverse_add_ringInverse hAp hBp)
  rw [harmonicMean_eq_ringInverse_half_add hAp hBp, Ring.inverse_inverse hM.isUnit,
    ringInverse_rpow_eq_ringInverse hA p, ringInverse_rpow_eq_ringInverse hB p]

private lemma le_of_ringInverse_le_ringInverse {X Y : E →L[𝕜] E}
    (hX : IsStrictlyPositive X) (hY : IsStrictlyPositive Y)
    (hle : Ring.inverse Y ≤ Ring.inverse X) : X ≤ Y := by
  have hanti := ringInverse_le_ringInverse hY.ringInverse hle
  rwa [Ring.inverse_inverse hY.isUnit, Ring.inverse_inverse hX.isUnit] at hanti

/-- Harmonic-mean power inequality `H_2(A, B) ^ p ≤ H_2(A ^ p, B ^ p)` for `p ∈ [0, 1]` and
strictly positive `A, B`. -/
theorem harmonicMean_rpow_le_harmonicMean_rpow {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {A B : E →L[𝕜] E} (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    harmonicMean A B ^ p ≤ harmonicMean (A ^ p) (B ^ p) := by
  have hconc := (ContinuousLinearMap.concaveOn_rpow hp).2 hA.ringInverse.nonneg
    hB.ringInverse.nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  dsimp only at hconc
  rw [← smul_add, ← smul_add, ← ringInverse_harmonicMean_rpow_args_eq hA hB p,
    ← ringInverse_harmonicMean_rpow_eq hA hB p] at hconc
  exact le_of_ringInverse_le_ringInverse
    (IsStrictlyPositive.rpow _ p (isStrictlyPositive_harmonicMean hA hB))
    (isStrictlyPositive_harmonicMean (IsStrictlyPositive.rpow A p hA)
      (IsStrictlyPositive.rpow B p hB))
    hconc

/-- Square-root harmonic-mean inequality `H_2(A, B) ^ (1 / 2) ≤ H_2(A ^ (1 / 2), B ^ (1 / 2))` for
strictly positive `A, B`. -/
theorem harmonicMean_rpow_half_le {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    harmonicMean A B ^ (1 / 2 : ℝ) ≤ harmonicMean (A ^ (1 / 2 : ℝ)) (B ^ (1 / 2 : ℝ)) :=
  harmonicMean_rpow_le_harmonicMean_rpow ⟨by norm_num, by norm_num⟩ hA hB

/-- Reverse harmonic-mean power inequality `H_2(A ^ p, B ^ p) ≤ H_2(A, B) ^ p` for `p ∈ [-1, 0]`
and strictly positive `A, B`. -/
theorem harmonicMean_rpow_le_harmonicMean_rpow_of_mem_Icc_neg_one_zero {p : ℝ}
    (hp : p ∈ Set.Icc (-1 : ℝ) 0) {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    harmonicMean (A ^ p) (B ^ p) ≤ harmonicMean A B ^ p := by
  have hconv := (ContinuousLinearMap.convexOn_rpow_neg_one_zero hp).2 hA.ringInverse hB.ringInverse
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only at hconv
  rw [← smul_add, ← smul_add, ← ringInverse_harmonicMean_rpow_eq hA hB p,
    ← ringInverse_harmonicMean_rpow_args_eq hA hB p] at hconv
  exact le_of_ringInverse_le_ringInverse
    (isStrictlyPositive_harmonicMean (IsStrictlyPositive.rpow A p hA)
      (IsStrictlyPositive.rpow B p hB))
    (IsStrictlyPositive.rpow _ p (isStrictlyPositive_harmonicMean hA hB))
    hconv

/-- Reverse harmonic-mean power inequality `H_2(A ^ p, B ^ p) ≤ H_2(A, B) ^ p` for `p ∈ [1, 2]`
and strictly positive `A, B`. -/
theorem harmonicMean_rpow_le_harmonicMean_rpow_of_mem_Icc_one_two {p : ℝ}
    (hp : p ∈ Set.Icc (1 : ℝ) 2) {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    harmonicMean (A ^ p) (B ^ p) ≤ harmonicMean A B ^ p := by
  have hconv := (ContinuousLinearMap.convexOn_rpow hp).2 hA.ringInverse.nonneg
    hB.ringInverse.nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  dsimp only at hconv
  rw [← smul_add, ← smul_add, ← ringInverse_harmonicMean_rpow_eq hA hB p,
    ← ringInverse_harmonicMean_rpow_args_eq hA hB p] at hconv
  exact le_of_ringInverse_le_ringInverse
    (isStrictlyPositive_harmonicMean (IsStrictlyPositive.rpow A p hA)
      (IsStrictlyPositive.rpow B p hB))
    (IsStrictlyPositive.rpow _ p (isStrictlyPositive_harmonicMean hA hB))
    hconv

end HarmonicPowerInequalities

/-! ### Harmonic-Mean Power Conjecture Predicates and Unconditional Endpoint Cases -/

section Conjectures

/-- The open harmonic-mean power inequality conjecture at exponent `p : ℝ` on bounded operators on
a Hilbert space `E` (Frank Hansen, *Linear Algebra and its Applications* 638 (2022), 1–6):
`harmonicMean A B ≤ harmonicMean (A ^ p) (B ^ p) ^ p⁻¹` for all strictly positive
`A, B : E →L[𝕜] E`. -/
def HarmonicMeanRpowConjectureAt (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)]
    [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] (p : ℝ) : Prop :=
  ∀ A B : E →L[𝕜] E, IsStrictlyPositive A → IsStrictlyPositive B →
    harmonicMean A B ≤ harmonicMean (A ^ p) (B ^ p) ^ p⁻¹

lemma harmonicMeanRpowConjectureAt_def (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)]
    [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] (p : ℝ) :
    HarmonicMeanRpowConjectureAt 𝕜 E p =
      (∀ A B : E →L[𝕜] E, IsStrictlyPositive A → IsStrictlyPositive B →
        harmonicMean A B ≤ harmonicMean (A ^ p) (B ^ p) ^ p⁻¹) :=
  rfl

@[simp]
lemma harmonicMeanRpowConjectureAt_iff (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)]
    [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] (p : ℝ) :
    HarmonicMeanRpowConjectureAt 𝕜 E p ↔
      ∀ A B : E →L[𝕜] E, IsStrictlyPositive A → IsStrictlyPositive B →
        harmonicMean A B ≤ harmonicMean (A ^ p) (B ^ p) ^ p⁻¹ :=
  Iff.rfl

/-- Upper-range harmonic-mean power conjecture (Frank Hansen, *Linear Algebra and its Applications*
638 (2022), 1–6) asserting `HarmonicMeanRpowConjectureAt 𝕜 E p` for all `p ∈ [1 / 2, 1]`. -/
def HarmonicMeanRpowUpperConjecture (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)]
    [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] : Prop :=
  ∀ p ∈ Set.Icc (1 / 2 : ℝ) 1, HarmonicMeanRpowConjectureAt 𝕜 E p

lemma harmonicMeanRpowUpperConjecture_def (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)]
    [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] :
    HarmonicMeanRpowUpperConjecture 𝕜 E =
      (∀ p ∈ Set.Icc (1 / 2 : ℝ) 1, HarmonicMeanRpowConjectureAt 𝕜 E p) :=
  rfl

@[simp]
lemma harmonicMeanRpowUpperConjecture_iff (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)]
    [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] :
    HarmonicMeanRpowUpperConjecture 𝕜 E ↔
      ∀ p ∈ Set.Icc (1 / 2 : ℝ) 1, HarmonicMeanRpowConjectureAt 𝕜 E p :=
  Iff.rfl

/-- Lower-range refutation conjecture (Frank Hansen, *Linear Algebra and its Applications* 638
(2022), 1–6) asserting that `HarmonicMeanRpowConjectureAt` fails on `EuclideanSpace ℝ (Fin 2)` for
every `p ∈ (0, 1 / 2)`. -/
def HarmonicMeanRpowLowerNegConjecture : Prop :=
  ∀ p ∈ Set.Ioo (0 : ℝ) (1 / 2), ¬ HarmonicMeanRpowConjectureAt ℝ (EuclideanSpace ℝ (Fin 2)) p

lemma harmonicMeanRpowLowerNegConjecture_def :
    HarmonicMeanRpowLowerNegConjecture =
      (∀ p ∈ Set.Ioo (0 : ℝ) (1 / 2),
        ¬ HarmonicMeanRpowConjectureAt ℝ (EuclideanSpace ℝ (Fin 2)) p) :=
  rfl

@[simp]
lemma harmonicMeanRpowLowerNegConjecture_iff :
    HarmonicMeanRpowLowerNegConjecture ↔
      ∀ p ∈ Set.Ioo (0 : ℝ) (1 / 2),
        ¬ HarmonicMeanRpowConjectureAt ℝ (EuclideanSpace ℝ (Fin 2)) p :=
  Iff.rfl

end Conjectures

section ConjectureBaseCases

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- Unconditional proof under standard Lean axioms of Hansen's harmonic-mean power inequality
`harmonicMean A B ≤ harmonicMean (A ^ p) (B ^ p) ^ p⁻¹` at the endpoint `p = 1 / 2`. -/
theorem hansen_harmonicMean_rpow_at_half : HarmonicMeanRpowConjectureAt 𝕜 E (1 / 2) := by
  intro A B hA hB
  rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num]
  exact harmonicMean_le_harmonicMean_rpow_half_sq hA hB

/-- Unconditional proof under standard Lean axioms of Hansen's harmonic-mean power inequality
`harmonicMean A B ≤ harmonicMean (A ^ p) (B ^ p) ^ p⁻¹` at the endpoint `p = 1`. -/
theorem hansen_harmonicMean_rpow_at_one : HarmonicMeanRpowConjectureAt 𝕜 E 1 := by
  intro A B hA hB
  rw [inv_one, CFC.rpow_one A hA.nonneg, CFC.rpow_one B hB.nonneg,
    CFC.rpow_one _ (harmonicMean_nonneg hA hB)]

end ConjectureBaseCases

/-! ### Power-Mean Inequalities (`1 ≤ p`) -/

section PowerMeans

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- Arithmetic–power mean inequality: for positive semidefinite `A, B` and `1 ≤ p`,
`(1 / 2 : ℝ) • (A + B) ≤ powerMean A B p`. -/
theorem half_smul_add_le_powerMean {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {p : ℝ} (hp : 1 ≤ p) :
    (1 / 2 : ℝ) • (A + B) ≤ powerMean A B p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hinv_mem : p⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr hp0.le, inv_le_one_of_one_le₀ hp⟩
  have hconc := (ContinuousLinearMap.concaveOn_rpow hinv_mem).2 (CFC.rpow_nonneg : 0 ≤ A ^ p)
    (CFC.rpow_nonneg : 0 ≤ B ^ p) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only at hconc
  have hAp_inv : (A ^ p) ^ p⁻¹ = A := by
    rw [CFC.rpow_rpow_of_exponent_nonneg A p p⁻¹ hp0.le (inv_nonneg.mpr hp0.le) hA,
      mul_inv_cancel₀ hp0.ne', CFC.rpow_one A hA]
  have hBp_inv : (B ^ p) ^ p⁻¹ = B := by
    rw [CFC.rpow_rpow_of_exponent_nonneg B p p⁻¹ hp0.le (inv_nonneg.mpr hp0.le) hB,
      mul_inv_cancel₀ hp0.ne', CFC.rpow_one B hB]
  rw [hAp_inv, hBp_inv, ← smul_add, ← smul_add, ← powerMean_def] at hconc
  exact hconc

/-- Weak parallel-sum–power-mean inequality `parallelSum A B ≤ powerMean A B p` for strictly
positive `A, B` and `1 ≤ p`. -/
theorem parallelSum_le_powerMean {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) {p : ℝ} (hp : 1 ≤ p) :
    ContinuousLinearMap.parallelSum A B ≤ powerMean A B p :=
  (parallelSum_le_harmonicMean hA hB).trans
    ((harmonicMean_le_arithmeticMean hA hB).trans
      (half_smul_add_le_powerMean hA.nonneg hB.nonneg hp))

/-- Full four-term mean inequality chain
`parallelSum A B ≤ harmonicMean A B ≤ (1 / 2 : ℝ) • (A + B) ≤ powerMean A B p` for strictly
positive `A, B` and `1 ≤ p`. -/
theorem parallelSum_le_harmonicMean_le_arithmeticMean_le_powerMean {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) {p : ℝ} (hp : 1 ≤ p) :
    ContinuousLinearMap.parallelSum A B ≤ harmonicMean A B ∧
      harmonicMean A B ≤ (1 / 2 : ℝ) • (A + B) ∧
      (1 / 2 : ℝ) • (A + B) ≤ powerMean A B p :=
  ⟨parallelSum_le_harmonicMean hA hB, harmonicMean_le_arithmeticMean hA hB,
    half_smul_add_le_powerMean hA.nonneg hB.nonneg hp⟩

/-- Strict inequality `parallelSum A B < (2 : ℝ) • parallelSum A B` on any nontrivial Hilbert
space for strictly positive `A, B`. -/
theorem parallelSum_lt_two_smul_parallelSum [Nontrivial E] {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    ContinuousLinearMap.parallelSum A B < (2 : ℝ) • ContinuousLinearMap.parallelSum A B := by
  simpa only [harmonicMean_eq_two_smul] using parallelSum_lt_harmonicMean hA hB

/-- Strict parallel-sum–power-mean inequality `parallelSum A B < powerMean A B p` on any
nontrivial Hilbert space for strictly positive `A, B` and `1 ≤ p`. -/
theorem parallelSum_lt_powerMean [Nontrivial E] {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) {p : ℝ} (hp : 1 ≤ p) :
    ContinuousLinearMap.parallelSum A B < powerMean A B p :=
  lt_of_lt_of_le (parallelSum_lt_harmonicMean hA hB)
    ((harmonicMean_le_arithmeticMean hA hB).trans
      (half_smul_add_le_powerMean hA.nonneg hB.nonneg hp))

end PowerMeans

/-! ### Matrix Counterparts via `Matrix.toEuclideanCLM` -/

namespace Matrices

open Matrix

section MatrixHarmonicInequalities

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma toEuclideanCLM_lt_iff {A B : Matrix n n 𝕜} :
    toEuclideanCLM (𝕜 := 𝕜) A < toEuclideanCLM (𝕜 := 𝕜) B ↔ A < B := by
  simp only [lt_iff_le_and_ne, toEuclideanCLM_le_iff,
    (EquivLike.injective (toEuclideanCLM (n := n) (𝕜 := 𝕜))).ne_iff]

private lemma toEuclideanCLM_rpow_of_nonneg {A : Matrix n n 𝕜} (hA : 0 ≤ A)
    {p : ℝ} (hp : 0 ≤ p) :
    (toEuclideanCLM (𝕜 := 𝕜) A) ^ p = toEuclideanCLM (𝕜 := 𝕜) (A ^ p) := by
  let e : Matrix n n 𝕜 ≃⋆ₐ[ℝ] (EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n) :=
    (toEuclideanCLM (n := n) (𝕜 := 𝕜)).restrictScalars ℝ
  have hAe : 0 ≤ e A := (toEuclideanCLM_nonneg_iff A).mpr hA
  rcases eq_or_lt_of_le hp with rfl | hp0
  · change (e A) ^ (0 : ℝ) = e (A ^ (0 : ℝ))
    rw [CFC.rpow_zero _ hAe, CFC.rpow_zero A hA]
    exact (map_one e).symm
  · have hcont : ContinuousOn (fun r : ℝ ↦ r ^ p) (spectrum ℝ A) :=
      continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp0.le
    change (e A) ^ p = e (A ^ p)
    rw [CFC.rpow_eq_cfc_real hAe, CFC.rpow_eq_cfc_real hA]
    exact (e.toStarAlgHom.map_cfc (fun r : ℝ ↦ r ^ p) A hcont Matrix.continuous_toEuclideanCLM
      hA.isSelfAdjoint hAe.isSelfAdjoint).symm

/-- Harmonic-mean power generator inequality for positive definite matrices and any `p : ℝ`. -/
theorem harmonicMean_le_harmonicMean_rpow_mul {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) (p : ℝ) :
    Matrices.harmonicMean A B ≤
      Matrices.harmonicMean (A ^ p) (B ^ p) *
        (Matrices.harmonicMean (A ^ (2 * p - 1)) (B ^ (2 * p - 1)))⁻¹ *
        Matrices.harmonicMean (A ^ p) (B ^ p) := by
  rw [← toEuclideanCLM_le_iff, toEuclideanCLM_harmonicMean, map_mul, map_mul,
    toEuclideanCLM_harmonicMean, ← toEuclideanCLM_ringInverse, toEuclideanCLM_harmonicMean,
    ← toEuclideanCLM_rpow hA p, ← toEuclideanCLM_rpow hB p,
    ← toEuclideanCLM_rpow hA (2 * p - 1), ← toEuclideanCLM_rpow hB (2 * p - 1)]
  exact Papers.arxiv_2107_07935.harmonicMean_le_harmonicMean_rpow_comp
    ((toEuclideanCLM_isStrictlyPositive_iff A).mpr hA)
    ((toEuclideanCLM_isStrictlyPositive_iff B).mpr hB) p

/-- Square-root harmonic-mean inequality
`Matrices.harmonicMean A B ≤ Matrices.harmonicMean (A ^ (1 / 2)) (B ^ (1 / 2)) ^ (2 : ℝ)` for
positive definite matrices `A, B`. -/
theorem harmonicMean_le_harmonicMean_rpow_half_sq {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) :
    Matrices.harmonicMean A B ≤
      Matrices.harmonicMean (A ^ (1 / 2 : ℝ)) (B ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
  have hAp : (A ^ (1 / 2 : ℝ)).PosDef :=
    Matrix.isStrictlyPositive_iff_posDef.mp
      (IsStrictlyPositive.rpow A (1 / 2) hA.isStrictlyPositive)
  have hBp : (B ^ (1 / 2 : ℝ)).PosDef :=
    Matrix.isStrictlyPositive_iff_posDef.mp
      (IsStrictlyPositive.rpow B (1 / 2) hB.isStrictlyPositive)
  rw [← toEuclideanCLM_le_iff, toEuclideanCLM_harmonicMean,
    ← toEuclideanCLM_rpow (posDef_harmonicMean hAp hBp) 2, toEuclideanCLM_harmonicMean,
    ← toEuclideanCLM_rpow hA (1 / 2), ← toEuclideanCLM_rpow hB (1 / 2)]
  exact Papers.arxiv_2107_07935.harmonicMean_le_harmonicMean_rpow_half_sq
    ((toEuclideanCLM_isStrictlyPositive_iff A).mpr hA)
    ((toEuclideanCLM_isStrictlyPositive_iff B).mpr hB)

/-- Matrix harmonic-mean power inequality
`Matrices.harmonicMean A B ^ p ≤ Matrices.harmonicMean (A ^ p) (B ^ p)` for `p ∈ [0, 1]` and
positive definite `A, B`. -/
theorem harmonicMean_rpow_le_harmonicMean_rpow {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    Matrices.harmonicMean A B ^ p ≤ Matrices.harmonicMean (A ^ p) (B ^ p) := by
  rw [← toEuclideanCLM_le_iff, ← toEuclideanCLM_rpow (posDef_harmonicMean hA hB) p,
    toEuclideanCLM_harmonicMean, toEuclideanCLM_harmonicMean,
    ← toEuclideanCLM_rpow hA p, ← toEuclideanCLM_rpow hB p]
  exact Papers.arxiv_2107_07935.harmonicMean_rpow_le_harmonicMean_rpow hp
    ((toEuclideanCLM_isStrictlyPositive_iff A).mpr hA)
    ((toEuclideanCLM_isStrictlyPositive_iff B).mpr hB)

/-- Square-root matrix harmonic-mean inequality
`Matrices.harmonicMean A B ^ (1 / 2) ≤ Matrices.harmonicMean (A ^ (1 / 2)) (B ^ (1 / 2))` for
positive definite `A, B`. -/
theorem harmonicMean_rpow_half_le {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) :
    Matrices.harmonicMean A B ^ (1 / 2 : ℝ) ≤
      Matrices.harmonicMean (A ^ (1 / 2 : ℝ)) (B ^ (1 / 2 : ℝ)) :=
  Matrices.harmonicMean_rpow_le_harmonicMean_rpow ⟨by norm_num, by norm_num⟩ hA hB

/-- Reverse matrix harmonic-mean power inequality
`Matrices.harmonicMean (A ^ p) (B ^ p) ≤ Matrices.harmonicMean A B ^ p` for `p ∈ [-1, 0]` and
positive definite `A, B`. -/
theorem harmonicMean_rpow_le_harmonicMean_rpow_of_mem_Icc_neg_one_zero {p : ℝ}
    (hp : p ∈ Set.Icc (-1 : ℝ) 0) {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    Matrices.harmonicMean (A ^ p) (B ^ p) ≤ Matrices.harmonicMean A B ^ p := by
  rw [← toEuclideanCLM_le_iff, toEuclideanCLM_harmonicMean,
    ← toEuclideanCLM_rpow (posDef_harmonicMean hA hB) p, toEuclideanCLM_harmonicMean,
    ← toEuclideanCLM_rpow hA p, ← toEuclideanCLM_rpow hB p]
  exact Papers.arxiv_2107_07935.harmonicMean_rpow_le_harmonicMean_rpow_of_mem_Icc_neg_one_zero hp
    ((toEuclideanCLM_isStrictlyPositive_iff A).mpr hA)
    ((toEuclideanCLM_isStrictlyPositive_iff B).mpr hB)

/-- Reverse matrix harmonic-mean power inequality
`Matrices.harmonicMean (A ^ p) (B ^ p) ≤ Matrices.harmonicMean A B ^ p` for `p ∈ [1, 2]` and
positive definite `A, B`. -/
theorem harmonicMean_rpow_le_harmonicMean_rpow_of_mem_Icc_one_two {p : ℝ}
    (hp : p ∈ Set.Icc (1 : ℝ) 2) {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    Matrices.harmonicMean (A ^ p) (B ^ p) ≤ Matrices.harmonicMean A B ^ p := by
  rw [← toEuclideanCLM_le_iff, toEuclideanCLM_harmonicMean,
    ← toEuclideanCLM_rpow (posDef_harmonicMean hA hB) p, toEuclideanCLM_harmonicMean,
    ← toEuclideanCLM_rpow hA p, ← toEuclideanCLM_rpow hB p]
  exact Papers.arxiv_2107_07935.harmonicMean_rpow_le_harmonicMean_rpow_of_mem_Icc_one_two hp
    ((toEuclideanCLM_isStrictlyPositive_iff A).mpr hA)
    ((toEuclideanCLM_isStrictlyPositive_iff B).mpr hB)

end MatrixHarmonicInequalities

/-! ### Matrix Harmonic-Mean Power Conjecture Predicates and Endpoint Cases -/

section MatrixConjectures

/-- The open harmonic-mean power inequality conjecture at exponent `p : ℝ` on `Matrix n n 𝕜`
(Frank Hansen, *Linear Algebra and its Applications* 638 (2022), 1–6):
`Matrices.harmonicMean A B ≤ Matrices.harmonicMean (A ^ p) (B ^ p) ^ p⁻¹` for all positive
definite `A, B : Matrix n n 𝕜`. -/
def HarmonicMeanRpowConjectureAt (𝕜 n : Type*) [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (p : ℝ) : Prop :=
  ∀ A B : Matrix n n 𝕜, A.PosDef → B.PosDef →
    Matrices.harmonicMean A B ≤ Matrices.harmonicMean (A ^ p) (B ^ p) ^ p⁻¹

lemma harmonicMeanRpowConjectureAt_def (𝕜 n : Type*) [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (p : ℝ) :
    Matrices.HarmonicMeanRpowConjectureAt 𝕜 n p =
      (∀ A B : Matrix n n 𝕜, A.PosDef → B.PosDef →
        Matrices.harmonicMean A B ≤ Matrices.harmonicMean (A ^ p) (B ^ p) ^ p⁻¹) :=
  rfl

@[simp]
lemma harmonicMeanRpowConjectureAt_iff (𝕜 n : Type*) [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (p : ℝ) :
    Matrices.HarmonicMeanRpowConjectureAt 𝕜 n p ↔
      ∀ A B : Matrix n n 𝕜, A.PosDef → B.PosDef →
        Matrices.harmonicMean A B ≤ Matrices.harmonicMean (A ^ p) (B ^ p) ^ p⁻¹ :=
  Iff.rfl

/-- Upper-range matrix harmonic-mean power conjecture (Frank Hansen, *Linear Algebra and its
Applications* 638 (2022), 1–6) asserting `Matrices.HarmonicMeanRpowConjectureAt 𝕜 n p` for all
`p ∈ [1 / 2, 1]`. -/
def HarmonicMeanRpowUpperConjecture (𝕜 n : Type*) [RCLike 𝕜] [Fintype n] [DecidableEq n] :
    Prop :=
  ∀ p ∈ Set.Icc (1 / 2 : ℝ) 1, Matrices.HarmonicMeanRpowConjectureAt 𝕜 n p

lemma harmonicMeanRpowUpperConjecture_def (𝕜 n : Type*) [RCLike 𝕜] [Fintype n] [DecidableEq n] :
    Matrices.HarmonicMeanRpowUpperConjecture 𝕜 n =
      (∀ p ∈ Set.Icc (1 / 2 : ℝ) 1, Matrices.HarmonicMeanRpowConjectureAt 𝕜 n p) :=
  rfl

@[simp]
lemma harmonicMeanRpowUpperConjecture_iff (𝕜 n : Type*) [RCLike 𝕜] [Fintype n] [DecidableEq n] :
    Matrices.HarmonicMeanRpowUpperConjecture 𝕜 n ↔
      ∀ p ∈ Set.Icc (1 / 2 : ℝ) 1, Matrices.HarmonicMeanRpowConjectureAt 𝕜 n p :=
  Iff.rfl

/-- Lower-range matrix refutation conjecture (Frank Hansen, *Linear Algebra and its Applications*
638 (2022), 1–6) asserting that `Matrices.HarmonicMeanRpowConjectureAt` fails on `2 × 2` real
matrices for every `p ∈ (0, 1 / 2)`. -/
def HarmonicMeanRpowLowerNegConjecture : Prop :=
  ∀ p ∈ Set.Ioo (0 : ℝ) (1 / 2), ¬ Matrices.HarmonicMeanRpowConjectureAt ℝ (Fin 2) p

lemma harmonicMeanRpowLowerNegConjecture_def :
    Matrices.HarmonicMeanRpowLowerNegConjecture =
      (∀ p ∈ Set.Ioo (0 : ℝ) (1 / 2), ¬ Matrices.HarmonicMeanRpowConjectureAt ℝ (Fin 2) p) :=
  rfl

@[simp]
lemma harmonicMeanRpowLowerNegConjecture_iff :
    Matrices.HarmonicMeanRpowLowerNegConjecture ↔
      ∀ p ∈ Set.Ioo (0 : ℝ) (1 / 2), ¬ Matrices.HarmonicMeanRpowConjectureAt ℝ (Fin 2) p :=
  Iff.rfl

/-- Equivalence between `Matrices.HarmonicMeanRpowConjectureAt 𝕜 n p` and
`HarmonicMeanRpowConjectureAt 𝕜 (EuclideanSpace 𝕜 n) p` via `Matrix.toEuclideanCLM`. -/
theorem harmonicMeanRpowConjectureAt_iff_euclideanCLM (𝕜 n : Type*) [RCLike 𝕜] [Fintype n]
    [DecidableEq n] (p : ℝ) :
    Matrices.HarmonicMeanRpowConjectureAt 𝕜 n p ↔
      Papers.arxiv_2107_07935.HarmonicMeanRpowConjectureAt 𝕜 (EuclideanSpace 𝕜 n) p := by
  rw [Matrices.harmonicMeanRpowConjectureAt_iff,
    Papers.arxiv_2107_07935.harmonicMeanRpowConjectureAt_iff]
  constructor
  · intro h A_op B_op hA_op hB_op
    let A := (toEuclideanCLM (n := n) (𝕜 := 𝕜)).symm A_op
    let B := (toEuclideanCLM (n := n) (𝕜 := 𝕜)).symm B_op
    have hA_eq : toEuclideanCLM (𝕜 := 𝕜) A = A_op := StarAlgEquiv.apply_symm_apply _ A_op
    have hB_eq : toEuclideanCLM (𝕜 := 𝕜) B = B_op := StarAlgEquiv.apply_symm_apply _ B_op
    have hA : A.PosDef := (toEuclideanCLM_isStrictlyPositive_iff A).mp (hA_eq.symm ▸ hA_op)
    have hB : B.PosDef := (toEuclideanCLM_isStrictlyPositive_iff B).mp (hB_eq.symm ▸ hB_op)
    have hAp : (A ^ p).PosDef :=
      Matrix.isStrictlyPositive_iff_posDef.mp (IsStrictlyPositive.rpow A p hA.isStrictlyPositive)
    have hBp : (B ^ p).PosDef :=
      Matrix.isStrictlyPositive_iff_posDef.mp (IsStrictlyPositive.rpow B p hB.isStrictlyPositive)
    have hmat := (toEuclideanCLM_le_iff _ _).mpr (h A B hA hB)
    rw [toEuclideanCLM_harmonicMean,
      ← toEuclideanCLM_rpow (posDef_harmonicMean hAp hBp) p⁻¹, toEuclideanCLM_harmonicMean,
      ← toEuclideanCLM_rpow hA p, ← toEuclideanCLM_rpow hB p, hA_eq, hB_eq] at hmat
    exact hmat
  · intro h A B hA hB
    have hAp : (A ^ p).PosDef :=
      Matrix.isStrictlyPositive_iff_posDef.mp (IsStrictlyPositive.rpow A p hA.isStrictlyPositive)
    have hBp : (B ^ p).PosDef :=
      Matrix.isStrictlyPositive_iff_posDef.mp (IsStrictlyPositive.rpow B p hB.isStrictlyPositive)
    have hop := h (toEuclideanCLM (𝕜 := 𝕜) A) (toEuclideanCLM (𝕜 := 𝕜) B)
      ((toEuclideanCLM_isStrictlyPositive_iff A).mpr hA)
      ((toEuclideanCLM_isStrictlyPositive_iff B).mpr hB)
    rwa [← toEuclideanCLM_harmonicMean, toEuclideanCLM_rpow hA p, toEuclideanCLM_rpow hB p,
      ← toEuclideanCLM_harmonicMean, toEuclideanCLM_rpow (posDef_harmonicMean hAp hBp) p⁻¹,
      toEuclideanCLM_le_iff] at hop

end MatrixConjectures

section MatrixPowerMeans

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Unconditional proof under standard Lean axioms of Hansen's matrix harmonic-mean power
inequality at `p = 1 / 2`. -/
theorem hansen_harmonicMean_rpow_at_half : Matrices.HarmonicMeanRpowConjectureAt 𝕜 n (1 / 2) := by
  intro A B hA hB
  rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num]
  exact Matrices.harmonicMean_le_harmonicMean_rpow_half_sq hA hB

/-- Unconditional proof under standard Lean axioms of Hansen's matrix harmonic-mean power
inequality at `p = 1`. -/
theorem hansen_harmonicMean_rpow_at_one : Matrices.HarmonicMeanRpowConjectureAt 𝕜 n 1 := by
  intro A B hA hB
  have hHnn : 0 ≤ Matrices.harmonicMean A B := (posDef_harmonicMean hA hB).posSemidef.nonneg
  rw [inv_one, CFC.rpow_one A hA.posSemidef.nonneg, CFC.rpow_one B hB.posSemidef.nonneg,
    CFC.rpow_one _ hHnn]

/-! ### Matrix Power-Mean Inequalities (`1 ≤ p`) -/

/-- Matrix arithmetic–power mean inequality: for positive semidefinite `A, B` and `1 ≤ p`,
`(1 / 2 : ℝ) • (A + B) ≤ Matrices.powerMean A B p`. -/
theorem half_smul_add_le_powerMean {A B : Matrix n n 𝕜} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {p : ℝ} (hp : 1 ≤ p) :
    (1 / 2 : ℝ) • (A + B) ≤ Matrices.powerMean A B p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let e : Matrix n n 𝕜 ≃⋆ₐ[ℝ] (EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n) :=
    (toEuclideanCLM (n := n) (𝕜 := 𝕜)).restrictScalars ℝ
  rw [← toEuclideanCLM_le_iff]
  change e ((1 / 2 : ℝ) • (A + B)) ≤ e (Matrices.powerMean A B p)
  have hPM : e (Matrices.powerMean A B p) =
      Papers.arxiv_2107_07935.powerMean (e A) (e B) p := by
    have hAp0 : 0 ≤ A ^ p := CFC.rpow_nonneg
    have hBp0 : 0 ≤ B ^ p := CFC.rpow_nonneg
    have hsum0 : 0 ≤ (1 / 2 : ℝ) • (A ^ p + B ^ p) :=
      smul_nonneg (by norm_num) (add_nonneg hAp0 hBp0)
    change toEuclideanCLM (𝕜 := 𝕜) (((1 / 2 : ℝ) • (A ^ p + B ^ p)) ^ p⁻¹) =
      ((1 / 2 : ℝ) • (toEuclideanCLM (𝕜 := 𝕜) A ^ p + toEuclideanCLM (𝕜 := 𝕜) B ^ p)) ^ p⁻¹
    rw [← toEuclideanCLM_rpow_of_nonneg hsum0 (inv_nonneg.mpr hp0.le)]
    change (e ((1 / 2 : ℝ) • (A ^ p + B ^ p))) ^ p⁻¹ =
      ((1 / 2 : ℝ) • (e A ^ p + e B ^ p)) ^ p⁻¹
    rw [map_smul, map_add]
    change ((1 / 2 : ℝ) • (toEuclideanCLM (𝕜 := 𝕜) (A ^ p) +
        toEuclideanCLM (𝕜 := 𝕜) (B ^ p))) ^ p⁻¹ =
      ((1 / 2 : ℝ) • (toEuclideanCLM (𝕜 := 𝕜) A ^ p + toEuclideanCLM (𝕜 := 𝕜) B ^ p)) ^ p⁻¹
    rw [← toEuclideanCLM_rpow_of_nonneg hA hp0.le, ← toEuclideanCLM_rpow_of_nonneg hB hp0.le]
  rw [map_smul, map_add, hPM]
  exact Papers.arxiv_2107_07935.half_smul_add_le_powerMean
    ((toEuclideanCLM_nonneg_iff A).mpr hA) ((toEuclideanCLM_nonneg_iff B).mpr hB) hp

/-- Weak matrix parallel-sum–harmonic-mean inequality
`Matrix.parallelSum A B ≤ Matrices.harmonicMean A B` for positive definite `A, B`. -/
theorem parallelSum_le_harmonicMean {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    Matrix.parallelSum A B ≤ Matrices.harmonicMean A B := by
  rw [← toEuclideanCLM_le_iff, toEuclideanCLM_parallelSum, toEuclideanCLM_harmonicMean]
  exact Papers.arxiv_2107_07935.parallelSum_le_harmonicMean
    ((toEuclideanCLM_isStrictlyPositive_iff A).mpr hA)
    ((toEuclideanCLM_isStrictlyPositive_iff B).mpr hB)

/-- Matrix harmonic–arithmetic mean inequality `Matrices.harmonicMean A B ≤ (1 / 2 : ℝ) • (A + B)`
for positive definite `A, B`. -/
theorem harmonicMean_le_arithmeticMean {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) :
    Matrices.harmonicMean A B ≤ (1 / 2 : ℝ) • (A + B) := by
  let e : Matrix n n 𝕜 ≃⋆ₐ[ℝ] (EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n) :=
    (toEuclideanCLM (n := n) (𝕜 := 𝕜)).restrictScalars ℝ
  rw [← toEuclideanCLM_le_iff, toEuclideanCLM_harmonicMean]
  change Papers.arxiv_2107_07935.harmonicMean (e A) (e B) ≤ e ((1 / 2 : ℝ) • (A + B))
  rw [map_smul, map_add]
  exact Papers.arxiv_2107_07935.harmonicMean_le_arithmeticMean
    ((toEuclideanCLM_isStrictlyPositive_iff A).mpr hA)
    ((toEuclideanCLM_isStrictlyPositive_iff B).mpr hB)

/-- Weak matrix parallel-sum–power-mean inequality
`Matrix.parallelSum A B ≤ Matrices.powerMean A B p` for positive definite `A, B` and `1 ≤ p`. -/
theorem parallelSum_le_powerMean {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    {p : ℝ} (hp : 1 ≤ p) :
    Matrix.parallelSum A B ≤ Matrices.powerMean A B p :=
  (Matrices.parallelSum_le_harmonicMean hA hB).trans
    ((Matrices.harmonicMean_le_arithmeticMean hA hB).trans
      (Matrices.half_smul_add_le_powerMean hA.posSemidef.nonneg hB.posSemidef.nonneg hp))

/-- Full four-term matrix mean inequality chain
`Matrix.parallelSum A B ≤ Matrices.harmonicMean A B ≤ (1 / 2 : ℝ) • (A + B) ≤`
`Matrices.powerMean A B p` for positive definite `A, B` and `1 ≤ p`. -/
theorem parallelSum_le_harmonicMean_le_arithmeticMean_le_powerMean {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) {p : ℝ} (hp : 1 ≤ p) :
    Matrix.parallelSum A B ≤ Matrices.harmonicMean A B ∧
      Matrices.harmonicMean A B ≤ (1 / 2 : ℝ) • (A + B) ∧
      (1 / 2 : ℝ) • (A + B) ≤ Matrices.powerMean A B p :=
  ⟨Matrices.parallelSum_le_harmonicMean hA hB, Matrices.harmonicMean_le_arithmeticMean hA hB,
    Matrices.half_smul_add_le_powerMean hA.posSemidef.nonneg hB.posSemidef.nonneg hp⟩

/-- Strict matrix parallel-sum–harmonic-mean inequality
`Matrix.parallelSum A B < Matrices.harmonicMean A B` for positive definite `A, B` on any nonempty
index type `n`. -/
theorem parallelSum_lt_harmonicMean [Nonempty n] {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) :
    Matrix.parallelSum A B < Matrices.harmonicMean A B := by
  let _ : Nontrivial (EuclideanSpace 𝕜 n) :=
    ⟨⟨EuclideanSpace.single (Classical.arbitrary n) (1 : 𝕜), 0, fun h0 ↦ by
      have hc := congr_arg (fun v : EuclideanSpace 𝕜 n ↦ v (Classical.arbitrary n)) h0
      simp at hc⟩⟩
  rw [← toEuclideanCLM_lt_iff, toEuclideanCLM_parallelSum, toEuclideanCLM_harmonicMean]
  exact Papers.arxiv_2107_07935.parallelSum_lt_harmonicMean
    ((toEuclideanCLM_isStrictlyPositive_iff A).mpr hA)
    ((toEuclideanCLM_isStrictlyPositive_iff B).mpr hB)

/-- Strict matrix inequality
`Matrix.parallelSum A B < (2 : ℝ) • Matrix.parallelSum A B` for positive definite `A, B` on any
nonempty index type `n`. -/
theorem parallelSum_lt_two_smul_parallelSum [Nonempty n] {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) :
    Matrix.parallelSum A B < (2 : ℝ) • Matrix.parallelSum A B := by
  simpa only [Matrices.harmonicMean_def] using Matrices.parallelSum_lt_harmonicMean hA hB

/-- Strict matrix parallel-sum–power-mean inequality
`Matrix.parallelSum A B < Matrices.powerMean A B p` for positive definite `A, B` and `1 ≤ p` on
any nonempty index type `n`. -/
theorem parallelSum_lt_powerMean [Nonempty n] {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) {p : ℝ} (hp : 1 ≤ p) :
    Matrix.parallelSum A B < Matrices.powerMean A B p :=
  lt_of_lt_of_le (Matrices.parallelSum_lt_harmonicMean hA hB)
    ((Matrices.harmonicMean_le_arithmeticMean hA hB).trans
      (Matrices.half_smul_add_le_powerMean hA.posSemidef.nonneg hB.posSemidef.nonneg hp))

end MatrixPowerMeans

end Matrices

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

section InequalitiesWitnesses

/-- Non-commuting `2 × 2` joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with a
nontrivial rank-1 orthogonal projection `P` satisfying all generated operator, harmonic-mean,
and power-mean inequalities simultaneously. -/
theorem exists_inequalities_witness_noncomm_finTwo :
    ∃ A B P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      IsStrictlyPositive A ∧ IsStrictlyPositive B ∧ A ∘L B ≠ B ∘L A ∧
        IsStarProjection P ∧ P ≠ 0 ∧ P ≠ 1 ∧
        ContinuousLinearMap.parallelSum A B ≤ P ∘L A ∘L P + (1 - P) ∘L B ∘L (1 - P) ∧
        ContinuousLinearMap.parallelSum A B ≤
          Ring.inverse (A + B) ∘L (B ∘L A ∘L B + A ∘L B ∘L A) ∘L Ring.inverse (A + B) ∧
        (∀ p : ℝ, ContinuousLinearMap.parallelSum A B ≤
          ContinuousLinearMap.parallelSum (A ^ p) (B ^ p) ∘L
            Ring.inverse (ContinuousLinearMap.parallelSum (A ^ (2 * p - 1)) (B ^ (2 * p - 1))) ∘L
            ContinuousLinearMap.parallelSum (A ^ p) (B ^ p)) ∧
        harmonicMean A B ≤ harmonicMean (A ^ (1 / 2 : ℝ)) (B ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∧
        (∀ p ∈ Set.Icc (0 : ℝ) 1, harmonicMean A B ^ p ≤ harmonicMean (A ^ p) (B ^ p)) ∧
        (∀ p ∈ Set.Icc (1 : ℝ) 2, harmonicMean (A ^ p) (B ^ p) ≤ harmonicMean A B ^ p) ∧
        ContinuousLinearMap.parallelSum A B < (2 : ℝ) • ContinuousLinearMap.parallelSum A B ∧
        (∀ p : ℝ, 1 ≤ p →
          ContinuousLinearMap.parallelSum A B < harmonicMean A B ∧
          harmonicMean A B ≤ (1 / 2 : ℝ) • (A + B) ∧
          (1 / 2 : ℝ) • (A + B) ≤ powerMean A B p ∧
          ContinuousLinearMap.parallelSum A B < powerMean A B p) := by
  obtain ⟨A, B, hA, hB, hnc, -, -, -⟩ := exists_parallelSum_noncomm_finTwo
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    InnerProductSpace.rankOne ℝ e0 e0
  have he0_norm : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  have hP : IsStarProjection P := InnerProductSpace.isStarProjection_rankOne_self he0_norm
  have hPe0 : P e0 = e0 := by
    rw [InnerProductSpace.rankOne_apply, real_inner_self_eq_norm_sq, he0_norm]
    simp
  have hPe1 : P e1 = 0 := by
    have horth : ⟪e0, e1⟫_ℝ = 0 := by simp [e0, e1, EuclideanSpace.inner_single_left]
    rw [InnerProductSpace.rankOne_apply, horth, zero_smul]
  have hP0 : P ≠ 0 := fun h ↦ by
    have hz : e0 = 0 := by simpa [h] using hPe0.symm
    have h0 : ‖e0‖ = 0 := by simp [hz]
    linarith [he0_norm]
  have hP1 : P ≠ 1 := fun h ↦ by
    have hz : (0 : EuclideanSpace ℝ (Fin 2)) = e1 := by
      simpa [h] using hPe1.symm
    have he1_norm : ‖e1‖ = 1 := by simp [e1, PiLp.norm_single]
    have h0 : ‖e1‖ = 0 := by simp [← hz]
    linarith [he1_norm]
  exact ⟨A, B, P, hA, hB, hnc, hP, hP0, hP1,
    parallelSum_le_starProjection hA hB hP,
    parallelSum_le_ringInverse_add_comp hA hB,
    fun p ↦ parallelSum_le_parallelSum_rpow_comp hA hB p,
    harmonicMean_le_harmonicMean_rpow_half_sq hA hB,
    fun p hp ↦ harmonicMean_rpow_le_harmonicMean_rpow hp hA hB,
    fun p hp ↦ harmonicMean_rpow_le_harmonicMean_rpow_of_mem_Icc_one_two hp hA hB,
    parallelSum_lt_two_smul_parallelSum hA hB,
    fun p hp ↦ ⟨parallelSum_lt_harmonicMean hA hB, harmonicMean_le_arithmeticMean hA hB,
      half_smul_add_le_powerMean hA.nonneg hB.nonneg hp, parallelSum_lt_powerMean hA hB hp⟩⟩

/-- Infinite-dimensional joint non-vacuity witness on `ℓ²(ℕ, ℂ)` with a nontrivial rank-1
orthogonal projection `P` satisfying all generated operator, harmonic-mean, and power-mean
inequalities simultaneously. -/
theorem exists_inequalities_witness_l2 :
    ∃ A B P : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      IsStrictlyPositive A ∧ IsStrictlyPositive B ∧ A ≠ B ∧
        IsStarProjection P ∧ P ≠ 0 ∧ P ≠ 1 ∧
        ContinuousLinearMap.parallelSum A B ≤ P ∘L A ∘L P + (1 - P) ∘L B ∘L (1 - P) ∧
        ContinuousLinearMap.parallelSum A B ≤
          Ring.inverse (A + B) ∘L (B ∘L A ∘L B + A ∘L B ∘L A) ∘L Ring.inverse (A + B) ∧
        (∀ p : ℝ, ContinuousLinearMap.parallelSum A B ≤
          ContinuousLinearMap.parallelSum (A ^ p) (B ^ p) ∘L
            Ring.inverse (ContinuousLinearMap.parallelSum (A ^ (2 * p - 1)) (B ^ (2 * p - 1))) ∘L
            ContinuousLinearMap.parallelSum (A ^ p) (B ^ p)) ∧
        harmonicMean A B ≤ harmonicMean (A ^ (1 / 2 : ℝ)) (B ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∧
        (∀ p ∈ Set.Icc (0 : ℝ) 1, harmonicMean A B ^ p ≤ harmonicMean (A ^ p) (B ^ p)) ∧
        (∀ p ∈ Set.Icc (1 : ℝ) 2, harmonicMean (A ^ p) (B ^ p) ≤ harmonicMean A B ^ p) ∧
        ContinuousLinearMap.parallelSum A B < (2 : ℝ) • ContinuousLinearMap.parallelSum A B ∧
        (∀ p : ℝ, 1 ≤ p →
          ContinuousLinearMap.parallelSum A B < harmonicMean A B ∧
          harmonicMean A B ≤ (1 / 2 : ℝ) • (A + B) ∧
          (1 / 2 : ℝ) • (A + B) ≤ powerMean A B p ∧
          ContinuousLinearMap.parallelSum A B < powerMean A B p) := by
  obtain ⟨A, B, hA, hB, hne, -, -, -, -⟩ := exists_l2_parallelSum_witness
  let e0 : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
  let e1 : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 1 (1 : ℂ)
  let P : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := InnerProductSpace.rankOne ℂ e0 e0
  have he0_norm : ‖e0‖ = 1 := by simp [e0, lp.norm_single]
  have he1_norm : ‖e1‖ = 1 := by simp [e1, lp.norm_single]
  have hP : IsStarProjection P := InnerProductSpace.isStarProjection_rankOne_self he0_norm
  have hPe0 : P e0 = e0 := by
    rw [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, he0_norm]
    simp
  have hPe1 : P e1 = 0 := by
    have horth : ⟪e0, e1⟫_ℂ = 0 := by
      dsimp only [e0, e1]
      rw [lp.inner_single_left,
        lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 1 (1 : ℂ) (by decide : (0 : ℕ) ≠ 1),
        inner_zero_right]
    rw [InnerProductSpace.rankOne_apply, horth, zero_smul]
  have hP0 : P ≠ 0 := fun h ↦ by
    have hz : e0 = 0 := by simpa [h] using hPe0.symm
    have h0 : ‖e0‖ = 0 := by simp [hz]
    linarith [he0_norm]
  have hP1 : P ≠ 1 := fun h ↦ by
    have hz : (0 : lp (fun _ : ℕ ↦ ℂ) 2) = e1 := by simpa [h] using hPe1.symm
    have h0 : ‖e1‖ = 0 := by simp [← hz]
    linarith [he1_norm]
  let _ : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) := ⟨⟨e0, 0, fun h ↦ by
    have h0 : ‖e0‖ = 0 := by simp [h]
    linarith [he0_norm]⟩⟩
  exact ⟨A, B, P, hA, hB, hne, hP, hP0, hP1,
    parallelSum_le_starProjection hA hB hP,
    parallelSum_le_ringInverse_add_comp hA hB,
    fun p ↦ parallelSum_le_parallelSum_rpow_comp hA hB p,
    harmonicMean_le_harmonicMean_rpow_half_sq hA hB,
    fun p hp ↦ harmonicMean_rpow_le_harmonicMean_rpow hp hA hB,
    fun p hp ↦ harmonicMean_rpow_le_harmonicMean_rpow_of_mem_Icc_one_two hp hA hB,
    parallelSum_lt_two_smul_parallelSum hA hB,
    fun p hp ↦ ⟨parallelSum_lt_harmonicMean hA hB, harmonicMean_le_arithmeticMean hA hB,
      half_smul_add_le_powerMean hA.nonneg hB.nonneg hp, parallelSum_lt_powerMean hA hB hp⟩⟩

end InequalitiesWitnesses

end Papers.arxiv_2107_07935
