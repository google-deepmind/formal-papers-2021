/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyang Yuan, Hui Zhang, Hongxia Wang,
   "Sparse Sampling Kaczmarz-Motzkin Method with Linear Convergence", arXiv:2101.04807 (v2),
   https://arxiv.org/abs/2101.04807, DOI: https://doi.org/10.1002/mma.7990. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2101_04807.ErrorBound

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Noiseless Linear Convergence of the SSKM Method

Formalization of the noiseless Section 4.2 convergence analysis (``, `\eqref{a1}`,
`\eqref{A2}`, and the `\gamma_k` Remark) of Ziyang Yuan, Hui Zhang, and Hongxia Wang,
*Sparse Sampling Kaczmarz-Motzkin Method with Linear Convergence* (`arXiv:2101.04807v2`,
`docsiamart.tex`) under standard Lean axioms.

## Main declarations

- **Subset combinatorics & dynamic ratio `\gamma_k`**:
  - `Papers.arxiv_2101_04807.sum_powersetCard_sum_eq_choose_mul`,
    `Papers.arxiv_2101_04807.beta_div_m_mul_choose`,
    `Papers.arxiv_2101_04807.sum_powersetCard_submatrixSq_eq`,
    `Papers.arxiv_2101_04807.gammaRatio`,
    `Papers.arxiv_2101_04807.one_le_gammaRatio`,
    `Papers.arxiv_2101_04807.gammaRatio_le`,
    `Papers.arxiv_2101_04807.sum_greedy_resSq_eq_div_gammaRatio`,
    `Papers.arxiv_2101_04807.gammaRatio_eq_one_of_unique_nonzero_residual`,
    `Papers.arxiv_2101_04807.gammaRatio_eq_beta_of_const_residual`.
- **Contraction rate & noiseless linear convergence (``)**:
  - `Papers.arxiv_2101_04807.sskmContractionFactor`,
    `Papers.arxiv_2101_04807.sskmContractionFactor_le_one`,
    `Papers.arxiv_2101_04807.sskmContractionFactor_lt_one`,
    `Papers.arxiv_2101_04807.sskmContractionFactor_mono_gamma`,
    `Papers.arxiv_2101_04807.sskmContractionFactor_nonneg_of_le`,
    `Papers.arxiv_2101_04807.sskmContractionFactor_gamma_eq_one`,
    `Papers.arxiv_2101_04807.one_sub_sskmContractionFactor_mul_bregmanDist_le`,
    `Papers.arxiv_2101_04807.distExpect_sskmTransitionDist_eq`,
    `Papers.arxiv_2101_04807.conditional_bregmanDist_sskmTransitionDist_le`,
    `Papers.arxiv_2101_04807.sskmStateDist_bregmanDist_expect_succ_le`,
    `Papers.arxiv_2101_04807.sskmContractionFactor_gammaRatio_nonneg_of_pos`,
    `Papers.arxiv_2101_04807.sskmStateDist_bregmanDist_expect_succ_le_of_gammaBound`,
    `Papers.arxiv_2101_04807.supportGammaSup`,
    `Papers.arxiv_2101_04807.sskmStateDist_bregmanDist_expect_succ_le_supportGammaSup`,
    `Papers.arxiv_2101_04807.sskmStateDist_bregmanDist_expect_succ_le_worstCase`,
    `Papers.arxiv_2101_04807.sskmStateDist_bregmanDist_expect_le_prod`,
    `Papers.arxiv_2101_04807.norm_expect_le_sqrt_two_mul_bregmanDist_expect`,
    `Papers.arxiv_2101_04807.sskmStateDist_norm_sub_expect_le`,
    `Papers.arxiv_2101_04807.sskmStateDist_bregmanDist_expect_le_supportGammaSup`,
    `Papers.arxiv_2101_04807.sskmStateDist_norm_sub_expect_le_supportGammaSup`,
    `Papers.arxiv_2101_04807.sskmStateDist_bregmanDist_expect_le_worstCase`,
    `Papers.arxiv_2101_04807.sskmStateDist_norm_sub_expect_le_worstCase`.
- **Section 3.1 sampling limits & Table 1 RK/SRK rate specializations**:
  - `Papers.arxiv_2101_04807.greedyRowIndex_singleton`,
    `Papers.arxiv_2101_04807.sskmSubsetProb_one`,
    `Papers.arxiv_2101_04807.distExpect_sskmTransitionDist_one`,
    `Papers.arxiv_2101_04807.sskmSubsetProb_self`,
    `Papers.arxiv_2101_04807.sskmSamplingDist_self`,
    `Papers.arxiv_2101_04807.sskmTransitionDist_self`,
    `Papers.arxiv_2101_04807.sskmContractionFactor_beta_one`,
    `Papers.arxiv_2101_04807.sskmStateDist_bregmanDist_expect_le_srk`,
    `Papers.arxiv_2101_04807.sskmStateDist_norm_sq_expect_le_rk`.

## Source correspondence

Anchored to `docsiamart.tex` (`arXiv:2101.04807v2`):
- Section 3.1 (`lines 399–400`): `\beta_k = 1` randomized Kaczmarz reduction
  (`sskmSubsetProb_one`, `distExpect_sskmTransitionDist_one`) and `\beta_k = m` Motzkin reduction
  (`sskmSubsetProb_self`, `sskmSamplingDist_self`, `sskmTransitionDist_self`).
- Table 1 (`lines 221, 225`): RK (`\lambda = 0`, `sskmStateDist_norm_sq_expect_le_rk`) and SRK
  (`sskmContractionFactor_beta_one`, `sskmStateDist_bregmanDist_expect_le_srk`) rate reductions at
  `\beta_k = 1`.
- Section 4.2, Theorem `` & `\eqref{a1}` (`lines 476–490`):
  `sskmStateDist_bregmanDist_expect_succ_le`,
  `sskmStateDist_bregmanDist_expect_succ_le_of_gammaBound`,
  `sskmStateDist_bregmanDist_expect_succ_le_supportGammaSup`,
  `sskmStateDist_bregmanDist_expect_succ_le_worstCase`,
  `sskmStateDist_bregmanDist_expect_le_prod`,
  `sskmStateDist_bregmanDist_expect_le_supportGammaSup`,
  `sskmStateDist_bregmanDist_expect_le_worstCase`.
- Estimate `\eqref{A2}` (`line 493`):
  `sskmStateDist_norm_sub_expect_le`,
  `sskmStateDist_norm_sub_expect_le_supportGammaSup`,
  `sskmStateDist_norm_sub_expect_le_worstCase`.
- Remark on `1 \le \gamma_k \le \beta_k` & `\gamma_k = 1` (`lines 496–502`):
  `one_le_gammaRatio`, `gammaRatio_le`, `gammaRatio_eq_beta_of_const_residual`,
  `gammaRatio_eq_one_of_unique_nonzero_residual`, `sskmContractionFactor_gamma_eq_one`.

## Formalization notes

1. `\eqref{a1}` (`line 489`) pulls random `q_k(\gamma_k(\mathbf{x}_k))` out of
   `\mathbb{E}[q_k D_k]`; valid unconditional recursions use any deterministic upper bound
   `\Gamma_k \ge \gamma_k` on non-converged support points (such as `supportGammaSup` or
   worst-case `\Gamma_k = \beta_k`), or the exact rate `q_k` when `\beta_k = 1`.
2. `\eqref{A2}` (`line 493`) prints `2\lambda\Vert\hat{\mathbf{x}}\Vert_1^2` instead of
   `2\lambda\Vert\hat{\mathbf{x}}\Vert_1` and `\prod_{i=0}^k q_k^{1/2}` instead of
   `\prod_{i=0}^k q_i^{1/2}`.
3. Remark (`lines 499–500`) drops `\beta_k / m` from the `\gamma_k = 1` contraction factor.
-/

public section

namespace Papers.arxiv_2101_04807

open Filter Finset Matrix PaperLib Set Topology
open scoped BigOperators InnerProductSpace Matrix

/-! ### Subset combinatorics and the dynamic residual ratio `γ_k` -/

section CombinatoricsAndGamma

/-- Double-counting identity on `β`-element subsets of `Fin m`: for `1 ≤ β`,
`∑ τ ∈ powersetCard β univ, ∑ i ∈ τ, f i = Nat.choose (m - 1) (β - 1) * ∑ i : Fin m, f i`. -/
theorem sum_powersetCard_sum_eq_choose_mul {m β : ℕ} (hβ : 1 ≤ β) (f : Fin m → ℝ) :
    ∑ τ ∈ Finset.powersetCard β (Finset.univ : Finset (Fin m)), ∑ i ∈ τ, f i =
      (Nat.choose (m - 1) (β - 1) : ℝ) * ∑ i : Fin m, f i := by
  classical
  have hswap :
      (∑ τ ∈ Finset.powersetCard β (Finset.univ : Finset (Fin m)), ∑ i ∈ τ, f i) =
        ∑ i : Fin m, ∑ τ ∈ Finset.powersetCard β (Finset.univ : Finset (Fin m)),
          if i ∈ τ then f i else 0 := by
    calc
      ∑ τ ∈ Finset.powersetCard β (Finset.univ : Finset (Fin m)), ∑ i ∈ τ, f i
          = ∑ τ ∈ Finset.powersetCard β (Finset.univ : Finset (Fin m)),
              ∑ i : Fin m, if i ∈ τ then f i else 0 :=
            Finset.sum_congr rfl fun τ _ ↦
              (by rw [Finset.univ_inter] :
                (∑ i ∈ τ, f i) = ∑ i ∈ Finset.univ ∩ τ, f i).trans
                (Finset.sum_ite_mem Finset.univ τ f).symm
      _ = ∑ i : Fin m, ∑ τ ∈ Finset.powersetCard β (Finset.univ : Finset (Fin m)),
              if i ∈ τ then f i else 0 :=
            Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfilt :
      (∑ τ ∈ Finset.powersetCard β (Finset.univ : Finset (Fin m)), if i ∈ τ then f i else 0) =
        (#((Finset.powersetCard β (Finset.univ : Finset (Fin m))).filter
            ({i} ⊆ ·)) : ℝ) * f i := by
    rw [← Finset.sum_filter (p := fun τ ↦ i ∈ τ), Finset.sum_const, nsmul_eq_mul]
    have heq : (Finset.powersetCard β (Finset.univ : Finset (Fin m))).filter (fun τ ↦ i ∈ τ) =
        (Finset.powersetCard β (Finset.univ : Finset (Fin m))).filter ({i} ⊆ ·) := by
      ext τ; simp [Finset.singleton_subset_iff]
    rw [heq]
  have hcard :
      #((Finset.powersetCard β (Finset.univ : Finset (Fin m))).filter ({i} ⊆ ·)) =
        Nat.choose (m - 1) (β - 1) := by
    simpa using Finset.card_filter_powersetCard_subset ({i} : Finset (Fin m)) Finset.univ β
      (Finset.subset_univ _) (by simpa using hβ)
  rw [hfilt, hcard]

/-- Pascal absorption identity over `ℝ`: for `1 ≤ β ≤ m`,
`((β : ℝ) / m) * Nat.choose m β = Nat.choose (m - 1) (β - 1)`. -/
theorem beta_div_m_mul_choose {m β : ℕ} (hβ1 : 1 ≤ β) (hβm : β ≤ m) :
    ((β : ℝ) / (m : ℝ)) * (Nat.choose m β : ℝ) = (Nat.choose (m - 1) (β - 1) : ℝ) := by
  have hm : 0 < m := hβ1.trans hβm
  obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Nat.succ_eq_add_one] at hm'
  subst hm'
  obtain ⟨β', hβ'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : β ≠ 0)
  rw [Nat.succ_eq_add_one] at hβ'
  subst hβ'
  have hnat := Nat.add_one_mul_choose_eq m' β'
  have hcast : ((m' + 1 : ℕ) : ℝ) * (Nat.choose m' β' : ℝ) =
      (Nat.choose (m' + 1) (β' + 1) : ℝ) * ((β' + 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hm_ne : ((m' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel]
  rw [div_mul_eq_mul_div, div_eq_iff hm_ne]
  linarith

/-- Sum of `β`-subset squared row residuals normalized by the full squared residual norm:
`∑ τ ∈ powersetCard β univ, ∑ i ∈ τ, (⟪rowVec A i, x⟫ - b i)^2
  = ((β : ℝ) / m * Nat.choose m β) * ‖A x - b‖^2`. -/
theorem sum_powersetCard_submatrixSq_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) {β : ℕ} (hβ1 : 1 ≤ β) (hβm : β ≤ m) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ τ ∈ Finset.powersetCard β (Finset.univ : Finset (Fin m)),
        ∑ i ∈ τ, (⟪rowVec A i, x⟫_ℝ - b i) ^ 2 =
      ((β : ℝ) / (m : ℝ) * (Nat.choose m β : ℝ)) *
        ‖Matrix.toEuclideanLin A x - WithLp.toLp 2 b‖ ^ 2 := by
  rw [sum_powersetCard_sum_eq_choose_mul hβ1 (fun i ↦ (⟪rowVec A i, x⟫_ℝ - b i) ^ 2),
    ← norm_toEuclideanLin_sub_sq, beta_div_m_mul_choose hβ1 hβm]

/-- Dynamic residual ratio `γ_k(x) = ∑ τ, ‖A_τ x - b_τ‖_2^2 / ∑ τ, ‖A_τ x - b_τ‖_∞^2`, guarded to
return `1` when the denominator vanishes. -/
@[expose]
noncomputable def gammaRatio {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (β : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let resSq : Fin m → ℝ := fun i ↦ (⟪rowVec A i, x⟫_ℝ - b i) ^ 2
  let den : ℝ := ∑ τ ∈ (Finset.powersetCard β (Finset.univ : Finset (Fin m))).attach,
    if hτ : τ.1.Nonempty then resSq (greedyRowIndex A b x τ.1 hτ) else 0
  if den = 0 then 1
  else (∑ τ ∈ Finset.powersetCard β (Finset.univ : Finset (Fin m)), ∑ i ∈ τ, resSq i) / den

/-- Unfolding formula for `gammaRatio`. -/
lemma gammaRatio_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (β : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    gammaRatio A b β x =
      let resSq : Fin m → ℝ := fun i ↦ (⟪rowVec A i, x⟫_ℝ - b i) ^ 2
      let den : ℝ := ∑ τ ∈ (Finset.powersetCard β (Finset.univ : Finset (Fin m))).attach,
        if hτ : τ.1.Nonempty then resSq (greedyRowIndex A b x τ.1 hτ) else 0
      if den = 0 then 1
      else (∑ τ ∈ Finset.powersetCard β (Finset.univ : Finset (Fin m)), ∑ i ∈ τ, resSq i) / den :=
  rfl

private lemma greedy_resSq_le_submatrix_sum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) {β : ℕ} (hβ1 : 1 ≤ β) :
    (∑ τ ∈ (Finset.powersetCard β (Finset.univ : Finset (Fin m))).attach,
        if hτ : τ.1.Nonempty then (⟪rowVec A (greedyRowIndex A b x τ.1 hτ), x⟫_ℝ -
          b (greedyRowIndex A b x τ.1 hτ)) ^ 2 else 0) ≤
      ∑ τ ∈ Finset.powersetCard β (Finset.univ : Finset (Fin m)),
        ∑ i ∈ τ, (⟪rowVec A i, x⟫_ℝ - b i) ^ 2 := by
  rw [← Finset.sum_attach (Finset.powersetCard β (Finset.univ : Finset (Fin m)))
    (fun τ ↦ ∑ i ∈ τ, (⟪rowVec A i, x⟫_ℝ - b i) ^ 2)]
  refine Finset.sum_le_sum fun τ _ ↦ ?_
  have hτ : τ.1.Nonempty :=
    Finset.card_pos.mp (hβ1.trans_eq (Finset.mem_powersetCard.mp τ.2).2.symm)
  rw [dite_eq_left hτ]
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (⟪rowVec A i, x⟫_ℝ - b i))
    (greedyRowIndex_mem A b x hτ)

private lemma submatrix_sum_le_beta_mul_greedy_resSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) {β : ℕ} (hβ1 : 1 ≤ β) :
    (∑ τ ∈ Finset.powersetCard β (Finset.univ : Finset (Fin m)),
        ∑ i ∈ τ, (⟪rowVec A i, x⟫_ℝ - b i) ^ 2) ≤
      (β : ℝ) * ∑ τ ∈ (Finset.powersetCard β (Finset.univ : Finset (Fin m))).attach,
        if hτ : τ.1.Nonempty then (⟪rowVec A (greedyRowIndex A b x τ.1 hτ), x⟫_ℝ -
          b (greedyRowIndex A b x τ.1 hτ)) ^ 2 else 0 := by
  rw [← Finset.sum_attach (Finset.powersetCard β (Finset.univ : Finset (Fin m)))
    (fun τ ↦ ∑ i ∈ τ, (⟪rowVec A i, x⟫_ℝ - b i) ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun τ _ ↦ ?_
  have hτ_card : τ.1.card = β := (Finset.mem_powersetCard.mp τ.2).2
  have hτ : τ.1.Nonempty := Finset.card_pos.mp (hβ1.trans_eq hτ_card.symm)
  rw [dite_eq_left hτ]
  calc ∑ i ∈ τ.1, (⟪rowVec A i, x⟫_ℝ - b i) ^ 2
      ≤ ∑ _i ∈ τ.1, (⟪rowVec A (greedyRowIndex A b x τ.1 hτ), x⟫_ℝ -
          b (greedyRowIndex A b x τ.1 hτ)) ^ 2 :=
        Finset.sum_le_sum fun i hi ↦ sq_sub_le_greedyRowIndex A b x hτ i hi
    _ = (β : ℝ) * (⟪rowVec A (greedyRowIndex A b x τ.1 hτ), x⟫_ℝ -
          b (greedyRowIndex A b x τ.1 hτ)) ^ 2 := by
        rw [Finset.sum_const, hτ_card, nsmul_eq_mul]

private lemma greedyResSqDenom_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (β : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ∑ τ ∈ (Finset.powersetCard β (Finset.univ : Finset (Fin m))).attach,
      if hτ : τ.1.Nonempty then (⟪rowVec A (greedyRowIndex A b x τ.1 hτ), x⟫_ℝ -
        b (greedyRowIndex A b x τ.1 hτ)) ^ 2 else 0 :=
  Finset.sum_nonneg fun _ _ ↦ by
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl

private lemma gammaRatio_cases {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (β : ℕ) (x : EuclideanSpace ℝ (Fin n)) {P : ℝ → Prop} (h1 : P 1)
    (hpos : ∀ den : ℝ, 0 < den →
      den = (∑ τ ∈ (Finset.powersetCard β (Finset.univ : Finset (Fin m))).attach,
        if hτ : τ.1.Nonempty then (⟪rowVec A (greedyRowIndex A b x τ.1 hτ), x⟫_ℝ -
          b (greedyRowIndex A b x τ.1 hτ)) ^ 2 else 0) →
      P ((∑ τ ∈ Finset.powersetCard β (Finset.univ : Finset (Fin m)),
        ∑ i ∈ τ, (⟪rowVec A i, x⟫_ℝ - b i) ^ 2) / den)) :
    P (gammaRatio A b β x) := by
  rw [gammaRatio_def]
  dsimp only
  split_ifs with hden
  · exact h1
  · exact hpos _ (lt_of_le_of_ne (greedyResSqDenom_nonneg A b β x) (Ne.symm hden)) rfl

/-- Lower bound `1 ≤ gammaRatio A b β x` whenever `1 ≤ β`. -/
theorem one_le_gammaRatio {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {β : ℕ} (hβ1 : 1 ≤ β) (x : EuclideanSpace ℝ (Fin n)) :
    1 ≤ gammaRatio A b β x :=
  gammaRatio_cases A b β x (P := (1 ≤ ·)) le_rfl fun _ hden_pos hden_eq ↦
    (one_le_div hden_pos).mpr (hden_eq ▸ greedy_resSq_le_submatrix_sum A b x hβ1)

/-- Upper bound `gammaRatio A b β x ≤ β` whenever `1 ≤ β`. -/
theorem gammaRatio_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {β : ℕ} (hβ1 : 1 ≤ β) (x : EuclideanSpace ℝ (Fin n)) :
    gammaRatio A b β x ≤ β :=
  gammaRatio_cases A b β x (P := (· ≤ (β : ℝ))) (by exact_mod_cast hβ1)
    fun _ hden_pos hden_eq ↦
      (div_le_iff₀ hden_pos).mpr (hden_eq ▸ submatrix_sum_le_beta_mul_greedy_resSq A b x hβ1)

/-- When `β = 1`, `gammaRatio A b 1 x = 1` unconditionally. -/
@[simp, grind =]
theorem gammaRatio_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : gammaRatio A b 1 x = 1 :=
  le_antisymm (by simpa using gammaRatio_le A b le_rfl x) (one_le_gammaRatio A b le_rfl x)

/-- Exact residual sum-of-max-squares identity in terms of `gammaRatio`: for `1 ≤ β ≤ m`,
`∑ τ ∈ (powersetCard β univ).attach, resSq (greedyRowIndex τ)
  = ((β : ℝ) / m * Nat.choose m β) * ‖A x - b‖^2 / gammaRatio A b β x`. -/
theorem sum_greedy_resSq_eq_div_gammaRatio {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) {β : ℕ} (hβ1 : 1 ≤ β) (hβm : β ≤ m) (x : EuclideanSpace ℝ (Fin n)) :
    (∑ τ ∈ (Finset.powersetCard β (Finset.univ : Finset (Fin m))).attach,
        (⟪rowVec A (greedyRowIndex A b x τ.1
            (Finset.card_pos.mp (hβ1.trans_eq (Finset.mem_powersetCard.mp τ.2).2.symm))),
            x⟫_ℝ -
          b (greedyRowIndex A b x τ.1
            (Finset.card_pos.mp (hβ1.trans_eq (Finset.mem_powersetCard.mp τ.2).2.symm)))) ^ 2) =
      ((β : ℝ) / (m : ℝ) * (Nat.choose m β : ℝ)) *
        ‖Matrix.toEuclideanLin A x - WithLp.toLp 2 b‖ ^ 2 / gammaRatio A b β x := by
  have hcongr :
      (∑ τ ∈ (Finset.powersetCard β (Finset.univ : Finset (Fin m))).attach,
        (⟪rowVec A (greedyRowIndex A b x τ.1
            (Finset.card_pos.mp (hβ1.trans_eq (Finset.mem_powersetCard.mp τ.2).2.symm))),
            x⟫_ℝ -
          b (greedyRowIndex A b x τ.1
            (Finset.card_pos.mp (hβ1.trans_eq (Finset.mem_powersetCard.mp τ.2).2.symm)))) ^ 2) =
      ∑ τ ∈ (Finset.powersetCard β (Finset.univ : Finset (Fin m))).attach,
        if hτ : τ.1.Nonempty then (⟪rowVec A (greedyRowIndex A b x τ.1 hτ), x⟫_ℝ -
          b (greedyRowIndex A b x τ.1 hτ)) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hτ : τ.1.Nonempty :=
      Finset.card_pos.mp (hβ1.trans_eq (Finset.mem_powersetCard.mp τ.2).2.symm)
    rw [dite_eq_left hτ]
  rw [hcongr]
  set den : ℝ := ∑ τ ∈ (Finset.powersetCard β (Finset.univ : Finset (Fin m))).attach,
    if hτ : τ.1.Nonempty then (⟪rowVec A (greedyRowIndex A b x τ.1 hτ), x⟫_ℝ -
      b (greedyRowIndex A b x τ.1 hτ)) ^ 2 else 0
  have hnum := sum_powersetCard_submatrixSq_eq A b hβ1 hβm x
  by_cases hden : den = 0
  · have hsub_sum : ∑ τ ∈ Finset.powersetCard β (Finset.univ : Finset (Fin m)),
        ∑ i ∈ τ, (⟪rowVec A i, x⟫_ℝ - b i) ^ 2 = 0 := by
      have hge := submatrix_sum_le_beta_mul_greedy_resSq A b x hβ1
      change _ ≤ (β : ℝ) * den at hge
      rw [hden, mul_zero] at hge
      exact le_antisymm hge (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [hsub_sum] at hnum
    have hgr : gammaRatio A b β x = 1 := by
      rw [gammaRatio_def]
      dsimp only
      exact ite_eq_left hden
    rw [hden, ← hnum, hgr, div_one]
  · have hgr : gammaRatio A b β x =
        ((β : ℝ) / (m : ℝ) * (Nat.choose m β : ℝ)) *
          ‖Matrix.toEuclideanLin A x - WithLp.toLp 2 b‖ ^ 2 / den := by
      rw [gammaRatio_def]
      dsimp only
      rw [ite_eq_right hden, hnum]
    rw [hgr]
    have hnum_ne : ((β : ℝ) / (m : ℝ) * (Nat.choose m β : ℝ)) *
        ‖Matrix.toEuclideanLin A x - WithLp.toLp 2 b‖ ^ 2 ≠ 0 := by
      intro h0
      rw [← hnum] at h0
      have hle := greedy_resSq_le_submatrix_sum A b x hβ1
      change den ≤ _ at hle
      exact hden (le_antisymm (h0 ▸ hle) (greedyResSqDenom_nonneg A b β x))
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ den hnum_ne]

/-- Lower-bound attainment (`γ_k = 1`): if at most one row index `i₀` has nonzero residual
`(⟪rowVec A i, x⟫ - b i)^2`, then `gammaRatio A b β x = 1`. -/
theorem gammaRatio_eq_one_of_unique_nonzero_residual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) {β : ℕ} (hβ1 : 1 ≤ β) (x : EuclideanSpace ℝ (Fin n)) (i₀ : Fin m)
    (hi₀ : ∀ i : Fin m, i ≠ i₀ → ⟪rowVec A i, x⟫_ℝ - b i = 0) :
    gammaRatio A b β x = 1 := by
  refine le_antisymm ?_ (one_le_gammaRatio A b hβ1 x)
  refine gammaRatio_cases A b β x (P := (· ≤ 1)) le_rfl fun den hden_pos hden_eq ↦ ?_
  refine (div_le_one hden_pos).mpr ?_
  rw [hden_eq, ← Finset.sum_attach (Finset.powersetCard β (Finset.univ : Finset (Fin m)))
    (fun τ ↦ ∑ i ∈ τ, (⟪rowVec A i, x⟫_ℝ - b i) ^ 2)]
  refine Finset.sum_le_sum fun τ _ ↦ ?_
  have hτ : τ.1.Nonempty :=
    Finset.card_pos.mp (hβ1.trans_eq (Finset.mem_powersetCard.mp τ.2).2.symm)
  rw [dite_eq_left hτ]
  by_cases hmem : i₀ ∈ τ.1
  · have hsum_i₀ : ∑ i ∈ τ.1, (⟪rowVec A i, x⟫_ℝ - b i) ^ 2 =
        (⟪rowVec A i₀, x⟫_ℝ - b i₀) ^ 2 := by
      refine (Finset.sum_eq_single i₀ (fun i _ hii₀ ↦ ?_) fun hnot ↦ absurd hmem hnot).trans rfl
      rw [hi₀ i hii₀, zero_pow two_ne_zero]
    rw [hsum_i₀]
    exact sq_sub_le_greedyRowIndex A b x hτ i₀ hmem
  · have hzero : ∑ i ∈ τ.1, (⟪rowVec A i, x⟫_ℝ - b i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [hi₀ i fun heq ↦ hmem (heq ▸ hi), zero_pow two_ne_zero]
    rw [hzero]
    exact sq_nonneg _

/-- Upper-bound attainment (`γ_k = β_k`): when all squared residuals `(⟪rowVec A i, x⟫ - b i)^2`
equal a positive constant `c > 0` and `1 ≤ β ≤ m`, `gammaRatio A b β x = β`. -/
theorem gammaRatio_eq_beta_of_const_residual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) {β : ℕ} (hβ1 : 1 ≤ β) (hβm : β ≤ m) (x : EuclideanSpace ℝ (Fin n))
    {c : ℝ} (hc_pos : 0 < c) (hconst : ∀ i : Fin m, (⟪rowVec A i, x⟫_ℝ - b i) ^ 2 = c) :
    gammaRatio A b β x = β := by
  have hden_val :
      (∑ τ ∈ (Finset.powersetCard β (Finset.univ : Finset (Fin m))).attach,
        if hτ : τ.1.Nonempty then (⟪rowVec A (greedyRowIndex A b x τ.1 hτ), x⟫_ℝ -
          b (greedyRowIndex A b x τ.1 hτ)) ^ 2 else 0) = (Nat.choose m β : ℝ) * c := by
    have hterm : ∀ τ ∈ (Finset.powersetCard β (Finset.univ : Finset (Fin m))).attach,
        (if hτ : τ.1.Nonempty then (⟪rowVec A (greedyRowIndex A b x τ.1 hτ), x⟫_ℝ -
          b (greedyRowIndex A b x τ.1 hτ)) ^ 2 else 0) = c := fun τ _ ↦ by
      have hτ : τ.1.Nonempty :=
        Finset.card_pos.mp (hβ1.trans_eq (Finset.mem_powersetCard.mp τ.2).2.symm)
      rw [dite_eq_left hτ, hconst]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_attach, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnum_val :
      ∑ τ ∈ Finset.powersetCard β (Finset.univ : Finset (Fin m)),
        ∑ i ∈ τ, (⟪rowVec A i, x⟫_ℝ - b i) ^ 2 = (Nat.choose m β : ℝ) * (β * c) := by
    have hterm : ∀ τ ∈ Finset.powersetCard β (Finset.univ : Finset (Fin m)),
        ∑ i ∈ τ, (⟪rowVec A i, x⟫_ℝ - b i) ^ 2 = β * c := fun τ hτ ↦ by
      rw [Finset.sum_congr rfl fun i _ ↦ hconst i, Finset.sum_const,
        (Finset.mem_powersetCard.mp hτ).2, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hchoose_pos : (0 : ℝ) < (Nat.choose m β : ℝ) := by
    exact_mod_cast Nat.choose_pos hβm
  have hden_ne : (Nat.choose m β : ℝ) * c ≠ 0 := (mul_pos hchoose_pos hc_pos).ne'
  rw [gammaRatio_def]
  dsimp only
  rw [hden_val, hnum_val, ite_eq_right hden_ne]
  field_simp [hchoose_pos.ne', hc_pos.ne']

end CombinatoricsAndGamma

/-! ### Noiseless linear convergence -/

section NoiselessConvergence

/-- One-step contraction factor `q_k` for the sparse sampling Kaczmarz-Motzkin method:
- `1 - (β * σ̃_min(A)^2 / (2 * γ * m)) * (|xHat|_min / (|xHat|_min + 2 * lam))` for `0 < lam`,
- `1 - (β * σ_min^+(A)^2) / (γ * m)` for `lam = 0`. -/
@[expose]
noncomputable def sskmContractionFactor {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ)
    (β : ℕ) (γ : ℝ) (xHat : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if 0 < lam then
    1 - ((β : ℝ) * submatrixSmallestNonzeroSingularValue A ^ 2 / (2 * γ * (m : ℝ))) *
      (absMinNonzero xHat / (absMinNonzero xHat + 2 * lam))
  else
    1 - ((β : ℝ) *
        (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue ^ 2) /
      (γ * (m : ℝ))

/-- Unfolding formula for `sskmContractionFactor`. -/
lemma sskmContractionFactor_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ)
    (β : ℕ) (γ : ℝ) (xHat : EuclideanSpace ℝ (Fin n)) :
    sskmContractionFactor A lam β γ xHat =
      if 0 < lam then
        1 - ((β : ℝ) * submatrixSmallestNonzeroSingularValue A ^ 2 / (2 * γ * (m : ℝ))) *
          (absMinNonzero xHat / (absMinNonzero xHat + 2 * lam))
      else
        1 - ((β : ℝ) *
            (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue ^ 2) /
          (γ * (m : ℝ)) := rfl

/-- Evaluation of `sskmContractionFactor` in the `0 < lam` regime. -/
lemma sskmContractionFactor_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {lam : ℝ}
    (hlam : 0 < lam) (β : ℕ) (γ : ℝ) (xHat : EuclideanSpace ℝ (Fin n)) :
    sskmContractionFactor A lam β γ xHat =
      1 - ((β : ℝ) * submatrixSmallestNonzeroSingularValue A ^ 2 / (2 * γ * (m : ℝ))) *
        (absMinNonzero xHat / (absMinNonzero xHat + 2 * lam)) :=
  ite_eq_left hlam

/-- Evaluation of `sskmContractionFactor` in the `lam = 0` regime. -/
lemma sskmContractionFactor_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (β : ℕ) (γ : ℝ) (xHat : EuclideanSpace ℝ (Fin n)) :
    sskmContractionFactor A 0 β γ xHat =
      1 - ((β : ℝ) *
          (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue ^ 2) /
        (γ * (m : ℝ)) :=
  ite_eq_right (lt_irrefl (0 : ℝ))

/-- When `γ = 1`, the sampling factor `β / m` remains present in both the `0 < lam` and
`lam = 0` contraction factors. -/
theorem sskmContractionFactor_gamma_eq_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) (β : ℕ) (xHat : EuclideanSpace ℝ (Fin n)) :
    sskmContractionFactor A lam β 1 xHat =
      if 0 < lam then
        1 - ((β : ℝ) * submatrixSmallestNonzeroSingularValue A ^ 2 / (2 * (m : ℝ))) *
          (absMinNonzero xHat / (absMinNonzero xHat + 2 * lam))
      else
        1 - ((β : ℝ) *
            (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue ^ 2) /
          (m : ℝ) := by
  rcases hlam.eq_or_lt with rfl | hpos
  · simp [sskmContractionFactor_zero]
  · simp [sskmContractionFactor_pos, hpos]

/-- Upper bound `sskmContractionFactor A lam β γ xHat ≤ 1` for `0 ≤ γ`. -/
theorem sskmContractionFactor_le_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ)
    (β : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (xHat : EuclideanSpace ℝ (Fin n)) :
    sskmContractionFactor A lam β γ xHat ≤ 1 := by
  rw [sskmContractionFactor_def]
  split_ifs with hl
  · have h1 := submatrixSmallestNonzeroSingularValue_nonneg A
    have h2 := absMinNonzero_nonneg xHat
    have hsub : 0 ≤ ((β : ℝ) * submatrixSmallestNonzeroSingularValue A ^ 2 /
        (2 * γ * (m : ℝ))) * (absMinNonzero xHat / (absMinNonzero xHat + 2 * lam)) := by
      positivity
    linarith
  · have hsub : 0 ≤ ((β : ℝ) *
        (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue ^ 2) /
        (γ * (m : ℝ)) := by positivity
    linarith

/-- Strict contraction `sskmContractionFactor A lam β γ xHat < 1` under nonzero `A`, `1 ≤ β`,
`1 ≤ m`, `0 < γ`, and (when `0 < lam`) `xHat ≠ 0`. -/
theorem sskmContractionFactor_lt_one {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hAne : A ≠ 0)
    (lam : ℝ) {β : ℕ} (hβ : 1 ≤ β) (hm : 1 ≤ m) {γ : ℝ} (hγ : 0 < γ)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : 0 < lam → xHat ≠ 0) :
    sskmContractionFactor A lam β γ xHat < 1 := by
  have hβ_pos : (0 : ℝ) < β := by exact_mod_cast hβ
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [sskmContractionFactor_def]
  split_ifs with hl
  · have hσ : 0 < submatrixSmallestNonzeroSingularValue A :=
      (submatrixSmallestNonzeroSingularValue_pos_iff A).mpr hAne
    have hx : 0 < absMinNonzero xHat := (absMinNonzero_pos_iff xHat).mpr (hxHat hl)
    have hsub : 0 < ((β : ℝ) * submatrixSmallestNonzeroSingularValue A ^ 2 /
        (2 * γ * (m : ℝ))) * (absMinNonzero xHat / (absMinNonzero xHat + 2 * lam)) := by
      positivity
    linarith
  · have hT_ne : (Matrix.toEuclideanLin A).toContinuousLinearMap ≠ 0 := fun h0 ↦ hAne (by
      ext i j
      have hvec : (Matrix.toEuclideanLin A).toContinuousLinearMap (EuclideanSpace.single j 1) =
          0 := by rw [h0, zero_apply]
      have hi := congrArg (fun u : EuclideanSpace ℝ (Fin m) ↦ u i) hvec
      simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, EuclideanSpace.single,
        PiLp.single_apply] using hi)
    have hσ : 0 < (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue :=
      (ContinuousLinearMap.smallestNonzeroSingularValue_pos_iff _).mpr hT_ne
    have hsub : 0 < ((β : ℝ) *
        (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue ^ 2) /
        (γ * (m : ℝ)) := by positivity
    linarith

/-- Monotonicity of `sskmContractionFactor` in `γ > 0`: larger `γ` yields a larger (slower)
contraction factor. -/
theorem sskmContractionFactor_mono_gamma {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ)
    (β : ℕ) {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hle : γ₁ ≤ γ₂)
    (xHat : EuclideanSpace ℝ (Fin n)) :
    sskmContractionFactor A lam β γ₁ xHat ≤ sskmContractionFactor A lam β γ₂ xHat := by
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [sskmContractionFactor_def, sskmContractionFactor_def]
  split_ifs with hl
  · have h1 := submatrixSmallestNonzeroSingularValue_nonneg A
    have h2 := absMinNonzero_nonneg xHat
    have hc_nn : 0 ≤ absMinNonzero xHat / (absMinNonzero xHat + 2 * lam) := by positivity
    have hnum_nn : 0 ≤ (β : ℝ) * submatrixSmallestNonzeroSingularValue A ^ 2 := by positivity
    have hden1 : 0 ≤ 2 * γ₁ * (m : ℝ) := by positivity
    have hden2 : 2 * γ₁ * (m : ℝ) ≤ 2 * γ₂ * (m : ℝ) := by nlinarith
    rcases eq_or_lt_of_le hm_nn with hm0 | hm_pos
    · have hm0' : (m : ℝ) = 0 := hm0.symm
      simp [hm0']
    · have hinv : 1 / (2 * γ₂ * (m : ℝ)) ≤ 1 / (2 * γ₁ * (m : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) hden2
      have hdiv : (β : ℝ) * submatrixSmallestNonzeroSingularValue A ^ 2 / (2 * γ₂ * (m : ℝ)) ≤
          (β : ℝ) * submatrixSmallestNonzeroSingularValue A ^ 2 / (2 * γ₁ * (m : ℝ)) := by
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv hnum_nn
      have hmul := mul_le_mul_of_nonneg_right hdiv hc_nn
      linarith
  · have hσ := ContinuousLinearMap.smallestNonzeroSingularValue_nonneg
      (Matrix.toEuclideanLin A).toContinuousLinearMap
    have hnum_nn : 0 ≤ (β : ℝ) *
        (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue ^ 2 := by
      positivity
    rcases eq_or_lt_of_le hm_nn with hm0 | hm_pos
    · have hm0' : (m : ℝ) = 0 := hm0.symm
      simp [hm0']
    · have hinv : 1 / (γ₂ * (m : ℝ)) ≤ 1 / (γ₁ * (m : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hle hm_nn)
      have hdiv : ((β : ℝ) *
            (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue ^ 2) /
            (γ₂ * (m : ℝ)) ≤
          ((β : ℝ) *
            (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue ^ 2) /
            (γ₁ * (m : ℝ)) := by
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv hnum_nn
      linarith

private lemma smallestNonzeroSingularValue_sq_le_card_of_row_norm {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hnorm : ∀ i : Fin m, ‖rowVec A i‖ = 1) :
    (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue ^ 2 ≤ m := by
  by_cases hT0 : (Matrix.toEuclideanLin A).toContinuousLinearMap = 0
  · simp [hT0]
  · obtain ⟨u, _, hu_norm, hu_eq⟩ :=
      ContinuousLinearMap.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hT0
    rw [← hu_eq, EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin m, ((Matrix.toEuclideanLin A).toContinuousLinearMap u i) ^ 2
        = ∑ i : Fin m, ⟪rowVec A i, u⟫_ℝ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change (Matrix.toEuclideanLin A u i) ^ 2 = _
          rw [toEuclideanLin_apply_eq_inner_rowVec]
      _ ≤ ∑ i : Fin m, (‖rowVec A i‖ * ‖u‖) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← sq_abs]
          exact sq_le_sq' (by
            have h := abs_real_inner_le_norm (rowVec A i) u
            linarith [abs_nonneg ⟪rowVec A i, u⟫_ℝ, neg_le_abs ⟪rowVec A i, u⟫_ℝ,
              le_abs_self ⟪rowVec A i, u⟫_ℝ]) (abs_real_inner_le_norm _ _)
      _ = (m : ℝ) := by
          have h1 : ∀ i : Fin m, (‖rowVec A i‖ * ‖u‖) ^ 2 = 1 := fun i ↦ by
            rw [hnorm i, hu_norm, one_mul, one_pow]
          rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Under unit row normalization (`‖rowVec A i‖ = 1`) and any bound `(β : ℝ) ≤ γ` (in particular
the worst-case bound `γ = β`), `0 ≤ sskmContractionFactor A lam β γ xHat`. -/
theorem sskmContractionFactor_nonneg_of_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hnorm : ∀ i : Fin m, ‖rowVec A i‖ = 1) (lam : ℝ) (β : ℕ) {γ : ℝ}
    (hγ_pos : 0 < γ) (hβγ : (β : ℝ) ≤ γ) (xHat : EuclideanSpace ℝ (Fin n)) :
    0 ≤ sskmContractionFactor A lam β γ xHat := by
  have hsing_le :
      (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue ^ 2 ≤ m :=
    smallestNonzeroSingularValue_sq_le_card_of_row_norm hnorm
  have hsub_le : submatrixSmallestNonzeroSingularValue A ^ 2 ≤ m := by
    have h1 := submatrixSmallestNonzeroSingularValue_nonneg A
    have h2 := submatrixSmallestNonzeroSingularValue_le_singVal A
    exact (pow_le_pow_left₀ h1 h2 2).trans hsing_le
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rcases eq_or_lt_of_le hm_nn with hm0 | hm_pos
  · have hm0' : (m : ℝ) = 0 := hm0.symm
    rw [sskmContractionFactor_def]; split_ifs <;> simp [hm0']
  · have hβ_le_γ : (β : ℝ) / γ ≤ 1 := (div_le_one hγ_pos).mpr hβγ
    rw [sskmContractionFactor_def]
    split_ifs with hl
    · have h1 := absMinNonzero_nonneg xHat
      have hfrac : absMinNonzero xHat / (absMinNonzero xHat + 2 * lam) ≤ 1 :=
        (div_le_one (by linarith)).mpr (by linarith)
      have hterm1 : (β : ℝ) * submatrixSmallestNonzeroSingularValue A ^ 2 /
          (2 * γ * (m : ℝ)) ≤ 1 / 2 := by
        calc (β : ℝ) * submatrixSmallestNonzeroSingularValue A ^ 2 / (2 * γ * (m : ℝ))
            = ((β : ℝ) / γ) * (submatrixSmallestNonzeroSingularValue A ^ 2 / (2 * (m : ℝ))) := by
              ring
          _ ≤ 1 * ((m : ℝ) / (2 * (m : ℝ))) := by
              refine mul_le_mul hβ_le_γ ?_ (by positivity) zero_le_one
              exact div_le_div_of_nonneg_right hsub_le (by positivity)
          _ = 1 / 2 := by field_simp [hm_pos.ne']
      have hprod : ((β : ℝ) * submatrixSmallestNonzeroSingularValue A ^ 2 / (2 * γ * (m : ℝ))) *
          (absMinNonzero xHat / (absMinNonzero xHat + 2 * lam)) ≤ 1 := by
        calc _ ≤ (1 / 2) * 1 :=
              mul_le_mul hterm1 hfrac (by positivity) (by norm_num)
          _ ≤ 1 := by norm_num
      linarith
    · have hterm : ((β : ℝ) *
          (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue ^ 2) /
          (γ * (m : ℝ)) ≤ 1 := by
        calc ((β : ℝ) *
              (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue ^ 2) /
              (γ * (m : ℝ))
            = ((β : ℝ) / γ) *
                ((Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue ^ 2 /
                  (m : ℝ)) := by ring
          _ ≤ 1 * ((m : ℝ) / (m : ℝ)) := by
              refine mul_le_mul hβ_le_γ (div_le_div_of_nonneg_right hsing_le hm_nn)
                (by positivity) zero_le_one
          _ = 1 := by field_simp [hm_pos.ne']
      linarith

/-- Error-bound bridge inequality connecting `1 - sskmContractionFactor` to the squared full
residual norm `‖A x - b‖²` for admissible dual states `st`. -/
lemma one_sub_sskmContractionFactor_mul_bregmanDist_le {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hAne : A ≠ 0) {b : Fin m → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hb : 0 < lam → b ≠ 0) {β : ℕ} (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : IsBpSolution A b lam xHat)
    {st : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hst_sub : st.2 ∈ Optimization.hilbertSubdiff (bpObjective lam) st.1)
    (hst_rng : st.2 ∈ LinearMap.range (Matrix.toEuclideanLin Aᵀ)) :
    (1 - sskmContractionFactor A lam β γ xHat) * bregmanDist (bpObjective lam) st.2 st.1 xHat ≤
      ((β : ℝ) / (2 * γ * (m : ℝ))) * ‖Matrix.toEuclideanLin A st.1 - WithLp.toLp 2 b‖ ^ 2 := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  rcases hlam.eq_or_lt with rfl | hl
  · have herr := bregmanDist_bpObjective_zero_le_of_mem_range_transpose hAne hxHat hst_sub hst_rng
    have hT_ne : (Matrix.toEuclideanLin A).toContinuousLinearMap ≠ 0 := fun h0 ↦ hAne (by
      ext i j
      have hvec : (Matrix.toEuclideanLin A).toContinuousLinearMap (EuclideanSpace.single j 1) =
          0 := by rw [h0, zero_apply]
      have hi := congrArg (fun u : EuclideanSpace ℝ (Fin m) ↦ u i) hvec
      simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, EuclideanSpace.single,
        PiLp.single_apply] using hi)
    have hσ_pos : 0 <
        (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue :=
      (ContinuousLinearMap.smallestNonzeroSingularValue_pos_iff _).mpr hT_ne
    have hmul : 2 *
        (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue ^ 2 *
        bregmanDist (bpObjective 0) st.2 st.1 xHat ≤
        ‖Matrix.toEuclideanLin A st.1 - WithLp.toLp 2 b‖ ^ 2 := by
      have h0 := mul_le_mul_of_nonneg_left herr (by positivity : (0 : ℝ) ≤
        2 * (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue ^ 2)
      have hid : (2 *
          (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue ^ 2) *
          ((1 / (2 *
            (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue ^ 2)) *
            ‖Matrix.toEuclideanLin A st.1 - WithLp.toLp 2 b‖ ^ 2) =
          ‖Matrix.toEuclideanLin A st.1 - WithLp.toLp 2 b‖ ^ 2 := by
        field_simp [hσ_pos.ne']
      linarith [h0]
    rw [sskmContractionFactor_zero]
    have hfac : 1 - (1 - ((β : ℝ) *
        (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue ^ 2) /
        (γ * (m : ℝ))) =
        ((β : ℝ) / (2 * γ * (m : ℝ))) *
          (2 * (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue ^ 2) :=
      by field_simp [hγ.ne', hm_pos.ne']; ring
    rw [hfac, mul_assoc]
    exact mul_le_mul_of_nonneg_left hmul (by positivity)
  · have herr := bregmanDist_bpObjective_le_errorBound (hb hl) hl hxHat hst_sub hst_rng
    have hσ_pos : 0 < submatrixSmallestNonzeroSingularValue A :=
      (submatrixSmallestNonzeroSingularValue_pos_iff A).mpr hAne
    have hxHat_pos : 0 < absMinNonzero xHat :=
      (absMinNonzero_pos_iff xHat).mpr (isBpSolution_ne_zero (hb hl) hxHat)
    have hmul : submatrixSmallestNonzeroSingularValue A ^ 2 *
        (absMinNonzero xHat / (absMinNonzero xHat + 2 * lam)) *
        bregmanDist (bpObjective lam) st.2 st.1 xHat ≤
        ‖Matrix.toEuclideanLin A st.1 - WithLp.toLp 2 b‖ ^ 2 := by
      have hcoef : 0 ≤ submatrixSmallestNonzeroSingularValue A ^ 2 *
          (absMinNonzero xHat / (absMinNonzero xHat + 2 * lam)) := by positivity
      have h0 := mul_le_mul_of_nonneg_left herr hcoef
      have hid : (submatrixSmallestNonzeroSingularValue A ^ 2 *
          (absMinNonzero xHat / (absMinNonzero xHat + 2 * lam))) *
          ((1 / submatrixSmallestNonzeroSingularValue A ^ 2) *
            ((absMinNonzero xHat + 2 * lam) / absMinNonzero xHat) *
            ‖Matrix.toEuclideanLin A st.1 - WithLp.toLp 2 b‖ ^ 2) =
          ‖Matrix.toEuclideanLin A st.1 - WithLp.toLp 2 b‖ ^ 2 := by
        field_simp [hσ_pos.ne', hxHat_pos.ne', (by positivity : absMinNonzero xHat + 2 * lam ≠ 0)]
      linarith [h0]
    rw [sskmContractionFactor_pos A hl]
    have hfac : 1 - (1 - ((β : ℝ) * submatrixSmallestNonzeroSingularValue A ^ 2 /
        (2 * γ * (m : ℝ))) * (absMinNonzero xHat / (absMinNonzero xHat + 2 * lam))) =
        ((β : ℝ) / (2 * γ * (m : ℝ))) *
          (submatrixSmallestNonzeroSingularValue A ^ 2 *
            (absMinNonzero xHat / (absMinNonzero xHat + 2 * lam))) := by ring
    rw [hfac, mul_assoc]
    exact mul_le_mul_of_nonneg_left hmul (by positivity)

/-- Explicit uniform average formula for one-step SSKM transition expectations over all `β`-subsets
of rows. -/
lemma distExpect_sskmTransitionDist_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hnorm : ∀ i : Fin m, ‖rowVec A i‖ = 1) (kind : SskmStepKind) (bSel bUpd : Fin m → ℝ)
    (lam : ℝ) {β : ℕ} (hβ1 : 1 ≤ β)
    (st : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ) :
    distExpect (sskmTransitionDist kind A bSel bUpd lam β st) g =
      (1 / (Nat.choose m β : ℝ)) *
        ∑ τ ∈ (Finset.powersetCard β (Finset.univ : Finset (Fin m))).attach,
          g (sskmRowStep kind A bUpd lam st (greedyRowIndex A bSel st.1 τ.1
            (Finset.card_pos.mp (hβ1.trans_eq (Finset.mem_powersetCard.mp τ.2).2.symm)))) := by
  rw [sskmTransitionDist_def, distExpect_mapDomain, distExpect_def, Finsupp.sum]
  have hsub := support_sskmSamplingDist_subset A bSel β st.1
  rw [Finset.sum_subset hsub (fun τ _ hnot ↦ by
    rw [Finsupp.notMem_support_iff.mp hnot, zero_mul])]
  rw [← Finset.sum_attach (Finset.powersetCard β (Finset.univ : Finset (Fin m))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hτ : τ.1.Nonempty :=
    Finset.card_pos.mp (hβ1.trans_eq (Finset.mem_powersetCard.mp τ.2).2.symm)
  change sskmSamplingDist A bSel β st.1 τ.1 *
      g (if h : τ.1.Nonempty then
        sskmRowStep kind A bUpd lam st (greedyRowIndex A bSel st.1 τ.1 h) else st) = _
  rw [sskmSamplingDist_apply, sskmSubsetProb_eq_one_div_choose hnorm bSel hβ1 st.1 τ.2,
    dite_eq_left hτ]

/-- Conditional one-step Bregman descent for `sskmTransitionDist`: for every admissible state `st`
with `st.2 ∈ hilbertSubdiff (bpObjective lam) st.1 ∩ range(Aᵀ)`,
`E_{next ~ P(st)}[D_f^{next*}(next, xHat)] ≤ q(gammaRatio(st.1)) * D_f^{st*}(st.1, xHat)`. -/
theorem conditional_bregmanDist_sskmTransitionDist_le (kind : SskmStepKind) {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hnorm : ∀ i : Fin m, ‖rowVec A i‖ = 1) {b : Fin m → ℝ}
    {lam : ℝ} (hlam : 0 ≤ lam) (hb : 0 < lam → b ≠ 0) {β : ℕ} (hβ1 : 1 ≤ β) (hβm : β ≤ m)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : IsBpSolution A b lam xHat)
    {st : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hst_sub : st.2 ∈ Optimization.hilbertSubdiff (bpObjective lam) st.1)
    (hst_rng : st.2 ∈ LinearMap.range (Matrix.toEuclideanLin Aᵀ)) :
    distExpect (sskmTransitionDist kind A b b lam β st)
        (fun next ↦ bregmanDist (bpObjective lam) next.2 next.1 xHat) ≤
      sskmContractionFactor A lam β (gammaRatio A b β st.1) xHat *
        bregmanDist (bpObjective lam) st.2 st.1 xHat := by
  have hm : 0 < m := hβ1.trans hβm
  have hAne : A ≠ 0 := fun h0 ↦ by
    have h := hnorm ⟨0, hm⟩
    have hrow0 : rowVec A ⟨0, hm⟩ = 0 := by ext j; simp [h0]
    rw [hrow0, norm_zero] at h
    exact zero_ne_one h
  have hstep_le : ∀ τ ∈ (Finset.powersetCard β (Finset.univ : Finset (Fin m))).attach,
      bregmanDist (bpObjective lam)
        (sskmRowStep kind A b lam st (greedyRowIndex A b st.1 τ.1
          (Finset.card_pos.mp (hβ1.trans_eq (Finset.mem_powersetCard.mp τ.2).2.symm)))).2
        (sskmRowStep kind A b lam st (greedyRowIndex A b st.1 τ.1
          (Finset.card_pos.mp (hβ1.trans_eq (Finset.mem_powersetCard.mp τ.2).2.symm)))).1
        xHat ≤
        bregmanDist (bpObjective lam) st.2 st.1 xHat -
          (1 / 2) * (⟪rowVec A (greedyRowIndex A b st.1 τ.1
            (Finset.card_pos.mp (hβ1.trans_eq (Finset.mem_powersetCard.mp τ.2).2.symm))),
            st.1⟫_ℝ - b (greedyRowIndex A b st.1 τ.1
            (Finset.card_pos.mp (hβ1.trans_eq (Finset.mem_powersetCard.mp τ.2).2.symm)))) ^ 2 := by
    intro τ _
    set hτ := Finset.card_pos.mp (hβ1.trans_eq (Finset.mem_powersetCard.mp τ.2).2.symm)
    set idx := greedyRowIndex A b st.1 τ.1 hτ
    have hidx_ne : rowVec A idx ≠ 0 := fun h0 ↦ by
      have h := hnorm idx; rw [h0, norm_zero] at h; exact zero_ne_one h
    have hy_mem : xHat ∈ InnerProductSpace.hyperplane (rowVec A idx) (b idx) := by
      rw [InnerProductSpace.mem_hyperplane_iff, inner_rowVec]
      exact congrFun hxHat.1 idx
    have hdec := bregmanDist_sskmRowStep_le kind A b hlam hidx_ne hst_sub hy_mem
    rwa [hnorm idx, one_pow, div_one] at hdec
  rw [distExpect_sskmTransitionDist_eq hnorm kind b b lam hβ1]
  have hchoose_pos : (0 : ℝ) < (Nat.choose m β : ℝ) := by exact_mod_cast Nat.choose_pos hβm
  have hs := Finset.sum_le_sum hstep_le
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_attach, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hs
  have hmul := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 1 / (Nat.choose m β : ℝ))
  have havg1 : (1 / (Nat.choose m β : ℝ)) *
      ((Nat.choose m β : ℝ) * bregmanDist (bpObjective lam) st.2 st.1 xHat) =
      bregmanDist (bpObjective lam) st.2 st.1 xHat := by
    field_simp [hchoose_pos.ne']
  rw [mul_sub, havg1, ← mul_assoc,
    sum_greedy_resSq_eq_div_gammaRatio A b hβ1 hβm st.1] at hmul
  have hγ_pos : 0 < gammaRatio A b β st.1 :=
    lt_of_lt_of_le zero_lt_one (one_le_gammaRatio A b hβ1 st.1)
  have hcoef_eq :
      (1 / (Nat.choose m β : ℝ) * (1 / 2)) *
        (((β : ℝ) / (m : ℝ) * (Nat.choose m β : ℝ)) *
          ‖Matrix.toEuclideanLin A st.1 - WithLp.toLp 2 b‖ ^ 2 / gammaRatio A b β st.1) =
        ((β : ℝ) / (2 * gammaRatio A b β st.1 * (m : ℝ))) *
          ‖Matrix.toEuclideanLin A st.1 - WithLp.toLp 2 b‖ ^ 2 := by
    field_simp [hchoose_pos.ne']
  rw [hcoef_eq] at hmul
  have hcontr := one_sub_sskmContractionFactor_mul_bregmanDist_le hAne hlam hb hm hγ_pos hxHat
    hst_sub hst_rng (β := β)
  linarith

/-- Tower one-step descent on `sskmStateDist` with state-dependent contraction factor
`q_k(gammaRatio(x_k))`:
`E[D_{k+1}] ≤ E[q_k(gammaRatio(x_k)) * D_k]`. -/
theorem sskmStateDist_bregmanDist_expect_succ_le (kind : SskmStepKind) {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hnorm : ∀ i : Fin m, ‖rowVec A i‖ = 1) {b : Fin m → ℝ}
    {lam : ℝ} (hlam : 0 ≤ lam) (hb : 0 < lam → b ≠ 0) {β : ℕ → ℕ}
    (hβ1 : ∀ k, 1 ≤ β k) (hβm : ∀ k, β k ≤ m)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : IsBpSolution A b lam xHat) (k : ℕ) :
    distExpect (sskmStateDist kind A b b lam β (k + 1))
        (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat) ≤
      distExpect (sskmStateDist kind A b b lam β k)
        (fun st ↦ sskmContractionFactor A lam (β k) (gammaRatio A b (β k) st.1) xHat *
          bregmanDist (bpObjective lam) st.2 st.1 xHat) := by
  have hrow : ∀ i : Fin m, rowVec A i ≠ 0 := fun i h0 ↦ by
    have h := hnorm i; rw [h0, norm_zero] at h; exact zero_ne_one h
  have hp := isProbMeasure_sskmStateDist kind hrow b b lam hβ1 hβm k
  rw [sskmStateDist_succ, distExpect_linearCombination]
  refine distExpect_le_of_forall_on_support hp.nonneg fun st hst ↦ ?_
  obtain ⟨hst_sub, hst_rng⟩ := sskmStateDist_support_spec kind A b b hlam β k hst
  exact conditional_bregmanDist_sskmTransitionDist_le kind hnorm hlam hb (hβ1 k) (hβm k) hxHat
    hst_sub hst_rng

/-- Conditional nonnegativity implies `0 ≤ q(gammaRatio(x))` on any admissible state with
`0 < bregmanDist (bpObjective lam) st.2 st.1 xHat`. -/
theorem sskmContractionFactor_gammaRatio_nonneg_of_pos (kind : SskmStepKind) {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hnorm : ∀ i : Fin m, ‖rowVec A i‖ = 1) {b : Fin m → ℝ}
    {lam : ℝ} (hlam : 0 ≤ lam) (hb : 0 < lam → b ≠ 0) {β : ℕ} (hβ1 : 1 ≤ β) (hβm : β ≤ m)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : IsBpSolution A b lam xHat)
    {st : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hst_sub : st.2 ∈ Optimization.hilbertSubdiff (bpObjective lam) st.1)
    (hst_rng : st.2 ∈ LinearMap.range (Matrix.toEuclideanLin Aᵀ))
    (hD_pos : 0 < bregmanDist (bpObjective lam) st.2 st.1 xHat) :
    0 ≤ sskmContractionFactor A lam β (gammaRatio A b β st.1) xHat := by
  have hcond := conditional_bregmanDist_sskmTransitionDist_le kind hnorm hlam hb hβ1 hβm hxHat
    hst_sub hst_rng
  have hrow : ∀ i : Fin m, rowVec A i ≠ 0 := fun i h0 ↦ by
    have h := hnorm i; rw [h0, norm_zero] at h; exact zero_ne_one h
  have htrans_p := isProbMeasure_sskmTransitionDist kind hrow b b lam hβ1 hβm st
  have hE_nn : 0 ≤ distExpect (sskmTransitionDist kind A b b lam β st)
      (fun next ↦ bregmanDist (bpObjective lam) next.2 next.1 xHat) := by
    refine distExpect_nonneg htrans_p.nonneg fun next hnext ↦ ?_
    rw [sskmTransitionDist_def, Finsupp.mem_support_iff,
      Finsupp.mapDomain_apply_sum_filter] at hnext
    obtain ⟨τ, hτ_filt, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnext
    obtain ⟨hτ_supp, rfl⟩ := Finset.mem_filter.mp hτ_filt
    split_ifs with hτ
    · exact bregmanDist_nonneg (sskmRowStep_mem_hilbertSubdiff kind A b hlam st _) xHat
    · exact bregmanDist_nonneg hst_sub xHat
  exact nonneg_of_mul_nonneg_left (hE_nn.trans hcond) hD_pos

/-- Deterministic-rate recursion: for any deterministic bound `Γ` satisfying
`gammaRatio A b (β k) st.1 ≤ Γ` on every non-converged state in `(sskmStateDist ... k).support`
(`st.1 ≠ xHat`), `E[D_{k+1}] ≤ sskmContractionFactor A lam (β k) Γ xHat * E[D_k]`. -/
theorem sskmStateDist_bregmanDist_expect_succ_le_of_gammaBound (kind : SskmStepKind) {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hnorm : ∀ i : Fin m, ‖rowVec A i‖ = 1) {b : Fin m → ℝ}
    {lam : ℝ} (hlam : 0 ≤ lam) (hb : 0 < lam → b ≠ 0) {β : ℕ → ℕ}
    (hβ1 : ∀ k, 1 ≤ β k) (hβm : ∀ k, β k ≤ m)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : IsBpSolution A b lam xHat) (k : ℕ) {Γ : ℝ}
    (hΓ_bound : ∀ st ∈ (sskmStateDist kind A b b lam β k).support, st.1 ≠ xHat →
      gammaRatio A b (β k) st.1 ≤ Γ) :
    distExpect (sskmStateDist kind A b b lam β (k + 1))
        (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat) ≤
      sskmContractionFactor A lam (β k) Γ xHat *
        distExpect (sskmStateDist kind A b b lam β k)
          (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat) := by
  have hrow : ∀ i : Fin m, rowVec A i ≠ 0 := fun i h0 ↦ by
    have h := hnorm i; rw [h0, norm_zero] at h; exact zero_ne_one h
  have hp := isProbMeasure_sskmStateDist kind hrow b b lam hβ1 hβm k
  refine (sskmStateDist_bregmanDist_expect_succ_le kind hnorm hlam hb hβ1 hβm hxHat k).trans ?_
  rw [← distExpect_const_mul]
  refine distExpect_le_of_forall_on_support hp.nonneg fun st hst ↦ ?_
  obtain ⟨hst_sub, _⟩ := sskmStateDist_support_spec kind A b b hlam β k hst
  by_cases hxeq : st.1 = xHat
  · have hD0 : bregmanDist (bpObjective lam) st.2 st.1 xHat = 0 :=
      (bregmanDist_eq_zero_iff one_pos (strongConvexOn_bpObjective hlam) hst_sub).mpr hxeq
    simp [hD0]
  · have hD_nn : 0 ≤ bregmanDist (bpObjective lam) st.2 st.1 xHat :=
      bregmanDist_nonneg hst_sub xHat
    have hγ_pos : 0 < gammaRatio A b (β k) st.1 :=
      lt_of_lt_of_le zero_lt_one (one_le_gammaRatio A b (hβ1 k) st.1)
    have hmono := sskmContractionFactor_mono_gamma A lam (β k) hγ_pos (hΓ_bound st hst hxeq) xHat
    exact mul_le_mul_of_nonneg_right hmono hD_nn

/-- Worst-case deterministic one-step expected Bregman descent bound using `\Gamma_k = \beta_k`. -/
theorem sskmStateDist_bregmanDist_expect_succ_le_worstCase (kind : SskmStepKind) {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hnorm : ∀ i : Fin m, ‖rowVec A i‖ = 1) {b : Fin m → ℝ}
    {lam : ℝ} (hlam : 0 ≤ lam) (hb : 0 < lam → b ≠ 0) {β : ℕ → ℕ}
    (hβ1 : ∀ k, 1 ≤ β k) (hβm : ∀ k, β k ≤ m)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : IsBpSolution A b lam xHat) (k : ℕ) :
    distExpect (sskmStateDist kind A b b lam β (k + 1))
        (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat) ≤
      sskmContractionFactor A lam (β k) (β k) xHat *
        distExpect (sskmStateDist kind A b b lam β k)
          (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat) :=
  sskmStateDist_bregmanDist_expect_succ_le_of_gammaBound kind hnorm hlam hb hβ1 hβm hxHat k
    fun st _ _ ↦ gammaRatio_le A b (hβ1 k) st.1

/-- Tightest deterministic step-`k` ratio bound on `(sskmStateDist ... k).support`: the supremum
of `gammaRatio A b (β k) st.1` over all non-converged states (`st.1 ≠ xHat`) in the support of
step `k`, and `β k` when all support states already equal `xHat`. -/
@[expose]
noncomputable def supportGammaSup (kind : SskmStepKind) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (lam : ℝ) (β : ℕ → ℕ) (xHat : EuclideanSpace ℝ (Fin n)) (k : ℕ) : ℝ :=
  let active := (sskmStateDist kind A b b lam β k).support.filter fun st ↦ st.1 ≠ xHat
  if h : active.Nonempty then active.sup' h fun st ↦ gammaRatio A b (β k) st.1
  else (β k : ℝ)

/-- Unfolding formula for `supportGammaSup`. -/
lemma supportGammaSup_def (kind : SskmStepKind) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (lam : ℝ) (β : ℕ → ℕ) (xHat : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    supportGammaSup kind A b lam β xHat k =
      let active := (sskmStateDist kind A b b lam β k).support.filter fun st ↦ st.1 ≠ xHat
      if h : active.Nonempty then active.sup' h fun st ↦ gammaRatio A b (β k) st.1
      else (β k : ℝ) := rfl

/-- Bounds `1 ≤ supportGammaSup ... k ≤ β k` whenever `1 ≤ β k`. -/
theorem one_le_supportGammaSup_and_le (kind : SskmStepKind) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (lam : ℝ) {β : ℕ → ℕ}
    (hβ1 : ∀ k, 1 ≤ β k) (xHat : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    1 ≤ supportGammaSup kind A b lam β xHat k ∧
      supportGammaSup kind A b lam β xHat k ≤ β k := by
  rw [supportGammaSup_def]
  dsimp only
  split_ifs with h
  · obtain ⟨st₀, _, hmax⟩ := Finset.exists_mem_eq_sup' h fun st ↦ gammaRatio A b (β k) st.1
    rw [hmax]
    exact ⟨one_le_gammaRatio A b (hβ1 k) st₀.1, gammaRatio_le A b (hβ1 k) st₀.1⟩
  · exact ⟨by exact_mod_cast hβ1 k, le_rfl⟩

/-- Nonnegativity of `sskmContractionFactor` at the tightest deterministic support bound
`supportGammaSup`. -/
theorem sskmContractionFactor_supportGammaSup_nonneg (kind : SskmStepKind) {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hnorm : ∀ i : Fin m, ‖rowVec A i‖ = 1) {b : Fin m → ℝ}
    {lam : ℝ} (hlam : 0 ≤ lam) (hb : 0 < lam → b ≠ 0) {β : ℕ → ℕ}
    (hβ1 : ∀ k, 1 ≤ β k) (hβm : ∀ k, β k ≤ m)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : IsBpSolution A b lam xHat) (k : ℕ) :
    0 ≤ sskmContractionFactor A lam (β k) (supportGammaSup kind A b lam β xHat k) xHat := by
  rw [supportGammaSup_def]
  dsimp only
  split_ifs with h
  · obtain ⟨st₀, hst₀, hmax⟩ := Finset.exists_mem_eq_sup' h fun st ↦ gammaRatio A b (β k) st.1
    rw [hmax]
    have hmem := Finset.mem_filter.mp hst₀
    obtain ⟨hst₀_sub, hst₀_rng⟩ := sskmStateDist_support_spec kind A b b hlam β k hmem.1
    have hD_pos : 0 < bregmanDist (bpObjective lam) st₀.2 st₀.1 xHat :=
      lt_of_le_of_ne (bregmanDist_nonneg hst₀_sub xHat) fun hz ↦ hmem.2
        ((bregmanDist_eq_zero_iff one_pos (strongConvexOn_bpObjective hlam) hst₀_sub).mp hz.symm)
    exact sskmContractionFactor_gammaRatio_nonneg_of_pos kind hnorm hlam hb (hβ1 k) (hβm k)
      hxHat hst₀_sub hst₀_rng hD_pos
  · exact sskmContractionFactor_nonneg_of_le hnorm lam (β k) (by exact_mod_cast hβ1 k) le_rfl xHat

/-- Tightest deterministic one-step expected Bregman descent bound using `supportGammaSup`. -/
theorem sskmStateDist_bregmanDist_expect_succ_le_supportGammaSup (kind : SskmStepKind) {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hnorm : ∀ i : Fin m, ‖rowVec A i‖ = 1) {b : Fin m → ℝ}
    {lam : ℝ} (hlam : 0 ≤ lam) (hb : 0 < lam → b ≠ 0) {β : ℕ → ℕ}
    (hβ1 : ∀ k, 1 ≤ β k) (hβm : ∀ k, β k ≤ m)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : IsBpSolution A b lam xHat) (k : ℕ) :
    distExpect (sskmStateDist kind A b b lam β (k + 1))
        (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat) ≤
      sskmContractionFactor A lam (β k) (supportGammaSup kind A b lam β xHat k) xHat *
        distExpect (sskmStateDist kind A b b lam β k)
          (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat) := by
  refine sskmStateDist_bregmanDist_expect_succ_le_of_gammaBound kind hnorm hlam hb hβ1 hβm hxHat
    k fun st hst hxne ↦ ?_
  rw [supportGammaSup_def]
  dsimp only
  have hmem : st ∈ (sskmStateDist kind A b b lam β k).support.filter fun st ↦ st.1 ≠ xHat :=
    Finset.mem_filter.mpr ⟨hst, hxne⟩
  split_ifs with h
  · exact (Finset.sup'_le_iff h (fun st ↦ gammaRatio A b (β k) st.1)).mp le_rfl st hmem
  · exact absurd ⟨st, hmem⟩ h

/-- Product linear-convergence bound for expected Bregman distance: for any deterministic bound
sequence `Γ : ℕ → ℝ` dominating `gammaRatio` on non-converged support points with
`0 ≤ sskmContractionFactor A lam (β i) (Γ i) xHat`,
`E[D_{k+1}] ≤ (∏ i ∈ range (k+1), q_i) * (λ ‖xHat‖₁ + (1/2) ‖xHat‖₂²)`. -/
theorem sskmStateDist_bregmanDist_expect_le_prod (kind : SskmStepKind) {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hnorm : ∀ i : Fin m, ‖rowVec A i‖ = 1) {b : Fin m → ℝ}
    {lam : ℝ} (hlam : 0 ≤ lam) (hb : 0 < lam → b ≠ 0) {β : ℕ → ℕ}
    (hβ1 : ∀ k, 1 ≤ β k) (hβm : ∀ k, β k ≤ m)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : IsBpSolution A b lam xHat)
    (Γ : ℕ → ℝ)
    (hΓ_bound : ∀ i, ∀ st ∈ (sskmStateDist kind A b b lam β i).support, st.1 ≠ xHat →
      gammaRatio A b (β i) st.1 ≤ Γ i)
    (hq_nn : ∀ i, 0 ≤ sskmContractionFactor A lam (β i) (Γ i) xHat) (k : ℕ) :
    distExpect (sskmStateDist kind A b b lam β (k + 1))
        (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat) ≤
      (∏ i ∈ Finset.range (k + 1), sskmContractionFactor A lam (β i) (Γ i) xHat) *
        (lam * (∑ j : Fin n, |xHat j|) + (1 / 2) * ‖xHat‖ ^ 2) := by
  have hD0 : distExpect (sskmStateDist kind A b b lam β 0)
      (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat) =
      lam * (∑ j : Fin n, |xHat j|) + (1 / 2) * ‖xHat‖ ^ 2 := by
    rw [sskmStateDist_zero, distExpect_single, bregmanDist_zero_subgrad, bpObjective_zero,
      sub_zero, bpObjective_def]
  suffices h : ∀ t : ℕ, distExpect (sskmStateDist kind A b b lam β t)
      (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat) ≤
      (∏ i ∈ Finset.range t, sskmContractionFactor A lam (β i) (Γ i) xHat) *
        (lam * (∑ j : Fin n, |xHat j|) + (1 / 2) * ‖xHat‖ ^ 2) from h (k + 1)
  intro t
  induction t with
  | zero => rw [hD0, Finset.prod_range_zero, one_mul]
  | succ t ih =>
    have hstep := sskmStateDist_bregmanDist_expect_succ_le_of_gammaBound kind hnorm hlam hb hβ1 hβm
      hxHat t (hΓ_bound t)
    calc distExpect (sskmStateDist kind A b b lam β (t + 1))
          (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat)
        ≤ sskmContractionFactor A lam (β t) (Γ t) xHat *
            distExpect (sskmStateDist kind A b b lam β t)
              (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat) := hstep
      _ ≤ sskmContractionFactor A lam (β t) (Γ t) xHat *
            ((∏ i ∈ Finset.range t, sskmContractionFactor A lam (β i) (Γ i) xHat) *
              (lam * (∑ j : Fin n, |xHat j|) + (1 / 2) * ‖xHat‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left ih (hq_nn t)
      _ = (∏ i ∈ Finset.range (t + 1), sskmContractionFactor A lam (β i) (Γ i) xHat) *
            (lam * (∑ j : Fin n, |xHat j|) + (1 / 2) * ‖xHat‖ ^ 2) := by
          rw [Finset.prod_range_succ, mul_assoc]; ring

/-- Jensen + `1`-strong convexity bound: `E[‖x - xHat‖] ≤ √(2 * E[D_f^{x*}(x, xHat)])`. -/
lemma norm_expect_le_sqrt_two_mul_bregmanDist_expect {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {η : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →₀ ℝ} (hη : η.IsProbMeasure)
    (hsub : ∀ st ∈ η.support, st.2 ∈ Optimization.hilbertSubdiff (bpObjective lam) st.1)
    (xHat : EuclideanSpace ℝ (Fin n)) :
    distExpect η (fun st ↦ ‖st.1 - xHat‖) ≤
      Real.sqrt (2 * distExpect η (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat)) := by
  have hjensen := sq_distExpect_le_distExpect_sq hη (fun st ↦ ‖st.1 - xHat‖)
  have hbound : distExpect η (fun st ↦ ‖st.1 - xHat‖ ^ 2) ≤
      2 * distExpect η (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat) := by
    rw [← distExpect_const_mul]
    refine distExpect_le_of_forall_on_support hη.nonneg fun st hst ↦ ?_
    have hsc := strongConvexOn_add_inner_add_sq_le (strongConvexOn_bpObjective hlam)
      (hsub st hst) (y := xHat)
    rw [bregmanDist_apply]
    linarith
  have hsq : (distExpect η (fun st ↦ ‖st.1 - xHat‖)) ^ 2 ≤
      2 * distExpect η (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat) :=
    hjensen.trans hbound
  exact Real.le_sqrt_of_sq_le hsq

/-- Deterministic Euclidean error bound on iterates under bounded residual ratios `Γ`:
`E[‖x_{k+1} - xHat‖] ≤ (∏ i ∈ range (k+1), √q_i) * √(2λ ‖xHat‖₁ + ‖xHat‖₂²)`. -/
theorem sskmStateDist_norm_sub_expect_le (kind : SskmStepKind) {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hnorm : ∀ i : Fin m, ‖rowVec A i‖ = 1) {b : Fin m → ℝ}
    {lam : ℝ} (hlam : 0 ≤ lam) (hb : 0 < lam → b ≠ 0) {β : ℕ → ℕ}
    (hβ1 : ∀ k, 1 ≤ β k) (hβm : ∀ k, β k ≤ m)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : IsBpSolution A b lam xHat)
    (Γ : ℕ → ℝ)
    (hΓ_bound : ∀ i, ∀ st ∈ (sskmStateDist kind A b b lam β i).support, st.1 ≠ xHat →
      gammaRatio A b (β i) st.1 ≤ Γ i)
    (hq_nn : ∀ i, 0 ≤ sskmContractionFactor A lam (β i) (Γ i) xHat) (k : ℕ) :
    distExpect (sskmStateDist kind A b b lam β (k + 1)) (fun st ↦ ‖st.1 - xHat‖) ≤
      (∏ i ∈ Finset.range (k + 1), Real.sqrt (sskmContractionFactor A lam (β i) (Γ i) xHat)) *
        Real.sqrt (2 * lam * (∑ j : Fin n, |xHat j|) + ‖xHat‖ ^ 2) := by
  have hrow : ∀ i : Fin m, rowVec A i ≠ 0 := fun i h0 ↦ by
    have h := hnorm i; rw [h0, norm_zero] at h; exact zero_ne_one h
  have hp := isProbMeasure_sskmStateDist kind hrow b b lam hβ1 hβm (k + 1)
  have hnorm_le := norm_expect_le_sqrt_two_mul_bregmanDist_expect hlam hp
    (fun st hst ↦ (sskmStateDist_support_spec kind A b b hlam β (k + 1) hst).1) xHat
  have hD_le := sskmStateDist_bregmanDist_expect_le_prod kind hnorm hlam hb hβ1 hβm hxHat Γ
    hΓ_bound hq_nn k
  have hprod_nn :
      0 ≤ ∏ i ∈ Finset.range (k + 1), sskmContractionFactor A lam (β i) (Γ i) xHat :=
    Finset.prod_nonneg fun i _ ↦ hq_nn i
  have hinit_nn : 0 ≤ 2 * lam * (∑ j : Fin n, |xHat j|) + ‖xHat‖ ^ 2 := by
    have hsum_nn : 0 ≤ ∑ j : Fin n, |xHat j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    positivity
  have h2_eq : 2 * ((∏ i ∈ Finset.range (k + 1), sskmContractionFactor A lam (β i) (Γ i) xHat) *
      (lam * (∑ j : Fin n, |xHat j|) + (1 / 2) * ‖xHat‖ ^ 2)) =
      (∏ i ∈ Finset.range (k + 1), sskmContractionFactor A lam (β i) (Γ i) xHat) *
        (2 * lam * (∑ j : Fin n, |xHat j|) + ‖xHat‖ ^ 2) := by ring
  have hsqrt_le :
      Real.sqrt (2 * distExpect (sskmStateDist kind A b b lam β (k + 1))
        (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat)) ≤
        (∏ i ∈ Finset.range (k + 1), Real.sqrt (sskmContractionFactor A lam (β i) (Γ i) xHat)) *
          Real.sqrt (2 * lam * (∑ j : Fin n, |xHat j|) + ‖xHat‖ ^ 2) := by
    calc Real.sqrt (2 * distExpect (sskmStateDist kind A b b lam β (k + 1))
            (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat))
        ≤ Real.sqrt (2 * ((∏ i ∈ Finset.range (k + 1),
              sskmContractionFactor A lam (β i) (Γ i) xHat) *
            (lam * (∑ j : Fin n, |xHat j|) + (1 / 2) * ‖xHat‖ ^ 2))) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hD_le zero_le_two)
      _ = Real.sqrt ((∏ i ∈ Finset.range (k + 1), sskmContractionFactor A lam (β i) (Γ i) xHat) *
            (2 * lam * (∑ j : Fin n, |xHat j|) + ‖xHat‖ ^ 2)) := by rw [h2_eq]
      _ = Real.sqrt (∏ i ∈ Finset.range (k + 1), sskmContractionFactor A lam (β i) (Γ i) xHat) *
            Real.sqrt (2 * lam * (∑ j : Fin n, |xHat j|) + ‖xHat‖ ^ 2) :=
          Real.sqrt_mul hprod_nn _
      _ = (∏ i ∈ Finset.range (k + 1), Real.sqrt (sskmContractionFactor A lam (β i) (Γ i) xHat)) *
            Real.sqrt (2 * lam * (∑ j : Fin n, |xHat j|) + ‖xHat‖ ^ 2) := by
          rw [Real.sqrt_prod _ fun i _ ↦ hq_nn i]
  exact hnorm_le.trans hsqrt_le

private lemma gammaRatio_le_supportGammaSup (kind : SskmStepKind) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (lam : ℝ) (β : ℕ → ℕ)
    (xHat : EuclideanSpace ℝ (Fin n)) (i : ℕ)
    {st : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hst : st ∈ (sskmStateDist kind A b b lam β i).support) (hxne : st.1 ≠ xHat) :
    gammaRatio A b (β i) st.1 ≤ supportGammaSup kind A b lam β xHat i := by
  rw [supportGammaSup_def]
  dsimp only
  have hmem : st ∈ (sskmStateDist kind A b b lam β i).support.filter fun st ↦ st.1 ≠ xHat :=
    Finset.mem_filter.mpr ⟨hst, hxne⟩
  split_ifs with h
  · convert Finset.le_sup' (fun st ↦ gammaRatio A b (β i) st.1) hmem
  · exact absurd ⟨st, hmem⟩ h

/-- Parameter-free product linear-convergence bound for expected Bregman distance using the
tightest deterministic support bound `supportGammaSup`:
`E[D_{k+1}] ≤ (∏ i ∈ range (k+1), q_i(supportGammaSup i)) * (λ ‖xHat‖₁ + (1/2) ‖xHat‖₂²)`. -/
theorem sskmStateDist_bregmanDist_expect_le_supportGammaSup (kind : SskmStepKind) {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hnorm : ∀ i : Fin m, ‖rowVec A i‖ = 1) {b : Fin m → ℝ}
    {lam : ℝ} (hlam : 0 ≤ lam) (hb : 0 < lam → b ≠ 0) {β : ℕ → ℕ}
    (hβ1 : ∀ k, 1 ≤ β k) (hβm : ∀ k, β k ≤ m)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : IsBpSolution A b lam xHat) (k : ℕ) :
    distExpect (sskmStateDist kind A b b lam β (k + 1))
        (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat) ≤
      (∏ i ∈ Finset.range (k + 1),
          sskmContractionFactor A lam (β i) (supportGammaSup kind A b lam β xHat i) xHat) *
        (lam * (∑ j : Fin n, |xHat j|) + (1 / 2) * ‖xHat‖ ^ 2) :=
  sskmStateDist_bregmanDist_expect_le_prod kind hnorm hlam hb hβ1 hβm hxHat
    (supportGammaSup kind A b lam β xHat)
    (fun i _ hst hxne ↦ gammaRatio_le_supportGammaSup kind A b lam β xHat i hst hxne)
    (sskmContractionFactor_supportGammaSup_nonneg kind hnorm hlam hb hβ1 hβm hxHat) k

/-- Parameter-free Euclidean error bound on iterates using the tightest deterministic support
bound `supportGammaSup`:
`E[‖x_{k+1} - xHat‖] ≤ (∏ i ∈ range (k+1), √q_i(supportGammaSup i)) * √(2λ ‖xHat‖₁ + ‖xHat‖₂²)`. -/
theorem sskmStateDist_norm_sub_expect_le_supportGammaSup (kind : SskmStepKind) {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hnorm : ∀ i : Fin m, ‖rowVec A i‖ = 1) {b : Fin m → ℝ}
    {lam : ℝ} (hlam : 0 ≤ lam) (hb : 0 < lam → b ≠ 0) {β : ℕ → ℕ}
    (hβ1 : ∀ k, 1 ≤ β k) (hβm : ∀ k, β k ≤ m)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : IsBpSolution A b lam xHat) (k : ℕ) :
    distExpect (sskmStateDist kind A b b lam β (k + 1)) (fun st ↦ ‖st.1 - xHat‖) ≤
      (∏ i ∈ Finset.range (k + 1),
          Real.sqrt
            (sskmContractionFactor A lam (β i) (supportGammaSup kind A b lam β xHat i) xHat)) *
        Real.sqrt (2 * lam * (∑ j : Fin n, |xHat j|) + ‖xHat‖ ^ 2) :=
  sskmStateDist_norm_sub_expect_le kind hnorm hlam hb hβ1 hβm hxHat
    (supportGammaSup kind A b lam β xHat)
    (fun i _ hst hxne ↦ gammaRatio_le_supportGammaSup kind A b lam β xHat i hst hxne)
    (sskmContractionFactor_supportGammaSup_nonneg kind hnorm hlam hb hβ1 hβm hxHat) k

/-- Worst-case parameter-free product linear-convergence bound for expected Bregman distance
using `\Gamma_i = \beta_i`:
`E[D_{k+1}] ≤ (∏ i ∈ range (k+1), q_i(β_i)) * (λ ‖xHat‖₁ + (1/2) ‖xHat‖₂²)`. -/
theorem sskmStateDist_bregmanDist_expect_le_worstCase (kind : SskmStepKind) {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hnorm : ∀ i : Fin m, ‖rowVec A i‖ = 1) {b : Fin m → ℝ}
    {lam : ℝ} (hlam : 0 ≤ lam) (hb : 0 < lam → b ≠ 0) {β : ℕ → ℕ}
    (hβ1 : ∀ k, 1 ≤ β k) (hβm : ∀ k, β k ≤ m)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : IsBpSolution A b lam xHat) (k : ℕ) :
    distExpect (sskmStateDist kind A b b lam β (k + 1))
        (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat) ≤
      (∏ i ∈ Finset.range (k + 1), sskmContractionFactor A lam (β i) (β i) xHat) *
        (lam * (∑ j : Fin n, |xHat j|) + (1 / 2) * ‖xHat‖ ^ 2) :=
  sskmStateDist_bregmanDist_expect_le_prod kind hnorm hlam hb hβ1 hβm hxHat
    (fun i ↦ (β i : ℝ)) (fun i st _ _ ↦ gammaRatio_le A b (hβ1 i) st.1)
    (fun i ↦ sskmContractionFactor_nonneg_of_le hnorm lam (β i) (by exact_mod_cast hβ1 i)
      le_rfl xHat)
    k

/-- Worst-case parameter-free Euclidean error bound on iterates using `\Gamma_i = \beta_i`:
`E[‖x_{k+1} - xHat‖] ≤ (∏ i ∈ range (k+1), √q_i(β_i)) * √(2λ ‖xHat‖₁ + ‖xHat‖₂²)`. -/
theorem sskmStateDist_norm_sub_expect_le_worstCase (kind : SskmStepKind) {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hnorm : ∀ i : Fin m, ‖rowVec A i‖ = 1) {b : Fin m → ℝ}
    {lam : ℝ} (hlam : 0 ≤ lam) (hb : 0 < lam → b ≠ 0) {β : ℕ → ℕ}
    (hβ1 : ∀ k, 1 ≤ β k) (hβm : ∀ k, β k ≤ m)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : IsBpSolution A b lam xHat) (k : ℕ) :
    distExpect (sskmStateDist kind A b b lam β (k + 1)) (fun st ↦ ‖st.1 - xHat‖) ≤
      (∏ i ∈ Finset.range (k + 1), Real.sqrt (sskmContractionFactor A lam (β i) (β i) xHat)) *
        Real.sqrt (2 * lam * (∑ j : Fin n, |xHat j|) + ‖xHat‖ ^ 2) :=
  sskmStateDist_norm_sub_expect_le kind hnorm hlam hb hβ1 hβm hxHat
    (fun i ↦ (β i : ℝ)) (fun i st _ _ ↦ gammaRatio_le A b (hβ1 i) st.1)
    (fun i ↦ sskmContractionFactor_nonneg_of_le hnorm lam (β i) (by exact_mod_cast hβ1 i)
      le_rfl xHat)
    k

end NoiselessConvergence

/-! ### Section 3.1 sampling limits and Table 1 SRK specialization -/

section SamplingAndTable1Specializations

/-- The greedy row index of a singleton `{i}` is always `i`. -/
@[simp, grind =]
theorem greedyRowIndex_singleton {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    greedyRowIndex A b x ({i} : Finset (Fin m)) (Finset.singleton_nonempty i) = i :=
  Finset.mem_singleton.mp (greedyRowIndex_mem A b x (Finset.singleton_nonempty i))

private lemma exists_eq_singleton_greedyRowIndex {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (τ : Finset.powersetCard 1 (Finset.univ : Finset (Fin m))) :
    ∃ j : Fin m, τ.1 = {j} ∧
      greedyRowIndex A b x τ.1
        (Finset.card_pos.mp (le_rfl.trans_eq (Finset.mem_powersetCard.mp τ.2).2.symm)) = j := by
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp τ.2).2
  have hmem := greedyRowIndex_mem A b x
    (Finset.card_pos.mp (le_rfl.trans_eq (Finset.mem_powersetCard.mp τ.2).2.symm))
  have hj_mem :
      greedyRowIndex A b x τ.1
        (Finset.card_pos.mp (le_rfl.trans_eq (Finset.mem_powersetCard.mp τ.2).2.symm)) ∈
        ({j} : Finset (Fin m)) := by
    rw [← hj]
    exact hmem
  exact ⟨j, hj, Finset.mem_singleton.mp hj_mem⟩

/-- Section 3.1 (`lines 399–400`): when `β = 1`, `sskmSubsetProb` reduces to the unnormalized
randomized Kaczmarz row probability `‖a_i‖² / ∑ j, ‖a_j‖²`. -/
theorem sskmSubsetProb_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    sskmSubsetProb A b 1 x {i} = ‖rowVec A i‖ ^ 2 / ∑ j : Fin m, ‖rowVec A j‖ ^ 2 := by
  classical
  have hi : ({i} : Finset (Fin m)) ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin m)) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_singleton i⟩
  rw [sskmSubsetProb_of_mem A b le_rfl x hi, greedyRowIndex_singleton]
  have hden : (∑ π ∈ (Finset.powersetCard 1 (Finset.univ : Finset (Fin m))).attach,
      ‖rowVec A (greedyRowIndex A b x π.1
        (Finset.card_pos.mp (le_rfl.trans_eq (Finset.mem_powersetCard.mp π.2).2.symm)))‖ ^ 2) =
      ∑ j : Fin m, ‖rowVec A j‖ ^ 2 := by
    refine Finset.sum_bij'
      (fun π _ ↦ greedyRowIndex A b x π.1
        (Finset.card_pos.mp (le_rfl.trans_eq (Finset.mem_powersetCard.mp π.2).2.symm)))
      (fun j _ ↦ ⟨{j}, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, Finset.card_singleton j⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_attach _ _)
      (fun π _ ↦ by
        obtain ⟨j, hj, hgr⟩ := exists_eq_singleton_greedyRowIndex A b x π
        exact Subtype.ext (by rw [hgr, hj]))
      (fun j _ ↦ greedyRowIndex_singleton A b x j)
      (fun _ _ ↦ rfl)
  rw [hden]

private lemma sskmSubsetProb_powersetCard_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (τ : Finset.powersetCard 1 (Finset.univ : Finset (Fin m))) :
    sskmSubsetProb A b 1 x τ.1 =
      ‖rowVec A (greedyRowIndex A b x τ.1
        (Finset.card_pos.mp (le_rfl.trans_eq (Finset.mem_powersetCard.mp τ.2).2.symm)))‖ ^ 2 /
        ∑ j : Fin m, ‖rowVec A j‖ ^ 2 := by
  obtain ⟨j, hj, hgr⟩ := exists_eq_singleton_greedyRowIndex A b x τ
  rw [hgr]
  obtain ⟨τ0, hτ0⟩ := τ
  dsimp only at hj ⊢
  subst hj
  exact sskmSubsetProb_one A b x j

/-- Section 3.1 (`lines 399–400`): when `β = 1`, `sskmTransitionDist` expectations equal the
randomized Kaczmarz row expectation with weights `‖a_i‖² / ∑ j, ‖a_j‖²`. -/
theorem distExpect_sskmTransitionDist_one (kind : SskmStepKind) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (bSel bUpd : Fin m → ℝ) (lam : ℝ)
    (st : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ) :
    distExpect (sskmTransitionDist kind A bSel bUpd lam 1 st) g =
      ∑ i : Fin m,
        (‖rowVec A i‖ ^ 2 / ∑ j : Fin m, ‖rowVec A j‖ ^ 2) *
          g (sskmRowStep kind A bUpd lam st i) := by
  classical
  rw [sskmTransitionDist_def, distExpect_mapDomain, distExpect_def, Finsupp.sum]
  have hsub := support_sskmSamplingDist_subset A bSel 1 st.1
  rw [Finset.sum_subset hsub (fun τ _ hnot ↦ by
    rw [Finsupp.notMem_support_iff.mp hnot, zero_mul])]
  rw [← Finset.sum_attach (Finset.powersetCard 1 (Finset.univ : Finset (Fin m)))]
  refine Finset.sum_bij'
    (fun τ _ ↦ greedyRowIndex A bSel st.1 τ.1
      (Finset.card_pos.mp (le_rfl.trans_eq (Finset.mem_powersetCard.mp τ.2).2.symm)))
    (fun i _ ↦ ⟨{i}, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, Finset.card_singleton i⟩⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_attach _ _)
    (fun τ _ ↦ by
      obtain ⟨j, hj, hgr⟩ := exists_eq_singleton_greedyRowIndex A bSel st.1 τ
      exact Subtype.ext (by rw [hgr, hj]))
    (fun i _ ↦ greedyRowIndex_singleton A bSel st.1 i)
    (fun τ _ ↦ ?_)
  have hτ : τ.1.Nonempty :=
    Finset.card_pos.mp (le_rfl.trans_eq (Finset.mem_powersetCard.mp τ.2).2.symm)
  change sskmSamplingDist A bSel 1 st.1 τ.1 *
      g (if h : τ.1.Nonempty then
        sskmRowStep kind A bUpd lam st (greedyRowIndex A bSel st.1 τ.1 h) else st) = _
  rw [dite_eq_left hτ]
  congr 1
  rw [sskmSamplingDist_apply, sskmSubsetProb_powersetCard_one]

private lemma powersetCard_fin_self {m : ℕ} :
    Finset.powersetCard m (Finset.univ : Finset (Fin m)) = {Finset.univ} := by
  simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin m))

/-- Section 3.1 (`line 400`): when `β = m` (`1 ≤ m`) and all rows are nonzero, `sskmSubsetProb`
assigns probability `1` to `Finset.univ`. -/
theorem sskmSubsetProb_self {m n : ℕ} (hm : 1 ≤ m) {A : Matrix (Fin m) (Fin n) ℝ}
    (hrow : ∀ i : Fin m, rowVec A i ≠ 0) (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sskmSubsetProb A b m x Finset.univ = 1 := by
  have huniv : (Finset.univ : Finset (Fin m)) ∈
      Finset.powersetCard m (Finset.univ : Finset (Fin m)) := by
    rw [powersetCard_fin_self, Finset.mem_singleton]
  have hattach : (Finset.powersetCard m (Finset.univ : Finset (Fin m))).attach =
      {⟨Finset.univ, huniv⟩} := by
    ext ⟨τ, hτ⟩
    have hτ' : τ = Finset.univ := by
      rw [powersetCard_fin_self, Finset.mem_singleton] at hτ
      exact hτ
    simp [hτ']
  rw [sskmSubsetProb_of_mem A b hm x huniv, hattach, Finset.sum_singleton, div_self]
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hrow _))

/-- Section 3.1 (`line 400`): when `β = m` (`1 ≤ m`) and all rows are nonzero, `sskmSamplingDist`
is the Dirac measure on `Finset.univ`. -/
theorem sskmSamplingDist_self {m n : ℕ} (hm : 1 ≤ m) {A : Matrix (Fin m) (Fin n) ℝ}
    (hrow : ∀ i : Fin m, rowVec A i ≠ 0) (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sskmSamplingDist A b m x = Finsupp.single Finset.univ 1 := by
  ext τ
  by_cases hτ : τ = Finset.univ
  · subst hτ
    simp [sskmSamplingDist_apply, sskmSubsetProb_self hm hrow]
  · have hnot : τ ∉ Finset.powersetCard m (Finset.univ : Finset (Fin m)) := by
      rw [powersetCard_fin_self, Finset.mem_singleton]; exact hτ
    rw [sskmSamplingDist_apply, sskmSubsetProb_of_notMem A b m x fun h ↦ hnot h.2,
      Finsupp.single_apply, ite_eq_right (Ne.symm hτ)]

/-- Section 3.1 (`line 400`): when `β = m` (`1 ≤ m`) and all rows are nonzero, `sskmTransitionDist`
is the deterministic Dirac mass at the greedy step on the globally most violated row of `A`. -/
theorem sskmTransitionDist_self (kind : SskmStepKind) {m n : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin m) (Fin n) ℝ} (hrow : ∀ i : Fin m, rowVec A i ≠ 0) (bSel bUpd : Fin m → ℝ)
    (lam : ℝ) (st : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    sskmTransitionDist kind A bSel bUpd lam m st =
      Finsupp.single (sskmRowStep kind A bUpd lam st
        (greedyRowIndex A bSel st.1 Finset.univ
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩))) 1 := by
  have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  rw [sskmTransitionDist_def, sskmSamplingDist_self hm hrow, Finsupp.mapDomain_single,
    dite_eq_left huniv_ne]

/-- Table 1 (`line 225`): evaluation of `sskmContractionFactor` at `β = 1`, `γ = 1` recovering the
SRK contraction factor. -/
theorem sskmContractionFactor_beta_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) (xHat : EuclideanSpace ℝ (Fin n)) :
    sskmContractionFactor A lam 1 1 xHat =
      if 0 < lam then
        1 - (submatrixSmallestNonzeroSingularValue A ^ 2 / (2 * (m : ℝ))) *
          (absMinNonzero xHat / (absMinNonzero xHat + 2 * lam))
      else
        1 - (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue ^ 2 /
          (m : ℝ) := by
  simpa using sskmContractionFactor_gamma_eq_one A hlam 1 xHat

/-- Table 1 (`line 225`): specialization of SSKM to `β_k = 1` yields the unconditional SRK linear
convergence bound in expected Bregman distance. -/
theorem sskmStateDist_bregmanDist_expect_le_srk (kind : SskmStepKind) {m n : ℕ}
    (hm : 1 ≤ m) {A : Matrix (Fin m) (Fin n) ℝ} (hnorm : ∀ i : Fin m, ‖rowVec A i‖ = 1)
    {b : Fin m → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (hb : 0 < lam → b ≠ 0)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : IsBpSolution A b lam xHat) (k : ℕ) :
    distExpect (sskmStateDist kind A b b lam (fun _ ↦ 1) (k + 1))
        (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat) ≤
      (sskmContractionFactor A lam 1 1 xHat) ^ (k + 1) *
        (lam * (∑ j : Fin n, |xHat j|) + (1 / 2) * ‖xHat‖ ^ 2) := by
  have hq_nn : 0 ≤ sskmContractionFactor A lam 1 1 xHat :=
    sskmContractionFactor_nonneg_of_le hnorm lam 1 zero_lt_one (by norm_num) xHat
  have hprod := sskmStateDist_bregmanDist_expect_le_prod kind hnorm hlam hb (fun _ ↦ le_rfl)
    (fun _ ↦ hm) hxHat (fun _ ↦ 1) (fun _ st _ _ ↦ by rw [gammaRatio_one]) (fun _ ↦ hq_nn) k
  simpa using hprod

/-- Equation `\eqref{lin}` & Table 1 (`line 221`): specialization of SSKM to `λ = 0` and
`β_k = 1` on unit-row matrices (`‖A‖_F^2 = m`) recovers the randomized Kaczmarz linear
convergence bound `E[‖x_{k+1} - xHat‖^2] ≤ (1 - σ_min^+(A)^2 / m)^(k+1) * ‖xHat‖^2`. -/
theorem sskmStateDist_norm_sq_expect_le_rk (kind : SskmStepKind) {m n : ℕ}
    (hm : 1 ≤ m) {A : Matrix (Fin m) (Fin n) ℝ} (hnorm : ∀ i : Fin m, ‖rowVec A i‖ = 1)
    {b : Fin m → ℝ} {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : IsBpSolution A b 0 xHat)
    (k : ℕ) :
    distExpect (sskmStateDist kind A b b 0 (fun _ ↦ 1) (k + 1)) (fun st ↦ ‖st.1 - xHat‖ ^ 2) ≤
      (1 - (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue ^ 2 /
        (m : ℝ)) ^ (k + 1) * ‖xHat‖ ^ 2 := by
  have hsrk := sskmStateDist_bregmanDist_expect_le_srk kind hm hnorm le_rfl
    (fun h ↦ absurd h (lt_irrefl 0)) hxHat k
  rw [sskmContractionFactor_beta_one A le_rfl xHat, ite_eq_right (lt_irrefl 0), zero_mul, zero_add]
    at hsrk
  have hf0 : bpObjective (n := n) 0 = fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
    ext z
    simp [bpObjective_def]
  have hD_eq :
      distExpect (sskmStateDist kind A b b 0 (fun _ ↦ 1) (k + 1))
          (fun st ↦ bregmanDist (bpObjective 0) st.2 st.1 xHat) =
        (1 / 2 : ℝ) *
          distExpect (sskmStateDist kind A b b 0 (fun _ ↦ 1) (k + 1))
            (fun st ↦ ‖st.1 - xHat‖ ^ 2) := by
    rw [← distExpect_const_mul, distExpect_def, distExpect_def, Finsupp.sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun st hst ↦ ?_
    have hsub := (sskmStateDist_support_spec kind A b b le_rfl (fun _ ↦ 1) (k + 1) hst).1
    have hst_eq : st.2 = st.1 := by
      have h := (mem_hilbertSubdiff_bpObjective_iff le_rfl st.1 st.2).mp hsub
      rw [EuclideanSpace.softThreshold_zero_left] at h
      exact h.symm
    rw [hst_eq, hf0, bregmanDist_half_norm_sq]
  rw [hD_eq] at hsrk
  linarith

end SamplingAndTable1Specializations

end Papers.arxiv_2101_04807
