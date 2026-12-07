module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragos Ghioca, Alina Ostafe, Sina Saleh,
   and Igor E. Shparlinski, "On sparsity of representations of polynomials as linear
   combinations of exponential functions", arXiv:2102.01949v1, https://arxiv.org/abs/2102.01949
   (Journal of the London Mathematical Society, 2022, https://doi.org/10.1112/jlms.12554).
   Original paper copyright (c) 2021-2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_01949.ExpCongruences
public import Papers.arxiv_2102_01949.SievingPrimes

import PaperLib.NumberTheory.Sieve.BrunTitchmarsh
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Box Square-Sieve Estimates for Exponential Forms

This module formalizes the exponent optimization and Sections 5.2--5.4 of Ghioca, Ostafe, Saleh,
and Shparlinski, *On sparsity of representations of polynomials as linear combinations of
exponential functions* (`arXiv:2102.01949v1`), together with the Section 6 Sophie Germain exponent
limit and the Appendix A specialization to sieving prime sets.

Given $m \ge 3$, nonzero integer coefficients $c_1, \dots, c_m$, an integer base $g \ge 2$, and
an exponent $\alpha \in [2 / 3, 1)$ satisfying `Nat.HasShiftedPrimeLargeFactor α`, applying
Heath-Brown's square sieve over the sieving set $\mathcal{L}_z$ bounds the number of tuples
$\mathbf{k} \in \{0, \dots, K\}^m$ for which $F(\mathbf{k}) = \sum_{i=1}^m c_i g^{k_i}$ is a
perfect square by $K^{m - \gamma_m(\alpha) + o(1)}$.

## Main declarations

All declarations live in `namespace Papers.arxiv_2102_01949`:

- **Exponents and optimization**:
  - `gammaAlpha`, `gammaAlpha_def`, `gammaExp`, `gammaExp_def`
  - `gammaAlpha_bakerHarman`, `gammaAlpha_pos`, `gammaAlpha_lt_one`, `half_lt_gammaExp_iff`,
    `tendsto_gammaAlpha_one_left`.
- **Sieving-set exponential congruence bound**:
  - `congExpCount_isSievingPrimeSet_le`.
- **Box square-sieve bound (Sections 5.2--5.4)**:
  - `squareExpBox`, `squareExpBox_def`, `mem_squareExpBox_iff`
  - `card_squareExpBox_le_of_hasShiftedPrimeLargeFactor`.

## Source correspondence

`main.tex` (`arXiv:2102.01949v1`):
- Section 1.3 (`\gamma_m` formula and `\gamma_m > 1/2` for $m \ge 44$): `gammaExp`,
  `half_lt_gammaExp_iff`.
- Sections 5.2--5.4 (equation (5.3), equation (5.5), equation (5.10),
  equation (5.11), equation (5.14), equation (5.15)):
  `squareExpBox`, `gammaAlpha`, `card_squareExpBox_le_of_hasShiftedPrimeLargeFactor`.
- Section 6 ($\gamma_m \to m / (m + 2)$ as $\alpha \to 1^-$) and Lemma A.2:
  `tendsto_gammaAlpha_one_left`, `congExpCount_isSievingPrimeSet_le`.

-/

public section

namespace Papers.arxiv_2102_01949

open Finset

/-! ### 1. Square-Sparsity Exponents and Optimization Algebra -/

section Exponents

/-- General saving exponent $\gamma_m(\alpha)$ attached to a shifted-prime large-factor exponent
$\alpha \in [2 / 3, 1)$ and $m \ge 3$: equals $\min(\alpha / (4 - 3\alpha), 3\alpha / (6 - \alpha))$
at $m = 3$ and $m \alpha / (2 m + 2 \alpha - \alpha m)$ for $m \ge 4$. -/
noncomputable def gammaAlpha (α : ℝ) (m : ℕ) : ℝ :=
  if m = 3 then min (α / (4 - 3 * α)) (3 * α / (6 - α))
  else (m : ℝ) * α / (2 * (m : ℝ) + 2 * α - α * (m : ℝ))

/-- Definitional unfolding of `gammaAlpha`. -/
theorem gammaAlpha_def (α : ℝ) (m : ℕ) :
    gammaAlpha α m =
      if m = 3 then min (α / (4 - 3 * α)) (3 * α / (6 - α))
      else (m : ℝ) * α / (2 * (m : ℝ) + 2 * α - α * (m : ℝ)) := by rfl

/-- Explicit exponent $\gamma_m$ in the main square-sparsity theorem (Theorem 1.2):
$\gamma_3 = 677 / 1969$ and $\gamma_m = 677 m / (1323 m + 1354)$ for $m \ge 4$. -/
noncomputable def gammaExp (m : ℕ) : ℝ :=
  if m = 3 then (677 : ℝ) / 1969 else (677 * (m : ℝ)) / (1323 * (m : ℝ) + 1354)

/-- Definitional unfolding of `gammaExp`. -/
theorem gammaExp_def (m : ℕ) :
    gammaExp m =
      if m = 3 then (677 : ℝ) / 1969 else (677 * (m : ℝ)) / (1323 * (m : ℝ) + 1354) := by rfl

private noncomputable def optBeta (α : ℝ) (m : ℕ) : ℝ :=
  if m = 3 then min (1 / (4 - 3 * α)) (3 / (6 - α))
  else (m : ℝ) / (2 * (m : ℝ) + 2 * α - α * (m : ℝ))

private lemma optBeta_eq_three_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 3 / 4) :
    optBeta α 3 = 1 / (4 - 3 * α) ∧ gammaAlpha α 3 = α / (4 - 3 * α) := by
  have hd1 : 0 < 4 - 3 * α := by linarith
  have hd2 : 0 < 6 - α := by linarith
  have h1 : 1 / (4 - 3 * α) ≤ 3 / (6 - α) := by rw [div_le_div_iff₀ hd1 hd2]; linarith
  have h2 : α / (4 - 3 * α) ≤ 3 * α / (6 - α) := by rw [div_le_div_iff₀ hd1 hd2]; nlinarith
  refine ⟨?_, ?_⟩
  · rw [optBeta, ite_eq_left rfl, min_eq_left h1]
  · rw [gammaAlpha_def, ite_eq_left rfl, min_eq_left h2]

private lemma optBeta_eq_three_ge {α : ℝ} (hα0 : 3 / 4 ≤ α) (hα1 : α < 1) :
    optBeta α 3 = 3 / (6 - α) ∧ gammaAlpha α 3 = 3 * α / (6 - α) := by
  have hd1 : 0 < 4 - 3 * α := by linarith
  have hd2 : 0 < 6 - α := by linarith
  have h1 : 3 / (6 - α) ≤ 1 / (4 - 3 * α) := by rw [div_le_div_iff₀ hd2 hd1]; linarith
  have h2 : 3 * α / (6 - α) ≤ α / (4 - 3 * α) := by rw [div_le_div_iff₀ hd2 hd1]; nlinarith
  refine ⟨?_, ?_⟩
  · rw [optBeta, ite_eq_left rfl, min_eq_right h1]
  · rw [gammaAlpha_def, ite_eq_left rfl, min_eq_right h2]

/-- Specialization of `gammaAlpha` at `bakerHarmanAlpha` equals `gammaExp`. -/
theorem gammaAlpha_bakerHarman (m : ℕ) : gammaAlpha bakerHarmanAlpha m = gammaExp m := by
  rw [bakerHarmanAlpha_def, gammaExp_def]
  by_cases hm3 : m = 3
  · subst hm3; rw [(optBeta_eq_three_le (by norm_num) (by norm_num)).2, ite_eq_left rfl]; norm_num
  · rw [gammaAlpha_def, ite_eq_right hm3, ite_eq_right hm3]
    have hden : 2 * (m : ℝ) + 2 * (677 / 1000 : ℝ) - (677 / 1000 : ℝ) * (m : ℝ) =
        (1323 * (m : ℝ) + 1354) / 1000 := by ring
    have h1 : (1323 * (m : ℝ) + 1354) ≠ 0 := by positivity
    rw [hden]; field_simp [h1]

/-- Positivity of `gammaAlpha` for $0 < \alpha < 1$ and $m \ge 3$. -/
theorem gammaAlpha_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {m : ℕ} (hm : 3 ≤ m) :
    0 < gammaAlpha α m := by
  rw [gammaAlpha_def]
  by_cases hm3 : m = 3
  · subst hm3; rw [ite_eq_left rfl, lt_min_iff]
    exact ⟨div_pos hα0 (by linarith), div_pos (by linarith) (by linarith)⟩
  · rw [ite_eq_right hm3]
    have hm_R : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hden : 0 < 2 * (m : ℝ) + 2 * α - α * (m : ℝ) := by
      have : 2 * (m : ℝ) + 2 * α - α * (m : ℝ) = (m : ℝ) * (2 - α) + 2 * α := by ring
      nlinarith
    exact div_pos (mul_pos (by linarith) hα0) hden

/-- Strict upper bound `gammaAlpha α m < 1` for $0 < \alpha < 1$ and $m \ge 3$. -/
theorem gammaAlpha_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {m : ℕ} (hm : 3 ≤ m) :
    gammaAlpha α m < 1 := by
  rw [gammaAlpha_def]
  by_cases hm3 : m = 3
  · subst hm3; rw [ite_eq_left rfl, min_lt_iff]
    left; rw [div_lt_one (by linarith)]; linarith
  · rw [ite_eq_right hm3]
    have hm_R : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hden : 0 < 2 * (m : ℝ) + 2 * α - α * (m : ℝ) := by
      have : 2 * (m : ℝ) + 2 * α - α * (m : ℝ) = (m : ℝ) * (2 - α) + 2 * α := by ring
      nlinarith
    rw [div_lt_one hden]
    have : 2 * (m : ℝ) + 2 * α - α * (m : ℝ) - (m : ℝ) * α =
        2 * (m : ℝ) * (1 - α) + 2 * α := by ring
    nlinarith

/-- Characterization of $\gamma_m > 1 / 2$ (Section 1.3): for $m \ge 3$, $1 / 2 < \gamma_m$
if and only if $44 \le m$. -/
theorem half_lt_gammaExp_iff {m : ℕ} (hm : 3 ≤ m) : 1 / 2 < gammaExp m ↔ 44 ≤ m := by
  rw [gammaExp_def]
  by_cases hm3 : m = 3
  · subst hm3; norm_num
  · rw [ite_eq_right hm3]
    have hden : (0 : ℝ) < 1323 * (m : ℝ) + 1354 := by positivity
    rw [lt_div_iff₀ hden]
    constructor
    · intro h
      by_contra hlt
      have hm_le43 : (m : ℝ) ≤ 43 := by exact_mod_cast (by omega : m ≤ 43)
      linarith
    · intro h44
      have : (44 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h44
      linarith

/-- Sophie Germain limiting exponent (Section 6): for every $m \ge 3$,
$\gamma_m(\alpha) \to m / (m + 2)$ as $\alpha \to 1^-$. -/
theorem tendsto_gammaAlpha_one_left {m : ℕ} (hm : 3 ≤ m) :
    Filter.Tendsto (fun α : ℝ ↦ gammaAlpha α m) (nhdsWithin 1 (Set.Iio 1))
      (nhds ((m : ℝ) / ((m : ℝ) + 2))) := by
  have hev : ∀ᶠ α in nhdsWithin (1 : ℝ) (Set.Iio 1),
      gammaAlpha α m = (m : ℝ) * α / (2 * (m : ℝ) + 2 * α - α * (m : ℝ)) := by
    filter_upwards [Ioo_mem_nhdsLT (show (3 / 4 : ℝ) < 1 by norm_num)] with α hα
    by_cases hm3 : m = 3
    · subst hm3; rw [(optBeta_eq_three_ge hα.1.le hα.2).2]; push_cast; ring
    · rw [gammaAlpha_def, ite_eq_right hm3]
  rw [Filter.tendsto_congr' hev]
  have hden1 : 2 * (m : ℝ) + 2 * (1 : ℝ) - (1 : ℝ) * (m : ℝ) = (m : ℝ) + 2 := by ring
  have hnum1 : (m : ℝ) * (1 : ℝ) = (m : ℝ) := mul_one _
  have hne : 2 * (m : ℝ) + 2 * (1 : ℝ) - (1 : ℝ) * (m : ℝ) ≠ 0 := by rw [hden1]; positivity
  have hlim : Filter.Tendsto
      (fun α : ℝ ↦ (m : ℝ) * α / (2 * (m : ℝ) + 2 * α - α * (m : ℝ))) (nhds 1)
      (nhds (((m : ℝ) * 1) / (2 * (m : ℝ) + 2 * 1 - 1 * (m : ℝ)))) :=
    (tendsto_const_nhds.mul Filter.tendsto_id).div
      ((tendsto_const_nhds.add (tendsto_const_nhds.mul Filter.tendsto_id)).sub
        (Filter.tendsto_id.mul tendsto_const_nhds)) hne
  rw [hnum1, hden1] at hlim
  exact hlim.mono_left nhdsWithin_le_nhds

private lemma optBeta_bounds {α : ℝ} (hα0 : 2 / 3 ≤ α) (hα1 : α < 1) {m : ℕ} (hm : 3 ≤ m) :
    0 < optBeta α m ∧ optBeta α m < 1 := by
  by_cases hm3 : m = 3
  · subst hm3
    rcases le_or_gt α (3 / 4) with hle | hgt
    · rw [(optBeta_eq_three_le (by linarith) hle).1]
      exact ⟨div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    · rw [(optBeta_eq_three_ge hgt.le hα1).1]
      exact ⟨div_pos (by norm_num) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  · have hm_ge4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 4 ≤ m)
    have hden : 0 < 2 * (m : ℝ) + 2 * α - α * (m : ℝ) := by
      have : 2 * (m : ℝ) + 2 * α - α * (m : ℝ) = (m : ℝ) * (2 - α) + 2 * α := by ring
      nlinarith
    rw [optBeta, ite_eq_right hm3]
    refine ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr ?_⟩
    have : 2 * (m : ℝ) + 2 * α - α * (m : ℝ) - (m : ℝ) = (m : ℝ) * (1 - α) + 2 * α := by ring
    nlinarith

private lemma opt_exponents_le {α : ℝ} (hα0 : 2 / 3 ≤ α) (hα1 : α < 1) {m : ℕ} (hm : 3 ≤ m) :
    let β := optBeta α m
    (m : ℝ) - α * β ≤ (m : ℝ) - gammaAlpha α m ∧
      (m : ℝ) - 1 + (2 - ((m : ℝ) - 1) * (2 * α - 1)) * β ≤ (m : ℝ) - gammaAlpha α m ∧
      (2 * (m : ℝ) + α - α * (m : ℝ)) * β ≤ (m : ℝ) - gammaAlpha α m := by
  dsimp only
  by_cases hm3 : m = 3
  · subst hm3; push_cast
    rcases le_or_gt α (3 / 4) with hle | hgt
    · obtain ⟨hβ, hγ⟩ := optBeta_eq_three_le (by linarith) hle
      rw [hβ, hγ]
      have hd : 0 < 4 - 3 * α := by linarith
      have heq1 : (3 : ℝ) - α * (1 / (4 - 3 * α)) = 3 - α / (4 - 3 * α) := by ring
      have heq2 : (3 : ℝ) - 1 + (2 - (3 - 1) * (2 * α - 1)) * (1 / (4 - 3 * α)) =
          3 - α / (4 - 3 * α) := by field_simp [hd.ne']; ring
      refine ⟨heq1.le, heq2.le, ?_⟩
      rw [show (2 * (3 : ℝ) + α - α * 3) * (1 / (4 - 3 * α)) = (6 - 2 * α) / (4 - 3 * α) by ring,
        show (3 : ℝ) - α / (4 - 3 * α) = (12 - 10 * α) / (4 - 3 * α) by
          field_simp [hd.ne']; ring]
      exact div_le_div_of_nonneg_right (by linarith) hd.le
    · obtain ⟨hβ, hγ⟩ := optBeta_eq_three_ge hgt.le hα1
      rw [hβ, hγ]
      have hd : 0 < 6 - α := by linarith
      have heq1 : (3 : ℝ) - α * (3 / (6 - α)) = 3 - 3 * α / (6 - α) := by ring
      have heq3 : (2 * (3 : ℝ) + α - α * 3) * (3 / (6 - α)) = 3 - 3 * α / (6 - α) := by
        field_simp [hd.ne']; ring
      refine ⟨heq1.le, ?_, heq3.le⟩
      rw [show (3 : ℝ) - 1 + (2 - (3 - 1) * (2 * α - 1)) * (3 / (6 - α)) =
            (24 - 14 * α) / (6 - α) by field_simp [hd.ne']; ring,
        show (3 : ℝ) - 3 * α / (6 - α) = (18 - 6 * α) / (6 - α) by
          field_simp [hd.ne']; ring]
      exact div_le_div_of_nonneg_right (by linarith) hd.le
  · have hm_ge4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 4 ≤ m)
    set D : ℝ := 2 * (m : ℝ) + 2 * α - α * (m : ℝ)
    have hd : 0 < D := by
      have : D = (m : ℝ) * (2 - α) + 2 * α := by dsimp [D]; ring
      nlinarith
    have hβ : optBeta α m = (m : ℝ) / D := by rw [optBeta, ite_eq_right hm3]
    have hγ : gammaAlpha α m = (m : ℝ) * α / D := by rw [gammaAlpha_def, ite_eq_right hm3]
    rw [hβ, hγ]
    have heq1 : (m : ℝ) - α * ((m : ℝ) / D) = (m : ℝ) - (m : ℝ) * α / D := by ring
    have heq3 : (2 * (m : ℝ) + α - α * (m : ℝ)) * ((m : ℝ) / D) = (m : ℝ) - (m : ℝ) * α / D := by
      have hD_sub : 2 * (m : ℝ) + α - α * (m : ℝ) = D - α := by dsimp [D]; ring
      rw [hD_sub]; field_simp [hd.ne']
    refine ⟨heq1.le, ?_, heq3.le⟩
    rw [← sub_nonneg]
    have hdiff : ((m : ℝ) - (m : ℝ) * α / D) -
        ((m : ℝ) - 1 + (2 - ((m : ℝ) - 1) * (2 * α - 1)) * ((m : ℝ) / D)) =
        (((m : ℝ) - 4) ^ 2 * (2 * α - 1) + ((m : ℝ) - 4) * (12 * α - 7) +
          6 * (3 * α - 2)) / D := by
      field_simp [hd.ne']; dsimp [D]; ring
    rw [hdiff]
    have hm4 : 0 ≤ (m : ℝ) - 4 := sub_nonneg.mpr hm_ge4
    exact div_nonneg (by nlinarith [sq_nonneg ((m : ℝ) - 4)]) hd.le

end Exponents

/-! ### 2. Box Square-Sieve Estimates (Sections 5.2--5.4) -/

section BoxSquareSieve

/-- Specialization of the exponential congruence bound Lemma A.2 to primes in a
sieving prime set satisfying `IsSievingPrimeSet`. -/
theorem congExpCount_isSievingPrimeSet_le {m : ℕ} (hm : 3 ≤ m) (c : Fin m → ℤ)
    (hc : ∀ i, c i ≠ 0) {α C₁ : ℝ} (hC₁ : 1 ≤ C₁) :
    ∃ C > (0 : ℝ), ∀ {g K l u₀ : ℕ} {z : ℝ} {L : Finset ℕ},
      1 ≤ z → z ≤ (K : ℝ) → IsSievingPrimeSet g α C₁ z u₀ L → l ∈ L →
        (congExpCount c g K l : ℝ) ≤
          C * ((K : ℝ) ^ m * z ^ (-1 : ℝ) +
            (K : ℝ) ^ m * z ^ ((m : ℝ) / 2 - α * ((m : ℝ) - 1) - 1)) := by
  obtain ⟨C, hC, hbound⟩ := congExpCount_sieving_of_le hm c hc (α := α) hC₁
  refine ⟨C, hC, fun {g K l u₀ z L} hz hzK hL hl ↦ ?_⟩
  obtain ⟨hpr, hndvd, hzl, hlCz, _, _, _⟩ := (isSievingPrimeSet_iff.mp hL) l hl
  refine hbound hz hzK hpr hndvd hzl hlCz ?_
  rw [multOrder_def, Int.cast_natCast]
  exact hL.rpow_le_orderOf hl

/-- The set of exponent tuples $\mathbf{k} \in \{0, \dots, K\}^m$ for which
$F(\mathbf{k}) = \sum_{i=1}^m c_i g^{k_i}$ is a square of a natural number. -/
noncomputable def squareExpBox {m : ℕ} (c : Fin m → ℤ) (g K : ℕ) : Finset (Fin m → ℕ) := by
  classical exact (expBox m K).filter fun k ↦ ∃ n : ℕ, expForm c g k = (n : ℤ) ^ 2

/-- Definitional unfolding of `squareExpBox`. -/
theorem squareExpBox_def {m : ℕ} (c : Fin m → ℤ) (g K : ℕ) :
    squareExpBox c g K =
      (by classical exact (expBox m K).filter fun k ↦ ∃ n : ℕ, expForm c g k = (n : ℤ) ^ 2) := by
  rfl

/-- Membership characterization for `squareExpBox`. -/
@[simp, grind =]
theorem mem_squareExpBox_iff {m : ℕ} (c : Fin m → ℤ) (g K : ℕ) (k : Fin m → ℕ) :
    k ∈ squareExpBox c g K ↔ (∀ i : Fin m, k i ≤ K) ∧ ∃ n : ℕ, expForm c g k = (n : ℤ) ^ 2 := by
  classical simp [squareExpBox, mem_expBox_iff]

private lemma jacobiSym_sq_nat_prime {n l : ℕ} (hl : l.Prime) :
    jacobiSym ((n : ℤ) ^ 2) l = if (l : ℤ) ∣ (n : ℤ) ^ 2 then 0 else 1 := by
  by_cases hdvd : (l : ℤ) ∣ (n : ℤ) ^ 2
  · rw [ite_eq_left hdvd, jacobiSym.eq_zero_iff]
    refine ⟨hl.ne_zero, fun hgcd ↦ ?_⟩
    have hl_dvd : l ∣ Nat.gcd ((n : ℤ) ^ 2).natAbs l :=
      Nat.dvd_gcd (Int.natCast_dvd.mp hdvd) dvd_rfl
    have hgcd_eq : Nat.gcd ((n : ℤ) ^ 2).natAbs l = 1 := by
      simpa [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hgcd
    rw [hgcd_eq] at hl_dvd
    exact hl.not_dvd_one hl_dvd
  · rw [ite_eq_right hdvd]
    have hndvd_n : ¬ l ∣ n :=
      fun hd ↦ hdvd (Int.natCast_dvd.mpr (hd.trans (dvd_pow_self n (by decide))))
    have hcop : ((n : ℤ)).gcd l = 1 := by
      rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]; exact (hl.coprime_iff_not_dvd.mpr hndvd_n).symm
    exact jacobiSym.sq_one' hcop

private lemma squareSieve_card_le {m : ℕ} (c : Fin m → ℤ) (g K : ℕ) {L : Finset ℕ}
    (hL_pr : ∀ l ∈ L, l.Prime) (hL_pos : 0 < L.card) :
    let W : ℝ := ∑ k ∈ expBox m K,
      (∑ l ∈ L, (jacobiSym (expForm c g k) l : ℝ)) ^ 2
    ((squareExpBox c g K).card : ℝ) ≤
      2 * (∑ k ∈ expBox m K, (omegaIn L (expForm c g k) : ℝ)) / (L.card : ℝ) +
        4 * W / (L.card : ℝ) ^ 2 := by
  classical
  dsimp only
  set S := squareExpBox c g K
  set W : ℝ := ∑ k ∈ expBox m K, (∑ l ∈ L, (jacobiSym (expForm c g k) l : ℝ)) ^ 2
  have hpoint : ∀ k ∈ S, (L.card : ℝ) ≤
      |∑ l ∈ L, (jacobiSym (expForm c g k) l : ℝ)| + (omegaIn L (expForm c g k) : ℝ) := by
    intro k hk
    obtain ⟨_, n, hn⟩ := (mem_squareExpBox_iff c g K k).mp hk
    have hsum_Z : ∑ l ∈ L, jacobiSym (expForm c g k) l =
        ((L.filter fun l : ℕ ↦ ¬ (l : ℤ) ∣ expForm c g k).card : ℤ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [hn, jacobiSym_sq_nat_prime (hL_pr l hl)]
      by_cases hdvd : (l : ℤ) ∣ (n : ℤ) ^ 2 <;> simp [hdvd]
    have hsplit : (L.filter fun l : ℕ ↦ ¬ (l : ℤ) ∣ expForm c g k).card +
        omegaIn L (expForm c g k) = L.card := by
      rw [omegaIn_def, add_comm]
      exact Finset.card_filter_add_card_filter_not (s := L) (fun l : ℕ ↦ (l : ℤ) ∣ expForm c g k)
    have hsplitR : (L.card : ℝ) =
        ((L.filter fun l : ℕ ↦ ¬ (l : ℤ) ∣ expForm c g k).card : ℝ) +
          (omegaIn L (expForm c g k) : ℝ) := by exact_mod_cast hsplit.symm
    have hsumR : ∑ l ∈ L, (jacobiSym (expForm c g k) l : ℝ) =
        ((L.filter fun l : ℕ ↦ ¬ (l : ℤ) ∣ expForm c g k).card : ℝ) := by exact_mod_cast hsum_Z
    linarith [le_abs_self (∑ l ∈ L, (jacobiSym (expForm c g k) l : ℝ))]
  set A : ℝ := ∑ k ∈ S, |∑ l ∈ L, (jacobiSym (expForm c g k) l : ℝ)|
  set B : ℝ := ∑ k ∈ expBox m K, (omegaIn L (expForm c g k) : ℝ)
  have hS_sub : S ⊆ expBox m K := fun k hk ↦
    (mem_expBox_iff).mpr ((mem_squareExpBox_iff c g K k).mp hk).1
  have hAB : (S.card : ℝ) * (L.card : ℝ) ≤ A + B := by
    calc (S.card : ℝ) * (L.card : ℝ)
      _ = ∑ _k ∈ S, (L.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ S, (|∑ l ∈ L, (jacobiSym (expForm c g k) l : ℝ)| +
            (omegaIn L (expForm c g k) : ℝ)) := Finset.sum_le_sum hpoint
      _ = A + ∑ k ∈ S, (omegaIn L (expForm c g k) : ℝ) := by rw [Finset.sum_add_distrib]
      _ ≤ A + B := by
            gcongr
            exact Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ Nat.cast_nonneg _
  have hL_pos_R : (0 : ℝ) < (L.card : ℝ) := Nat.cast_pos.mpr hL_pos
  rcases eq_or_ne S.card 0 with h0 | hne0
  · rw [h0, Nat.cast_zero]; positivity
  · have hS_pos_R : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne0)
    by_cases hdom : (S.card : ℝ) * (L.card : ℝ) ≤ 2 * B
    · have h1 : (S.card : ℝ) ≤ 2 * B / (L.card : ℝ) := (le_div_iff₀ hL_pos_R).mpr hdom
      have hW_nn : 0 ≤ 4 * W / (L.card : ℝ) ^ 2 := by positivity
      linarith
    · push Not at hdom
      have hSL_le : (S.card : ℝ) * (L.card : ℝ) ≤ 2 * A := by linarith
      have hsq : (S.card : ℝ) ^ 2 * (L.card : ℝ) ^ 2 ≤ 4 * A ^ 2 := by
        have h1 : ((S.card : ℝ) * (L.card : ℝ)) ^ 2 ≤ (2 * A) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hSL_le 2
        linarith
      have hcs : A ^ 2 ≤ (S.card : ℝ) * W := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ))
          (fun k ↦ |∑ l ∈ L, (jacobiSym (expForm c g k) l : ℝ)|)
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at h1
        have hleW : ∑ k ∈ S, (∑ l ∈ L, (jacobiSym (expForm c g k) l : ℝ)) ^ 2 ≤ W :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ sq_nonneg _
        exact h1.trans (mul_le_mul_of_nonneg_left hleW (Nat.cast_nonneg _))
      have h2 : (S.card : ℝ) * (L.card : ℝ) ^ 2 ≤ 4 * W :=
        le_of_mul_le_mul_left (by linarith) hS_pos_R
      have h3 : (S.card : ℝ) ≤ 4 * W / (L.card : ℝ) ^ 2 :=
        (le_div_iff₀ (sq_pos_of_pos hL_pos_R)).mpr h2
      have hB_nn : 0 ≤ 2 * B / (L.card : ℝ) := by positivity
      linarith

private lemma sum_inv_sq_Icc_ge_two_le {a b : ℕ} (ha : 2 ≤ a) :
    ∑ d ∈ Finset.Icc a b, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / ((a - 1 : ℕ) : ℝ) := by
  by_cases hab : b < a
  · rw [Finset.Icc_eq_empty (not_le.mpr hab), Finset.sum_empty]; positivity
  · push Not at hab
    have hstep : ∀ d ∈ Finset.Icc a b,
        (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ) := fun d hd ↦ by
      have hda : a ≤ d := (Finset.mem_Icc.mp hd).1
      have hd1 : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
      have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hdiff : 1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ) =
          1 / (((d - 1 : ℕ) : ℝ) * (d : ℝ)) := by
        field_simp [hd1.ne', hd0.ne']; rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
      rw [hdiff]
      refine one_div_le_one_div_of_le (mul_pos hd1 hd0) ?_
      have hle : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
      nlinarith
    have hsum : ∑ d ∈ Finset.Icc a b, (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) =
        1 / ((a - 1 : ℕ) : ℝ) - 1 / (b : ℝ) := by
      clear hstep
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ k hk ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]; ring
    calc ∑ d ∈ Finset.Icc a b, (1 : ℝ) / (d : ℝ) ^ 2
      _ ≤ ∑ d ∈ Finset.Icc a b, (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) :=
            Finset.sum_le_sum hstep
      _ = 1 / ((a - 1 : ℕ) : ℝ) - 1 / (b : ℝ) := hsum
      _ ≤ 1 / ((a - 1 : ℕ) : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (b : ℝ) by positivity]

private lemma two_lt_three_rpow_two_thirds : (2 : ℝ) < (3 : ℝ) ^ (2 / 3 : ℝ) := by
  have h8 : (2 : ℝ) = (8 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have h9 : (3 : ℝ) ^ (2 / 3 : ℝ) = (9 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  conv_lhs => rw [h8]
  conv_rhs => rw [h9]
  exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)

private lemma diagSum_jacobi_le {m K g : ℕ} (hK : 1 ≤ K) (c : Fin m → ℤ)
    {α C₁ z : ℝ} (hα : 2 / 3 ≤ α) (hC₁ : 1 ≤ C₁) (hz : 3 ≤ z) {u₀ : ℕ} {L : Finset ℕ}
    (hL : IsSievingPrimeSet g α C₁ z u₀ L) :
    |∑ p ∈ (L ×ˢ L).filter (fun p : ℕ × ℕ ↦ (p.1 - 1).maxPrimeFac = (p.2 - 1).maxPrimeFac),
        ∑ k ∈ expBox m K, (jacobiSym (expForm c g k) (p.1 * p.2) : ℝ)| ≤
      (2 : ℝ) ^ (m + 1) * C₁ ^ 2 * (K : ℝ) ^ m * z ^ (2 - α) := by
  classical
  set P_eq := (L ×ˢ L).filter fun p : ℕ × ℕ ↦ (p.1 - 1).maxPrimeFac = (p.2 - 1).maxPrimeFac
  have hbox_le : ∀ l r : ℕ, |∑ k ∈ expBox m K, (jacobiSym (expForm c g k) (l * r) : ℝ)| ≤
      (2 : ℝ) ^ m * (K : ℝ) ^ m := fun l r ↦ by
    have htri := abs_sum_le_sum_abs (fun k ↦ (jacobiSym (expForm c g k) (l * r) : ℝ)) (expBox m K)
    have h1 : ∀ k : Fin m → ℕ, |(jacobiSym (expForm c g k) (l * r) : ℝ)| ≤ 1 := fun k ↦ by
      rcases jacobiSym.trichotomy (expForm c g k) (l * r) with h | h | h <;> rw [h] <;> norm_num
    have hcard : ((expBox m K).card : ℝ) ≤ (2 : ℝ) ^ m * (K : ℝ) ^ m := by
      rw [card_expBox, Nat.cast_pow]
      have hK1 : ((K + 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast (by omega : K + 1 ≤ 2 * K)
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hK1 m).trans_eq (mul_pow _ _ _)
    exact htri.trans ((Finset.sum_le_sum fun k _ ↦ h1 k).trans
      ((by simp : ∑ _k ∈ expBox m K, (1 : ℝ) = ((expBox m K).card : ℝ)) ▸ hcard))
  have hz_pos : 0 < z := by linarith
  have hzα_gt2 : 2 < z ^ α := by
    calc (2 : ℝ) < (3 : ℝ) ^ (2 / 3 : ℝ) := two_lt_three_rpow_two_thirds
      _ ≤ z ^ (2 / 3 : ℝ) := Real.rpow_le_rpow (by norm_num) hz (by norm_num)
      _ ≤ z ^ α := Real.rpow_le_rpow_of_exponent_le (by linarith) hα
  set a : ℕ := Nat.ceil (z ^ α)
  set b : ℕ := Nat.floor (C₁ * z)
  have ha_ge3 : 3 ≤ a := by
    have hlt : (2 : ℝ) < (a : ℝ) := hzα_gt2.trans_le (Nat.le_ceil _)
    have : 2 < a := by exact_mod_cast hlt
    omega
  have hmaps : ∀ p ∈ P_eq, (p.1 - 1).maxPrimeFac ∈ Finset.Icc a b := fun p hp ↦ by
    obtain ⟨_, _, _, hlCz, hmpf, _, _⟩ :=
      (isSievingPrimeSet_iff.mp hL) p.1 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hmpf, (Nat.le_floor_iff (by positivity)).mpr
      ((Nat.cast_le.mpr (Nat.maxPrimeFac_le.trans (Nat.sub_le p.1 1))).trans hlCz)⟩
  have hP_card : (P_eq.card : ℝ) ≤ 2 * C₁ ^ 2 * z ^ (2 - α) := by
    have hfib : (P_eq.card : ℝ) = ∑ d ∈ Finset.Icc a b,
        ((P_eq.filter fun p ↦ (p.1 - 1).maxPrimeFac = d).card : ℝ) := by
      have h := (Finset.sum_fiberwise_of_maps_to hmaps (fun _ : ℕ × ℕ ↦ (1 : ℝ))).symm
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using h
    rw [hfib]
    have hterm : ∀ d ∈ Finset.Icc a b,
        ((P_eq.filter fun p ↦ (p.1 - 1).maxPrimeFac = d).card : ℝ) ≤
          (C₁ * z) ^ 2 * (1 / (d : ℝ) ^ 2) := fun d hd ↦ by
      have hd_ge2 : 2 ≤ d := le_trans (by omega) (Finset.mem_Icc.mp hd).1
      set Ld := L.filter fun l ↦ d ∣ l - 1
      have hsub : P_eq.filter (fun p ↦ (p.1 - 1).maxPrimeFac = d) ⊆ Ld ×ˢ Ld := fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hpEq, hd1⟩
        rcases Finset.mem_filter.mp hpEq with ⟨hpProd, heq⟩
        rcases Finset.mem_product.mp hpProd with ⟨hl, hr⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hl, hd1 ▸ Nat.maxPrimeFac_dvd⟩,
          Finset.mem_filter.mpr ⟨hr, by rw [← hd1, heq]; exact Nat.maxPrimeFac_dvd⟩⟩
      have hLd_sub : (Ld.card : ℝ) ≤ (((Finset.Icc 1 b).filter fun x ↦ d ∣ x).card : ℝ) := by
        refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun l ↦ l - 1) (fun l hl ↦ ?_)
          fun l₁ hl₁ l₂ hl₂ h ↦ ?_)
        · rcases Finset.mem_filter.mp hl with ⟨hlL, hdvd⟩
          obtain ⟨hpr, _, _, hlCz, _, _, _⟩ := (isSievingPrimeSet_iff.mp hL) l hlL
          have hle_b : l - 1 ≤ b := (Nat.le_floor_iff (by positivity)).mpr
            ((Nat.cast_le.mpr (Nat.sub_le l 1)).trans hlCz)
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt hpr.one_lt, hle_b⟩,
            hdvd⟩
        · have h1 := ((isSievingPrimeSet_iff.mp hL) l₁ (Finset.mem_filter.mp hl₁).1).1.two_le
          have h2 := ((isSievingPrimeSet_iff.mp hL) l₂ (Finset.mem_filter.mp hl₂).1).1.two_le
          dsimp only at h; omega
      have hLd_le : (Ld.card : ℝ) ≤ C₁ * z / (d : ℝ) :=
        hLd_sub.trans (Nat.card_filter_dvd_Icc_le (by omega) (by positivity))
      have hcard_sq : ((P_eq.filter fun p ↦ (p.1 - 1).maxPrimeFac = d).card : ℝ) ≤
          (Ld.card : ℝ) ^ 2 := by
        have hnat := (Finset.card_le_card hsub).trans_eq (Finset.card_product Ld Ld)
        have hcast : ((P_eq.filter fun p ↦ (p.1 - 1).maxPrimeFac = d).card : ℝ) ≤
            (Ld.card : ℝ) * (Ld.card : ℝ) := by exact_mod_cast hnat
        linarith [sq (Ld.card : ℝ)]
      exact hcard_sq.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) hLd_le 2).trans_eq (by ring))
    have hinv_le : ∑ d ∈ Finset.Icc a b, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 2 / z ^ α := by
      refine (sum_inv_sq_Icc_ge_two_le (by omega : 2 ≤ a)).trans ?_
      have ha1_pos : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a - 1)
      have ha_le : z ^ α ≤ (a : ℝ) := Nat.le_ceil _
      have hhalf : (a : ℝ) ≤ 2 * ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : a ≤ 2 * (a - 1))
      rw [div_le_div_iff₀ ha1_pos (by positivity)]; linarith
    calc ∑ d ∈ Finset.Icc a b, ((P_eq.filter fun p ↦ (p.1 - 1).maxPrimeFac = d).card : ℝ)
      _ ≤ (C₁ * z) ^ 2 * ∑ d ∈ Finset.Icc a b, (1 : ℝ) / (d : ℝ) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ (C₁ * z) ^ 2 * (2 / z ^ α) := mul_le_mul_of_nonneg_left hinv_le (sq_nonneg _)
      _ = 2 * C₁ ^ 2 * (z ^ ((2 : ℕ) : ℝ) / z ^ α) := by
            rw [mul_pow, Real.rpow_natCast z 2]; ring
      _ = 2 * C₁ ^ 2 * z ^ (2 - α) := by rw [← Real.rpow_sub hz_pos]; norm_num
  calc |∑ p ∈ P_eq, ∑ k ∈ expBox m K, (jacobiSym (expForm c g k) (p.1 * p.2) : ℝ)|
    _ ≤ ∑ p ∈ P_eq, |∑ k ∈ expBox m K, (jacobiSym (expForm c g k) (p.1 * p.2) : ℝ)| :=
          abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ P_eq, (2 : ℝ) ^ m * (K : ℝ) ^ m := Finset.sum_le_sum fun p _ ↦ hbox_le p.1 p.2
    _ = (P_eq.card : ℝ) * ((2 : ℝ) ^ m * (K : ℝ) ^ m) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * C₁ ^ 2 * z ^ (2 - α)) * ((2 : ℝ) ^ m * (K : ℝ) ^ m) := by gcongr
    _ = (2 : ℝ) ^ (m + 1) * C₁ ^ 2 * (K : ℝ) ^ m * z ^ (2 - α) := by rw [pow_succ]; ring

private lemma maxPrimeFac_dvd_div_gcd {g : ℕ} {α C₁ z : ℝ} {u₀ : ℕ} {L : Finset ℕ}
    (hL : IsSievingPrimeSet g α C₁ z u₀ L) (hα0 : 0 < α) (hz : 3 ≤ z)
    (hz_pow : C₁ * z < z ^ (2 * α)) {l r : ℕ} (hl : l ∈ L) (hr : r ∈ L)
    (hne : (l - 1).maxPrimeFac ≠ (r - 1).maxPrimeFac) :
    z ^ α ≤ ((multOrder l (g : ℤ) / Nat.gcd (multOrder l (g : ℤ)) (multOrder r (g : ℤ)) : ℕ) :
      ℝ) := by
  obtain ⟨hl_pr, hndvd_g_l, _, _, hmpf_l, hdvd_l, _⟩ := (isSievingPrimeSet_iff.mp hL) l hl
  obtain ⟨hr_pr, hndvd_g_r, _, hrCz, hmpf_r, _, _⟩ := (isSievingPrimeSet_iff.mp hL) r hr
  have hz_pos : 0 < z := by linarith
  have h1lt_zα : 1 < z ^ α := Real.one_lt_rpow (by linarith) hα0
  set p := (l - 1).maxPrimeFac
  set q := (r - 1).maxPrimeFac
  have h1lt_l : 1 < l - 1 :=
    lt_of_lt_of_le (by exact_mod_cast h1lt_zα.trans_le hmpf_l : 1 < p) Nat.maxPrimeFac_le
  have h1lt_r : 1 < r - 1 :=
    lt_of_lt_of_le (by exact_mod_cast h1lt_zα.trans_le hmpf_r : 1 < q) Nat.maxPrimeFac_le
  have hp : p.Prime := Nat.prime_maxPrimeFac_of_one_lt h1lt_l
  have hq : q.Prime := Nat.prime_maxPrimeFac_of_one_lt h1lt_r
  have hndvd_p_r : ¬ p ∣ r - 1 := fun hd ↦ by
    have hmul : p * q ∣ r - 1 :=
      ((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd hd Nat.maxPrimeFac_dvd
    have hle : (p : ℝ) * (q : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast (Nat.le_of_dvd (by omega) hmul).trans (Nat.sub_le r 1)
    have h2α : z ^ (2 * α) ≤ (p : ℝ) * (q : ℝ) := by
      rw [two_mul, Real.rpow_add hz_pos]
      exact mul_le_mul hmpf_l hmpf_r (by positivity) (by positivity)
    linarith [hle.trans hrCz]
  have hcop_l : Nat.Coprime l (g : ℤ).natAbs := by
    rw [Int.natAbs_natCast]; exact hl_pr.coprime_iff_not_dvd.mpr hndvd_g_l
  have hcop_r : Nat.Coprime r (g : ℤ).natAbs := by
    rw [Int.natAbs_natCast]; exact hr_pr.coprime_iff_not_dvd.mpr hndvd_g_r
  set tl := multOrder l (g : ℤ)
  set tr := multOrder r (g : ℤ)
  set h := Nat.gcd tl tr
  have htl_pos : 0 < tl := multOrder_pos_of_coprime hl_pr.pos hcop_l
  have htr_pos : 0 < tr := multOrder_pos_of_coprime hr_pr.pos hcop_r
  have hh_pos : 0 < h := Nat.gcd_pos_of_pos_left _ htl_pos
  have htr_dvd : tr ∣ r - 1 := by
    simpa [Nat.totient_prime hr_pr] using multOrder_dvd_totient hr_pr.pos hcop_r
  have hndvd_h : ¬ p ∣ h := fun hd ↦ hndvd_p_r (hd.trans ((Nat.gcd_dvd_right tl tr).trans htr_dvd))
  have hmul_tl : h * (tl / h) = tl := Nat.mul_div_cancel' (Nat.gcd_dvd_left tl tr)
  have hp_dvd : p ∣ tl / h := by
    have hord_eq : orderOf (g : ZMod l) = tl := by dsimp [tl]; rw [multOrder_def, Int.cast_natCast]
    rcases hp.dvd_mul.mp ((hord_eq ▸ hdvd_l).trans hmul_tl.symm.dvd) with h1 | h2
    · exact absurd h1 hndvd_h
    · exact h2
  have hq_pos : 0 < tl / h := Nat.div_pos (Nat.le_of_dvd htl_pos (Nat.gcd_dvd_left _ _)) hh_pos
  exact hmpf_l.trans (by exact_mod_cast Nat.le_of_dvd hq_pos hp_dvd)

private lemma sum_expBox_split_mod {m K h : ℕ} (hh : 1 ≤ h) (f : (Fin m → ℕ) → ℝ) :
    ∑ k ∈ expBox m K, f k =
      ∑ j ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 0 (min K (h - 1))),
        ∑ q ∈ Fintype.piFinset (fun i : Fin m ↦ Finset.Icc 1 ((K - j i) / h + 1)),
          f (fun i ↦ (q i - 1) * h + j i) := by
  classical
  symm
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun k _ ↦ ⟨fun i ↦ k i % h, fun i ↦ k i / h + 1⟩)
    (fun k hk ↦ ?_) (fun k₁ _ k₂ _ heq ↦ ?_) (fun p hp ↦ ?_) (fun k _ ↦ ?_)
  · have hkK := mem_expBox_iff.mp hk
    refine Finset.mem_sigma.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _,
        le_min ((Nat.mod_le _ h).trans (hkK i)) (Nat.le_sub_one_of_lt (Nat.mod_lt _ hh))⟩,
      Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 _, ?_⟩⟩
    have h1 : h * (k i / h) ≤ K - k i % h :=
      Nat.le_sub_of_add_le (by linarith [Nat.div_add_mod (k i) h, hkK i])
    exact Nat.succ_le_succ ((Nat.le_div_iff_mul_le hh).mpr (by rw [mul_comm]; exact h1))
  · funext i
    have hj : k₁ i % h = k₂ i % h := congrFun (congrArg Sigma.fst heq) i
    have hq : k₁ i / h + 1 = k₂ i / h + 1 :=
      congrFun (congrArg (fun x : Sigma (fun _ : Fin m → ℕ ↦ Fin m → ℕ) ↦ x.2) heq) i
    rw [← Nat.div_add_mod (k₁ i) h, ← Nat.div_add_mod (k₂ i) h, hj,
      show k₁ i / h = k₂ i / h by omega]
  · rcases Finset.mem_sigma.mp hp with ⟨hj, hq⟩
    have hj' := Fintype.mem_piFinset.mp hj
    have hq' := Fintype.mem_piFinset.mp hq
    refine ⟨fun i ↦ (p.2 i - 1) * h + p.1 i, mem_expBox_iff.mpr fun i ↦ ?_, ?_⟩
    · have hji := (Finset.mem_Icc.mp (hj' i)).2
      have hqi := (Finset.mem_Icc.mp (hq' i)).2
      have h1 : p.2 i - 1 ≤ (K - p.1 i) / h := Nat.sub_le_of_le_add hqi
      have h2 := (Nat.mul_le_mul_right h h1).trans (Nat.div_mul_le_self (K - p.1 i) h)
      have hjk : p.1 i ≤ K := le_trans hji (min_le_left _ _)
      exact (Nat.add_le_add_right h2 (p.1 i)).trans_eq (Nat.sub_add_cancel hjk)
    · refine Sigma.ext (funext fun i ↦ ?_) (heq_of_eq (funext fun i ↦ ?_))
      · have hjh : p.1 i < h := by
          have h1 := le_trans (Finset.mem_Icc.mp (hj' i)).2 (min_le_right _ _); omega
        dsimp only; rw [Nat.mul_add_mod_of_lt hjh]
      · have hjh : p.1 i < h := by
          have h1 := le_trans (Finset.mem_Icc.mp (hj' i)).2 (min_le_right _ _); omega
        have hq1 := (Finset.mem_Icc.mp (hq' i)).1
        dsimp only
        rw [show (p.2 i - 1) * h = h * (p.2 i - 1) by ring,
          Nat.mul_add_div hh (p.2 i - 1), Nat.div_eq_of_lt hjh, add_zero]
        exact Nat.sub_add_cancel hq1
  · congr 1; funext i; dsimp only; rw [Nat.add_sub_cancel, mul_comm, Nat.div_add_mod]

private lemma offDiag_inner_jacobi_le {m K g l r : ℕ} (hm : 1 ≤ m) (c : Fin m → ℤ)
    (hl_pr : l.Prime) (hr_pr : r.Prime) (hlr : l ≠ r) (hl_odd : Odd l) (hr_odd : Odd r)
    (hcop_gl : Nat.Coprime l (g : ℤ).natAbs) (hcop_gr : Nat.Coprime r (g : ℤ).natAbs)
    (hcop_c : ∀ i : Fin m, Nat.Coprime (l * r) (c i).natAbs)
    {α C₁ z : ℝ} (hC₁ : 1 ≤ C₁) (hz : 3 ≤ z) (hlCz : (l : ℝ) ≤ C₁ * z)
    (hrCz : (r : ℝ) ≤ C₁ * z) (j : Fin m → ℕ) :
    let tl := multOrder l (g : ℤ)
    let tr := multOrder r (g : ℤ)
    let h := Nat.gcd tl tr
    let θ : ℤ := (g : ℤ) ^ h
    let t := multOrder (l * r) θ
    z ^ (2 * α) ≤ (t : ℝ) →
      |∑ q ∈ Fintype.piFinset (fun i : Fin m ↦ Finset.Icc 1 ((K - j i) / h + 1)),
          (jacobiSym (expForm c g (fun i ↦ (q i - 1) * h + j i)) (l * r) : ℝ)| ≤
        (4 : ℝ) ^ m * C₁ ^ (m + 1) * (2 * Real.log (C₁ * z)) ^ m *
          ((((K / h : ℕ) : ℝ) + 1) ^ m * z ^ (((m : ℝ) - 1) * (1 - 2 * α)) +
            (((K / h : ℕ) : ℝ) + 1) ^ (m - 1) * z ^ (((m : ℝ) - 1) * (1 - 2 * α) + 2) +
            z ^ ((m : ℝ) + 1)) := by
  intro tl tr h θ t ht_lo
  have htl_pos : 0 < tl := multOrder_pos_of_coprime hl_pr.pos hcop_gl
  have htr_pos : 0 < tr := multOrder_pos_of_coprime hr_pr.pos hcop_gr
  have hh_pos : 0 < h := Nat.gcd_pos_of_pos_left _ htl_pos
  have hcop_θl : Nat.Coprime l θ.natAbs := by
    dsimp [θ]; rw [Int.natAbs_pow]; exact hcop_gl.pow_right h
  have hcop_θr : Nat.Coprime r θ.natAbs := by
    dsimp [θ]; rw [Int.natAbs_pow]; exact hcop_gr.pow_right h
  have hcop_θlr : Nat.Coprime (l * r) θ.natAbs := hcop_θl.mul_left hcop_θr
  have hord_l : multOrder l θ = tl / h := by
    dsimp [θ]; rw [multOrder_pow_eq_div_gcd hl_pr.pos hcop_gl h]
    congr 1; exact Nat.gcd_eq_right (Nat.gcd_dvd_left tl tr)
  have hord_r : multOrder r θ = tr / h := by
    dsimp [θ]; rw [multOrder_pow_eq_div_gcd hr_pr.pos hcop_gr h]
    congr 1; exact Nat.gcd_eq_right (Nat.gcd_dvd_right tl tr)
  have hcop_t : Nat.Coprime (multOrder l θ) (multOrder r θ) := by
    rw [hord_l, hord_r]; exact Nat.coprime_div_gcd_div_gcd hh_pos
  have ht_pos : 0 < t := multOrder_pos_of_coprime (Nat.mul_pos hl_pr.pos hr_pr.pos) hcop_θlr
  have hz_pos : 0 < z := by linarith
  set a : Fin m → ℤ := fun i ↦ c i * (g : ℤ) ^ (j i) * θ ^ (t - 1)
  set L_j : Fin m → ℕ := fun i ↦ (K - j i) / h + 1
  have hcop_a : Nat.Coprime (l * r) ((∏ i, a i) * θ).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_prod]
    refine Nat.Coprime.mul_right (Nat.Coprime.prod_right fun i _ ↦ ?_) hcop_θlr
    dsimp [a]; rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
      Int.natAbs_pow]
    exact ((hcop_c i).mul_right ((hcop_gl.mul_left hcop_gr).pow_right (j i))).mul_right
      (hcop_θlr.pow_right (t - 1))
  have hsum_eq :
      |(∑ q ∈ Fintype.piFinset (fun i : Fin m ↦ Finset.Icc 1 (L_j i)),
          (jacobiSym (expForm c g (fun i ↦ (q i - 1) * h + j i)) (l * r) : ℝ))| =
        ‖∑ q ∈ Fintype.piFinset (fun i : Fin m ↦ Finset.Icc 1 (L_j i)),
          (jacobiSym (∑ i, a i * θ ^ (q i)) (l * r) : ℂ)‖ := by
    have hcongr : ∑ q ∈ Fintype.piFinset (fun i : Fin m ↦ Finset.Icc 1 (L_j i)),
          (jacobiSym (expForm c g (fun i ↦ (q i - 1) * h + j i)) (l * r) : ℂ) =
        ∑ q ∈ Fintype.piFinset (fun i : Fin m ↦ Finset.Icc 1 (L_j i)),
          (jacobiSym (∑ i, a i * θ ^ (q i)) (l * r) : ℂ) := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq1 : ∀ i, 1 ≤ q i := fun i ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hq i)).1
      have hmod : expForm c g (fun i ↦ (q i - 1) * h + j i) ≡
          ∑ i, a i * θ ^ (q i) [ZMOD ((l * r : ℕ) : ℤ)] := by
        rw [expForm_def]
        refine intModEq_sum Finset.univ fun i _ ↦ ?_
        have hqi : 1 ≤ q i := hq1 i
        have hpow : θ ^ (q i - 1) ≡ θ ^ (t - 1) * θ ^ (q i) [ZMOD ((l * r : ℕ) : ℤ)] := by
          have h1 : θ ^ (t - 1) * θ ^ (q i) = θ ^ t * θ ^ (q i - 1) := by
            rw [← pow_add, ← pow_add, show t - 1 + q i = t + (q i - 1) by omega]
          rw [h1]
          simpa only [one_mul] using
            (pow_multOrder_modEq (q := l * r) (g := θ)).symm.mul_right (θ ^ (q i - 1))
        have hpow_g : (g : ℤ) ^ ((q i - 1) * h + j i) = (g : ℤ) ^ (j i) * θ ^ (q i - 1) := by
          dsimp [θ]; rw [pow_add, ← pow_mul, mul_comm h (q i - 1), mul_comm]
        rw [hpow_g, show a i * θ ^ (q i) = c i * ((g : ℤ) ^ (j i) * (θ ^ (t - 1) * θ ^ (q i))) by
          dsimp [a]; ring]
        exact (hpow.mul_left _).mul_left _
      rw [jacobiSym.mod_left' hmod]
    rw [← hcongr, show (∑ q ∈ Fintype.piFinset (fun i : Fin m ↦ Finset.Icc 1 (L_j i)),
        (jacobiSym (expForm c g (fun i ↦ (q i - 1) * h + j i)) (l * r) : ℂ)) =
        ((∑ q ∈ Fintype.piFinset (fun i : Fin m ↦ Finset.Icc 1 (L_j i)),
          (jacobiSym (expForm c g (fun i ↦ (q i - 1) * h + j i)) (l * r) : ℝ) : ℝ) : ℂ) by
      push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
  rw [hsum_eq]
  have hmain := norm_sum_jacobi_incomplete_le hm a hl_pr hr_pr hlr hl_odd hr_odd hcop_a hcop_t L_j
  set M : ℝ := ((K / h : ℕ) : ℝ) + 1
  have hL_le : ∀ i : Fin m, (L_j i : ℝ) ≤ M := fun i ↦ by
    have hnat : L_j i ≤ K / h + 1 := Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le _ _)) 1
    exact (Nat.cast_le.mpr hnat).trans (by push_cast; rfl)
  have hprod_L : ∏ i : Fin m, (L_j i : ℝ) ≤ M ^ m :=
    (Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦ hL_le i).trans_eq (by simp)
  have hLmax : (((Finset.univ : Finset (Fin m)).sup L_j : ℕ) : ℝ) ≤ M := by
    have hsup : (Finset.univ : Finset (Fin m)).sup L_j ≤ K / h + 1 := by
      rw [Finset.sup_le_iff]; intro i _
      exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le K (j i))) 1
    exact (Nat.cast_le.mpr hsup).trans (by push_cast; rfl)
  have hlr_le : ((l * r : ℕ) : ℝ) ≤ (C₁ * z) ^ 2 := by
    have hmul := mul_le_mul hlCz hrCz (by positivity) (by positivity)
    push_cast; nlinarith
  have hlr_ge1 : (1 : ℝ) ≤ ((l * r : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hl_pr.pos hr_pr.pos
  have hlog_lr : Real.log ((l * r : ℕ) : ℝ) ≤ 2 * Real.log (C₁ * z) := by
    have h1 := Real.log_le_log (by positivity) hlr_le
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hC₁_sq : C₁ ^ (m + 1) = (C₁ ^ 2) ^ (((m : ℝ) + 1) / 2) := by
    rw [← Real.rpow_natCast C₁ 2, ← Real.rpow_mul (by linarith), ← Real.rpow_natCast C₁ (m + 1)]
    congr 1; push_cast; ring
  have hC₁_sub : C₁ ^ (m - 1) = (C₁ ^ 2) ^ (((m : ℝ) - 1) / 2) := by
    rw [← Real.rpow_natCast C₁ 2, ← Real.rpow_mul (by linarith), ← Real.rpow_natCast C₁ (m - 1),
      Nat.cast_sub hm, Nat.cast_one]
    congr 1; ring
  have hlr_pow1 : ((l * r : ℕ) : ℝ) ^ (((m : ℝ) - 1) / 2) ≤ C₁ ^ (m + 1) * z ^ ((m : ℝ) - 1) := by
    have hm1_nn : 0 ≤ ((m : ℝ) - 1) / 2 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    calc ((l * r : ℕ) : ℝ) ^ (((m : ℝ) - 1) / 2)
      _ ≤ ((C₁ * z) ^ 2) ^ (((m : ℝ) - 1) / 2) := Real.rpow_le_rpow (by positivity) hlr_le hm1_nn
      _ = C₁ ^ (m - 1) * z ^ ((m : ℝ) - 1) := by
            rw [mul_pow, Real.mul_rpow (sq_nonneg C₁) (sq_nonneg z), ← hC₁_sub,
              ← Real.rpow_natCast z 2, ← Real.rpow_mul hz_pos.le,
              show ((2 : ℕ) : ℝ) * (((m : ℝ) - 1) / 2) = (m : ℝ) - 1 by norm_num; ring]
      _ ≤ C₁ ^ (m + 1) * z ^ ((m : ℝ) - 1) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC₁ (by omega : m - 1 ≤ m + 1))
              (by positivity)
  have hlr_pow2 : ((l * r : ℕ) : ℝ) ^ (((m : ℝ) + 1) / 2) ≤ C₁ ^ (m + 1) * z ^ ((m : ℝ) + 1) := by
    calc ((l * r : ℕ) : ℝ) ^ (((m : ℝ) + 1) / 2)
      _ ≤ ((C₁ * z) ^ 2) ^ (((m : ℝ) + 1) / 2) :=
            Real.rpow_le_rpow (by positivity) hlr_le (by positivity)
      _ = C₁ ^ (m + 1) * z ^ ((m : ℝ) + 1) := by
            rw [mul_pow, Real.mul_rpow (sq_nonneg C₁) (sq_nonneg z), ← hC₁_sq,
              ← Real.rpow_natCast z 2, ← Real.rpow_mul hz_pos.le,
              show ((2 : ℕ) : ℝ) * (((m : ℝ) + 1) / 2) = (m : ℝ) + 1 by norm_num; ring]
  have ht_pow : (t : ℝ) ^ (-(m : ℝ) + 1) ≤ z ^ (-(2 * α) * ((m : ℝ) - 1)) := by
    have hm1 : 0 ≤ (m : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    calc (t : ℝ) ^ (-(m : ℝ) + 1)
      _ = ((t : ℝ) ^ ((m : ℝ) - 1))⁻¹ := by
            rw [show -(m : ℝ) + 1 = -((m : ℝ) - 1) by ring, Real.rpow_neg (Nat.cast_nonneg _)]
      _ ≤ ((z ^ (2 * α)) ^ ((m : ℝ) - 1))⁻¹ :=
            inv_anti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hz_pos _) _)
              (Real.rpow_le_rpow (by positivity) ht_lo hm1)
      _ = z ^ (-(2 * α) * ((m : ℝ) - 1)) := by
            rw [← Real.rpow_mul hz_pos.le, ← Real.rpow_neg hz_pos.le]; congr 1; ring
  have hlog_ge1 : (1 : ℝ) ≤ 2 * Real.log (C₁ * z) := by
    have hCz : Real.exp 1 ≤ C₁ * z := by
      linarith [Real.exp_one_lt_three.le, show 3 ≤ C₁ * z by nlinarith]
    have h1 := Real.log_le_log (Real.exp_pos 1) hCz
    rw [Real.log_exp] at h1; linarith
  have hlog_pow1 : (1 : ℝ) ≤ (2 * Real.log (C₁ * z)) ^ m := one_le_pow₀ hlog_ge1
  have hlog_pow2 : (Real.log ((l * r : ℕ) : ℝ)) ^ m ≤ (2 * Real.log (C₁ * z)) ^ m :=
    pow_le_pow_left₀ (Real.log_nonneg hlr_ge1) hlog_lr m
  have hz1 : z ^ (-(2 * α) * ((m : ℝ) - 1)) * z ^ ((m : ℝ) - 1) =
      z ^ (((m : ℝ) - 1) * (1 - 2 * α)) := by rw [← Real.rpow_add hz_pos]; congr 1; ring
  have hz2 : z ^ (-(2 * α) * ((m : ℝ) - 1)) * z ^ ((m : ℝ) + 1) =
      z ^ (((m : ℝ) - 1) * (1 - 2 * α) + 2) := by rw [← Real.rpow_add hz_pos]; congr 1; ring
  have hterm1 : (∏ i : Fin m, (L_j i : ℝ)) * (t : ℝ) ^ (-(m : ℝ) + 1) *
        ((l * r : ℕ) : ℝ) ^ (((m : ℝ) - 1) / 2) ≤
      C₁ ^ (m + 1) * (2 * Real.log (C₁ * z)) ^ m *
        (M ^ m * z ^ (((m : ℝ) - 1) * (1 - 2 * α))) := by
    calc _ ≤ M ^ m * z ^ (-(2 * α) * ((m : ℝ) - 1)) * (C₁ ^ (m + 1) * z ^ ((m : ℝ) - 1)) := by
            gcongr
      _ = C₁ ^ (m + 1) * 1 * (M ^ m * z ^ (((m : ℝ) - 1) * (1 - 2 * α))) := by rw [← hz1]; ring
      _ ≤ _ := by gcongr
  have hterm2 : (((Finset.univ : Finset (Fin m)).sup L_j : ℕ) : ℝ) ^ (m - 1) *
        (t : ℝ) ^ (-(m : ℝ) + 1) + 1 ≤
      M ^ (m - 1) * z ^ (-(2 * α) * ((m : ℝ) - 1)) + 1 := by gcongr
  refine hmain.trans ?_
  have h4m : (1 : ℝ) ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  calc (∏ i : Fin m, (L_j i : ℝ)) * (t : ℝ) ^ (-(m : ℝ) + 1) *
          ((l * r : ℕ) : ℝ) ^ (((m : ℝ) - 1) / 2) +
        ((((Finset.univ : Finset (Fin m)).sup L_j : ℕ) : ℝ) ^ (m - 1) *
            (t : ℝ) ^ (-(m : ℝ) + 1) + 1) *
          ((l * r : ℕ) : ℝ) ^ (((m : ℝ) + 1) / 2) * (Real.log ((l * r : ℕ) : ℝ)) ^ m
    _ ≤ 1 * (C₁ ^ (m + 1) * (2 * Real.log (C₁ * z)) ^ m *
            (M ^ m * z ^ (((m : ℝ) - 1) * (1 - 2 * α))) +
          (M ^ (m - 1) * z ^ (-(2 * α) * ((m : ℝ) - 1)) + 1) *
            (C₁ ^ (m + 1) * z ^ ((m : ℝ) + 1)) * (2 * Real.log (C₁ * z)) ^ m) := by
          rw [one_mul]; gcongr
    _ ≤ (4 : ℝ) ^ m * (C₁ ^ (m + 1) * (2 * Real.log (C₁ * z)) ^ m *
            (M ^ m * z ^ (((m : ℝ) - 1) * (1 - 2 * α))) +
          (M ^ (m - 1) * z ^ (-(2 * α) * ((m : ℝ) - 1)) + 1) *
            (C₁ ^ (m + 1) * z ^ ((m : ℝ) + 1)) * (2 * Real.log (C₁ * z)) ^ m) := by
          exact mul_le_mul_of_nonneg_right h4m (by positivity)
    _ = (4 : ℝ) ^ m * C₁ ^ (m + 1) * (2 * Real.log (C₁ * z)) ^ m *
          (M ^ m * z ^ (((m : ℝ) - 1) * (1 - 2 * α)) +
            M ^ (m - 1) * (z ^ (-(2 * α) * ((m : ℝ) - 1)) * z ^ ((m : ℝ) + 1)) +
            z ^ ((m : ℝ) + 1)) := by ring
    _ = _ := by rw [hz2]

private lemma offDiag_term_jacobi_le {m K g : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ K) (c : Fin m → ℤ)
    (hc : ∀ i, c i ≠ 0) {α C₁ z : ℝ} (hα : 2 / 3 ≤ α) (hC₁ : 1 ≤ C₁) (hz : 3 ≤ z)
    (hz_pow : C₁ * z < z ^ (2 * α)) (hzc : ∀ i, ((c i).natAbs : ℝ) < z)
    {u₀ : ℕ} {L : Finset ℕ} (hL : IsSievingPrimeSet g α C₁ z u₀ L)
    {l r : ℕ} (hl : l ∈ L) (hr : r ∈ L)
    (hne : (l - 1).maxPrimeFac ≠ (r - 1).maxPrimeFac) :
    let h := Nat.gcd (multOrder l (g : ℤ)) (multOrder r (g : ℤ))
    |∑ k ∈ expBox m K, (jacobiSym (expForm c g k) (l * r) : ℝ)| ≤
      (4 : ℝ) ^ m * C₁ ^ (m + 1) * (2 * Real.log (C₁ * z)) ^ m *
        ((2 * (K : ℝ)) ^ m * z ^ (((m : ℝ) - 1) * (1 - 2 * α)) +
          (2 * (K : ℝ)) ^ (m - 1) * (h : ℝ) * z ^ (((m : ℝ) - 1) * (1 - 2 * α) + 2) +
          (h : ℝ) ^ m * z ^ ((m : ℝ) + 1)) := by
  classical
  obtain ⟨hl_pr, hndvd_g_l, _, hlCz, _, _, _⟩ := (isSievingPrimeSet_iff.mp hL) l hl
  obtain ⟨hr_pr, hndvd_g_r, _, hrCz, _, _, _⟩ := (isSievingPrimeSet_iff.mp hL) r hr
  have hlr : l ≠ r := fun heq ↦ hne (heq ▸ rfl)
  have hl_odd : Odd l := hl_pr.odd_of_ne_two (by
    have hzl := (isSievingPrimeSet_iff.mp hL l hl).2.2.1
    have hlt : (2 : ℝ) < (l : ℝ) := by linarith
    exact_mod_cast hlt.ne')
  have hr_odd : Odd r := hr_pr.odd_of_ne_two (by
    have hzr := (isSievingPrimeSet_iff.mp hL r hr).2.2.1
    have hlt : (2 : ℝ) < (r : ℝ) := by linarith
    exact_mod_cast hlt.ne')
  have hcop_gl : Nat.Coprime l (g : ℤ).natAbs := by
    rw [Int.natAbs_natCast]; exact hl_pr.coprime_iff_not_dvd.mpr hndvd_g_l
  have hcop_gr : Nat.Coprime r (g : ℤ).natAbs := by
    rw [Int.natAbs_natCast]; exact hr_pr.coprime_iff_not_dvd.mpr hndvd_g_r
  set tl := multOrder l (g : ℤ)
  set tr := multOrder r (g : ℤ)
  set h := Nat.gcd tl tr
  have htl_pos : 0 < tl := multOrder_pos_of_coprime hl_pr.pos hcop_gl
  have htr_pos : 0 < tr := multOrder_pos_of_coprime hr_pr.pos hcop_gr
  have hh_pos : 0 < h := Nat.gcd_pos_of_pos_left _ htl_pos
  set θ : ℤ := (g : ℤ) ^ h
  have hord_l : multOrder l θ = tl / h := by
    dsimp [θ]; rw [multOrder_pow_eq_div_gcd hl_pr.pos hcop_gl h]
    congr 1; exact Nat.gcd_eq_right (Nat.gcd_dvd_left tl tr)
  have hord_r : multOrder r θ = tr / h := by
    dsimp [θ]; rw [multOrder_pow_eq_div_gcd hr_pr.pos hcop_gr h]
    congr 1; exact Nat.gcd_eq_right (Nat.gcd_dvd_right tl tr)
  have hcop_t : Nat.Coprime (multOrder l θ) (multOrder r θ) := by
    rw [hord_l, hord_r]; exact Nat.coprime_div_gcd_div_gcd hh_pos
  have ht_eq : multOrder (l * r) θ = multOrder l θ * multOrder r θ :=
    multOrder_mul_of_coprime ((Nat.coprime_primes hl_pr hr_pr).mpr hlr) hcop_t
  have hz_pos : 0 < z := by linarith
  have ht_lo : z ^ (2 * α) ≤ (multOrder (l * r) θ : ℝ) := by
    have h1 := maxPrimeFac_dvd_div_gcd hL (by linarith) hz hz_pow hl hr hne
    have h2 := maxPrimeFac_dvd_div_gcd hL (by linarith) hz hz_pow hr hl hne.symm
    rw [Nat.gcd_comm] at h2
    rw [← hord_l] at h1; rw [← hord_r] at h2
    have hmul : z ^ α * z ^ α ≤ (multOrder l θ : ℝ) * (multOrder r θ : ℝ) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    rwa [← Real.rpow_add hz_pos, ← two_mul, ← Nat.cast_mul, ← ht_eq] at hmul
  have hcop_c : ∀ i : Fin m, Nat.Coprime (l * r) (c i).natAbs := fun i ↦ by
    have hndvd_c_l : ¬ l ∣ (c i).natAbs := fun hd ↦ by
      have hle : (l : ℝ) ≤ ((c i).natAbs : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr (hc i)) hd
      linarith [(isSievingPrimeSet_iff.mp hL l hl).2.2.1, hzc i]
    have hndvd_c_r : ¬ r ∣ (c i).natAbs := fun hd ↦ by
      have hle : (r : ℝ) ≤ ((c i).natAbs : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr (hc i)) hd
      linarith [(isSievingPrimeSet_iff.mp hL r hr).2.2.1, hzc i]
    exact (hl_pr.coprime_iff_not_dvd.mpr hndvd_c_l).mul_left
      (hr_pr.coprime_iff_not_dvd.mpr hndvd_c_r)
  rw [sum_expBox_split_mod hh_pos]
  set J := Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 0 (min K (h - 1)))
  have hJ_card : (J.card : ℝ) = ((min (K + 1) h : ℕ) : ℝ) ^ m := by
    simp only [J, Fintype.card_piFinset, Nat.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.cast_pow]
    congr 1; exact_mod_cast (by omega : min K (h - 1) + 1 - 0 = min (K + 1) h)
  have hterm_j := fun j (_ : j ∈ J) ↦
    offDiag_inner_jacobi_le (K := K) hm c hl_pr hr_pr hlr hl_odd hr_odd hcop_gl hcop_gr hcop_c
      hC₁ hz hlCz hrCz j ht_lo
  have hmh_le : ((min (K + 1) h : ℕ) : ℝ) * (((K / h : ℕ) : ℝ) + 1) ≤ 2 * (K : ℝ) := by
    by_cases hKh : h ≤ K
    · rw [min_eq_right (by omega : h ≤ K + 1)]
      exact_mod_cast (by
        have hdm := Nat.div_mul_le_self K h
        rw [Nat.mul_add, Nat.mul_one, mul_comm]; omega : h * (K / h + 1) ≤ 2 * K)
    · rw [min_eq_left (by omega : K + 1 ≤ h), Nat.div_eq_of_lt (by omega : K < h),
        Nat.cast_zero, zero_add, mul_one]
      exact_mod_cast (by omega : K + 1 ≤ 2 * K)
  have hm_le_h : ((min (K + 1) h : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast min_le_right (K + 1) h
  have h1_mul : (J.card : ℝ) * (((K / h : ℕ) : ℝ) + 1) ^ m ≤ (2 * (K : ℝ)) ^ m := by
    rw [hJ_card, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hmh_le m
  have h2_mul : (J.card : ℝ) * (((K / h : ℕ) : ℝ) + 1) ^ (m - 1) ≤
      (2 * (K : ℝ)) ^ (m - 1) * (h : ℝ) := by
    have hJ_split : (J.card : ℝ) =
        ((min (K + 1) h : ℕ) : ℝ) ^ (m - 1) * ((min (K + 1) h : ℕ) : ℝ) := by
      rw [hJ_card, ← pow_succ, Nat.sub_add_cancel hm]
    rw [hJ_split, mul_right_comm, ← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hmh_le (m - 1)) hm_le_h
      (Nat.cast_nonneg _) (by positivity)
  have h3_mul : (J.card : ℝ) ≤ (h : ℝ) ^ m := by
    rw [hJ_card]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le_h m
  have hlog_pos : 0 ≤ (4 : ℝ) ^ m * C₁ ^ (m + 1) * (2 * Real.log (C₁ * z)) ^ m := by
    have : 1 ≤ C₁ * z := by nlinarith
    have : 0 ≤ Real.log (C₁ * z) := Real.log_nonneg this
    positivity
  calc |∑ j ∈ J, ∑ q ∈ Fintype.piFinset (fun i : Fin m ↦ Finset.Icc 1 ((K - j i) / h + 1)),
          (jacobiSym (expForm c g (fun i ↦ (q i - 1) * h + j i)) (l * r) : ℝ)|
    _ ≤ ∑ j ∈ J, |∑ q ∈ Fintype.piFinset (fun i : Fin m ↦ Finset.Icc 1 ((K - j i) / h + 1)),
          (jacobiSym (expForm c g (fun i ↦ (q i - 1) * h + j i)) (l * r) : ℝ)| :=
          abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ J, (4 : ℝ) ^ m * C₁ ^ (m + 1) * (2 * Real.log (C₁ * z)) ^ m *
          ((((K / h : ℕ) : ℝ) + 1) ^ m * z ^ (((m : ℝ) - 1) * (1 - 2 * α)) +
            (((K / h : ℕ) : ℝ) + 1) ^ (m - 1) * z ^ (((m : ℝ) - 1) * (1 - 2 * α) + 2) +
            z ^ ((m : ℝ) + 1)) := Finset.sum_le_sum hterm_j
    _ = (4 : ℝ) ^ m * C₁ ^ (m + 1) * (2 * Real.log (C₁ * z)) ^ m *
          ((J.card : ℝ) * (((K / h : ℕ) : ℝ) + 1) ^ m * z ^ (((m : ℝ) - 1) * (1 - 2 * α)) +
            (J.card : ℝ) * (((K / h : ℕ) : ℝ) + 1) ^ (m - 1) *
              z ^ (((m : ℝ) - 1) * (1 - 2 * α) + 2) +
            (J.card : ℝ) * z ^ ((m : ℝ) + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := by gcongr

private lemma offDiagSum_jacobi_le {m K g : ℕ} (hm : 3 ≤ m) (hK : 1 ≤ K) (c : Fin m → ℤ)
    (hc : ∀ i, c i ≠ 0) {α C₁ z : ℝ} (hα0 : 2 / 3 ≤ α) (hα1 : α < 1) (hC₁ : 1 ≤ C₁)
    (hz : 3 ≤ z) (hz_pow : C₁ * z < z ^ (2 * α)) (hzc : ∀ i, ((c i).natAbs : ℝ) < z)
    {u₀ : ℕ} {L : Finset ℕ} (hL : IsSievingPrimeSet g α C₁ z u₀ L)
    (hL_le_Cz : (L.card : ℝ) ≤ C₁ * z) :
    let P_ne := (L ×ˢ L).filter (fun p : ℕ × ℕ ↦ (p.1 - 1).maxPrimeFac ≠ (p.2 - 1).maxPrimeFac)
    |∑ p ∈ P_ne, ∑ k ∈ expBox m K, (jacobiSym (expForm c g k) (p.1 * p.2) : ℝ)| ≤
      (4 : ℝ) ^ m * C₁ ^ (m + 1) * (2 : ℝ) ^ m *
        ((2 : ℝ) ^ m * C₁ ^ 2 + (2 : ℝ) ^ (m - 1) * C₁ ^ 2 + C₁ ^ ((m : ℝ) + 1)) *
        (1 + Real.log (C₁ * z)) ^ (m + 1) *
        ((K : ℝ) ^ m * z ^ (((m : ℝ) - 1) * (1 - 2 * α) + 2) +
          (K : ℝ) ^ (m - 1) * z ^ (((m : ℝ) - 1) * (1 - 2 * α) + 4) +
          z ^ (2 * (m : ℝ) + α - α * (m : ℝ) + 2)) := by
  classical
  dsimp only
  set P_ne := (L ×ˢ L).filter fun p : ℕ × ℕ ↦ (p.1 - 1).maxPrimeFac ≠ (p.2 - 1).maxPrimeFac
  have hz_pos : 0 < z := by linarith
  have hlogCz_ge1 : 1 ≤ 1 + Real.log (C₁ * z) := by
    have : 1 ≤ C₁ * z := by nlinarith
    linarith [Real.log_nonneg this]
  have hlogCz_nn : 0 ≤ Real.log (C₁ * z) := Real.log_nonneg (by nlinarith)
  have hPne_card : (P_ne.card : ℝ) ≤ C₁ ^ 2 * z ^ 2 := by
    have hnat : P_ne.card ≤ L.card * L.card :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_product L L)
    have hcast : (P_ne.card : ℝ) ≤ (L.card : ℝ) * (L.card : ℝ) := by exact_mod_cast hnat
    exact hcast.trans (by nlinarith)
  have hgcd1 := sumGcdPow_le hL (by linarith) hα1.le hC₁ (by linarith : 2 ≤ z) (κ := 1) le_rfl
  have hgcdm := sumGcdPow_le hL (by linarith) hα1.le hC₁ (by linarith : 2 ≤ z)
    (κ := (m : ℝ)) (by exact_mod_cast (by omega : 1 ≤ m))
  have hV_term : ∀ p ∈ P_ne,
      |∑ k ∈ expBox m K, (jacobiSym (expForm c g k) (p.1 * p.2) : ℝ)| ≤
        (4 : ℝ) ^ m * C₁ ^ (m + 1) * (2 * Real.log (C₁ * z)) ^ m *
          ((2 * (K : ℝ)) ^ m * z ^ (((m : ℝ) - 1) * (1 - 2 * α)) +
            (2 * (K : ℝ)) ^ (m - 1) * (Nat.gcd (p.1 - 1) (p.2 - 1) : ℝ) *
              z ^ (((m : ℝ) - 1) * (1 - 2 * α) + 2) +
            (Nat.gcd (p.1 - 1) (p.2 - 1) : ℝ) ^ m * z ^ ((m : ℝ) + 1)) := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hpProd, hne⟩
    rcases Finset.mem_product.mp hpProd with ⟨hl, hr⟩
    have hl_pr := ((isSievingPrimeSet_iff.mp hL) p.1 hl).1
    have hr_pr := ((isSievingPrimeSet_iff.mp hL) p.2 hr).1
    have hndvd_l := ((isSievingPrimeSet_iff.mp hL) p.1 hl).2.1
    have hndvd_r := ((isSievingPrimeSet_iff.mp hL) p.2 hr).2.1
    have hord_l_dvd : multOrder p.1 (g : ℤ) ∣ p.1 - 1 := by
      simpa [Nat.totient_prime hl_pr] using multOrder_dvd_totient hl_pr.pos
        (by rw [Int.natAbs_natCast]; exact hl_pr.coprime_iff_not_dvd.mpr hndvd_l)
    have hord_r_dvd : multOrder p.2 (g : ℤ) ∣ p.2 - 1 := by
      simpa [Nat.totient_prime hr_pr] using multOrder_dvd_totient hr_pr.pos
        (by rw [Int.natAbs_natCast]; exact hr_pr.coprime_iff_not_dvd.mpr hndvd_r)
    have hh_le : (Nat.gcd (multOrder p.1 (g : ℤ)) (multOrder p.2 (g : ℤ)) : ℝ) ≤
        (Nat.gcd (p.1 - 1) (p.2 - 1) : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt hl_pr.one_lt))
        (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hord_l_dvd)
          ((Nat.gcd_dvd_right _ _).trans hord_r_dvd))
    refine (offDiag_term_jacobi_le (by omega) hK c hc hα0 hC₁ hz hz_pow hzc hL hl hr hne).trans ?_
    have : 0 ≤ (4 : ℝ) ^ m * C₁ ^ (m + 1) * (2 * Real.log (C₁ * z)) ^ m := by positivity
    gcongr
  have hsum_1 : ∑ _p ∈ P_ne, (1 : ℝ) ≤ C₁ ^ 2 * z ^ 2 := by simpa using hPne_card
  have hsum_gcd1 : ∑ p ∈ P_ne, (Nat.gcd (p.1 - 1) (p.2 - 1) : ℝ) ≤
      C₁ ^ 2 * z ^ 2 * (1 + Real.log (C₁ * z)) := by
    have heq : ∑ p ∈ P_ne, (Nat.gcd (p.1 - 1) (p.2 - 1) : ℝ) = sumGcdPow L 1 := by
      rw [sumGcdPow_def]; exact Finset.sum_congr rfl fun p _ ↦ (Real.rpow_one _).symm
    rw [heq]; refine hgcd1.trans_eq ?_; congr 1; norm_num
  have hsum_gcdm : ∑ p ∈ P_ne, (Nat.gcd (p.1 - 1) (p.2 - 1) : ℝ) ^ m ≤
      C₁ ^ ((m : ℝ) + 1) * z ^ ((m : ℝ) + α - α * (m : ℝ) + 1) * (1 + Real.log (C₁ * z)) := by
    have heq : ∑ p ∈ P_ne, (Nat.gcd (p.1 - 1) (p.2 - 1) : ℝ) ^ m = sumGcdPow L m := by
      rw [sumGcdPow_def]; exact Finset.sum_congr rfl fun p _ ↦ (Real.rpow_natCast _ m).symm
    rw [heq]; exact hgcdm
  have hlog_pow : (2 * Real.log (C₁ * z)) ^ m * (1 + Real.log (C₁ * z)) ≤
      (2 : ℝ) ^ m * (1 + Real.log (C₁ * z)) ^ (m + 1) := by
    have hpow : (Real.log (C₁ * z)) ^ m ≤ (1 + Real.log (C₁ * z)) ^ m :=
      pow_le_pow_left₀ hlogCz_nn (by linarith) m
    calc (2 * Real.log (C₁ * z)) ^ m * (1 + Real.log (C₁ * z))
      _ = (2 : ℝ) ^ m * ((Real.log (C₁ * z)) ^ m * (1 + Real.log (C₁ * z))) := by
            rw [mul_pow]; ring
      _ ≤ (2 : ℝ) ^ m * ((1 + Real.log (C₁ * z)) ^ m * (1 + Real.log (C₁ * z))) := by gcongr
      _ = (2 : ℝ) ^ m * (1 + Real.log (C₁ * z)) ^ (m + 1) := by rw [← pow_succ]
  have hz_a : z ^ (((m : ℝ) - 1) * (1 - 2 * α)) * z ^ 2 =
      z ^ (((m : ℝ) - 1) * (1 - 2 * α) + 2) := by
    rw [← Real.rpow_ofNat z 2, ← Real.rpow_add hz_pos]
  have hz_b : z ^ (((m : ℝ) - 1) * (1 - 2 * α) + 2) * z ^ 2 =
      z ^ (((m : ℝ) - 1) * (1 - 2 * α) + 4) := by
    rw [← Real.rpow_ofNat z 2, ← Real.rpow_add hz_pos]; congr 1; ring
  have hz_c : z ^ ((m : ℝ) + α - α * (m : ℝ) + 1) * z ^ ((m : ℝ) + 1) =
      z ^ (2 * (m : ℝ) + α - α * (m : ℝ) + 2) := by
    rw [← Real.rpow_add hz_pos]; congr 1; ring
  set S_V : ℝ := (K : ℝ) ^ m * z ^ (((m : ℝ) - 1) * (1 - 2 * α) + 2) +
    (K : ℝ) ^ (m - 1) * z ^ (((m : ℝ) - 1) * (1 - 2 * α) + 4) +
    z ^ (2 * (m : ℝ) + α - α * (m : ℝ) + 2)
  have hA : (2 * (K : ℝ)) ^ m * z ^ (((m : ℝ) - 1) * (1 - 2 * α)) * (∑ _p ∈ P_ne, (1 : ℝ)) ≤
      (1 + Real.log (C₁ * z)) * ((2 : ℝ) ^ m * C₁ ^ 2 * S_V) := by
    calc _ ≤ (2 : ℝ) ^ m * C₁ ^ 2 * ((K : ℝ) ^ m * z ^ (((m : ℝ) - 1) * (1 - 2 * α) + 2)) := by
            rw [mul_pow, ← hz_a]
            exact (mul_le_mul_of_nonneg_left hsum_1 (by positivity)).trans_eq (by ring)
      _ ≤ 1 * ((2 : ℝ) ^ m * C₁ ^ 2 * S_V) := by
            simp only [one_mul, S_V]; gcongr
            linarith [show (0 : ℝ) ≤ (K : ℝ) ^ (m - 1) *
              z ^ (((m : ℝ) - 1) * (1 - 2 * α) + 4) by positivity,
              show (0 : ℝ) ≤ z ^ (2 * (m : ℝ) + α - α * (m : ℝ) + 2) by positivity]
      _ ≤ (1 + Real.log (C₁ * z)) * ((2 : ℝ) ^ m * C₁ ^ 2 * S_V) := by gcongr
  have hB : (2 * (K : ℝ)) ^ (m - 1) * z ^ (((m : ℝ) - 1) * (1 - 2 * α) + 2) *
        (∑ p ∈ P_ne, (Nat.gcd (p.1 - 1) (p.2 - 1) : ℝ)) ≤
      (1 + Real.log (C₁ * z)) * ((2 : ℝ) ^ (m - 1) * C₁ ^ 2 * S_V) := by
    calc _ ≤ (2 : ℝ) ^ (m - 1) * C₁ ^ 2 * (1 + Real.log (C₁ * z)) *
            ((K : ℝ) ^ (m - 1) * z ^ (((m : ℝ) - 1) * (1 - 2 * α) + 4)) := by
          rw [mul_pow, ← hz_b]
          exact (mul_le_mul_of_nonneg_left hsum_gcd1 (by positivity)).trans_eq (by ring)
      _ ≤ (1 + Real.log (C₁ * z)) * ((2 : ℝ) ^ (m - 1) * C₁ ^ 2 * S_V) := by
            rw [show (2 : ℝ) ^ (m - 1) * C₁ ^ 2 * (1 + Real.log (C₁ * z)) *
                ((K : ℝ) ^ (m - 1) * z ^ (((m : ℝ) - 1) * (1 - 2 * α) + 4)) =
              (1 + Real.log (C₁ * z)) * ((2 : ℝ) ^ (m - 1) * C₁ ^ 2 *
                ((K : ℝ) ^ (m - 1) * z ^ (((m : ℝ) - 1) * (1 - 2 * α) + 4))) by ring]
            gcongr; simp only [S_V]
            linarith [show (0 : ℝ) ≤ (K : ℝ) ^ m *
              z ^ (((m : ℝ) - 1) * (1 - 2 * α) + 2) by positivity,
              show (0 : ℝ) ≤ z ^ (2 * (m : ℝ) + α - α * (m : ℝ) + 2) by positivity]
  have hC : z ^ ((m : ℝ) + 1) * (∑ p ∈ P_ne, (Nat.gcd (p.1 - 1) (p.2 - 1) : ℝ) ^ m) ≤
      (1 + Real.log (C₁ * z)) * (C₁ ^ ((m : ℝ) + 1) * S_V) := by
    calc _ ≤ C₁ ^ ((m : ℝ) + 1) * (1 + Real.log (C₁ * z)) *
            z ^ (2 * (m : ℝ) + α - α * (m : ℝ) + 2) := by
          rw [← hz_c]
          exact (mul_le_mul_of_nonneg_left hsum_gcdm (by positivity)).trans_eq (by ring)
      _ ≤ (1 + Real.log (C₁ * z)) * (C₁ ^ ((m : ℝ) + 1) * S_V) := by
            rw [show C₁ ^ ((m : ℝ) + 1) * (1 + Real.log (C₁ * z)) *
                z ^ (2 * (m : ℝ) + α - α * (m : ℝ) + 2) =
              (1 + Real.log (C₁ * z)) * (C₁ ^ ((m : ℝ) + 1) *
                z ^ (2 * (m : ℝ) + α - α * (m : ℝ) + 2)) by ring]
            gcongr; simp only [S_V]
            linarith [show (0 : ℝ) ≤ (K : ℝ) ^ m *
              z ^ (((m : ℝ) - 1) * (1 - 2 * α) + 2) by positivity,
              show (0 : ℝ) ≤ (K : ℝ) ^ (m - 1) *
                z ^ (((m : ℝ) - 1) * (1 - 2 * α) + 4) by positivity]
  calc |∑ p ∈ P_ne, ∑ k ∈ expBox m K, (jacobiSym (expForm c g k) (p.1 * p.2) : ℝ)|
    _ ≤ ∑ p ∈ P_ne, |∑ k ∈ expBox m K, (jacobiSym (expForm c g k) (p.1 * p.2) : ℝ)| :=
          abs_sum_le_sum_abs _ _
    _ ≤ (4 : ℝ) ^ m * C₁ ^ (m + 1) * (2 * Real.log (C₁ * z)) ^ m *
          ((2 * (K : ℝ)) ^ m * z ^ (((m : ℝ) - 1) * (1 - 2 * α)) * (∑ _p ∈ P_ne, (1 : ℝ)) +
            (2 * (K : ℝ)) ^ (m - 1) * z ^ (((m : ℝ) - 1) * (1 - 2 * α) + 2) *
              (∑ p ∈ P_ne, (Nat.gcd (p.1 - 1) (p.2 - 1) : ℝ)) +
            z ^ ((m : ℝ) + 1) * (∑ p ∈ P_ne, (Nat.gcd (p.1 - 1) (p.2 - 1) : ℝ) ^ m)) := by
          refine (Finset.sum_le_sum hV_term).trans_eq ?_
          rw [← Finset.mul_sum]
          congr 1
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
            ← Finset.mul_sum, ← Finset.sum_mul]
          ring
    _ ≤ (4 : ℝ) ^ m * C₁ ^ (m + 1) * (2 * Real.log (C₁ * z)) ^ m *
          ((1 + Real.log (C₁ * z)) *
            (((2 : ℝ) ^ m * C₁ ^ 2 + (2 : ℝ) ^ (m - 1) * C₁ ^ 2 + C₁ ^ ((m : ℝ) + 1)) * S_V)) := by
          have hadd : (2 * (K : ℝ)) ^ m * z ^ (((m : ℝ) - 1) * (1 - 2 * α)) *
                  (∑ _p ∈ P_ne, (1 : ℝ)) +
                (2 * (K : ℝ)) ^ (m - 1) * z ^ (((m : ℝ) - 1) * (1 - 2 * α) + 2) *
                  (∑ p ∈ P_ne, (Nat.gcd (p.1 - 1) (p.2 - 1) : ℝ)) +
                z ^ ((m : ℝ) + 1) * (∑ p ∈ P_ne, (Nat.gcd (p.1 - 1) (p.2 - 1) : ℝ) ^ m) ≤
              (1 + Real.log (C₁ * z)) *
                (((2 : ℝ) ^ m * C₁ ^ 2 + (2 : ℝ) ^ (m - 1) * C₁ ^ 2 + C₁ ^ ((m : ℝ) + 1)) * S_V) :=
            (add_le_add (add_le_add hA hB) hC).trans_eq (by ring)
          exact mul_le_mul_of_nonneg_left hadd (by positivity)
    _ = (4 : ℝ) ^ m * C₁ ^ (m + 1) * ((2 * Real.log (C₁ * z)) ^ m * (1 + Real.log (C₁ * z))) *
          (((2 : ℝ) ^ m * C₁ ^ 2 + (2 : ℝ) ^ (m - 1) * C₁ ^ 2 + C₁ ^ ((m : ℝ) + 1)) * S_V) := by
          ring
    _ ≤ (4 : ℝ) ^ m * C₁ ^ (m + 1) * ((2 : ℝ) ^ m * (1 + Real.log (C₁ * z)) ^ (m + 1)) *
          (((2 : ℝ) ^ m * C₁ ^ 2 + (2 : ℝ) ^ (m - 1) * C₁ ^ 2 + C₁ ^ ((m : ℝ) + 1)) * S_V) := by
          gcongr
    _ = _ := by ring

private lemma squareExpBox_sieving_polylog_bound {m g : ℕ} (hm : 3 ≤ m) (c : Fin m → ℤ)
    (hc : ∀ i, c i ≠ 0) {α C₁ C₂ : ℝ} (hα0 : 2 / 3 ≤ α) (hα1 : α < 1)
    (hC₁ : 1 < C₁) (hC₂ : 0 < C₂) :
    ∃ (C_pre Z_pre : ℝ), 0 < C_pre ∧ Real.exp (Real.exp 1) ≤ Z_pre ∧
      ∀ {K u₀ : ℕ} {z : ℝ} {L : Finset ℕ},
        Z_pre ≤ z → z ≤ (K : ℝ) →
        IsSievingPrimeSet g α C₁ z u₀ L →
        C₂ * z / (Real.log z * Real.log (Real.log z)) ≤ (L.card : ℝ) →
        ((squareExpBox c g K).card : ℝ) ≤
          C_pre * (1 + Real.log (C₁ * z)) ^ (m + 1) * (Real.log z * Real.log (Real.log z)) ^ 2 *
            ((K : ℝ) ^ m * z ^ (-α) +
              (K : ℝ) ^ (m - 1) * z ^ (2 - ((m : ℝ) - 1) * (2 * α - 1)) +
              z ^ (2 * (m : ℝ) + α - α * (m : ℝ))) := by
  classical
  set M_c : ℕ := ∑ i : Fin m, (c i).natAbs
  have h2α_pos : 0 < 2 * α - 1 := by linarith
  set Z₁ : ℝ := max (Real.exp (Real.exp 1))
    (max 3 (max (C₁ ^ (1 / (2 * α - 1)) + 1) ((M_c : ℝ) + 1)))
  have hZ₁_ee : Real.exp (Real.exp 1) ≤ Z₁ := le_max_left _ _
  set C_V : ℝ := (4 : ℝ) ^ m * C₁ ^ (m + 1) * (2 : ℝ) ^ m *
    ((2 : ℝ) ^ m * C₁ ^ 2 + (2 : ℝ) ^ (m - 1) * C₁ ^ 2 + C₁ ^ ((m : ℝ) + 1))
  set C_pre : ℝ := (2 : ℝ) ^ (m + 2) + 4 / C₂ ^ 2 * ((2 : ℝ) ^ (m + 1) * C₁ ^ 2 + C_V)
  refine ⟨C_pre, Z₁, by positivity, hZ₁_ee, fun {K u₀ z L} hz hzK hL hL_card ↦ ?_⟩
  have hz3 : 3 ≤ z := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hz
  have hz_pos : 0 < z := by linarith
  have hzc : ∀ i, ((c i).natAbs : ℝ) < z := fun i ↦ by
    have hle : ((c i).natAbs : ℝ) ≤ (M_c : ℝ) := by
      exact_mod_cast Finset.single_le_sum (f := fun j ↦ (c j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hMz : (M_c : ℝ) + 1 ≤ z :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hz
    linarith
  have hz_pow : C₁ * z < z ^ (2 * α) := by
    have h1 : C₁ ^ (1 / (2 * α - 1)) < z := by
      have := le_trans (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))) hz
      linarith
    have h2 : C₁ < z ^ (2 * α - 1) := by
      have := Real.rpow_lt_rpow (by positivity) h1 h2α_pos
      rwa [← Real.rpow_mul (by linarith), one_div_mul_cancel h2α_pos.ne', Real.rpow_one] at this
    calc C₁ * z < z ^ (2 * α - 1) * z := mul_lt_mul_of_pos_right h2 hz_pos
      _ = z ^ (2 * α) := by
            conv_lhs => rhs; rw [← Real.rpow_one z]
            rw [← Real.rpow_add hz_pos]; congr 1; ring
  have hlogz_ge_e : Real.exp 1 ≤ Real.log z := (Real.le_log_iff_exp_le hz_pos).mpr (hZ₁_ee.trans hz)
  have hlogz_pos : 0 < Real.log z := lt_of_lt_of_le (Real.exp_pos 1) hlogz_ge_e
  have hloglog_ge1 : 1 ≤ Real.log (Real.log z) :=
    (Real.le_log_iff_exp_le hlogz_pos).mpr hlogz_ge_e
  have hlog_prod_ge1 : 1 ≤ Real.log z * Real.log (Real.log z) := by
    have : 1 ≤ Real.log z :=
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) ≤ Real.exp 1).trans hlogz_ge_e
    nlinarith
  have hlogCz_ge1 : 1 ≤ 1 + Real.log (C₁ * z) := by
    have : 1 ≤ C₁ * z := by nlinarith
    linarith [Real.log_nonneg this]
  have hL_card_pos : 0 < (L.card : ℝ) := lt_of_lt_of_le (by positivity) hL_card
  have hK_pos : 1 ≤ K := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (K : ℝ))
  have hsieve := squareSieve_card_le c g K (fun l hl ↦ ((isSievingPrimeSet_iff.mp hL) l hl).1)
    (Nat.cast_pos.mp hL_card_pos)
  have hω := sum_omegaIn_expForm_sieving_le (by omega : 1 ≤ m) hK_pos c hc (by linarith) hzc hL
  have hω' : 2 * (∑ k ∈ expBox m K, (omegaIn L (expForm c g k) : ℝ)) / (L.card : ℝ) ≤
      (2 : ℝ) ^ (m + 1) * ((K : ℝ) ^ m * z ^ (-α) + (K : ℝ) ^ (m - 1)) := by
    have hdiv := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hω (by norm_num : (0 : ℝ) ≤ 2)) hL_card_pos.le
    have heq : 2 * ((2 : ℝ) ^ m * ((K : ℝ) ^ m * z ^ (-α) + (K : ℝ) ^ (m - 1)) * (L.card : ℝ)) /
        (L.card : ℝ) = (2 : ℝ) ^ (m + 1) * ((K : ℝ) ^ m * z ^ (-α) + (K : ℝ) ^ (m - 1)) := by
      rw [pow_succ]; field_simp [hL_card_pos.ne']
    simpa [expForm_def, heq] using hdiv
  set P_eq := (L ×ˢ L).filter fun p : ℕ × ℕ ↦ (p.1 - 1).maxPrimeFac = (p.2 - 1).maxPrimeFac
  set P_ne := (L ×ˢ L).filter fun p : ℕ × ℕ ↦ (p.1 - 1).maxPrimeFac ≠ (p.2 - 1).maxPrimeFac
  set U : ℝ := ∑ p ∈ P_eq, ∑ k ∈ expBox m K, (jacobiSym (expForm c g k) (p.1 * p.2) : ℝ)
  set V : ℝ := ∑ p ∈ P_ne, ∑ k ∈ expBox m K, (jacobiSym (expForm c g k) (p.1 * p.2) : ℝ)
  have hW_eq : ∑ k ∈ expBox m K, (∑ l ∈ L, (jacobiSym (expForm c g k) l : ℝ)) ^ 2 = U + V := by
    have hexp : ∑ k ∈ expBox m K, (∑ l ∈ L, (jacobiSym (expForm c g k) l : ℝ)) ^ 2 =
        ∑ p ∈ L ×ˢ L, ∑ k ∈ expBox m K, (jacobiSym (expForm c g k) (p.1 * p.2) : ℝ) := by
      calc ∑ k ∈ expBox m K, (∑ l ∈ L, (jacobiSym (expForm c g k) l : ℝ)) ^ 2
        _ = ∑ k ∈ expBox m K, ∑ p ∈ L ×ˢ L, (jacobiSym (expForm c g k) (p.1 * p.2) : ℝ) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
              refine Finset.sum_congr rfl fun p hp ↦ ?_
              rcases Finset.mem_product.mp hp with ⟨hl, hr⟩
              rw [jacobiSym.mul_right' _ ((isSievingPrimeSet_iff.mp hL) p.1 hl).1.ne_zero
                ((isSievingPrimeSet_iff.mp hL) p.2 hr).1.ne_zero, Int.cast_mul]
        _ = _ := Finset.sum_comm
    rw [hexp, ← Finset.sum_filter_add_sum_filter_not (s := L ×ˢ L)
      (fun p : ℕ × ℕ ↦ (p.1 - 1).maxPrimeFac = (p.2 - 1).maxPrimeFac)]
  have hL_le_Cz : (L.card : ℝ) ≤ C₁ * z := by
    refine ((Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun l ↦ l) (fun l hl ↦ ?_)
        fun _ _ _ _ h ↦ h)).trans (Nat.card_filter_dvd_Icc_le (d := 1) (x := C₁ * z) le_rfl
        (by positivity))).trans_eq (by simp)
    obtain ⟨hpr, _, _, hlCz, _, _, _⟩ := (isSievingPrimeSet_iff.mp hL) l hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, (Nat.le_floor_iff
      (by positivity)).mpr hlCz⟩, one_dvd l⟩
  have hU_le := diagSum_jacobi_le hK_pos c hα0 hC₁.le hz3 hL
  have hV_le := offDiagSum_jacobi_le hm hK_pos c hc hα0 hα1 hC₁.le hz3 hz_pow hzc hL hL_le_Cz
  have hdiv_L : 4 * (U + V) / (L.card : ℝ) ^ 2 ≤
      4 / C₂ ^ 2 * (Real.log z * Real.log (Real.log z)) ^ 2 * ((|U| + |V|) / z ^ 2) := by
    have hL2 : C₂ ^ 2 * z ^ 2 / (Real.log z * Real.log (Real.log z)) ^ 2 ≤ (L.card : ℝ) ^ 2 := by
      calc C₂ ^ 2 * z ^ 2 / (Real.log z * Real.log (Real.log z)) ^ 2
        _ = (C₂ * z / (Real.log z * Real.log (Real.log z))) ^ 2 := by ring
        _ ≤ (L.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hL_card 2
    have h2 : 4 * (U + V) / (L.card : ℝ) ^ 2 ≤
        4 * (|U| + |V|) / (C₂ ^ 2 * z ^ 2 / (Real.log z * Real.log (Real.log z)) ^ 2) :=
      div_le_div₀ (by positivity) (by linarith [le_abs_self U, le_abs_self V])
        (by positivity) hL2
    exact h2.trans_eq (by field_simp [hz_pos.ne', hC₂.ne'])
  have hz_exp1 : z ^ (2 - α) / z ^ 2 = z ^ (-α) := by
    rw [← Real.rpow_natCast z 2, ← Real.rpow_sub hz_pos]; congr 1; ring
  have hz_exp2 : z ^ (((m : ℝ) - 1) * (1 - 2 * α) + 2) / z ^ 2 =
      z ^ (-(((m : ℝ) - 1) * (2 * α - 1))) := by
    rw [← Real.rpow_natCast z 2, ← Real.rpow_sub hz_pos]; congr 1; ring
  have hz_exp3 : z ^ (((m : ℝ) - 1) * (1 - 2 * α) + 4) / z ^ 2 =
      z ^ (2 - ((m : ℝ) - 1) * (2 * α - 1)) := by
    rw [← Real.rpow_natCast z 2, ← Real.rpow_sub hz_pos]; congr 1; ring
  have hz_exp4 : z ^ (2 * (m : ℝ) + α - α * (m : ℝ) + 2) / z ^ 2 =
      z ^ (2 * (m : ℝ) + α - α * (m : ℝ)) := by
    rw [← Real.rpow_natCast z 2, ← Real.rpow_sub hz_pos]; congr 1; ring
  have hKm_cmp : z ^ (-(((m : ℝ) - 1) * (2 * α - 1))) ≤ z ^ (-α) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by
      have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith)
  have hK_cmp : (K : ℝ) ^ (m - 1) ≤ (K : ℝ) ^ m * z ^ (-α) := by
    have hKm : (K : ℝ) ^ m = (K : ℝ) ^ (m - 1) * (K : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
    have hzα_le : z ^ α ≤ (K : ℝ) :=
      ((by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith) hα1.le :
        z ^ α ≤ z)).trans hzK
    have h1 : 1 ≤ (K : ℝ) * z ^ (-α) := by
      rw [Real.rpow_neg hz_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hz_pos α)]
      exact hzα_le
    rw [hKm, mul_assoc]; exact le_mul_of_one_le_right (by positivity) h1
  set S3 : ℝ := (K : ℝ) ^ m * z ^ (-α) +
    (K : ℝ) ^ (m - 1) * z ^ (2 - ((m : ℝ) - 1) * (2 * α - 1)) +
    z ^ (2 * (m : ℝ) + α - α * (m : ℝ))
  have hS3_nn : 0 ≤ S3 := by positivity
  have hlog_ge1 : 1 ≤ (1 + Real.log (C₁ * z)) ^ (m + 1) *
      (Real.log z * Real.log (Real.log z)) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hlogCz_ge1) (one_le_pow₀ hlog_prod_ge1)
  have hω_fin : 2 * (∑ k ∈ expBox m K, (omegaIn L (expForm c g k) : ℝ)) / (L.card : ℝ) ≤
      (2 : ℝ) ^ (m + 2) * (1 + Real.log (C₁ * z)) ^ (m + 1) *
        (Real.log z * Real.log (Real.log z)) ^ 2 * S3 := by
    have hsum_le : (K : ℝ) ^ m * z ^ (-α) + (K : ℝ) ^ (m - 1) ≤ 2 * S3 := by
      simp only [S3]
      linarith [hK_cmp, show (0 : ℝ) ≤ (K : ℝ) ^ (m - 1) *
        z ^ (2 - ((m : ℝ) - 1) * (2 * α - 1)) by positivity,
        show (0 : ℝ) ≤ z ^ (2 * (m : ℝ) + α - α * (m : ℝ)) by positivity]
    calc _ ≤ (2 : ℝ) ^ (m + 1) * ((K : ℝ) ^ m * z ^ (-α) + (K : ℝ) ^ (m - 1)) := hω'
      _ ≤ (2 : ℝ) ^ (m + 1) * (2 * S3) := by gcongr
      _ = (2 : ℝ) ^ (m + 2) * 1 * S3 := by rw [pow_succ]; ring
      _ ≤ (2 : ℝ) ^ (m + 2) * ((1 + Real.log (C₁ * z)) ^ (m + 1) *
            (Real.log z * Real.log (Real.log z)) ^ 2) * S3 := by gcongr
      _ = _ := by ring
  have hU_div : |U| / z ^ 2 ≤
      (2 : ℝ) ^ (m + 1) * C₁ ^ 2 * (1 + Real.log (C₁ * z)) ^ (m + 1) * S3 := by
    have hU_S3 : (K : ℝ) ^ m * z ^ (-α) ≤ S3 := by
      simp only [S3]
      linarith [show (0 : ℝ) ≤ (K : ℝ) ^ (m - 1) *
        z ^ (2 - ((m : ℝ) - 1) * (2 * α - 1)) by positivity,
        show (0 : ℝ) ≤ z ^ (2 * (m : ℝ) + α - α * (m : ℝ)) by positivity]
    have h1 := div_le_div_of_nonneg_right hU_le (sq_nonneg z)
    rw [show (2 : ℝ) ^ (m + 1) * C₁ ^ 2 * (K : ℝ) ^ m * z ^ (2 - α) / z ^ 2 =
      (2 : ℝ) ^ (m + 1) * C₁ ^ 2 * ((K : ℝ) ^ m * (z ^ (2 - α) / z ^ 2)) by ring, hz_exp1] at h1
    have h2 : |U| / z ^ 2 ≤ (2 : ℝ) ^ (m + 1) * C₁ ^ 2 * 1 * ((K : ℝ) ^ m * z ^ (-α)) := by
      simpa using h1
    exact h2.trans (by gcongr; exact one_le_pow₀ hlogCz_ge1)
  have hV_div : |V| / z ^ 2 ≤ C_V * (1 + Real.log (C₁ * z)) ^ (m + 1) * S3 := by
    have hV_S3 : (K : ℝ) ^ m * z ^ (-(((m : ℝ) - 1) * (2 * α - 1))) +
          (K : ℝ) ^ (m - 1) * z ^ (2 - ((m : ℝ) - 1) * (2 * α - 1)) +
          z ^ (2 * (m : ℝ) + α - α * (m : ℝ)) ≤ S3 := by simp only [S3]; gcongr
    refine (div_le_div_of_nonneg_right hV_le (sq_nonneg z)).trans ?_
    rw [mul_div_assoc, add_div, add_div, mul_div_assoc, mul_div_assoc, hz_exp2, hz_exp3, hz_exp4]
    exact mul_le_mul_of_nonneg_left hV_S3 (by positivity)
  have hW_fin : 4 * (U + V) / (L.card : ℝ) ^ 2 ≤
      4 / C₂ ^ 2 * ((2 : ℝ) ^ (m + 1) * C₁ ^ 2 + C_V) *
        (1 + Real.log (C₁ * z)) ^ (m + 1) * (Real.log z * Real.log (Real.log z)) ^ 2 * S3 := by
    refine hdiv_L.trans ?_
    rw [add_div]
    calc 4 / C₂ ^ 2 * (Real.log z * Real.log (Real.log z)) ^ 2 * (|U| / z ^ 2 + |V| / z ^ 2)
      _ ≤ 4 / C₂ ^ 2 * (Real.log z * Real.log (Real.log z)) ^ 2 *
            ((2 : ℝ) ^ (m + 1) * C₁ ^ 2 * (1 + Real.log (C₁ * z)) ^ (m + 1) * S3 +
              C_V * (1 + Real.log (C₁ * z)) ^ (m + 1) * S3) := by gcongr
      _ = _ := by ring
  calc ((squareExpBox c g K).card : ℝ)
    _ ≤ 2 * (∑ k ∈ expBox m K, (omegaIn L (expForm c g k) : ℝ)) / (L.card : ℝ) +
          4 * (∑ k ∈ expBox m K, (∑ l ∈ L, (jacobiSym (expForm c g k) l : ℝ)) ^ 2) /
            (L.card : ℝ) ^ 2 := hsieve
    _ = 2 * (∑ k ∈ expBox m K, (omegaIn L (expForm c g k) : ℝ)) / (L.card : ℝ) +
          4 * (U + V) / (L.card : ℝ) ^ 2 := by rw [hW_eq]
    _ ≤ _ := by dsimp [C_pre]; linarith [hω_fin, hW_fin]

private lemma eventually_polylog_le_rpow {C₀ C₁ ε : ℝ} (hC₀ : 0 < C₀) (hC₁ : 1 ≤ C₁)
    (hε : 0 < ε) (k : ℕ) :
    ∀ᶠ z : ℝ in Filter.atTop,
      C₀ * (1 + Real.log (C₁ * z)) ^ k * (Real.log z * Real.log (Real.log z)) ^ 2 ≤ z ^ ε := by
  have hk_pos : (0 : ℝ) < ((k + 4 : ℕ) : ℝ) := by positivity
  set δ : ℝ := ε / ((k + 4 : ℕ) : ℝ)
  have hδ : 0 < δ := div_pos hε hk_pos
  set B : ℝ := 2 + Real.log C₁
  have hB : 0 < B := by linarith [Real.log_nonneg hC₁]
  have h_log : Filter.Tendsto (fun z : ℝ ↦ (B + 1) * (Real.log z / z ^ δ)) Filter.atTop
      (nhds 0) := by
    simpa using ((isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero).const_mul (B + 1)
  have h_one : Filter.Tendsto (fun z : ℝ ↦ C₀ ^ ((1 : ℝ) / ((k + 4 : ℕ) : ℝ)) * (B / z ^ δ))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hδ)).const_mul _
  have h_lim : Filter.Tendsto
      (fun z : ℝ ↦ C₀ ^ ((1 : ℝ) / ((k + 4 : ℕ) : ℝ)) *
        (B / z ^ δ + Real.log z / z ^ δ)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hδ)).add
      ((isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero) |>.const_mul
        (C₀ ^ ((1 : ℝ) / ((k + 4 : ℕ) : ℝ)))
  filter_upwards [Filter.eventually_ge_atTop (Real.exp 1),
    h_lim.eventually (ge_mem_nhds zero_lt_one)] with z hz hlim
  have hz_pos : 0 < z := lt_of_lt_of_le (Real.exp_pos 1) hz
  have hCz1 : 1 ≤ C₁ * z := by nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have hlogz_ge1 : 1 ≤ Real.log z := (Real.le_log_iff_exp_le hz_pos).mpr hz
  have hloglog : Real.log (Real.log z) ≤ Real.log z := by
    have : Real.log z ≤ z := by linarith [Real.log_le_sub_one_of_pos hz_pos]
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hlogCz : 1 + Real.log (C₁ * z) ≤ B + Real.log z := by
    rw [Real.log_mul (by linarith) hz_pos.ne']; dsimp [B]; linarith
  have hprod : Real.log z * Real.log (Real.log z) ≤ (B + Real.log z) ^ 2 := by
    have h1 : Real.log (Real.log z) ≤ B + Real.log z := by linarith
    have h2 : Real.log z ≤ B + Real.log z := by linarith
    have hnn : 0 ≤ Real.log (Real.log z) := Real.log_nonneg hlogz_ge1
    exact (mul_le_mul h2 h1 hnn (by linarith)).trans_eq (sq _).symm
  have hLHS : C₀ * (1 + Real.log (C₁ * z)) ^ k * (Real.log z * Real.log (Real.log z)) ^ 2 ≤
      C₀ * (B + Real.log z) ^ (k + 4) := by
    have h1 : (1 + Real.log (C₁ * z)) ^ k ≤ (B + Real.log z) ^ k :=
      pow_le_pow_left₀ (by linarith [Real.log_nonneg hCz1]) hlogCz k
    have h2 : (Real.log z * Real.log (Real.log z)) ^ 2 ≤ ((B + Real.log z) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) (Real.log_nonneg hlogz_ge1)) hprod 2
    calc C₀ * (1 + Real.log (C₁ * z)) ^ k * (Real.log z * Real.log (Real.log z)) ^ 2
      _ ≤ C₀ * (B + Real.log z) ^ k * ((B + Real.log z) ^ 2) ^ 2 := by gcongr
      _ = C₀ * (B + Real.log z) ^ (k + 4) := by rw [← pow_mul, mul_assoc, ← pow_add]
  have hzδ_pos : 0 < z ^ δ := Real.rpow_pos_of_pos hz_pos δ
  have hbase : C₀ ^ ((1 : ℝ) / ((k + 4 : ℕ) : ℝ)) * (B + Real.log z) ≤ z ^ δ := by
    rw [show C₀ ^ ((1 : ℝ) / ((k + 4 : ℕ) : ℝ)) * (B / z ^ δ + Real.log z / z ^ δ) =
        C₀ ^ ((1 : ℝ) / ((k + 4 : ℕ) : ℝ)) * (B + Real.log z) / z ^ δ by ring] at hlim
    exact (div_le_one hzδ_pos).mp hlim
  have hpow := pow_le_pow_left₀ (by positivity) hbase (k + 4)
  rw [mul_pow, ← Real.rpow_natCast (C₀ ^ ((1 : ℝ) / ((k + 4 : ℕ) : ℝ))) (k + 4),
    ← Real.rpow_mul hC₀.le, one_div_mul_cancel hk_pos.ne', Real.rpow_one,
    ← Real.rpow_natCast (z ^ δ) (k + 4), ← Real.rpow_mul hz_pos.le,
    show δ * ((k + 4 : ℕ) : ℝ) = ε by dsimp [δ]; field_simp [hk_pos.ne']] at hpow
  exact hLHS.trans hpow

/-- Box square-sieve bound (Sections 5.2--5.4): for any $m \ge 3$, nonzero integer coefficients
$c : \mathrm{Fin}\, m \to \mathbb{Z}$, integer base $g \ge 2$, shifted-prime large-factor exponent
$\alpha \in [2 / 3, 1)$ satisfying `Nat.HasShiftedPrimeLargeFactor α`, and $\varepsilon > 0$,
eventually as $K \to \infty$ the number of $\mathbf{k} \in \{0, \dots, K\}^m$ for which
$F(\mathbf{k}) = \sum_{i=1}^m c_i g^{k_i}$ is a square is at most
$K^{m - \gamma_m(\alpha) + \varepsilon}$. -/
theorem card_squareExpBox_le_of_hasShiftedPrimeLargeFactor {m : ℕ} (hm : 3 ≤ m)
    (c : Fin m → ℤ) (hc : ∀ i, c i ≠ 0) {g : ℕ} (hg : 2 ≤ g) {α : ℝ}
    (hα0 : 2 / 3 ≤ α) (hα1 : α < 1) (hshift : Nat.HasShiftedPrimeLargeFactor α)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in Filter.atTop,
      ((squareExpBox c g K).card : ℝ) ≤ (K : ℝ) ^ ((m : ℝ) - gammaAlpha α m + ε) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, Z₀, hZ₀, hL_exists⟩ := exists_sievingPrimeSet (by linarith) hshift hg
  obtain ⟨C_pre, Z_pre, hC_pre, _, hbox⟩ :=
    squareExpBox_sieving_polylog_bound hm c hc hα0 hα1 hC₁ hC₂
  obtain ⟨hβ0, hβ1⟩ := optBeta_bounds hα0 hα1 hm
  set β := optBeta α m
  have hev_z := eventually_polylog_le_rpow (C₀ := 3 * C_pre) (C₁ := C₁) (ε := ε)
    (by positivity) hC₁.le hε (m + 1)
  obtain ⟨Z₂, hZ₂⟩ := Filter.eventually_atTop.mp hev_z
  set Z_req := max (max Z₀ Z_pre) Z₂
  have hK_tendsto : Filter.Tendsto (fun K : ℕ ↦ (K : ℝ) ^ β) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hβ0).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 1, hK_tendsto.eventually_ge_atTop (max 1 Z_req)] with
    K hK1 hz_req
  set z : ℝ := (K : ℝ) ^ β
  have hz1 : 1 ≤ z := le_trans (le_max_left _ _) hz_req
  have hz_Z₀ : Z₀ ≤ z :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hz_req)
  have hz_Zpre : Z_pre ≤ z :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hz_req)
  have hz_Z₂ : Z₂ ≤ z := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hz_req)
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hzK : z ≤ (K : ℝ) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hK_ge1 hβ1.le
  obtain ⟨u₀, L, hL, hL_card⟩ := hL_exists z hz_Z₀
  have hbox_K := hbox hz_Zpre hzK hL hL_card
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hopt := opt_exponents_le hα0 hα1 hm
  have hpow_simp : (K : ℝ) ^ m * z ^ (-α) = (K : ℝ) ^ ((m : ℝ) - α * β) := by
    dsimp [z]; rw [← Real.rpow_natCast (K : ℝ) m, ← Real.rpow_mul hK_pos.le,
      ← Real.rpow_add hK_pos]; congr 1; ring
  have hpow_simp2 : (K : ℝ) ^ (m - 1) * z ^ (2 - ((m : ℝ) - 1) * (2 * α - 1)) =
      (K : ℝ) ^ ((m : ℝ) - 1 + (2 - ((m : ℝ) - 1) * (2 * α - 1)) * β) := by
    dsimp [z]; rw [← Real.rpow_natCast (K : ℝ) (m - 1), ← Real.rpow_mul hK_pos.le,
      ← Real.rpow_add hK_pos, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; congr 1; ring
  have hpow_simp3 : z ^ (2 * (m : ℝ) + α - α * (m : ℝ)) =
      (K : ℝ) ^ ((2 * (m : ℝ) + α - α * (m : ℝ)) * β) := by
    dsimp [z]; rw [← Real.rpow_mul hK_pos.le]; congr 1; ring
  have hS3 : (K : ℝ) ^ m * z ^ (-α) +
        (K : ℝ) ^ (m - 1) * z ^ (2 - ((m : ℝ) - 1) * (2 * α - 1)) +
        z ^ (2 * (m : ℝ) + α - α * (m : ℝ)) ≤
      3 * (K : ℝ) ^ ((m : ℝ) - gammaAlpha α m) := by
    rw [hpow_simp, hpow_simp2, hpow_simp3]
    have h1 := Real.rpow_le_rpow_of_exponent_le hK_ge1 hopt.1
    have h2 := Real.rpow_le_rpow_of_exponent_le hK_ge1 hopt.2.1
    have h3 := Real.rpow_le_rpow_of_exponent_le hK_ge1 hopt.2.2
    linarith
  have hpre : 3 * C_pre * (1 + Real.log (C₁ * z)) ^ (m + 1) *
      (Real.log z * Real.log (Real.log z)) ^ 2 ≤ (K : ℝ) ^ ε := by
    have hzε : z ^ ε ≤ (K : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hzK hε.le
    exact (hZ₂ z hz_Z₂).trans hzε
  have hCz1 : 1 ≤ C₁ * z := by nlinarith
  have hlog_nn : 0 ≤ Real.log (C₁ * z) := Real.log_nonneg hCz1
  have hpref_nn : 0 ≤ C_pre * (1 + Real.log (C₁ * z)) ^ (m + 1) *
      (Real.log z * Real.log (Real.log z)) ^ 2 := by positivity
  calc ((squareExpBox c g K).card : ℝ)
    _ ≤ C_pre * (1 + Real.log (C₁ * z)) ^ (m + 1) * (Real.log z * Real.log (Real.log z)) ^ 2 *
          ((K : ℝ) ^ m * z ^ (-α) +
            (K : ℝ) ^ (m - 1) * z ^ (2 - ((m : ℝ) - 1) * (2 * α - 1)) +
            z ^ (2 * (m : ℝ) + α - α * (m : ℝ))) := hbox_K
    _ ≤ C_pre * (1 + Real.log (C₁ * z)) ^ (m + 1) * (Real.log z * Real.log (Real.log z)) ^ 2 *
          (3 * (K : ℝ) ^ ((m : ℝ) - gammaAlpha α m)) := by gcongr
    _ = (3 * C_pre * (1 + Real.log (C₁ * z)) ^ (m + 1) *
          (Real.log z * Real.log (Real.log z)) ^ 2) * (K : ℝ) ^ ((m : ℝ) - gammaAlpha α m) := by
          ring
    _ ≤ (K : ℝ) ^ ε * (K : ℝ) ^ ((m : ℝ) - gammaAlpha α m) := by gcongr
    _ = (K : ℝ) ^ ((m : ℝ) - gammaAlpha α m + ε) := by
          rw [← Real.rpow_add hK_pos]; congr 1; ring

end BoxSquareSieve

end Papers.arxiv_2102_01949
