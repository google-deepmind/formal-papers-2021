module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Gallagher, Rebecca Killick, Robert
   Lund, Xueheng Shi, "Autocovariance Estimation in the Presence of Changepoints",
   arXiv:2102.10669v2, https://arxiv.org/abs/2102.10669. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_10669.Model
public import PaperLib.Statistics.TimeSeries.Autocovariance
public import PaperLib.Statistics.TimeSeries.WhiteNoise
public import PaperLib.Analysis.Toeplitz.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Algebraic Derivation and Invertibility of the Yule–Walker Difference System

This module formalizes the second-order moment identities, Yule–Walker difference linear system,
lower-triangular symmetrization invertibility proof, repaired Schur-complement reduction, and
repaired innovation-variance moment equation from Section 3 of Gallagher–Killick–Lund–Shi
(`arXiv:2102.10669v2`).

## Main declarations

- `Papers.arxiv_2102_10669.autocovariance_diffSeries_eq`,
  `Papers.arxiv_2102_10669.isWeaklyStationary_diffSeries`: weak stationarity and lag-$h$
  autocovariance formula $\gamma_d(h) = 2\gamma_\epsilon(h) - \gamma_\epsilon(h+1) -
  \gamma_\epsilon(h-1)$ for first-order differences.
- `Papers.arxiv_2102_10669.autocovarianceDiffStep`,
  `Papers.arxiv_2102_10669.autocovarianceDiffStep_one`,
  `Papers.arxiv_2102_10669.autocovarianceDiffStep_succ`,
  `Papers.arxiv_2102_10669.autocovarianceDiffStep_eq_neg_half_sub_sum`,
  `Papers.arxiv_2102_10669.autocovarianceDiffStep_div_eq`: recursive step sequence
  $r(k) = \gamma_\epsilon(k) - \gamma_\epsilon(k-1)$ and normalized partial-sum formula.
- `Papers.arxiv_2102_10669.yuleWalkerDiffMatrix_row_zero_mulVec_eq`,
  `Papers.arxiv_2102_10669.yuleWalkerDiffMatrix_row_succ_mulVec_eq`,
  `Papers.arxiv_2102_10669.yuleWalkerDiffMatrix_mulVec_eq_rhs`: derivation of the Yule–Walker
  difference system $\mathbf{M}\boldsymbol{\phi} = \boldsymbol{\rho}_d$.
- `Papers.arxiv_2102_10669.yuleWalkerLowerTri`,
  `Papers.arxiv_2102_10669.isUnit_det_yuleWalkerLowerTri`,
  `Papers.arxiv_2102_10669.yuleWalkerLowerTri_mul_add_transpose`,
  `Papers.arxiv_2102_10669.isUnit_det_yuleWalkerDiffMatrix_of_posDef_toeplitz`,
  `Papers.arxiv_2102_10669.inv_mulVec_yuleWalkerDiffRhs_eq`: lower-triangular symmetrization
  $\mathbf{L}\mathbf{M} + (\mathbf{L}\mathbf{M})^\top = \mathbf{R}_d^{(p)}$ and invertibility
  when the lag-autocorrelation Toeplitz matrix is positive definite.
- `Papers.arxiv_2102_10669.yuleWalkerDiffMatrix_mulVec_iff_schur`,
  `Papers.arxiv_2102_10669.yuleWalker_schur_tail_eq`,
  `Papers.arxiv_2102_10669.yuleWalker_schur_head_eq`: repaired Schur-complement reduction for
  $(\phi_2, \dots, \phi_p)^\top$ and $\phi_1$.
- `Papers.arxiv_2102_10669.autocovariance_diffSeries_one_eq_of_arDiff`,
  `Papers.arxiv_2102_10669.repairedSigmaSq_eq`: repaired innovation-variance moment equation
  $\sigma^2 = \sum_{j=1}^p \phi_j \gamma_d(j - 1) - \gamma_d(1)$.

## Source correspondence

Corresponds to `arxiv_temp.tex` (`arXiv:2102.10669v2`, Section 3):
- Lines 152–165 (``): `autocovariance_diffSeries_eq`, `isWeaklyStationary_diffSeries`,
  `autocovarianceDiffStep`, `autocovarianceDiffStep_one`, `autocovarianceDiffStep_succ`,
  `autocovarianceDiffStep_eq_neg_half_sub_sum`, `autocovarianceDiffStep_div_eq`.
- Lines 166–200 (``, ``, ``):
  `yuleWalkerDiffMatrix_row_zero_mulVec_eq`, `yuleWalkerDiffMatrix_row_succ_mulVec_eq`,
  `yuleWalkerDiffMatrix_mulVec_eq_rhs`.
- Lines 150, 202–233 (``, repaired ``): `yuleWalkerLowerTri`,
  `isUnit_det_yuleWalkerLowerTri`, `yuleWalkerLowerTri_mul_add_transpose`,
  `isUnit_det_yuleWalkerDiffMatrix_of_posDef_toeplitz`, `inv_mulVec_yuleWalkerDiffRhs_eq`,
  `yuleWalkerDiffMatrix_mulVec_iff_schur`, `yuleWalker_schur_tail_eq`, `yuleWalker_schur_head_eq`.
- Lines 254–262 (``): `autocovariance_diffSeries_one_eq_of_arDiff`,
  `repairedSigmaSq_eq`.

## Formalization Notes

- Section 3 (``, lines 214–232) writes $+\mathbf{c}^\top \mathbf{A}^{-1}
  (\rho_d(1), \dots, \rho_d(p-1))^\top$ on the left and $+\mathbf{c}^\top \mathbf{A}^{-1}
  (\rho_d(2), \dots, \rho_d(p))^\top$ on the right after substituting `` into
  ``; since $\mathbf{c}^\top$ already carries the negative entries of row $0$ of
  $\mathbf{M}$, both signs are minus ($-\mathbf{c}^\top \mathbf{A}^{-1}\mathbf{r}_i$) in
  `yuleWalkerDiffMatrix_mulVec_iff_schur` and `yuleWalker_schur_head_eq`.
- Section 3 (lines 256, 261, ``) subtracts $\gamma_d(0)$ instead of
  $\gamma_d(1)$; `autocovariance_diffSeries_one_eq_of_arDiff` and `repairedSigmaSq_eq` formalize
  the corrected identity $\sigma^2 = \sum_{j=1}^p \phi_j \gamma_d(j - 1) - \gamma_d(1)$.
-/

public section

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace Papers.arxiv_2102_10669

/-! ### 1. Autocovariance of First-Order Differences and Recursive Step Sequence -/

section DifferenceAutocovariance

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma cov_diffSeries_eq {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : ℤ → Ω → ℝ}
    (hε : IsWeaklyStationary ε μ) (t s : ℤ) :
    cov[diffSeries ε t, diffSeries ε s; μ] =
      2 * autocovariance ε μ (t - s) - autocovariance ε μ (t - s + 1) -
        autocovariance ε μ (t - s - 1) := by
  have heq1 : diffSeries ε t = ε t - ε (t - 1) := diffSeries_apply ε t
  have heq2 : diffSeries ε s = ε s - ε (s - 1) := diffSeries_apply ε s
  rw [heq1, heq2,
    covariance_sub_left (hε.memLp t) (hε.memLp (t - 1)) ((hε.memLp s).sub (hε.memLp (s - 1))),
    covariance_sub_right (hε.memLp t) (hε.memLp s) (hε.memLp (s - 1)),
    covariance_sub_right (hε.memLp (t - 1)) (hε.memLp s) (hε.memLp (s - 1)),
    hε.cov_eq_autocovariance t s, hε.cov_eq_autocovariance t (s - 1),
    hε.cov_eq_autocovariance (t - 1) s, hε.cov_eq_autocovariance (t - 1) (s - 1)]
  have h1 : t - (s - 1) = t - s + 1 := by omega
  have h2 : t - 1 - s = t - s - 1 := by omega
  have h3 : t - 1 - (s - 1) = t - s := by omega
  rw [h1, h2, h3]
  ring

/-- The first-order difference series $d_t = \epsilon_t - \epsilon_{t-1}$ of a weakly stationary
process on a probability space is weakly stationary. -/
theorem isWeaklyStationary_diffSeries {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : ℤ → Ω → ℝ}
    (hε : IsWeaklyStationary ε μ) :
    IsWeaklyStationary (diffSeries ε) μ := by
  have heq (k : ℤ) : diffSeries ε k = ε k - ε (k - 1) := diffSeries_apply ε k
  rw [isWeaklyStationary_iff]
  refine ⟨fun t ↦ heq t ▸ (hε.memLp t).sub (hε.memLp (t - 1)), fun t ↦ ?_, fun t s ↦ ?_⟩
  · have hsub (k : ℤ) : ∫ ω, diffSeries ε k ω ∂μ = 0 := by
      simp only [diffSeries_apply, Pi.sub_apply]
      rw [integral_sub ((hε.memLp k).integrable one_le_two)
        ((hε.memLp (k - 1)).integrable one_le_two), hε.integral_eq k, hε.integral_eq (k - 1),
        sub_self]
    rw [hsub t, hsub 0]
  · rw [cov_diffSeries_eq hε t s, cov_diffSeries_eq hε (t - s) 0, sub_zero]

/-- Lag-$h$ autocovariance identity for the first-order difference series $d_t = \epsilon_t -
\epsilon_{t-1}$: $\gamma_d(h) = 2\gamma_\epsilon(h) - \gamma_\epsilon(h + 1) -
\gamma_\epsilon(h - 1)$. -/
theorem autocovariance_diffSeries_eq {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : ℤ → Ω → ℝ}
    (hε : IsWeaklyStationary ε μ) (h : ℤ) :
    autocovariance (diffSeries ε) μ h =
      2 * autocovariance ε μ h - autocovariance ε μ (h + 1) - autocovariance ε μ (h - 1) := by
  rw [autocovariance_apply, cov_diffSeries_eq hε h 0, sub_zero]

/-- Recursive lag-increment sequence $r(k) = \gamma_\epsilon(k) - \gamma_\epsilon(k - 1)$ for
$k \in \mathbb{N}$ used to express row $0$ of the Yule–Walker difference matrix. -/
noncomputable def autocovarianceDiffStep (ε : ℤ → Ω → ℝ) (μ : Measure Ω) (k : ℕ) : ℝ :=
  autocovariance ε μ (k : ℤ) - autocovariance ε μ ((k : ℤ) - 1)

/-- Definitional equality for `autocovarianceDiffStep`. -/
theorem autocovarianceDiffStep_def (ε : ℤ → Ω → ℝ) (μ : Measure Ω) (k : ℕ) :
    autocovarianceDiffStep ε μ k =
      autocovariance ε μ (k : ℤ) - autocovariance ε μ ((k : ℤ) - 1) := by
  unfold autocovarianceDiffStep; rfl

/-- Pointwise evaluation of `autocovarianceDiffStep`. -/
@[simp, grind =]
theorem autocovarianceDiffStep_apply (ε : ℤ → Ω → ℝ) (μ : Measure Ω) (k : ℕ) :
    autocovarianceDiffStep ε μ k =
      autocovariance ε μ (k : ℤ) - autocovariance ε μ ((k : ℤ) - 1) := by
  unfold autocovarianceDiffStep; rfl

/-- Initial value $r(1) = -\gamma_d(0) / 2$ of the autocovariance difference step sequence. -/
theorem autocovarianceDiffStep_one {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : ℤ → Ω → ℝ}
    (hε : IsWeaklyStationary ε μ) :
    autocovarianceDiffStep ε μ 1 = -autocovariance (diffSeries ε) μ 0 / 2 := by
  rw [autocovarianceDiffStep_apply, autocovariance_diffSeries_eq hε 0, zero_add, zero_sub,
    hε.autocovariance_neg 1]
  simp only [Nat.cast_one, sub_self]
  ring

/-- First-order recurrence $r(k + 1) = r(k) - \gamma_d(k)$ for $k \in \mathbb{N}$. -/
theorem autocovarianceDiffStep_succ {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : ℤ → Ω → ℝ}
    (hε : IsWeaklyStationary ε μ) (k : ℕ) :
    autocovarianceDiffStep ε μ (k + 1) =
      autocovarianceDiffStep ε μ k - autocovariance (diffSeries ε) μ (k : ℤ) := by
  rw [autocovarianceDiffStep_apply, autocovarianceDiffStep_apply,
    autocovariance_diffSeries_eq hε (k : ℤ)]
  push_cast
  ring_nf

/-- Closed-form partial-sum formula $r(k) = -\gamma_d(0) / 2 - \sum_{\ell = 1}^{k - 1}
\gamma_d(\ell)$ for all $k \ge 1$. -/
theorem autocovarianceDiffStep_eq_neg_half_sub_sum {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ε : ℤ → Ω → ℝ} (hε : IsWeaklyStationary ε μ) {k : ℕ} (hk : 1 ≤ k) :
    autocovarianceDiffStep ε μ k =
      -autocovariance (diffSeries ε) μ 0 / 2 -
        ∑ l ∈ Finset.Icc 1 (k - 1), autocovariance (diffSeries ε) μ (l : ℤ) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty,
      sub_zero]
    exact autocovarianceDiffStep_one hε
  | succ m hm ih =>
    rw [autocovarianceDiffStep_succ hε m, ih]
    have hsub1 : m + 1 - 1 = m := by omega
    have hsplit : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m ∉ Finset.Icc 1 (m - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsub1, hsplit, Finset.sum_insert hnotmem]
    ring

/-- Normalized step identity $r(k) / \gamma_d(0) = -\bigl(\frac{1}{2} + \sum_{\ell = 1}^{k - 1}
\gamma_d(\ell) / \gamma_d(0)\bigr)$ for $k \ge 1$ when $\gamma_d(0) \ne 0$. -/
theorem autocovarianceDiffStep_div_eq {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : ℤ → Ω → ℝ}
    (hε : IsWeaklyStationary ε μ) {k : ℕ} (hk : 1 ≤ k)
    (hg0 : autocovariance (diffSeries ε) μ 0 ≠ 0) :
    autocovarianceDiffStep ε μ k / autocovariance (diffSeries ε) μ 0 =
      -(1 / 2 +
        ∑ l ∈ Finset.Icc 1 (k - 1),
          autocovariance (diffSeries ε) μ (l : ℤ) / autocovariance (diffSeries ε) μ 0) := by
  rw [autocovarianceDiffStep_eq_neg_half_sub_sum hε hk, sub_div, Finset.sum_div]
  have hhalf : -autocovariance (diffSeries ε) μ 0 / 2 / autocovariance (diffSeries ε) μ 0 =
      -(1 / 2) := by
    field_simp [hg0]
  rw [hhalf]
  ring

end DifferenceAutocovariance

/-! ### 2. Derivation of the Yule–Walker Difference Linear System -/

section YuleWalkerSystem

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- First row of the Yule–Walker difference system $\mathbf{M}\boldsymbol{\phi} =
\boldsymbol{\rho}_d$, obtained by subtracting the lag-$2$ Yule–Walker equation from the lag-$1$
equation and dividing by $\gamma_d(0)$. -/
theorem yuleWalkerDiffMatrix_row_zero_mulVec_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ε : ℤ → Ω → ℝ} (hε : IsWeaklyStationary ε μ) {p : ℕ} (hp : 2 ≤ p) (ϕ : Fin p → ℝ)
    {rd : ℤ → ℝ}
    (hrd : ∀ h : ℤ, rd h = autocovariance (diffSeries ε) μ h / autocovariance (diffSeries ε) μ 0)
    (hg0 : autocovariance (diffSeries ε) μ 0 ≠ 0)
    (ha : ∀ h ∈ Finset.Icc 1 p,
      autocovariance ε μ (h : ℤ) =
        ∑ j : Fin p, ϕ j * autocovariance ε μ ((h : ℤ) - ((j.1 + 1 : ℕ) : ℤ))) :
    ∑ c : Fin p, yuleWalkerDiffMatrix p rd ⟨0, by omega⟩ c * ϕ c =
      yuleWalkerDiffRhs p rd ⟨0, by omega⟩ := by
  have ha1 := ha 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have ha2 := ha 2 (Finset.mem_Icc.mpr ⟨by omega, hp⟩)
  have hdiff : autocovariance ε μ 1 - autocovariance ε μ 2 =
      ∑ j : Fin p, ϕ j *
        (autocovariance ε μ ((1 : ℤ) - ((j.1 + 1 : ℕ) : ℤ)) -
          autocovariance ε μ ((2 : ℤ) - ((j.1 + 1 : ℕ) : ℤ))) := by
    calc autocovariance ε μ 1 - autocovariance ε μ 2
        = (∑ j : Fin p, ϕ j * autocovariance ε μ ((1 : ℤ) - ((j.1 + 1 : ℕ) : ℤ))) -
            ∑ j : Fin p, ϕ j * autocovariance ε μ ((2 : ℤ) - ((j.1 + 1 : ℕ) : ℤ)) := by
          simpa using congrArg₂ (· - ·) ha1 ha2
      _ = ∑ j : Fin p, ϕ j *
            (autocovariance ε μ ((1 : ℤ) - ((j.1 + 1 : ℕ) : ℤ)) -
              autocovariance ε μ ((2 : ℤ) - ((j.1 + 1 : ℕ) : ℤ))) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hlhs_step : (autocovariance ε μ 1 - autocovariance ε μ 2) /
      autocovariance (diffSeries ε) μ 0 = yuleWalkerDiffRhs p rd ⟨0, by omega⟩ := by
    have hstep2 : autocovariance ε μ 1 - autocovariance ε μ 2 = -autocovarianceDiffStep ε μ 2 := by
      simp only [autocovarianceDiffStep_apply]
      norm_num
    rw [hstep2, neg_div, autocovarianceDiffStep_div_eq hε (by omega) hg0,
      yuleWalkerDiffRhs_zero rd ⟨0, by omega⟩ rfl]
    have hIcc1 : Finset.Icc 1 (2 - 1) = {1} := by decide
    rw [hIcc1, Finset.sum_singleton, Nat.cast_one, ← hrd 1]
    ring
  have hrhs_term : ∀ j : Fin p,
      ϕ j * ((autocovariance ε μ ((1 : ℤ) - ((j.1 + 1 : ℕ) : ℤ)) -
        autocovariance ε μ ((2 : ℤ) - ((j.1 + 1 : ℕ) : ℤ))) /
        autocovariance (diffSeries ε) μ 0) =
      yuleWalkerDiffMatrix p rd ⟨0, by omega⟩ j * ϕ j := by
    intro j
    by_cases hj : j.1 = 0
    · have h0 : (1 : ℤ) - ((j.1 + 1 : ℕ) : ℤ) = 0 := by omega
      have h1 : (2 : ℤ) - ((j.1 + 1 : ℕ) : ℤ) = 1 := by omega
      have hneg1 : autocovariance ε μ 0 - autocovariance ε μ 1 = -autocovarianceDiffStep ε μ 1 := by
        simp only [autocovarianceDiffStep_apply]
        norm_num
      rw [h0, h1, hneg1, neg_div, autocovarianceDiffStep_div_eq hε le_rfl hg0,
        yuleWalkerDiffMatrix_zero_zero rd ⟨0, by omega⟩ j rfl hj]
      simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty,
        add_zero, neg_neg]
      ring
    · have hj1 : 1 ≤ j.1 := Nat.one_le_iff_ne_zero.mpr hj
      have hlag1 : (1 : ℤ) - ((j.1 + 1 : ℕ) : ℤ) = -(j.1 : ℤ) := by omega
      have hlag2 : (2 : ℤ) - ((j.1 + 1 : ℕ) : ℤ) = -((j.1 : ℤ) - 1) := by omega
      rw [hlag1, hlag2, hε.autocovariance_neg (j.1 : ℤ),
        hε.autocovariance_neg ((j.1 : ℤ) - 1), ← autocovarianceDiffStep_apply,
        autocovarianceDiffStep_div_eq hε hj1 hg0,
        yuleWalkerDiffMatrix_zero_succ rd ⟨0, by omega⟩ j rfl hj]
      simp_rw [← hrd]
      ring
  have hdiv := congrArg (· / autocovariance (diffSeries ε) μ 0) hdiff
  rw [hlhs_step, Finset.sum_div] at hdiv
  refine Eq.trans ?_ hdiv.symm
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_div_assoc, hrhs_term j]

/-- Rows $1, \dots, p - 1$ of the Yule–Walker difference system $\mathbf{M}\boldsymbol{\phi} =
\boldsymbol{\rho}_d$, obtained by dividing the differenced Yule–Walker equations at lags
$h = 2, \dots, p$ by $\gamma_d(0)$. -/
theorem yuleWalkerDiffMatrix_row_succ_mulVec_eq {μ : Measure Ω}
    {ε : ℤ → Ω → ℝ} {p : ℕ} (ϕ : Fin p → ℝ) {rd : ℤ → ℝ}
    (hrd : ∀ h : ℤ, rd h = autocovariance (diffSeries ε) μ h / autocovariance (diffSeries ε) μ 0)
    (hc : ∀ h ∈ Finset.Icc 2 p,
      autocovariance (diffSeries ε) μ (h : ℤ) =
        ∑ j : Fin p, ϕ j * autocovariance (diffSeries ε) μ ((h : ℤ) - ((j.1 + 1 : ℕ) : ℤ)))
    (r : Fin p) (hr : r.1 ≠ 0) :
    ∑ c : Fin p, yuleWalkerDiffMatrix p rd r c * ϕ c = yuleWalkerDiffRhs p rd r := by
  have hmem : r.1 + 1 ∈ Finset.Icc 2 p := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hdiv := congrArg (· / autocovariance (diffSeries ε) μ 0) (hc (r.1 + 1) hmem)
  rw [Finset.sum_div] at hdiv
  have hlhs : autocovariance (diffSeries ε) μ ((r.1 + 1 : ℕ) : ℤ) /
      autocovariance (diffSeries ε) μ 0 = yuleWalkerDiffRhs p rd r := by
    rw [yuleWalkerDiffRhs_succ rd r hr, hrd]
    push_cast
    rfl
  rw [hlhs] at hdiv
  refine Eq.trans ?_ hdiv.symm
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hlag : (((r.1 + 1 : ℕ) : ℤ) - ((c.1 + 1 : ℕ) : ℤ)) = (r : ℤ) - (c : ℤ) := by omega
  rw [mul_div_assoc, hlag, ← hrd, yuleWalkerDiffMatrix_succ_apply rd r c hr, mul_comm]

/-- Full matrix-vector Yule–Walker difference system $\mathbf{M}\boldsymbol{\phi} =
\boldsymbol{\rho}_d$ for an $\mathrm{AR}(p)$ process ($p \ge 2$). -/
theorem yuleWalkerDiffMatrix_mulVec_eq_rhs {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ε : ℤ → Ω → ℝ} (hε : IsWeaklyStationary ε μ) {p : ℕ} (hp : 2 ≤ p) (ϕ : Fin p → ℝ)
    {rd : ℤ → ℝ}
    (hrd : ∀ h : ℤ, rd h = autocovariance (diffSeries ε) μ h / autocovariance (diffSeries ε) μ 0)
    (hg0 : autocovariance (diffSeries ε) μ 0 ≠ 0)
    (ha : ∀ h ∈ Finset.Icc 1 p,
      autocovariance ε μ (h : ℤ) =
        ∑ j : Fin p, ϕ j * autocovariance ε μ ((h : ℤ) - ((j.1 + 1 : ℕ) : ℤ)))
    (hc : ∀ h ∈ Finset.Icc 2 p,
      autocovariance (diffSeries ε) μ (h : ℤ) =
        ∑ j : Fin p, ϕ j * autocovariance (diffSeries ε) μ ((h : ℤ) - ((j.1 + 1 : ℕ) : ℤ))) :
    (yuleWalkerDiffMatrix p rd).mulVec ϕ = yuleWalkerDiffRhs p rd := by
  ext r
  simp only [Matrix.mulVec, dotProduct]
  by_cases hr : r.1 = 0
  · have hr0 : r = ⟨0, Nat.zero_lt_of_lt r.isLt⟩ := Fin.ext hr
    rw [hr0]
    exact yuleWalkerDiffMatrix_row_zero_mulVec_eq hε hp ϕ hrd hg0 ha
  · exact yuleWalkerDiffMatrix_row_succ_mulVec_eq ϕ hrd hc r hr

end YuleWalkerSystem

/-! ### 3. Invertibility via Lower-Triangular Symmetrization -/

section MatrixInvertibility

/-- Unit lower-triangular summation matrix $\mathbf{L} \in \mathbb{R}^{p \times p}$ with
entries $L_{r, c} = 1$ for $c \le r$ and $0$ otherwise. -/
def yuleWalkerLowerTri (p : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun r c ↦ if c.1 ≤ r.1 then 1 else 0

/-- Definitional equality for `yuleWalkerLowerTri`. -/
theorem yuleWalkerLowerTri_def (p : ℕ) :
    yuleWalkerLowerTri p = Matrix.of fun r c ↦ if c.1 ≤ r.1 then 1 else 0 := by
  unfold yuleWalkerLowerTri; rfl

/-- Pointwise evaluation of `yuleWalkerLowerTri`. -/
@[simp, grind =]
theorem yuleWalkerLowerTri_apply (p : ℕ) (r c : Fin p) :
    yuleWalkerLowerTri p r c = if c.1 ≤ r.1 then 1 else 0 := by
  unfold yuleWalkerLowerTri; rfl

/-- `yuleWalkerLowerTri p` has unit determinant $\det(\mathbf{L}) = 1$. -/
theorem isUnit_det_yuleWalkerLowerTri (p : ℕ) : IsUnit (yuleWalkerLowerTri p).det := by
  have htri : (yuleWalkerLowerTri p).IsLowerTriangular := by
    intro i j hij
    simp only [yuleWalkerLowerTri_apply]
    exact ite_eq_right (not_le.mpr hij)
  rw [Matrix.det_of_isLowerTriangular _ htri]
  have hprod : ∏ i : Fin p, yuleWalkerLowerTri p i i = 1 :=
    Finset.prod_eq_one fun i _ ↦ by simp
  rw [hprod]
  exact isUnit_one

private lemma yuleWalkerLowerTri_mul_entry (p : ℕ) {rd : ℤ → ℝ}
    (hrd0 : rd 0 = 1) (hrd_neg : ∀ j : ℤ, rd (-j) = rd j) (i j : Fin p) :
    (yuleWalkerLowerTri p * yuleWalkerDiffMatrix p rd) i j =
      if j.1 ≤ i.1 then 1 / 2 + ∑ l ∈ Finset.Icc 1 (i.1 - j.1), rd (l : ℤ)
      else -(1 / 2 + ∑ l ∈ Finset.Icc 1 (j.1 - i.1 - 1), rd (l : ℤ)) := by
  have hmul : (yuleWalkerLowerTri p * yuleWalkerDiffMatrix p rd) i j =
      ∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ k.1 ≤ i.1), yuleWalkerDiffMatrix p rd k j := by
    rw [Matrix.mul_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [yuleWalkerLowerTri_apply]
    split_ifs <;> ring
  let r0 : Fin p := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  have hr0_mem : r0 ∈ Finset.univ.filter (fun k : Fin p ↦ k.1 ≤ i.1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, r0]
    exact Nat.zero_le _
  have herase :
      ∑ k ∈ (Finset.univ.filter (fun k : Fin p ↦ k.1 ≤ i.1)).erase r0,
        yuleWalkerDiffMatrix p rd k j =
      ∑ m ∈ Finset.Icc 1 i.1, rd ((m : ℤ) - (j : ℤ)) := by
    symm
    refine Finset.sum_bij (fun m hm ↦ (⟨m, by
        simp only [Finset.mem_Icc] at hm
        omega⟩ : Fin p))
      (fun m hm ↦ ?_) (fun a _ b _ hab ↦ congrArg Fin.val hab) (fun k hk ↦ ?_) (fun m hm ↦ ?_)
    · simp only [Finset.mem_Icc] at hm
      simp only [Finset.mem_erase, ne_eq, Fin.ext_iff, r0, Finset.mem_filter, Finset.mem_univ,
        true_and]
      omega
    · simp only [Finset.mem_erase, ne_eq, Fin.ext_iff, r0, Finset.mem_filter, Finset.mem_univ,
        true_and] at hk
      exact ⟨k.1, Finset.mem_Icc.mpr ⟨by omega, hk.2⟩, Fin.ext rfl⟩
    · simp only [Finset.mem_Icc] at hm
      rw [yuleWalkerDiffMatrix_succ_apply rd _ j (by dsimp; omega)]
  rw [hmul, ← Finset.add_sum_erase _ _ hr0_mem, herase]
  by_cases hj0 : j.1 = 0
  · rw [ite_eq_left (by omega), yuleWalkerDiffMatrix_zero_zero rd r0 j rfl hj0]
    have hsum0 : ∑ m ∈ Finset.Icc 1 i.1, rd ((m : ℤ) - (j : ℤ)) =
        ∑ l ∈ Finset.Icc 1 (i.1 - j.1), rd (l : ℤ) := by
      refine Finset.sum_congr (by congr 1; omega) fun m _ ↦ ?_
      have hsub : (m : ℤ) - (j : ℤ) = (m : ℤ) := by omega
      rw [hsub]
    rw [hsum0]
  · have hj1 : 1 ≤ j.1 := Nat.one_le_iff_ne_zero.mpr hj0
    rw [yuleWalkerDiffMatrix_zero_succ rd r0 j rfl hj0]
    by_cases hji : j.1 ≤ i.1
    · rw [ite_eq_left hji]
      have hdisj1 : Disjoint (Finset.Icc 1 (j.1 - 1)) ({j.1} : Finset ℕ) := by
        simp only [Finset.disjoint_left, Finset.mem_Icc, Finset.mem_singleton]
        omega
      have hdisj2 : Disjoint (Finset.Icc 1 (j.1 - 1) ∪ {j.1}) (Finset.Icc (j.1 + 1) i.1) := by
        simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]
        omega
      have hunion : Finset.Icc 1 i.1 =
          (Finset.Icc 1 (j.1 - 1) ∪ {j.1}) ∪ Finset.Icc (j.1 + 1) i.1 := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
        omega
      have hleft : ∑ m ∈ Finset.Icc 1 (j.1 - 1), rd ((m : ℤ) - (j : ℤ)) =
          ∑ l ∈ Finset.Icc 1 (j.1 - 1), rd (l : ℤ) := by
        refine Finset.sum_bij (fun m _ ↦ j.1 - m) (fun m hm ↦ ?_) (fun a ha b hb hab ↦ ?_)
          (fun l hl ↦ ?_) (fun m hm ↦ ?_)
        · simp only [Finset.mem_Icc] at hm ⊢
          omega
        · simp only [Finset.mem_Icc] at ha hb
          omega
        · simp only [Finset.mem_Icc] at hl
          exact ⟨j.1 - l, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · simp only [Finset.mem_Icc] at hm
          have hneg : (m : ℤ) - (j : ℤ) = -((j.1 - m : ℕ) : ℤ) := by omega
          rw [hneg, hrd_neg]
      have hright : ∑ m ∈ Finset.Icc (j.1 + 1) i.1, rd ((m : ℤ) - (j : ℤ)) =
          ∑ l ∈ Finset.Icc 1 (i.1 - j.1), rd (l : ℤ) := by
        refine Finset.sum_bij (fun m _ ↦ m - j.1) (fun m hm ↦ ?_) (fun a ha b hb hab ↦ ?_)
          (fun l hl ↦ ?_) (fun m hm ↦ ?_)
        · simp only [Finset.mem_Icc] at hm ⊢
          omega
        · simp only [Finset.mem_Icc] at ha hb
          omega
        · simp only [Finset.mem_Icc] at hl
          exact ⟨l + j.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · simp only [Finset.mem_Icc] at hm
          have hpos : (m : ℤ) - (j : ℤ) = ((m - j.1 : ℕ) : ℤ) := by omega
          rw [hpos]
      rw [hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton,
        sub_self, hrd0, hleft, hright]
      ring
    · rw [ite_eq_right hji]
      have hij : i.1 < j.1 := Nat.lt_of_not_ge hji
      have hdisj : Disjoint (Finset.Icc 1 (j.1 - i.1 - 1)) (Finset.Icc (j.1 - i.1) (j.1 - 1)) := by
        simp only [Finset.disjoint_left, Finset.mem_Icc]
        omega
      have hunion : Finset.Icc 1 (j.1 - 1) =
          Finset.Icc 1 (j.1 - i.1 - 1) ∪ Finset.Icc (j.1 - i.1) (j.1 - 1) := by
        ext l
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      have hsum : ∑ m ∈ Finset.Icc 1 i.1, rd ((m : ℤ) - (j : ℤ)) =
          ∑ l ∈ Finset.Icc (j.1 - i.1) (j.1 - 1), rd (l : ℤ) := by
        refine Finset.sum_bij (fun m _ ↦ j.1 - m) (fun m hm ↦ ?_) (fun a ha b hb hab ↦ ?_)
          (fun l hl ↦ ?_) (fun m hm ↦ ?_)
        · simp only [Finset.mem_Icc] at hm ⊢
          omega
        · simp only [Finset.mem_Icc] at ha hb
          omega
        · simp only [Finset.mem_Icc] at hl
          exact ⟨j.1 - l, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · simp only [Finset.mem_Icc] at hm
          have hneg : (m : ℤ) - (j : ℤ) = -((j.1 - m : ℕ) : ℤ) := by omega
          rw [hneg, hrd_neg]
      rw [hunion, Finset.sum_union hdisj, hsum]
      ring

/-- Lower-triangular symmetrization identity
$\mathbf{L}\mathbf{M} + (\mathbf{L}\mathbf{M})^\top = \mathbf{R}_d^{(p)}$, where
$\mathbf{R}_d^{(p)} = \mathrm{Toeplitz}_p(\rho_d)$ is the symmetric lag-autocorrelation
Toeplitz matrix. -/
theorem yuleWalkerLowerTri_mul_add_transpose (p : ℕ) {rd : ℤ → ℝ}
    (hrd0 : rd 0 = 1) (hrd_neg : ∀ j : ℤ, rd (-j) = rd j) :
    yuleWalkerLowerTri p * yuleWalkerDiffMatrix p rd +
      (yuleWalkerLowerTri p * yuleWalkerDiffMatrix p rd)ᵀ = Matrix.toeplitz p rd := by
  ext i j
  rw [Matrix.add_apply, Matrix.transpose_apply,
    yuleWalkerLowerTri_mul_entry p hrd0 hrd_neg i j,
    yuleWalkerLowerTri_mul_entry p hrd0 hrd_neg j i,
    Matrix.toeplitz_apply]
  rcases lt_trichotomy i.1 j.1 with hij | hij | hji
  · rw [ite_eq_right (not_le.mpr hij), ite_eq_left hij.le]
    have hsplit : Finset.Icc 1 (j.1 - i.1) =
        insert (j.1 - i.1) (Finset.Icc 1 (j.1 - i.1 - 1)) := by
      ext l
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : j.1 - i.1 ∉ Finset.Icc 1 (j.1 - i.1 - 1) := by
      simp only [Finset.mem_Icc]
      omega
    have hlag : (i : ℤ) - (j : ℤ) = -((j.1 - i.1 : ℕ) : ℤ) := by omega
    rw [hsplit, Finset.sum_insert hnotmem, hlag, hrd_neg]
    ring
  · have heq : i = j := Fin.ext hij
    subst heq
    simp only [le_refl, ↓reduceIte, Nat.sub_self, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1),
      Finset.sum_empty, add_zero, sub_self, hrd0]
    norm_num
  · rw [ite_eq_left hji.le, ite_eq_right (not_le.mpr hji)]
    have hsplit : Finset.Icc 1 (i.1 - j.1) =
        insert (i.1 - j.1) (Finset.Icc 1 (i.1 - j.1 - 1)) := by
      ext l
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : i.1 - j.1 ∉ Finset.Icc 1 (i.1 - j.1 - 1) := by
      simp only [Finset.mem_Icc]
      omega
    have hlag : (i : ℤ) - (j : ℤ) = ((i.1 - j.1 : ℕ) : ℤ) := by omega
    rw [hsplit, Finset.sum_insert hnotmem, hlag]
    ring

/-- If the symmetric lag-autocorrelation Toeplitz matrix $\mathbf{R}_d^{(p)} =
\mathrm{Toeplitz}_p(\rho_d)$ is positive definite (with $\rho_d(0) = 1$ and $\rho_d(-j) =
\rho_d(j)$), then $\mathbf{M}$ has unit determinant and is therefore invertible. -/
theorem isUnit_det_yuleWalkerDiffMatrix_of_posDef_toeplitz (p : ℕ) {rd : ℤ → ℝ}
    (hrd0 : rd 0 = 1) (hrd_neg : ∀ j : ℤ, rd (-j) = rd j)
    (hpos : (Matrix.toeplitz p rd).PosDef) :
    IsUnit (yuleWalkerDiffMatrix p rd).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  set LM := yuleWalkerLowerTri p * yuleWalkerDiffMatrix p rd
  have hLMv : LM.mulVec v = 0 := by
    simp [LM, ← Matrix.mulVec_mulVec, hMv]
  have hsymm := yuleWalkerLowerTri_mul_add_transpose p hrd0 hrd_neg
  have hquad : dotProduct v ((Matrix.toeplitz p rd).mulVec v) = 0 := by
    rw [← hsymm, Matrix.add_mulVec, dotProduct_add, hLMv, dotProduct_zero, zero_add,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hLMv, zero_dotProduct]
  have hpos_v := hpos.dotProduct_mulVec_pos hv
  simp only [star_trivial] at hpos_v
  linarith

/-- Whenever $\det(\mathbf{M})$ is a unit and $\mathbf{M}\boldsymbol{\phi} =
\boldsymbol{\rho}_d$, inverting $\mathbf{M}$ recovers $\boldsymbol{\phi} =
\mathbf{M}^{-1}\boldsymbol{\rho}_d$. -/
theorem inv_mulVec_yuleWalkerDiffRhs_eq {p : ℕ} {rd : ℤ → ℝ} {ϕ : Fin p → ℝ}
    (hdet : IsUnit (yuleWalkerDiffMatrix p rd).det)
    (heq : (yuleWalkerDiffMatrix p rd).mulVec ϕ = yuleWalkerDiffRhs p rd) :
    (yuleWalkerDiffMatrix p rd)⁻¹.mulVec (yuleWalkerDiffRhs p rd) = ϕ := by
  have hinv : Invertible (yuleWalkerDiffMatrix p rd) := Matrix.invertibleOfIsUnitDet _ hdet
  exact Matrix.inv_mulVec_eq_vec heq.symm

end MatrixInvertibility

/-! ### 4. Repaired Schur-Complement Reduction -/

section SchurComplement

private lemma yuleWalkerDiffMatrix_mulVec_zero_eq (q : ℕ) (rd : ℤ → ℝ) (ϕ : Fin (q + 1) → ℝ) :
    ((yuleWalkerDiffMatrix (q + 1) rd).mulVec ϕ) 0 =
      (1 / 2) * ϕ 0 + dotProduct (yuleWalkerTopTail (q + 1) rd) (fun j : Fin q ↦ ϕ j.succ) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  rw [yuleWalkerDiffMatrix_zero_zero rd 0 0 rfl rfl]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [yuleWalkerDiffMatrix_zero_succ rd 0 j.succ rfl (Nat.succ_ne_zero _),
    yuleWalkerTopTail_apply]
  simp only [Fin.val_succ, Nat.add_sub_cancel]

private lemma yuleWalkerDiffMatrix_mulVec_succ_eq (q : ℕ) (rd : ℤ → ℝ) (ϕ : Fin (q + 1) → ℝ)
    (i : Fin q) :
    ((yuleWalkerDiffMatrix (q + 1) rd).mulVec ϕ) i.succ =
      rd ((i.1 : ℤ) + 1) * ϕ 0 +
        ((yuleWalkerSubMatrix (q + 1) rd).mulVec (fun j : Fin q ↦ ϕ j.succ)) i := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  rw [yuleWalkerDiffMatrix_succ_apply rd i.succ 0 (Nat.succ_ne_zero _)]
  simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, Fin.val_zero, CharP.cast_eq_zero, sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [yuleWalkerDiffMatrix_succ_apply rd i.succ j.succ (Nat.succ_ne_zero _),
    yuleWalkerSubMatrix_apply]
  simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
  ring_nf

/-- Equivalence between the $(q + 1) \times (q + 1)$ Yule–Walker difference system
$\mathbf{M}\boldsymbol{\phi} = \boldsymbol{\rho}_d$ and the repaired Schur-complement
equations (`` and repaired ``) when $\det(\mathbf{A}) \ne 0$. -/
theorem yuleWalkerDiffMatrix_mulVec_iff_schur (q : ℕ) (rd : ℤ → ℝ) (ϕ : Fin (q + 1) → ℝ)
    (hdet : (yuleWalkerSubMatrix (q + 1) rd).det ≠ 0) :
    (yuleWalkerDiffMatrix (q + 1) rd).mulVec ϕ = yuleWalkerDiffRhs (q + 1) rd ↔
      (fun j : Fin q ↦ ϕ j.succ) =
        (yuleWalkerSubMatrix (q + 1) rd)⁻¹.mulVec
          (fun i : Fin q ↦ rd ((i.1 : ℤ) + 2) - ϕ 0 * rd ((i.1 : ℤ) + 1)) ∧
      ϕ 0 *
          (1 / 2 -
            dotProduct (yuleWalkerTopTail (q + 1) rd)
              ((yuleWalkerSubMatrix (q + 1) rd)⁻¹.mulVec
                (fun i : Fin q ↦ rd ((i.1 : ℤ) + 1)))) =
        rd 1 + 1 / 2 -
          dotProduct (yuleWalkerTopTail (q + 1) rd)
            ((yuleWalkerSubMatrix (q + 1) rd)⁻¹.mulVec
              (fun i : Fin q ↦ rd ((i.1 : ℤ) + 2))) := by
  have hunit : IsUnit (yuleWalkerSubMatrix (q + 1) rd).det := isUnit_iff_ne_zero.mpr hdet
  have hinv : Invertible (yuleWalkerSubMatrix (q + 1) rd) := Matrix.invertibleOfIsUnitDet _ hunit
  set A := yuleWalkerSubMatrix (q + 1) rd
  set c := yuleWalkerTopTail (q + 1) rd
  set r₁ : Fin q → ℝ := fun i ↦ rd ((i.1 : ℤ) + 1)
  set r₂ : Fin q → ℝ := fun i ↦ rd ((i.1 : ℤ) + 2)
  set ϕTail : Fin q → ℝ := fun j ↦ ϕ j.succ
  have hvec_decomp :
      (fun i : Fin q ↦ rd ((i.1 : ℤ) + 2) - ϕ 0 * rd ((i.1 : ℤ) + 1)) = r₂ - ϕ 0 • r₁ := by
    ext i
    simp [r₁, r₂]
  have hdot_expand :
      dotProduct c (A⁻¹.mulVec (r₂ - ϕ 0 • r₁)) =
        dotProduct c (A⁻¹.mulVec r₂) - ϕ 0 * dotProduct c (A⁻¹.mulVec r₁) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  constructor
  · intro heq
    have htail_lhs : A.mulVec ϕTail = r₂ - ϕ 0 • r₁ := by
      ext (i : Fin q)
      have hi := congr_fun heq i.succ
      rw [yuleWalkerDiffMatrix_mulVec_succ_eq q rd ϕ i,
        yuleWalkerDiffRhs_succ rd i.succ (Nat.succ_ne_zero i.1)] at hi
      dsimp only [Fin.val_succ, A, ϕTail, r₁, r₂] at hi ⊢
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast at hi
      ring_nf at hi ⊢
      linarith
    have hsol1 : ϕTail = A⁻¹.mulVec (r₂ - ϕ 0 • r₁) :=
      (Matrix.inv_mulVec_eq_vec htail_lhs.symm).symm
    have h0 := congr_fun heq 0
    rw [yuleWalkerDiffMatrix_mulVec_zero_eq q rd ϕ, yuleWalkerDiffRhs_zero rd 0 rfl] at h0
    change (1 / 2) * ϕ 0 + dotProduct c ϕTail = rd 1 + 1 / 2 at h0
    rw [hsol1, hdot_expand] at h0
    refine ⟨?_, by linarith⟩
    simpa only [hvec_decomp] using hsol1
  · rintro ⟨hsol1, hsol2⟩
    rw [hvec_decomp] at hsol1
    have htail_lhs : A.mulVec ϕTail = r₂ - ϕ 0 • r₁ := by
      rw [hsol1, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
    have h0 : (1 / 2) * ϕ 0 + dotProduct c ϕTail = rd 1 + 1 / 2 := by
      rw [hsol1, hdot_expand]
      linarith
    ext r
    refine Fin.cases ?_ (fun i ↦ ?_) r
    · rw [yuleWalkerDiffMatrix_mulVec_zero_eq q rd ϕ, yuleWalkerDiffRhs_zero rd 0 rfl]
      exact h0
    · rw [yuleWalkerDiffMatrix_mulVec_succ_eq q rd ϕ i,
        yuleWalkerDiffRhs_succ rd i.succ (Nat.succ_ne_zero i.1)]
      have hi := congr_fun htail_lhs i
      dsimp only [Fin.val_succ, A, ϕTail, r₁, r₂] at hi ⊢
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
      push_cast
      ring_nf at hi ⊢
      linarith

/-- Tail Schur-complement equation (``): $(\phi_2, \dots, \phi_p)^\top =
\mathbf{A}^{-1}(\mathbf{r}_2 - \phi_1 \mathbf{r}_1)$. -/
theorem yuleWalker_schur_tail_eq (q : ℕ) (rd : ℤ → ℝ) (ϕ : Fin (q + 1) → ℝ)
    (hdet : (yuleWalkerSubMatrix (q + 1) rd).det ≠ 0)
    (heq : (yuleWalkerDiffMatrix (q + 1) rd).mulVec ϕ = yuleWalkerDiffRhs (q + 1) rd) :
    (fun j : Fin q ↦ ϕ j.succ) =
      (yuleWalkerSubMatrix (q + 1) rd)⁻¹.mulVec
        (fun i : Fin q ↦ rd ((i.1 : ℤ) + 2) - ϕ 0 * rd ((i.1 : ℤ) + 1)) :=
  ((yuleWalkerDiffMatrix_mulVec_iff_schur q rd ϕ hdet).mp heq).1

/-- Repaired scalar Schur-complement equation (``):
$\phi_1 (\frac{1}{2} - \mathbf{c}^\top \mathbf{A}^{-1} \mathbf{r}_1) = \rho_d(1) + \frac{1}{2} -
\mathbf{c}^\top \mathbf{A}^{-1} \mathbf{r}_2$. -/
theorem yuleWalker_schur_head_eq (q : ℕ) (rd : ℤ → ℝ) (ϕ : Fin (q + 1) → ℝ)
    (hdet : (yuleWalkerSubMatrix (q + 1) rd).det ≠ 0)
    (heq : (yuleWalkerDiffMatrix (q + 1) rd).mulVec ϕ = yuleWalkerDiffRhs (q + 1) rd) :
    ϕ 0 *
        (1 / 2 -
          dotProduct (yuleWalkerTopTail (q + 1) rd)
            ((yuleWalkerSubMatrix (q + 1) rd)⁻¹.mulVec
              (fun i : Fin q ↦ rd ((i.1 : ℤ) + 1)))) =
      rd 1 + 1 / 2 -
        dotProduct (yuleWalkerTopTail (q + 1) rd)
          ((yuleWalkerSubMatrix (q + 1) rd)⁻¹.mulVec
            (fun i : Fin q ↦ rd ((i.1 : ℤ) + 2))) :=
  ((yuleWalkerDiffMatrix_mulVec_iff_schur q rd ϕ hdet).mp heq).2

end SchurComplement

/-! ### 5. Repaired Innovation Variance Identity -/

section InnovationVariance

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma covariance_finsetSum_left {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ) (hg : MemLp g 2 μ) :
    cov[∑ i ∈ s, f i, g; μ] = ∑ i ∈ s, cov[f i, g; μ] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      covariance_add_left (hf a (Finset.mem_insert_self a s))
        (memLp_finsetSum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hg,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Derivation of $\gamma_d(1) = \sum_{j=1}^p \phi_j \gamma_d(j - 1) - \sigma^2$ by multiplying
the differenced $\mathrm{AR}(p)$ equation $d_1 = \sum_{j=1}^p \phi_j d_{1 - j} + Z_1 - Z_0$ by
$d_0$ and taking covariances. -/
theorem autocovariance_diffSeries_one_eq_of_arDiff {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ε Z : ℤ → Ω → ℝ} (hε : IsWeaklyStationary ε μ) {p : ℕ} (ϕ : Fin p → ℝ) (σSq : ℝ)
    (hZ1 : MemLp (Z 1) 2 μ) (hZ0 : MemLp (Z 0) 2 μ)
    (hdiff_ar : ∀ ω : Ω,
      diffSeries ε 1 ω =
        (∑ j : Fin p, ϕ j * diffSeries ε ((1 : ℤ) - ((j.1 + 1 : ℕ) : ℤ)) ω) +
          (Z 1 ω - Z 0 ω))
    (horth1 : cov[Z 1, diffSeries ε 0; μ] = 0)
    (horth0 : cov[Z 0, diffSeries ε 0; μ] = σSq) :
    autocovariance (diffSeries ε) μ 1 =
      (∑ j : Fin p, ϕ j * autocovariance (diffSeries ε) μ (j.1 : ℤ)) - σSq := by
  have hd : IsWeaklyStationary (diffSeries ε) μ := isWeaklyStationary_diffSeries hε
  have hd0 : MemLp (diffSeries ε 0) 2 μ := hd.memLp 0
  have hsum_memLp :
      MemLp (∑ j : Fin p, fun ω ↦ ϕ j * diffSeries ε ((1 : ℤ) - ((j.1 + 1 : ℕ) : ℤ)) ω) 2 μ :=
    memLp_finsetSum' Finset.univ fun j _ ↦
      (hd.memLp ((1 : ℤ) - ((j.1 + 1 : ℕ) : ℤ))).const_mul (ϕ j)
  have hfun_eq :
      diffSeries ε 1 =
        (∑ j : Fin p, fun ω ↦ ϕ j * diffSeries ε ((1 : ℤ) - ((j.1 + 1 : ℕ) : ℤ)) ω) +
          (Z 1 - Z 0) := by
    ext ω
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
    exact hdiff_ar ω
  rw [autocovariance_apply, hfun_eq,
    covariance_add_left hsum_memLp (hZ1.sub hZ0) hd0,
    covariance_finsetSum_left Finset.univ
      (fun j _ ↦ (hd.memLp ((1 : ℤ) - ((j.1 + 1 : ℕ) : ℤ))).const_mul (ϕ j)) hd0,
    covariance_sub_left hZ1 hZ0 hd0, horth1, horth0, zero_sub]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covariance_const_mul_left, hd.cov_eq_autocovariance ((1 : ℤ) - ((j.1 + 1 : ℕ) : ℤ)) 0,
    sub_zero]
  have hlag : (1 : ℤ) - ((j.1 + 1 : ℕ) : ℤ) = -(j.1 : ℤ) := by omega
  rw [hlag, hd.autocovariance_neg (j.1 : ℤ)]

/-- Repaired innovation-variance moment identity (``): solving
$\gamma_d(1) = \sum_{j=1}^p \phi_j \gamma_d(j - 1) - \sigma^2$ for $\sigma^2$ yields
$\sigma^2 = \sum_{j=1}^p \phi_j \gamma_d(j - 1) - \gamma_d(1)$. -/
theorem repairedSigmaSq_eq (μ : Measure Ω) (ε : ℤ → Ω → ℝ) {p : ℕ} (ϕ : Fin p → ℝ) (σSq : ℝ)
    (h : autocovariance (diffSeries ε) μ 1 =
      (∑ j : Fin p, ϕ j * autocovariance (diffSeries ε) μ (j.1 : ℤ)) - σSq) :
    σSq = (∑ j : Fin p, ϕ j * autocovariance (diffSeries ε) μ (j.1 : ℤ)) -
      autocovariance (diffSeries ε) μ 1 := by
  linarith

end InnovationVariance

end Papers.arxiv_2102_10669
