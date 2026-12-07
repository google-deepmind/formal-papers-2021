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

public import PaperLib.Analysis.Toeplitz.Basic
public import PaperLib.Statistics.TimeSeries.Autocovariance

import Mathlib.Data.List.Sort
import Mathlib.Order.CompleteLattice.Finset

/-!
# Model Definitions, First-Order Differencing, and Yule–Walker Difference Estimators

This module defines the multiple mean-shift changepoint time series model, first-order difference
operators, empirical sample autocovariance and autocorrelation estimators of the differenced series,
and the Yule–Walker difference matrix and estimators from Sections 2–3 of Gallagher–Killick–Lund–Shi
(`arXiv:2102.10669v2`).

## Main declarations

- `Papers.arxiv_2102_10669.segmentIndex`, `Papers.arxiv_2102_10669.piecewiseMean`,
  `Papers.arxiv_2102_10669.meanShiftProcess`: piecewise-constant segment assignment and
  changepoint-contaminated time series $X_t = \kappa_{s(t)} + \epsilon_t$.
- `Papers.arxiv_2102_10669.diffSeries`, `Papers.arxiv_2102_10669.sampleDiffMean`,
  `Papers.arxiv_2102_10669.sampleDiffCov`, `Papers.arxiv_2102_10669.sampleDiffCorr`,
  `Papers.arxiv_2102_10669.sampleDiffCorrInt`,
  `Papers.arxiv_2102_10669.errorDiffSampleCov`: first-order differencing and sample moment
  estimators.
- `Papers.arxiv_2102_10669.yuleWalkerDiffMatrix`, `Papers.arxiv_2102_10669.yuleWalkerDiffRhs`,
  `Papers.arxiv_2102_10669.yuleWalkerSubMatrix`,
  `Papers.arxiv_2102_10669.yuleWalkerTopTail`,
  `Papers.arxiv_2102_10669.yuleWalkerDiffEstimator`,
  `Papers.arxiv_2102_10669.repairedSigmaSqEstimator`: Yule–Walker difference linear system and
  repaired moment estimators for $\boldsymbol{\phi}$ and $\sigma^2$.
- `Papers.arxiv_2102_10669.chakarAR1Estimator`: Chakar et al. (2017) robust AR(1) estimator.

## Source correspondence

Corresponds to `arxiv_temp.tex` (`arXiv:2102.10669v2`):
- `` (Section 2): `segmentIndex`, `piecewiseMean`, `meanShiftProcess`.
- `` (Section 2): `chakarAR1Estimator`.
- ``, ``, `` (Section 3): `diffSeries`,
  `sampleDiffMean`, `sampleDiffCov`, `sampleDiffCorr`, `sampleDiffCorrInt`, `yuleWalkerDiffMatrix`,
  `yuleWalkerDiffRhs`, `yuleWalkerSubMatrix`, `yuleWalkerTopTail`, `yuleWalkerDiffEstimator`.
- `` (Section 3): `repairedSigmaSqEstimator`, `paperSigmaSqEstimator`.
- `` proof (Section 4): `errorDiffSampleCov`.

## Formalization Notes

- Section 3 (``, lines 245–248) defines the centered numerator over
  $t = 2, \dots, N - h$ but writes the denominator sum over $t = 1, \dots, N$ and sample mean over
  $t = 1, \dots, N - 1$ even though $\{X_t\}_{t=1}^N$ yields $N - 1$ first differences
  $d_2, \dots, d_N$. Here `sampleDiffMean` and `sampleDiffCov` use the observable index range
  $t \in \{2, \dots, N - h\}$ uniformly for all $h \ge 0$ (including $h = 0$), with $N^{-1}$
  normalization matching `\tilde{\gamma}_d(h)` in the proof of ``.
- Section 3 (``, lines 256, 261) subtracts $\gamma_d(0)$ and $\hat{\gamma}_d(0)$
  instead of $\gamma_d(1)$ and $\hat{\gamma}_d(1)$; both `repairedSigmaSqEstimator` and
  `paperSigmaSqEstimator` are recorded here, with the latter refuted in `ErrataCounterexamples`.
-/

public section

open Filter Finset Matrix
open scoped BigOperators

namespace Papers.arxiv_2102_10669

/-! ### 1. Mean-Shift Changepoint Model and First-Order Differencing -/

section ChangepointModel

/-- Segment index `s(t) ∈ {0, ..., m}` induced by `m` changepoint times `τ : Fin m → ℕ`, counting
how many changepoints satisfy `τ i < t`. For strictly increasing `1 < τ 0 < ... < τ (m - 1)`,
`s(t) = 0` on `t ≤ τ 0`, `s(t) = k` on `τ (k - 1) < t ≤ τ k`, and `s(t) = m` on
`τ (m - 1) < t`. -/
def segmentIndex {m : ℕ} (τ : Fin m → ℕ) (t : ℕ) : Fin (m + 1) :=
  ⟨(Finset.univ.filter fun i : Fin m ↦ τ i < t).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

theorem segmentIndex_def {m : ℕ} (τ : Fin m → ℕ) (t : ℕ) :
    (segmentIndex τ t : ℕ) = (Finset.univ.filter fun i : Fin m ↦ τ i < t).card := by
  rfl

@[simp, grind =]
theorem segmentIndex_zero_m (τ : Fin 0 → ℕ) (t : ℕ) : segmentIndex τ t = 0 := by
  ext; simp

theorem segmentIndex_mono {m : ℕ} (τ : Fin m → ℕ) :
    Monotone (fun t ↦ (segmentIndex τ t : ℕ)) := fun a b hab ↦ by
  simp only [segmentIndex_def]
  exact Finset.card_le_card fun i hi ↦ by
    rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, lt_of_lt_of_le hi.2 hab⟩

theorem segmentIndex_eq_zero_of_le {m : ℕ} {τ : Fin m → ℕ} {t : ℕ}
    (hτ : ∀ i : Fin m, t ≤ τ i) : segmentIndex τ t = 0 := by
  ext
  simp only [segmentIndex_def, Fin.val_zero, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  exact fun i _ ↦ not_lt.mpr (hτ i)

theorem segmentIndex_eq_last_of_gt {m : ℕ} {τ : Fin m → ℕ} {t : ℕ}
    (hτ : ∀ i : Fin m, τ i < t) : segmentIndex τ t = Fin.last m := by
  ext
  simp [segmentIndex_def, Finset.filter_true_of_mem (fun i _ ↦ hτ i)]

/-- Piecewise-constant mean sequence `κ_{s(t)}` at discrete time `t : ℕ`. -/
def piecewiseMean {m : ℕ} (τ : Fin m → ℕ) (μSeg : Fin (m + 1) → ℝ) (t : ℕ) : ℝ :=
  μSeg (segmentIndex τ t)

theorem piecewiseMean_def {m : ℕ} (τ : Fin m → ℕ) (μSeg : Fin (m + 1) → ℝ) :
    piecewiseMean τ μSeg = fun t ↦ μSeg (segmentIndex τ t) := by
  rfl

@[simp, grind =]
theorem piecewiseMean_apply {m : ℕ} (τ : Fin m → ℕ) (μSeg : Fin (m + 1) → ℝ) (t : ℕ) :
    piecewiseMean τ μSeg t = μSeg (segmentIndex τ t) := by
  rfl

/-- When `τ` avoids `t`, `segmentIndex τ (t + 1) = segmentIndex τ t`. -/
theorem segmentIndex_succ_eq_self_of_forall_ne {m : ℕ} (τ : Fin m → ℕ) {t : ℕ}
    (ht : ∀ i : Fin m, τ i ≠ t) : segmentIndex τ (t + 1) = segmentIndex τ t := by
  ext
  simp only [segmentIndex_def]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hne := ht i
  omega

/-- At a changepoint jump `t = τ k + 1` for strictly monotone `τ`, `segmentIndex` steps from
`k.castSucc` to `k.succ`. -/
theorem segmentIndex_at_changepoint {m : ℕ} {τ : Fin m → ℕ} (hτ : StrictMono τ) (k : Fin m) :
    segmentIndex τ (τ k) = k.castSucc ∧ segmentIndex τ (τ k + 1) = k.succ := by
  constructor
  · ext
    simp only [segmentIndex_def, Fin.val_castSucc]
    have hset : Finset.univ.filter (fun i : Fin m ↦ τ i < τ k) =
        Finset.univ.filter (fun i : Fin m ↦ i < k) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hτ.lt_iff_lt]
    rw [hset, show Finset.univ.filter (fun i : Fin m ↦ i < k) =
      Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < (k : ℕ)) from rfl]
    refine (Finset.card_bij (fun (i : Fin m) _ ↦ (i : ℕ)) (fun i hi ↦ ?_)
      (fun (i₁ : Fin m) _ (i₂ : Fin m) _ h ↦ Fin.ext h) (fun b hb ↦ ?_)).trans
        (Finset.card_range (k : ℕ))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr hi
    · rw [Finset.mem_range] at hb
      exact ⟨⟨b, lt_trans hb k.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
  · ext
    simp only [segmentIndex_def, Fin.val_succ]
    have hset : Finset.univ.filter (fun i : Fin m ↦ τ i < τ k + 1) =
        Finset.univ.filter (fun i : Fin m ↦ i ≤ k) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff, hτ.le_iff_le]
    rw [hset]
    have hcard : (Finset.univ.filter (fun i : Fin m ↦ i ≤ k)).card =
        (Finset.range (k.1 + 1)).card := by
      refine Finset.card_bij (fun (i : Fin m) _ ↦ (i : ℕ)) (fun i hi ↦ ?_)
        (fun (i₁ : Fin m) _ (i₂ : Fin m) _ h ↦ Fin.ext h) (fun b hb ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hi
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
      · rw [Finset.mem_range, Nat.lt_succ_iff] at hb
        exact ⟨⟨b, lt_of_le_of_lt hb k.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr hb⟩, rfl⟩
    exact hcard.trans (Finset.card_range _)

/-- Mean-shift changepoint series $X_t = \kappa_{s(t)} + \epsilon_t$. -/
def meanShiftProcess {Ω : Type*} {m : ℕ} (τ : Fin m → ℕ) (μSeg : Fin (m + 1) → ℝ)
    (ε : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) : ℝ :=
  piecewiseMean τ μSeg t.toNat + ε t ω

theorem meanShiftProcess_def {Ω : Type*} {m : ℕ} (τ : Fin m → ℕ) (μSeg : Fin (m + 1) → ℝ)
    (ε : ℤ → Ω → ℝ) :
    meanShiftProcess τ μSeg ε = fun t ω ↦ piecewiseMean τ μSeg t.toNat + ε t ω := by
  rfl

@[simp, grind =]
theorem meanShiftProcess_apply {Ω : Type*} {m : ℕ} (τ : Fin m → ℕ) (μSeg : Fin (m + 1) → ℝ)
    (ε : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    meanShiftProcess τ μSeg ε t ω = piecewiseMean τ μSeg t.toNat + ε t ω := by
  rfl

end ChangepointModel

/-! ### 2. First-Order Difference Operator and Empirical Autocovariances -/

section SampleDifferenceEstimators

/-- First-order backward difference operator $d_t = x_t - x_{t-1}$ on $\mathbb{Z}$-indexed
values in an additive group `α`. -/
def diffSeries {α : Type*} [Sub α] (x : ℤ → α) (t : ℤ) : α :=
  x t - x (t - 1)

theorem diffSeries_def {α : Type*} [Sub α] (x : ℤ → α) :
    diffSeries x = fun t ↦ x t - x (t - 1) := by
  rfl

@[simp, grind =]
theorem diffSeries_apply {α : Type*} [Sub α] (x : ℤ → α) (t : ℤ) :
    diffSeries x t = x t - x (t - 1) := by
  rfl

/-- Sample mean $\bar{d} = (N - 1)^{-1} \sum_{t = 2}^N (x_t - x_{t-1})$ of the first differences
of $\{x_t\}_{t=1}^N$. -/
noncomputable def sampleDiffMean (x : ℤ → ℝ) (N : ℕ) : ℝ :=
  ((N : ℝ) - 1)⁻¹ * ∑ t ∈ Finset.Icc (2 : ℤ) (N : ℤ), diffSeries x t

theorem sampleDiffMean_def (x : ℤ → ℝ) (N : ℕ) :
    sampleDiffMean x N =
      ((N : ℝ) - 1)⁻¹ * ∑ t ∈ Finset.Icc (2 : ℤ) (N : ℤ), diffSeries x t := by
  rfl

/-- Exact telescoping formula $\bar{d} = (x_N - x_1) / (N - 1)$ for $N \ge 2$. -/
theorem sampleDiffMean_eq_div (x : ℤ → ℝ) {N : ℕ} (hN : 2 ≤ N) :
    sampleDiffMean x N = (x (N : ℤ) - x 1) / ((N : ℝ) - 1) := by
  have hsum : ∑ t ∈ Finset.Icc (2 : ℤ) (N : ℤ), diffSeries x t = x (N : ℤ) - x 1 := by
    have hrew : ∑ t ∈ Finset.Icc (2 : ℤ) (N : ℤ), diffSeries x t =
        ∑ k ∈ Finset.range (N - 1), (x ((k : ℤ) + 2) - x ((k : ℤ) + 1)) := by
      refine Finset.sum_bij (fun t _ ↦ (t - 2).toNat) ?_ ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_Icc] at ht
        rw [Finset.mem_range]
        omega
      · intro t₁ ht₁ t₂ ht₂ h
        rw [Finset.mem_Icc] at ht₁ ht₂
        omega
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨(k : ℤ) + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t ht
        rw [Finset.mem_Icc] at ht
        simp only [diffSeries_apply]
        congr 2 <;> omega
    rw [hrew]
    have htele := Finset.sum_range_sub (fun k : ℕ ↦ x ((k : ℤ) + 1)) (N - 1)
    have heq : ∑ k ∈ Finset.range (N - 1), (x ((k : ℤ) + 2) - x ((k : ℤ) + 1)) =
        ∑ k ∈ Finset.range (N - 1), (x (((k + 1 : ℕ) : ℤ) + 1) - x ((k : ℤ) + 1)) :=
      Finset.sum_congr rfl fun k _ ↦ by push_cast; ring_nf
    rw [heq, htele]
    have hN1 : ((N - 1 : ℕ) : ℤ) + 1 = (N : ℤ) := by omega
    rw [hN1, Nat.cast_zero, zero_add]
  rw [sampleDiffMean_def, hsum, div_eq_inv_mul]

/-- Centered sample lag-$h$ autocovariance of the differenced series $\{d_t\}_{t=2}^N$:
$\hat{\gamma}_d(h) = N^{-1} \sum_{t=2}^{N-h} (d_t - \bar{d})(d_{t+h} - \bar{d})$. -/
noncomputable def sampleDiffCov (x : ℤ → ℝ) (N h : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (2 : ℤ) ((N : ℤ) - (h : ℤ)),
    (diffSeries x t - sampleDiffMean x N) *
      (diffSeries x (t + (h : ℤ)) - sampleDiffMean x N)

theorem sampleDiffCov_def (x : ℤ → ℝ) (N h : ℕ) :
    sampleDiffCov x N h =
      (N : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (2 : ℤ) ((N : ℤ) - (h : ℤ)),
        (diffSeries x t - sampleDiffMean x N) *
          (diffSeries x (t + (h : ℤ)) - sampleDiffMean x N) := by
  rfl

theorem sampleDiffCov_zero_nonneg (x : ℤ → ℝ) (N : ℕ) : 0 ≤ sampleDiffCov x N 0 := by
  rw [sampleDiffCov_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun t _ ↦ ?_)
  simp only [Nat.cast_zero, add_zero]
  exact mul_self_nonneg _

/-- Sample lag-$h$ autocorrelation $\hat{\rho}_d(h) = \hat{\gamma}_d(h) / \hat{\gamma}_d(0)$. -/
noncomputable def sampleDiffCorr (x : ℤ → ℝ) (N h : ℕ) : ℝ :=
  sampleDiffCov x N h / sampleDiffCov x N 0

theorem sampleDiffCorr_def (x : ℤ → ℝ) (N h : ℕ) :
    sampleDiffCorr x N h = sampleDiffCov x N h / sampleDiffCov x N 0 := by
  rfl

/-- Symmetric $\mathbb{Z}$-indexed sample autocorrelation $\hat{\rho}_d(h)$ with diagonal
normalization $\hat{\rho}_d(0) = 1$. -/
noncomputable def sampleDiffCorrInt (x : ℤ → ℝ) (N : ℕ) (h : ℤ) : ℝ :=
  if h = 0 then 1 else sampleDiffCorr x N h.natAbs

theorem sampleDiffCorrInt_def (x : ℤ → ℝ) (N : ℕ) (h : ℤ) :
    sampleDiffCorrInt x N h = if h = 0 then 1 else sampleDiffCorr x N h.natAbs := by
  rfl

@[simp, grind =]
theorem sampleDiffCorrInt_zero (x : ℤ → ℝ) (N : ℕ) : sampleDiffCorrInt x N 0 = 1 := by
  simp [sampleDiffCorrInt_def]

@[simp, grind =]
theorem sampleDiffCorrInt_neg (x : ℤ → ℝ) (N : ℕ) (h : ℤ) :
    sampleDiffCorrInt x N (-h) = sampleDiffCorrInt x N h := by
  simp [sampleDiffCorrInt_def, Int.natAbs_neg]

/-- Uncentered lag-$h$ sample autocovariance of the true error differences
$\tilde{\gamma}_d(h) = N^{-1} \sum_{t=2}^{N-h} (\epsilon_t - \epsilon_{t-1})(\epsilon_{t+h} -
\epsilon_{t+h-1})$. -/
noncomputable def errorDiffSampleCov (ε : ℤ → ℝ) (N h : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (2 : ℤ) ((N : ℤ) - (h : ℤ)),
    diffSeries ε t * diffSeries ε (t + (h : ℤ))

theorem errorDiffSampleCov_def (ε : ℤ → ℝ) (N h : ℕ) :
    errorDiffSampleCov ε N h =
      (N : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (2 : ℤ) ((N : ℤ) - (h : ℤ)),
        diffSeries ε t * diffSeries ε (t + (h : ℤ)) := by
  rfl

end SampleDifferenceEstimators

/-! ### 3. Yule–Walker Difference Matrix, Estimators, and Benchmark Estimator -/

section YuleWalkerDifference

/-- Yule–Walker difference matrix $\mathbf{M} \in \mathbb{R}^{p \times p}$ determined by a
lag-autocorrelation sequence `rd : ℤ → ℝ`:
row $0$ has entries $\frac{1}{2}$, $-\frac{1}{2}$, $-\bigl(\frac{1}{2} + \sum_{j=1}^{c-1}
\rho_d(j)\bigr)$, and row $r \ge 1$ has Toeplitz entries $\rho_d(r - c)$. -/
noncomputable def yuleWalkerDiffMatrix (p : ℕ) (rd : ℤ → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun (r c : Fin p) ↦
    if r.1 = 0 then
      if c.1 = 0 then (1 / 2 : ℝ)
      else -(1 / 2 + ∑ j ∈ Finset.Icc 1 (c.1 - 1), rd (j : ℤ))
    else rd ((r : ℤ) - (c : ℤ))

theorem yuleWalkerDiffMatrix_def (p : ℕ) (rd : ℤ → ℝ) :
    yuleWalkerDiffMatrix p rd =
      Matrix.of fun (r c : Fin p) ↦
        if r.1 = 0 then
          if c.1 = 0 then (1 / 2 : ℝ)
          else -(1 / 2 + ∑ j ∈ Finset.Icc 1 (c.1 - 1), rd (j : ℤ))
        else rd ((r : ℤ) - (c : ℤ)) := by
  rfl

@[simp, grind =]
theorem yuleWalkerDiffMatrix_zero_zero {p : ℕ} (rd : ℤ → ℝ) (r c : Fin p)
    (hr : r.1 = 0) (hc : c.1 = 0) :
    yuleWalkerDiffMatrix p rd r c = (1 / 2 : ℝ) := by
  rw [yuleWalkerDiffMatrix_def]
  simp [hr, hc]

@[simp, grind =]
theorem yuleWalkerDiffMatrix_zero_succ {p : ℕ} (rd : ℤ → ℝ) (r c : Fin p)
    (hr : r.1 = 0) (hc : c.1 ≠ 0) :
    yuleWalkerDiffMatrix p rd r c = -(1 / 2 + ∑ j ∈ Finset.Icc 1 (c.1 - 1), rd (j : ℤ)) := by
  rw [yuleWalkerDiffMatrix_def]
  simp [hr, hc]

@[simp, grind =]
theorem yuleWalkerDiffMatrix_succ_apply {p : ℕ} (rd : ℤ → ℝ) (r c : Fin p) (hr : r.1 ≠ 0) :
    yuleWalkerDiffMatrix p rd r c = rd ((r : ℤ) - (c : ℤ)) := by
  rw [yuleWalkerDiffMatrix_def]
  simp [hr]

/-- Right-hand side vector $\boldsymbol{\rho}_d = [\rho_d(1) + \frac{1}{2}, \rho_d(2), \dots,
\rho_d(p)]^\top$ of the Yule–Walker difference equations. -/
noncomputable def yuleWalkerDiffRhs (p : ℕ) (rd : ℤ → ℝ) : Fin p → ℝ :=
  fun i ↦ if i.1 = 0 then rd 1 + 1 / 2 else rd ((i.1 : ℤ) + 1)

theorem yuleWalkerDiffRhs_def (p : ℕ) (rd : ℤ → ℝ) :
    yuleWalkerDiffRhs p rd = fun i ↦ if i.1 = 0 then rd 1 + 1 / 2 else rd ((i.1 : ℤ) + 1) := by
  rfl

@[simp, grind =]
theorem yuleWalkerDiffRhs_zero {p : ℕ} (rd : ℤ → ℝ) (i : Fin p) (hi : i.1 = 0) :
    yuleWalkerDiffRhs p rd i = rd 1 + 1 / 2 := by
  rw [yuleWalkerDiffRhs_def]
  simp [hi]

@[simp, grind =]
theorem yuleWalkerDiffRhs_succ {p : ℕ} (rd : ℤ → ℝ) (i : Fin p) (hi : i.1 ≠ 0) :
    yuleWalkerDiffRhs p rd i = rd ((i.1 : ℤ) + 1) := by
  rw [yuleWalkerDiffRhs_def]
  simp [hi]

/-- Lower-right $(p - 1) \times (p - 1)$ Toeplitz submatrix $\mathbf{A}$ of `yuleWalkerDiffMatrix`,
with $(i, j)$ entry $\rho_d(i - j)$. -/
def yuleWalkerSubMatrix (p : ℕ) (rd : ℤ → ℝ) : Matrix (Fin (p - 1)) (Fin (p - 1)) ℝ :=
  Matrix.toeplitz (p - 1) rd

theorem yuleWalkerSubMatrix_def (p : ℕ) (rd : ℤ → ℝ) :
    yuleWalkerSubMatrix p rd = Matrix.toeplitz (p - 1) rd := by
  rfl

@[simp, grind =]
theorem yuleWalkerSubMatrix_apply (p : ℕ) (rd : ℤ → ℝ) (i j : Fin (p - 1)) :
    yuleWalkerSubMatrix p rd i j = rd ((i : ℤ) - (j : ℤ)) := by
  rw [yuleWalkerSubMatrix_def, Matrix.toeplitz_apply]

/-- Vector $\mathbf{c} \in \mathbb{R}^{p-1}$ from row $0$, columns $1, \dots, p - 1$ of
`yuleWalkerDiffMatrix`: $c_j = -\bigl(\frac{1}{2} + \sum_{k=1}^{j} \rho_d(k)\bigr)$. -/
noncomputable def yuleWalkerTopTail (p : ℕ) (rd : ℤ → ℝ) : Fin (p - 1) → ℝ :=
  fun j : Fin (p - 1) ↦ -(1 / 2 + ∑ k ∈ Finset.Icc 1 (j : ℕ), rd (k : ℤ))

theorem yuleWalkerTopTail_def (p : ℕ) (rd : ℤ → ℝ) :
    yuleWalkerTopTail p rd =
      fun j : Fin (p - 1) ↦ -(1 / 2 + ∑ k ∈ Finset.Icc 1 (j : ℕ), rd (k : ℤ)) := by
  rfl

@[simp, grind =]
theorem yuleWalkerTopTail_apply (p : ℕ) (rd : ℤ → ℝ) (j : Fin (p - 1)) :
    yuleWalkerTopTail p rd j = -(1 / 2 + ∑ k ∈ Finset.Icc 1 (j : ℕ), rd (k : ℤ)) := by
  rfl

/-- Yule–Walker difference estimator $\hat{\boldsymbol{\phi}} = \hat{\mathbf{M}}^{-1}
\hat{\boldsymbol{\rho}}_d$. -/
noncomputable def yuleWalkerDiffEstimator (p : ℕ) (x : ℤ → ℝ) (N : ℕ) : Fin p → ℝ :=
  (yuleWalkerDiffMatrix p (sampleDiffCorrInt x N))⁻¹.mulVec
    (yuleWalkerDiffRhs p (sampleDiffCorrInt x N))

theorem yuleWalkerDiffEstimator_def (p : ℕ) (x : ℤ → ℝ) (N : ℕ) :
    yuleWalkerDiffEstimator p x N =
      (yuleWalkerDiffMatrix p (sampleDiffCorrInt x N))⁻¹.mulVec
        (yuleWalkerDiffRhs p (sampleDiffCorrInt x N)) := by
  rfl

/-- Repaired innovation-variance estimator
$\hat{\sigma}^2 = \sum_{j=1}^p \hat{\phi}_j \hat{\gamma}_d(j - 1) - \hat{\gamma}_d(1)$. -/
noncomputable def repairedSigmaSqEstimator (p : ℕ) (x : ℤ → ℝ) (N : ℕ) : ℝ :=
  (∑ j : Fin p, yuleWalkerDiffEstimator p x N j * sampleDiffCov x N j.1) - sampleDiffCov x N 1

theorem repairedSigmaSqEstimator_def (p : ℕ) (x : ℤ → ℝ) (N : ℕ) :
    repairedSigmaSqEstimator p x N =
      (∑ j : Fin p, yuleWalkerDiffEstimator p x N j * sampleDiffCov x N j.1) -
        sampleDiffCov x N 1 := by
  rfl

/-- Literal variance formula written in Section 3 of the source (`-\hat{\gamma}_d(0)` instead of
`-\hat{\gamma}_d(1)`), retained solely for verifying the source erratum counterexample. -/
noncomputable def paperSigmaSqEstimator (p : ℕ) (x : ℤ → ℝ) (N : ℕ) : ℝ :=
  (∑ j : Fin p, yuleWalkerDiffEstimator p x N j * sampleDiffCov x N j.1) - sampleDiffCov x N 0

theorem paperSigmaSqEstimator_def (p : ℕ) (x : ℤ → ℝ) (N : ℕ) :
    paperSigmaSqEstimator p x N =
      (∑ j : Fin p, yuleWalkerDiffEstimator p x N j * sampleDiffCov x N j.1) -
        sampleDiffCov x N 0 := by
  rfl

/-- Finite sample median of a list of real numbers (used in the Chakar et al. robust AR(1)
comparison estimator). -/
noncomputable def realListMedian (l : List ℝ) : ℝ :=
  let s := l.mergeSort (· ≤ ·)
  if h : s.length = 0 then 0
  else
    let m := s.length / 2
    if s.length % 2 = 1 then s[m]'(Nat.div_lt_self (Nat.pos_of_ne_zero h) (by norm_num))
    else (s[m - 1]'(by omega) + s[m]'(Nat.div_lt_self (Nat.pos_of_ne_zero h) (by norm_num))) / 2

/-- Definitional equality for `realListMedian`. -/
theorem realListMedian_def (l : List ℝ) :
    realListMedian l =
      let s := l.mergeSort (· ≤ ·)
      if h : s.length = 0 then 0
      else
        let m := s.length / 2
        if s.length % 2 = 1 then s[m]'(Nat.div_lt_self (Nat.pos_of_ne_zero h) (by norm_num))
        else
          (s[m - 1]'(by omega) +
            s[m]'(Nat.div_lt_self (Nat.pos_of_ne_zero h) (by norm_num))) / 2 := by
  rfl

/-- Chakar et al. (2017) robust AR(1) estimator based on medians of lag-2 and lag-1 absolute
differences. -/
noncomputable def chakarAR1Estimator (x : ℤ → ℝ) (N : ℕ) : ℝ :=
  let m2 := realListMedian ((List.range (N - 2)).map fun t ↦ |x ((t : ℤ) + 3) - x ((t : ℤ) + 1)|)
  let m1 := realListMedian ((List.range (N - 1)).map fun t ↦ |x ((t : ℤ) + 2) - x ((t : ℤ) + 1)|)
  m2 ^ 2 / m1 ^ 2 - 1

theorem chakarAR1Estimator_def (x : ℤ → ℝ) (N : ℕ) :
    chakarAR1Estimator x N =
      (realListMedian
        ((List.range (N - 2)).map fun t ↦ |x ((t : ℤ) + 3) - x ((t : ℤ) + 1)|)) ^ 2 /
        (realListMedian
          ((List.range (N - 1)).map fun t ↦ |x ((t : ℤ) + 2) - x ((t : ℤ) + 1)|)) ^ 2 -
          1 := by
  rfl

end YuleWalkerDifference

end Papers.arxiv_2102_10669
