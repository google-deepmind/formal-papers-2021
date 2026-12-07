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

public import Papers.arxiv_2102_10669.YuleWalkerAlgebra

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Concrete Counterexamples for Source Statement Discrepancies

This module constructs explicit, compiling counterexamples under all standing assumptions of
Gallagher–Killick–Lund–Shi (`arXiv:2102.10669v2`) for the five source statement discrepancies
recorded in `README.md#formalization-notes`:

1. **Schur-complement sign discrepancy (``, lines 214–232)**: on a stationary
   $\mathrm{AR}(2)$ autocorrelation sequence with $\boldsymbol{\phi} = (1/2, 1/4)$, the source's
   $+ \mathbf{c}^\top \mathbf{A}^{-1} \mathbf{r}_i$ equation fails
   (`erratum_sol2_sign_counterexample`), whereas the repaired minus-sign equation holds
   (`yuleWalker_schur_head_eq`).
2. **Innovation-variance lag discrepancy (``, lines 256, 261)**: subtracting
   $\gamma_d(0)$ / $\hat{\gamma}_d(0)$ instead of $\gamma_d(1)$ / $\hat{\gamma}_d(1)$ yields $-2$
   for unit-variance white noise ($\sigma^2 = 1$) and a strictly negative finite-sample estimate on
   $N = 4$ observations (`erratum_varestimate_pop_counterexample`,
   `erratum_varestimate_sample_counterexample`).
3. **Changepoint rate discrepancy (Assumption A.2, line 270)**: $m(N) = \lfloor \sqrt{N} \rfloor$
   satisfies $0 \le m(N) \le \sqrt{N}$ ($m(N) = O(\sqrt{N})$) yet $m(N)/\sqrt{N} \not\to 0$
   (`erratum_assumption_a2_counterexample`).
4. **Theorem 1 Jacobian discrepancy (``, lines 290–300)**: on an $\mathrm{AR}(1)$
   correlation sequence $\rho(h) = (1/2)^{|h|}$, the source's $k \times k$ matrix $\mathbf{B}$
   omits the quotient-rule term $+2\rho_d(h)$ in column $1$ and omits column $k + 1$, disagreeing
   with the true partial derivatives of $\rho_d(h)$ (`erratum_theorem1_jacobian_counterexample`).
5. **Corollary 1 asymptotic covariance discrepancy (``, line 340)**: the source
   formula $\mathbf{M}\mathbf{B}\mathbf{W}\mathbf{M}\mathbf{B}^\top$ uses $\mathbf{M}$ instead of
   $\mathbf{M}^{-1}$ (off by a factor of $16$ even for $p = 1$) and omits the Jacobian $\mathbf{D}$
   from the randomness of $\hat{\mathbf{M}}$ (`erratum_corollary1_p1_counterexample`,
   `erratum_corollary1_p2_jacobian_counterexample`).

## Main declarations

- `Papers.arxiv_2102_10669.erratum_sol2_sign_counterexample`
- `Papers.arxiv_2102_10669.erratum_varestimate_pop_counterexample`,
  `Papers.arxiv_2102_10669.erratum_varestimate_sample_counterexample`
- `Papers.arxiv_2102_10669.erratum_assumption_a2_counterexample`
- `Papers.arxiv_2102_10669.paperTheorem1B`, `Papers.arxiv_2102_10669.repairedTheorem1J`,
  `Papers.arxiv_2102_10669.erratum_theorem1_jacobian_counterexample`
- `Papers.arxiv_2102_10669.erratum_corollary1_p1_counterexample`,
  `Papers.arxiv_2102_10669.erratum_corollary1_p2_jacobian_counterexample`

## Source correspondence

Corresponds to `arxiv_temp.tex` (`arXiv:2102.10669v2`):
- Lines 214–232 (``), lines 256 & 261 (``), line 270
  (Assumption A.2), lines 290–300 (``), line 340 (``).

## Formalization Notes

All five counterexamples in this module document and refute the literal expressions in
`arXiv:2102.10669v2` listed above.
-/

public section

open Filter Finset Matrix
open scoped BigOperators Topology

namespace Papers.arxiv_2102_10669

/-! ### 1. Erratum 1: Schur-Complement Sign Discrepancy (``) -/

section ErratumSol2

/-- Lag-$h$ sequence matching the exact autocorrelations of the first difference
$d_t = \epsilon_t - \epsilon_{t-1}$ of the causal $\mathrm{AR}(2)$ process
$\epsilon_t = \frac{1}{2}\epsilon_{t-1} + \frac{1}{4}\epsilon_{t-2} + Z_t$ at all lags
$|h| \le 2$ entering `` ($\rho_d(0) = 1$, $\rho_d(1) = -3/8$, $\rho_d(2) = 1/16$). -/
noncomputable def ar2DiffCorrSample (h : ℤ) : ℝ :=
  if h = 0 then 1
  else if h.natAbs = 1 then -3 / 8
  else if h.natAbs = 2 then 1 / 16
  else 0

/-- Definitional equality for `ar2DiffCorrSample`. -/
theorem ar2DiffCorrSample_def (h : ℤ) :
    ar2DiffCorrSample h =
      if h = 0 then 1
      else if h.natAbs = 1 then -3 / 8
      else if h.natAbs = 2 then 1 / 16
      else 0 := by
  rfl

/-- Concrete counterexample to `` (lines 214–232): for $p = 2$ ($q = 1$),
$\boldsymbol{\phi} = (1/2, 1/4)^\top$, and $\rho_d$ from `ar2DiffCorrSample`, the Yule–Walker
difference system $\mathbf{M}\boldsymbol{\phi} = \boldsymbol{\rho}_d$ holds with
$\det(\mathbf{A}) = 1 \neq 0$, whereas the source's $+ \mathbf{c}^\top \mathbf{A}^{-1} \mathbf{r}_i$
equation fails strictly (`LHS = 11/32 ≠ 3/32 = RHS`). -/
theorem erratum_sol2_sign_counterexample :
    let ϕ : Fin 2 → ℝ := ![1 / 2, 1 / 4]
    let rd := ar2DiffCorrSample
    (yuleWalkerDiffMatrix 2 rd).mulVec ϕ = yuleWalkerDiffRhs 2 rd ∧
      (yuleWalkerSubMatrix 2 rd).det ≠ 0 ∧
      ϕ 0 *
          (1 / 2 +
            dotProduct (yuleWalkerTopTail 2 rd)
              ((yuleWalkerSubMatrix 2 rd)⁻¹.mulVec
                (fun i : Fin 1 ↦ rd ((i.1 : ℤ) + 1)))) ≠
        rd 1 + 1 / 2 +
          dotProduct (yuleWalkerTopTail 2 rd)
            ((yuleWalkerSubMatrix 2 rd)⁻¹.mulVec
              (fun i : Fin 1 ↦ rd ((i.1 : ℤ) + 2))) := by
  intro ϕ rd
  have hrd0 : rd 0 = 1 := by simp [rd, ar2DiffCorrSample]
  have hrd1 : rd 1 = -3 / 8 := by simp [rd, ar2DiffCorrSample]
  have hrd2 : rd 2 = 1 / 16 := by simp [rd, ar2DiffCorrSample]
  have hM : (yuleWalkerDiffMatrix 2 rd).mulVec ϕ = yuleWalkerDiffRhs 2 rd := by
    ext r
    fin_cases r
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, ϕ]
      rw [yuleWalkerDiffMatrix_zero_zero rd 0 0 rfl rfl,
        yuleWalkerDiffMatrix_zero_succ rd 0 1 rfl (by decide),
        yuleWalkerDiffRhs_zero rd 0 rfl, hrd1]
      have hIcc : Finset.Icc 1 ((1 : Fin 2).1 - 1) = ∅ := by decide
      rw [hIcc, Finset.sum_empty]
      norm_num
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ϕ]
      rw [yuleWalkerDiffMatrix_succ_apply rd ⟨1, by decide⟩ 0 (by decide),
        yuleWalkerDiffMatrix_succ_apply rd ⟨1, by decide⟩ 1 (by decide),
        yuleWalkerDiffRhs_succ rd ⟨1, by decide⟩ (by decide)]
      simp only [Fin.val_zero, Nat.cast_one, CharP.cast_eq_zero, sub_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show (1 : ℤ) - ↑(1 : Fin 2) = 0 by decide,
        show (1 : ℤ) + 1 = 2 by decide, hrd1, hrd0, hrd2]
      norm_num
  have hA_eq : yuleWalkerSubMatrix 2 rd = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [yuleWalkerSubMatrix_apply, hrd0]
  have hdet : (yuleWalkerSubMatrix 2 rd).det ≠ 0 := by
    rw [hA_eq]
    simp
  refine ⟨hM, hdet, ?_⟩
  rw [hA_eq, inv_one, Matrix.one_mulVec, Matrix.one_mulVec, dotProduct, dotProduct,
    Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [yuleWalkerTopTail_apply, Fin.val_zero, Nat.cast_zero, zero_add]
  have hIcc : Finset.Icc 1 0 = ∅ := by decide
  rw [hIcc, Finset.sum_empty, hrd1, hrd2]
  simp only [ϕ, Matrix.cons_val_zero]
  norm_num

end ErratumSol2

/-! ### 2. Erratum 2: Innovation-Variance Lag Discrepancy (``) -/

section ErratumVarEstimate

/-- Population counterexample to `` (line 256): for $p = 1$ with $\phi_1 = 0$
(unit-variance white noise, $\sigma^2 = 1$), $\gamma_d(0) = 2$ and $\gamma_d(1) = -1$. The repaired
formula $\phi_1 \gamma_d(0) - \gamma_d(1)$ equals $1 = \sigma^2$, whereas the source's
$\phi_1 \gamma_d(0) - \gamma_d(0)$ equals $-2 < 0$. -/
theorem erratum_varestimate_pop_counterexample :
    let ϕ : Fin 1 → ℝ := ![0]
    let γd : ℤ → ℝ := fun h ↦ if h = 0 then 2 else if h.natAbs = 1 then -1 else 0
    (∑ j : Fin 1, ϕ j * γd (j.1 : ℤ)) - γd 1 = 1 ∧
      (∑ j : Fin 1, ϕ j * γd (j.1 : ℤ)) - γd 0 = -2 := by
  intro ϕ γd
  simp only [Fin.sum_univ_one, Fin.val_zero, Nat.cast_zero, ϕ, γd]
  norm_num

/-- Concrete 4-point trajectory $x_1 = 0, x_2 = 1, x_3 = -1, x_4 = 0$ used to test
`repairedSigmaSqEstimator` versus `paperSigmaSqEstimator`. -/
def fourPointSample (t : ℤ) : ℝ :=
  if t = 2 then 1 else if t = 3 then -1 else 0

/-- Definitional equality for `fourPointSample`. -/
theorem fourPointSample_def (t : ℤ) :
    fourPointSample t = if t = 2 then 1 else if t = 3 then -1 else 0 := by
  rfl

/-- Finite-sample counterexample to `` (line 261): on `fourPointSample` with
$N = 4$ and $p = 1$, `repairedSigmaSqEstimator 1 fourPointSample 4 > 0` whereas
`paperSigmaSqEstimator 1 fourPointSample 4 < 0`. -/
theorem erratum_varestimate_sample_counterexample :
    0 < repairedSigmaSqEstimator 1 fourPointSample 4 ∧
      paperSigmaSqEstimator 1 fourPointSample 4 < 0 := by
  have hd2 : diffSeries fourPointSample 2 = 1 := by
    norm_num [diffSeries_apply, fourPointSample]
  have hd3 : diffSeries fourPointSample 3 = -2 := by
    norm_num [diffSeries_apply, fourPointSample]
  have hd4 : diffSeries fourPointSample 4 = 1 := by
    norm_num [diffSeries_apply, fourPointSample]
  have hmean : sampleDiffMean fourPointSample 4 = 0 := by
    rw [sampleDiffMean_eq_div fourPointSample (by norm_num)]
    norm_num [fourPointSample]
  have hcov0 : sampleDiffCov fourPointSample 4 0 = 3 / 2 := by
    rw [sampleDiffCov_def, hmean]
    have hIcc : Finset.Icc (2 : ℤ) ((4 : ℕ) - (0 : ℕ)) = {2, 3, 4} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp only [Nat.cast_zero, add_zero, sub_zero, hd2, hd3, hd4]
    norm_num
  have hcov1 : sampleDiffCov fourPointSample 4 1 = -1 := by
    rw [sampleDiffCov_def, hmean]
    have hIcc : Finset.Icc (2 : ℤ) ((4 : ℕ) - (1 : ℕ)) = {2, 3} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [fourPointSample]
  have hcorr1 : sampleDiffCorrInt fourPointSample 4 1 = -2 / 3 := by
    rw [sampleDiffCorrInt_def]
    simp only [one_ne_zero, ↓reduceIte, Int.natAbs_one, sampleDiffCorr_def, hcov1, hcov0]
    norm_num
  have hest0 : yuleWalkerDiffEstimator 1 fourPointSample 4 0 = -1 / 3 := by
    rw [yuleWalkerDiffEstimator_def]
    have hM1 : yuleWalkerDiffMatrix 1 (sampleDiffCorrInt fourPointSample 4) =
        Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := by
      ext i j
      fin_cases i; fin_cases j
      exact yuleWalkerDiffMatrix_zero_zero _ 0 0 rfl rfl
    have hMinv : (yuleWalkerDiffMatrix 1 (sampleDiffCorrInt fourPointSample 4))⁻¹ =
        Matrix.of fun _ _ ↦ (2 : ℝ) := by
      rw [hM1]
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i; fin_cases j
      simp [Matrix.mul_apply]
    rw [hMinv]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      yuleWalkerDiffRhs_zero (p := 1) _ 0 rfl, hcorr1]
    norm_num
  constructor
  · rw [repairedSigmaSqEstimator_def, Fin.sum_univ_one, Fin.val_zero, hest0, hcov0, hcov1]
    norm_num
  · rw [paperSigmaSqEstimator_def, Fin.sum_univ_one, Fin.val_zero, hest0, hcov0]
    norm_num

end ErratumVarEstimate

/-! ### 3. Erratum 3: Assumption A.2 Rate Discrepancy (`m(n) = O(\sqrt{n})` vs `o(\sqrt{n})`) -/

section ErratumAssumptionA2

/-- Counterexample to Assumption A.2 (line 270 vs lines 312–316): the changepoint count sequence
$m(N) = \lfloor \sqrt{N} \rfloor$ satisfies $0 \le m(N) \le \sqrt{N}$ for all $N \ge 1$ (so
$m(N) = O(\sqrt{N})$), yet $\lim_{N \to \infty} m(N)/\sqrt{N} = 1 \neq 0$ (so $m(N) \neq
o(\sqrt{N})$). -/
theorem erratum_assumption_a2_counterexample :
    let m : ℕ → ℕ := fun N ↦ Nat.floor (Real.sqrt (N : ℝ))
    (∀ N : ℕ, 1 ≤ N → (m N : ℝ) ≤ 1 * Real.sqrt (N : ℝ)) ∧
      ¬ Tendsto (fun N : ℕ ↦ (m N : ℝ) / Real.sqrt (N : ℝ)) atTop (nhds 0) := by
  intro m
  refine ⟨fun N _ ↦ ?_, fun htend ↦ ?_⟩
  · rw [one_mul]
    exact Nat.floor_le (Real.sqrt_nonneg _)
  · have hsub : Tendsto (fun k : ℕ ↦ (m ((k + 1) ^ 2) : ℝ) / Real.sqrt (((k + 1) ^ 2 : ℕ) : ℝ))
        atTop (nhds 0) :=
      htend.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0) |>.comp (tendsto_add_atTop_nat 1))
    have hconst : ∀ k : ℕ,
        (m ((k + 1) ^ 2) : ℝ) / Real.sqrt (((k + 1) ^ 2 : ℕ) : ℝ) = 1 := by
      intro k
      have hsq : Real.sqrt (((k + 1) ^ 2 : ℕ) : ℝ) = (k + 1 : ℝ) := by
        push_cast
        exact Real.sqrt_sq (by positivity)
      have hfl : m ((k + 1) ^ 2) = k + 1 := by
        dsimp [m]
        rw [hsq]
        exact_mod_cast Nat.floor_natCast (k + 1)
      rw [hfl, hsq]
      push_cast
      exact div_self (by positivity)
    simp_rw [hconst] at hsub
    exact zero_ne_one (tendsto_nhds_unique hsub tendsto_const_nhds)

end ErratumAssumptionA2

/-! ### 4. Erratum 4: Theorem 1 Delta-Method Jacobian Discrepancy (``) -/

section ErratumTheorem1

/-- Paper's $k \times k$ matrix $\mathbf{B}$ from Theorem 1 (``, lines 294–299):
$B_{h,j} = (-\mathbf{1}_{j=h-1} + 2\mathbf{1}_{j=h} - \mathbf{1}_{j=h+1}) / (2(1 - \rho(1)))$
for $1 \le h, j \le k$. -/
noncomputable def paperTheorem1B (k : ℕ) (ρ1 : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun (h j : Fin k) ↦
    let num : ℝ :=
      (if j.1 + 1 = h.1 then -1 else 0) +
      (if j.1 = h.1 then 2 else 0) +
      (if h.1 + 1 = j.1 then -1 else 0)
    num / (2 * (1 - ρ1))

/-- Definitional equality for `paperTheorem1B`. -/
theorem paperTheorem1B_def (k : ℕ) (ρ1 : ℝ) :
    paperTheorem1B k ρ1 =
      Matrix.of fun (h j : Fin k) ↦
        ((if j.1 + 1 = h.1 then -1 else 0) +
         (if j.1 = h.1 then 2 else 0) +
         (if h.1 + 1 = j.1 then -1 else 0)) / (2 * (1 - ρ1)) := by
  unfold paperTheorem1B; rfl

/-- Entrywise evaluation of `paperTheorem1B`. -/
@[simp, grind =]
theorem paperTheorem1B_apply (k : ℕ) (ρ1 : ℝ) (h j : Fin k) :
    paperTheorem1B k ρ1 h j =
      ((if j.1 + 1 = h.1 then -1 else 0) +
       (if j.1 = h.1 then 2 else 0) +
       (if h.1 + 1 = j.1 then -1 else 0)) / (2 * (1 - ρ1)) := by
  unfold paperTheorem1B; rfl

/-- Repaired $k \times (k + 1)$ Jacobian $\mathbf{J}$ of $(\rho(1), \dots, \rho(k + 1)) \mapsto
(\rho_d(1), \dots, \rho_d(k))$ where $\rho_d(h) = \frac{2\rho(h) - \rho(h-1) - \rho(h+1)}
{2(1 - \rho(1))}$:
$J_{h,j} = (-\mathbf{1}_{j=h-1} + 2\mathbf{1}_{j=h} - \mathbf{1}_{j=h+1} +
2\rho_d(h)\mathbf{1}_{j=1}) / (2(1 - \rho(1)))$ for $1 \le h \le k$, $1 \le j \le k + 1$. -/
noncomputable def repairedTheorem1J (k : ℕ) (ρ : ℕ → ℝ) : Matrix (Fin k) (Fin (k + 1)) ℝ :=
  Matrix.of fun (h : Fin k) (j : Fin (k + 1)) ↦
    let h1 : ℕ := h.1 + 1
    let j1 : ℕ := j.1 + 1
    let ρdh : ℝ := (2 * ρ h1 - ρ (h1 - 1) - ρ (h1 + 1)) / (2 * (1 - ρ 1))
    let num : ℝ :=
      (if j1 = h1 - 1 then -1 else 0) +
      (if j1 = h1 then 2 else 0) +
      (if j1 = h1 + 1 then -1 else 0) +
      (if j1 = 1 then 2 * ρdh else 0)
    num / (2 * (1 - ρ 1))

/-- Definitional equality for `repairedTheorem1J`. -/
theorem repairedTheorem1J_def (k : ℕ) (ρ : ℕ → ℝ) :
    repairedTheorem1J k ρ =
      Matrix.of fun (h : Fin k) (j : Fin (k + 1)) ↦
        ((if j.1 + 1 = h.1 then -1 else 0) +
         (if j.1 = h.1 then 2 else 0) +
         (if j.1 = h.1 + 1 then -1 else 0) +
         (if j.1 = 0 then
           2 * ((2 * ρ (h.1 + 1) - ρ h.1 - ρ (h.1 + 2)) / (2 * (1 - ρ 1))) else 0)) /
          (2 * (1 - ρ 1)) := by
  unfold repairedTheorem1J
  ext h j
  simp only [Matrix.of_apply]
  have h2 : (j.1 + 1 = h.1 + 1) ↔ (j.1 = h.1) := by omega
  have h3 : (j.1 + 1 = h.1 + 1 + 1) ↔ (j.1 = h.1 + 1) := by omega
  have h4 : (j.1 + 1 = 1) ↔ (j.1 = 0) := by omega
  simp only [Nat.add_sub_cancel, h2, h3, h4]

/-- Entrywise evaluation of `repairedTheorem1J`. -/
@[simp, grind =]
theorem repairedTheorem1J_apply (k : ℕ) (ρ : ℕ → ℝ) (h : Fin k) (j : Fin (k + 1)) :
    repairedTheorem1J k ρ h j =
      ((if j.1 + 1 = h.1 then -1 else 0) +
       (if j.1 = h.1 then 2 else 0) +
       (if j.1 = h.1 + 1 then -1 else 0) +
       (if j.1 = 0 then
         2 * ((2 * ρ (h.1 + 1) - ρ h.1 - ρ (h.1 + 2)) / (2 * (1 - ρ 1))) else 0)) /
        (2 * (1 - ρ 1)) := by
  rw [repairedTheorem1J_def]
  rfl

/-- Counterexample to Theorem 1 (``, lines 290–300): for the $\mathrm{AR}(1)$
correlation sequence $\rho(h) = (1/2)^h$ and $k = 2$, $\rho_d(1) = -1/4$ and $\rho_d(2) = -1/8$,
so `paperTheorem1B` disagrees with `repairedTheorem1J` in entry `(0, 0)` and omits column `2`.
Moreover, for unit-variance white noise ($\rho(0) = 1$, $\rho(h) = 0$ for $h \ge 1$) at $k = 1$,
$\mathbf{B}\mathbf{W}_1\mathbf{B}^\top = [1] \ne [1/2] = \mathbf{J}\mathbf{W}_2\mathbf{J}^\top$.
-/
theorem erratum_theorem1_jacobian_counterexample :
    let ρ : ℕ → ℝ := fun h ↦ (1 / 2 : ℝ) ^ h
    let ρwn : ℕ → ℝ := fun h ↦ if h = 0 then 1 else 0
    let Bwn := paperTheorem1B 1 (ρwn 1)
    let Jwn := repairedTheorem1J 1 ρwn
    paperTheorem1B 2 (ρ 1) 0 0 = 2 ∧
      repairedTheorem1J 2 ρ 0 0 = 3 / 2 ∧
      repairedTheorem1J 2 ρ 1 2 = -1 ∧
      (Bwn * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Bwnᵀ) 0 0 = 1 ∧
      (Jwn * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Jwnᵀ) 0 0 = 1 / 2 := by
  intro ρ ρwn Bwn Jwn
  have hρ0 : ρ 0 = 1 := by simp [ρ]
  have hρ1 : ρ 1 = 1 / 2 := by simp [ρ]
  have hρ2 : ρ 2 = 1 / 4 := by norm_num [ρ]
  have hρ3 : ρ 3 = 1 / 8 := by norm_num [ρ]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [paperTheorem1B, Matrix.of_apply, Fin.val_zero, hρ1]
    norm_num
  · simp only [repairedTheorem1J, Matrix.of_apply, Fin.val_zero, zero_add, Nat.sub_self,
      hρ0, hρ1, hρ2]
    norm_num
  · simp only [repairedTheorem1J, Matrix.of_apply, Fin.val_one, Fin.val_two, hρ1, hρ2, hρ3]
    norm_num
  · rw [mul_one]
    simp only [Bwn, paperTheorem1B, ρwn, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Fin.sum_univ_one, Fin.val_zero]
    norm_num
  · rw [Matrix.mul_one]
    simp only [Jwn, repairedTheorem1J, ρwn, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Fin.isValue]
    norm_num

end ErratumTheorem1

/-! ### 5. Erratum 5: Corollary 1 Asymptotic Covariance Discrepancy (``) -/

section ErratumCorollary1

/-- Counterexample to Corollary 1 (``, line 340) for $p = 1$: when $\phi_1 = 0$
(white noise, $\rho_d(1) = -1/2$), $\mathbf{M} = [1/2]$ so $\mathbf{M}^{-1} = [2]$. Even for a
$1 \times 1$ unit factor $\mathbf{B}_0 = [1]$, the paper's
$\mathbf{M}\mathbf{B}_0\mathbf{B}_0^\top\mathbf{M}^\top = [1/4]$ differs by a factor of $16$
from $\mathbf{M}^{-1}\mathbf{B}_0\mathbf{B}_0^\top(\mathbf{M}^{-1})^\top = [4]$. -/
theorem erratum_corollary1_p1_counterexample :
    let rd : ℤ → ℝ := fun h ↦ if h = 0 then 1 else if h.natAbs = 1 then -1 / 2 else 0
    let M := yuleWalkerDiffMatrix 1 rd
    let B₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    (M * B₀) * (M * B₀)ᵀ ≠ (M⁻¹ * B₀) * (M⁻¹ * B₀)ᵀ := by
  intro rd M B₀
  have hM : M = Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    exact yuleWalkerDiffMatrix_zero_zero rd 0 0 rfl rfl
  have hMinv : M⁻¹ = Matrix.of fun _ _ ↦ (2 : ℝ) := by
    rw [hM]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
  intro heq
  have h00 := congrFun (congrFun heq 0) 0
  rw [hMinv, hM] at h00
  simp only [B₀, mul_one, Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_one,
    Matrix.of_apply] at h00
  norm_num at h00

/-- Counterexample to Corollary 1 (``, line 340) for $p = 2$: because row $1$
of $\mathbf{M}(\mathbf{r}_d)$ contains $\rho_d(1)$, differentiating the residual
$g(\mathbf{r}_d) = \boldsymbol{\rho}_d(\mathbf{r}_d) - \mathbf{M}(\mathbf{r}_d)\boldsymbol{\phi}$
with respect to $\mathbf{r}_d = (\rho_d(1), \rho_d(2))$ gives the exact linear Jacobian
$\mathbf{D} = \begin{pmatrix} 1 & 0 \\ -\phi_1 & 1 \end{pmatrix} \neq \mathbf{I}_2$
whenever $\phi_1 \neq 0$ (and $\mathbf{D}_{0,0} = 1 + \phi_3$ enters for $p \ge 3$). -/
theorem erratum_corollary1_p2_jacobian_counterexample :
    let ϕ : Fin 2 → ℝ := ![1 / 2, 1 / 4]
    let extRd : (Fin 2 → ℝ) → ℤ → ℝ := fun r h ↦
      if h = 0 then 1 else if h.natAbs = 1 then r 0 else if h.natAbs = 2 then r 1 else 0
    let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun r ↦
      yuleWalkerDiffRhs 2 (extRd r) - (yuleWalkerDiffMatrix 2 (extRd r)).mulVec ϕ
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-ϕ 0, 1]]
    (∀ r r₀ : Fin 2 → ℝ, g r - g r₀ = D.mulVec (r - r₀)) ∧
      D ≠ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro ϕ extRd g D
  refine ⟨fun r r₀ ↦ ?_, fun heq ↦ ?_⟩
  · ext i
    fin_cases i
    · dsimp only [g, D]
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta,
        yuleWalkerDiffRhs_zero (p := 2) _ 0 rfl,
        yuleWalkerDiffMatrix_zero_zero (p := 2) _ 0 0 rfl rfl,
        yuleWalkerDiffMatrix_zero_succ (p := 2) _ 0 1 rfl (by decide),
        Fin.val_one, Nat.sub_self, Finset.Icc_eq_empty_of_lt (by decide : 0 < 1),
        Finset.sum_empty, add_zero, extRd, one_ne_zero, ↓reduceIte, Int.natAbs_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    · dsimp only [g, D]
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.mk_one,
        yuleWalkerDiffRhs_succ (p := 2) _ 1 (by decide),
        yuleWalkerDiffMatrix_succ_apply (p := 2) _ 1 0 (by decide),
        yuleWalkerDiffMatrix_succ_apply (p := 2) _ 1 1 (by decide),
        Fin.val_zero, Fin.val_one, Nat.cast_one, CharP.cast_eq_zero, sub_zero,
        show (1 : ℤ) + 1 = 2 by decide, show (1 : ℤ) - 1 = 0 by decide,
        extRd, OfNat.ofNat_ne_zero, one_ne_zero, ↓reduceIte, Int.natAbs_one,
        show (2 : ℤ).natAbs = 2 by decide, show (2 : ℕ) ≠ 1 by decide,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ϕ]
      ring
  · have h10 := congrFun (congrFun heq 1) 0
    simp only [D, ϕ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h10
    norm_num at h10

end ErratumCorollary1

end Papers.arxiv_2102_10669
