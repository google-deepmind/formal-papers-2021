module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Marchioni, Andriy Enttsel, Mauro
   Mangia, Riccardo Rovatti, Gianluca Setti, "Anomaly Detection based on Compressed Data: an
   Information Theoretic Characterization", arXiv:2110.02579 (v3),
   https://arxiv.org/abs/2110.02579. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Classification.RocAuc
public import Papers.arxiv_2110_02579.AsymptoticConcentration
public import Papers.arxiv_2110_02579.Distinguishability
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# Analytical Models, Simplex Sampling, and Detector Metrics for Numerical Examples

This module formalizes the analytical signal models, simplex sampling procedure, covariance
discrepancy metrics, principal component compression (`PCC`), and empirical distinguishability
measure from Section V (``) of Marchioni, Enttsel, Mangia, Rovatti, and Setti
(`arXiv:2110.02579v3`), proved under standard Lean axioms:

1. **Localization index and $\mathrm{AR}(1)$ correlation matrices**: orthogonal conjugation
   invariance of $\mathcal{L}(\Sigma) = \mathrm{tr}(\Sigma^2)/\mathrm{tr}(\Sigma)^2 - 1/n$, sharp
   bounds $0 \le \mathcal{L} \le 1 - 1/n$, white and rank-one characterizations, and Cholesky
   positivity of $\Sigma_{j,k} = \omega^{|j-k|}$.
2. **Onn–Weissman simplex sampling and scaling discrepancy**: exponential pushforward of
   $\mathrm{Unif}([0,1])$ under $-\ln$, standard-simplex law of `unscaledLogSimplex`, repaired law
   `scaledLogSimplex_map_eq_simplexProbMeasure`, and `erratum2_counterexample` for $n \ge 2$.
3. **Discrepancy metrics $\Delta_2$ and $\Delta_\infty$**: exact second moment
   $\mathbb{E}[\Delta_2^2] = (n-1)/(n(n+1))$ and convergence $\Delta_2 \to 0$ in probability.
4. **Principal component compression (`PCC`) and $\psi(\mathrm{AUC})$**: output Gaussian marginals,
   channel distortion, active-subspace trace formulas for $\zeta$ and $\kappa$, matched-distortion
   witness `pcc_can_exceed_rdc_zeta`, and `aucScore` / `empiricalDistinguishability`.

## Main declarations

* `Papers.arxiv_2110_02579.localizationIndex`, `localizationIndex_conj_orthogonal`,
  `localizationIndex_nonneg`, `localizationIndex_eq_zero_iff`, `localizationIndex_le_one_sub_inv`,
  `localizationIndex_diagonal_eq_max_iff`, `ar1CorrMatrix`, `ar1CorrMatrix_posSemidef`,
  `ar1CorrMatrix_posDef`.
* `Papers.arxiv_2110_02579.unitCubeProbMeasure`, `unscaledLogSimplex`, `scaledLogSimplex`,
  `map_neg_log_uniformMeasure_zero_one`, `unscaledLogSimplex_map_eq_dirichletMeasure`,
  `scaledLogSimplex_map_eq_simplexProbMeasure`, `erratum2_counterexample`.
* `Papers.arxiv_2110_02579.frobDiscrepancy`, `maxEntryDiscrepancy`, `expected_frobDiscrepancy_sq`,
  `frobDiscrepancy_tendsto_in_probability`.
* `Papers.arxiv_2110_02579.pccProjMat`, `pccEncoderKernel`, `pcc_normal_marginal`,
  `pcc_anomalous_marginal`, `pcc_channel_distortion`, `pccCovOkHat`, `pccCovKoHat`,
  `pccCovRatioMat`, `pccZetaAgnostic`, `pccKappaAware`, `pccZetaAgnostic_eq_trace`,
  `pccKappaAware_eq_trace`, `pcc_can_exceed_rdc_zeta`, `aucScore`, `aucScore_self`,
  `aucScore_neg`, `aucScore_eq_measureReal_lt_of_ae_ne`, `empiricalDistinguishability`,
  `empiricalDistinguishability_aucScore_self`.

## Source correspondence

* `` (lines 499–525, ``): `localizationIndex`,
  `ar1CorrMatrix`, `unitCubeProbMeasure`, `unscaledLogSimplex`, `scaledLogSimplex`,
  `erratum2_counterexample`, `frobDiscrepancy`, `maxEntryDiscrepancy`.
* `` (lines 531, 612–655): `pccProjMat`, `pccEncoderKernel`,
  `pccZetaAgnostic_eq_trace`, `pccKappaAware_eq_trace`, `pcc_can_exceed_rdc_zeta`, `aucScore`,
  `aucScore_self`, `aucScore_neg`, `aucScore_eq_measureReal_lt_of_ae_ne`,
  `empiricalDistinguishability`, `empiricalDistinguishability_aucScore_self`.

## Formalization Notes

* Section V, lines 510–514 (`arXiv:2110.02579v3`): $\ln \xi_j / \sum_k \ln \xi_k$ sums almost
  surely to $1$ rather than $n$, assigning measure $0$ to $\mathbb{S}^n$ for $n \ge 2$
  (`erratum2_counterexample`); scaling by $n$ (`scaledLogSimplex`) yields `simplexProbMeasure n`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2110_02579

private abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### 1. Signal Localization Index and AR(1) Correlation Matrix -/

section LocalizationAndAR1

/-- Signal localization index $\mathcal{L}(\Sigma) = \mathrm{tr}(\Sigma^2)/\mathrm{tr}(\Sigma)^2 -
1/n$. -/
noncomputable def localizationIndex {n : ℕ} (cov : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (cov * cov).trace / (cov.trace) ^ 2 - 1 / (n : ℝ)

/-- Definitional unfolding of `localizationIndex`. -/
theorem localizationIndex_def {n : ℕ} (cov : Matrix (Fin n) (Fin n) ℝ) :
    localizationIndex cov = (cov * cov).trace / (cov.trace) ^ 2 - 1 / (n : ℝ) := by rfl

/-- Orthogonal conjugation preserves `localizationIndex`. -/
theorem localizationIndex_conj_orthogonal {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (cov : Matrix (Fin n) (Fin n) ℝ) :
    localizationIndex (U.1 * cov * U.1ᵀ) = localizationIndex cov := by
  have horth : U.1ᵀ * U.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp U.2
  have htr : (U.1 * cov * U.1ᵀ).trace = cov.trace := by rw [Matrix.trace_mul_cycle, horth, one_mul]
  have hsq : (U.1 * cov * U.1ᵀ) * (U.1 * cov * U.1ᵀ) = U.1 * (cov * cov) * U.1ᵀ := by
    calc (U.1 * cov * U.1ᵀ) * (U.1 * cov * U.1ᵀ)
        = U.1 * cov * (U.1ᵀ * U.1) * cov * U.1ᵀ := by simp only [Matrix.mul_assoc]
      _ = U.1 * (cov * cov) * U.1ᵀ := by rw [horth, mul_one]; simp only [Matrix.mul_assoc]
  rw [localizationIndex_def, localizationIndex_def, htr, hsq, Matrix.trace_mul_cycle, horth,
    one_mul]

private lemma trace_mul_self_of_isHermitian {n : ℕ} {cov : Matrix (Fin n) (Fin n) ℝ}
    (hcov : cov.IsHermitian) :
    (cov * cov).trace = ∑ j : Fin n, ∑ k : Fin n, (cov j k) ^ 2 := by
  have hsymm : ∀ j k, cov k j = cov j k := fun j k ↦ by
    simpa using congrFun (congrFun hcov.eq j) k
  rw [Matrix.trace]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hsymm j k, sq]

private lemma trace_sq_sub_div_eq_sum_sq {n : ℕ} {cov : Matrix (Fin n) (Fin n) ℝ}
    (hn : 0 < n) (hcov : cov.IsHermitian) :
    (cov * cov).trace - (cov.trace) ^ 2 / (n : ℝ) =
      (∑ j : Fin n, (cov j j - cov.trace / (n : ℝ)) ^ 2) +
        ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, (cov j k) ^ 2 := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsplit : ∑ j : Fin n, ∑ k : Fin n, (cov j k) ^ 2 = (∑ j : Fin n, (cov j j) ^ 2) +
      ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, (cov j k) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦
      (Finset.add_sum_erase Finset.univ (fun k ↦ (cov j k) ^ 2) (Finset.mem_univ j)).symm
  have hdiag : ∑ j : Fin n, (cov j j - cov.trace / (n : ℝ)) ^ 2 =
      (∑ j : Fin n, (cov j j) ^ 2) - (cov.trace) ^ 2 / (n : ℝ) := by
    have hexp : ∀ j : Fin n, (cov j j - cov.trace / (n : ℝ)) ^ 2 =
        (cov j j) ^ 2 - 2 * (cov.trace / (n : ℝ)) * cov j j + (cov.trace / (n : ℝ)) ^ 2 :=
      fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change _ - 2 * _ * cov.trace + _ = _; field_simp [hne]; ring
  rw [trace_mul_self_of_isHermitian hcov, hsplit, hdiag]; ring

/-- For any real symmetric matrix with `0 < n` and nonzero trace, `0 ≤ localizationIndex cov`. -/
theorem localizationIndex_nonneg {n : ℕ} {cov : Matrix (Fin n) (Fin n) ℝ}
    (hn : 0 < n) (hcov : cov.IsHermitian) (htr : cov.trace ≠ 0) :
    0 ≤ localizationIndex cov := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiff : 0 ≤ (cov * cov).trace - (cov.trace) ^ 2 / (n : ℝ) := by
    rw [trace_sq_sub_div_eq_sum_sq hn hcov]
    exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [localizationIndex_def, sub_nonneg, div_le_div_iff₀ hn_pos (sq_pos_of_ne_zero htr)]
  linarith [(div_le_iff₀ hn_pos).mp (sub_nonneg.mp hdiff)]

/-- For a real symmetric matrix with `0 < n` and `cov.trace = n`, `localizationIndex cov = 0` iff
`cov = 1`. -/
theorem localizationIndex_eq_zero_iff {n : ℕ} {cov : Matrix (Fin n) (Fin n) ℝ}
    (hn : 0 < n) (hcov : cov.IsHermitian) (htr : cov.trace = (n : ℝ)) :
    localizationIndex cov = 0 ↔ cov = 1 := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · have htr_sq : (cov * cov).trace - (cov.trace) ^ 2 / (n : ℝ) = 0 := by
      rw [localizationIndex_def, htr, sub_eq_zero] at h0
      have hmul : (cov * cov).trace / (n : ℝ) ^ 2 * (n : ℝ) ^ 2 =
          1 / (n : ℝ) * (n : ℝ) ^ 2 := congrArg (· * (n : ℝ) ^ 2) h0
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hne)] at hmul
      rw [htr, sub_eq_zero, hmul]; field_simp [hne]
    rw [trace_sq_sub_div_eq_sum_sq hn hcov, htr, div_self hne] at htr_sq
    have hs1 : 0 ≤ ∑ j : Fin n, (cov j j - 1) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hs2 : 0 ≤ ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, (cov j k) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hd := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
      (by linarith : ∑ j : Fin n, (cov j j - 1) ^ 2 = 0)
    have ho := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp
      (by linarith : ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, (cov j k) ^ 2 = 0)
    ext j k; by_cases hjk : j = k
    · subst hjk
      simp [Matrix.one_apply_eq, sub_eq_zero.mp (sq_eq_zero_iff.mp (hd j (Finset.mem_univ j)))]
    · have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
        (ho j (Finset.mem_univ j)) k (Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ k⟩)
      simp [Matrix.one_apply_ne hjk, sq_eq_zero_iff.mp hk]
  · subst h1; rw [localizationIndex_def, mul_one, Matrix.trace_one, Fintype.card_fin]
    field_simp [hne]; ring

/-- For any positive semidefinite matrix with nonzero trace (hence `0 < n`),
`localizationIndex cov ≤ 1 - 1 / n`. -/
theorem localizationIndex_le_one_sub_inv {n : ℕ} {cov : Matrix (Fin n) (Fin n) ℝ}
    (hcov : cov.PosSemidef) (htr : cov.trace ≠ 0) :
    localizationIndex cov ≤ 1 - 1 / (n : ℝ) := by
  have hentry : ∀ j k : Fin n, (cov j k) ^ 2 ≤ cov j j * cov k k := fun j k ↦ by
    have hdet := (hcov.submatrix ![j, k]).det_nonneg
    have hsymm : cov k j = cov j k := by simpa using congrFun (congrFun hcov.isHermitian.eq j) k
    rw [Matrix.det_fin_two] at hdet
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hsymm] at hdet
    nlinarith
  have hsum_le : (cov * cov).trace ≤ (cov.trace) ^ 2 := by
    rw [trace_mul_self_of_isHermitian hcov.isHermitian]
    refine (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hentry j k).trans_eq ?_
    change ∑ j : Fin n, ∑ k : Fin n, cov j j * cov k k = (∑ j : Fin n, cov j j) ^ 2
    rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  rw [localizationIndex_def]; linarith [(div_le_one (sq_pos_of_ne_zero htr)).mpr hsum_le]

/-- For nonnegative eigenvalues summing to `n` (`0 < n`), `localizationIndex` of `diagonal lam`
attains `1 - 1 / n` iff `lam = Pi.single j₀ n` for some `j₀`. -/
theorem localizationIndex_diagonal_eq_max_iff {n : ℕ} {lam : Fin n → ℝ}
    (hn : 0 < n) (hlam : ∀ j, 0 ≤ lam j) (hsum : ∑ j, lam j = (n : ℝ)) :
    localizationIndex (Matrix.diagonal lam) = 1 - 1 / (n : ℝ) ↔
      ∃ j₀ : Fin n, lam = Pi.single j₀ (n : ℝ) := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have htr : (Matrix.diagonal lam).trace = (n : ℝ) := by rw [Matrix.trace_diagonal, hsum]
  have htr_sq : (Matrix.diagonal lam * Matrix.diagonal lam).trace = ∑ j : Fin n, (lam j) ^ 2 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    exact Finset.sum_congr rfl fun j _ ↦ (sq (lam j)).symm
  have hsq_exp : (∑ j : Fin n, lam j) ^ 2 = (∑ j : Fin n, (lam j) ^ 2) +
      ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, lam j * lam k := by
    rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, sq]
    exact (Finset.add_sum_erase Finset.univ (fun k ↦ lam j * lam k) (Finset.mem_univ j)).symm
  refine ⟨fun hmax ↦ ?_, fun ⟨j₀, hj₀⟩ ↦ ?_⟩
  · rw [localizationIndex_def, htr, htr_sq] at hmax
    have heq_sq : ∑ j : Fin n, (lam j) ^ 2 = (n : ℝ) ^ 2 :=
      (div_eq_one_iff_eq (pow_ne_zero 2 hne)).mp (by linarith)
    have hoff_zero : ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, lam j * lam k = 0 := by
      rw [hsum, heq_sq] at hsq_exp; linarith
    obtain ⟨j₀, _, hj₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.symm ▸ hne)
    have hoff_j₀ := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hlam j) (hlam k))).mp hoff_zero
      j₀ (Finset.mem_univ j₀)
    have hother : ∀ k : Fin n, k ≠ j₀ → lam k = 0 := fun k hk ↦
      (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun m _ ↦ mul_nonneg (hlam j₀) (hlam m))).mp hoff_j₀ k
        (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩))).resolve_left hj₀_ne
    have hj₀_val : lam j₀ = (n : ℝ) := by
      rw [← hsum, Finset.sum_eq_single j₀ (fun k _ hk ↦ hother k hk) (by simp)]
    refine ⟨j₀, funext fun k ↦ ?_⟩
    by_cases hk : k = j₀
    · subst hk; simp [hj₀_val]
    · simp [Pi.single_eq_of_ne hk, hother k hk]
  · rw [localizationIndex_def, htr, htr_sq, hj₀,
      Finset.sum_eq_single j₀ (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk]) (by simp)]
    simp [div_self (pow_ne_zero 2 hne)]

/-- Toeplitz $\mathrm{AR}(1)$ correlation matrix $\Sigma_{j,k} = \omega^{|j - k|}$ on `Fin n`. -/
noncomputable def ar1CorrMatrix (n : ℕ) (ω : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k : Fin n ↦ ω ^ Int.natAbs ((j : ℤ) - (k : ℤ))

/-- Definitional unfolding of `ar1CorrMatrix`. -/
theorem ar1CorrMatrix_def (n : ℕ) (ω : ℝ) :
    ar1CorrMatrix n ω = Matrix.of fun j k : Fin n ↦ ω ^ Int.natAbs ((j : ℤ) - (k : ℤ)) := by rfl

@[simp, grind =]
theorem ar1CorrMatrix_apply (n : ℕ) (ω : ℝ) (j k : Fin n) :
    ar1CorrMatrix n ω j k = ω ^ Int.natAbs ((j : ℤ) - (k : ℤ)) := by rfl

/-- `ar1CorrMatrix n ω` is real symmetric (`IsHermitian`). -/
theorem ar1CorrMatrix_isHermitian (n : ℕ) (ω : ℝ) : (ar1CorrMatrix n ω).IsHermitian := by
  ext j k; simp only [Matrix.conjTranspose_apply, star_trivial, ar1CorrMatrix_apply]
  rw [← neg_sub (j : ℤ) (k : ℤ), Int.natAbs_neg]

/-- `ar1CorrMatrix n ω` has trace equal to `n`. -/
theorem ar1CorrMatrix_trace (n : ℕ) (ω : ℝ) : (ar1CorrMatrix n ω).trace = (n : ℝ) := by
  simp [Matrix.trace, Matrix.diag_apply]

private noncomputable def ar1Cholesky (n : ℕ) (ω : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦
    if (k : ℕ) = 0 then ω ^ (j : ℕ)
    else if (k : ℕ) ≤ (j : ℕ) then Real.sqrt (1 - ω ^ 2) * ω ^ ((j : ℕ) - (k : ℕ)) else 0

private lemma ar1_geom_telescope (ω : ℝ) (d : ℕ) :
    ∀ K : ℕ, ω ^ (d + 2 * K) + ∑ t ∈ Finset.range K, (1 - ω ^ 2) * ω ^ (d + 2 * t) = ω ^ d
  | 0 => by simp
  | K + 1 => by
      rw [Finset.sum_range_succ, ← add_assoc, add_right_comm (ω ^ (d + 2 * (K + 1)))]
      have hstep : ω ^ (d + 2 * (K + 1)) + (1 - ω ^ 2) * ω ^ (d + 2 * K) = ω ^ (d + 2 * K) := by
        rw [show d + 2 * (K + 1) = (d + 2 * K) + 2 by omega, pow_add]; ring
      rw [hstep, ar1_geom_telescope ω d K]

private lemma ar1Cholesky_mul_transpose_le {n : ℕ} {ω : ℝ} (hω : |ω| ≤ 1)
    {j k : Fin n} (hkj : (k : ℕ) ≤ (j : ℕ)) :
    (ar1Cholesky n ω * (ar1Cholesky n ω)ᵀ) j k = ar1CorrMatrix n ω j k := by
  have h1m : 0 ≤ 1 - ω ^ 2 := by nlinarith [abs_le.mp hω]
  let e : Fin (k.1 + 1) → Fin n := Fin.castLE (Nat.succ_le_of_lt k.2)
  have hzero : ∀ l ∈ (Finset.univ : Finset (Fin n)), l ∉ Finset.univ.image e →
      ar1Cholesky n ω j l * (ar1Cholesky n ω)ᵀ l k = 0 := fun l _ hl ↦ by
    have hgt : k < l := by
      by_contra hle
      exact hl (Finset.mem_image.mpr ⟨⟨l.1, Nat.lt_succ_of_le (not_lt.mp hle)⟩,
        Finset.mem_univ _, Fin.ext rfl⟩)
    have hl0 : (l : ℕ) ≠ 0 := by omega
    simp [ar1Cholesky, Matrix.transpose_apply, hl0, not_le.mpr hgt]
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ _) hzero,
    Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective _ h), Fin.sum_univ_succ]
  let d : ℕ := j.1 - k.1
  have h0 : ar1Cholesky n ω j (e 0) * (ar1Cholesky n ω)ᵀ (e 0) k = ω ^ (d + 2 * k.1) := by
    simp only [ar1Cholesky, Matrix.transpose_apply, Matrix.of_apply, e, Fin.val_castLE,
      Fin.val_zero, ↓reduceIte, ← pow_add]
    congr 1; omega
  have hsucc : ∀ m : Fin k.1, ar1Cholesky n ω j (e m.succ) * (ar1Cholesky n ω)ᵀ (e m.succ) k =
      (1 - ω ^ 2) * ω ^ (d + 2 * (k.1 - 1 - m.1)) := fun m ↦ by
    have hm0 : (e m.succ : ℕ) ≠ 0 := by simp [e]
    have hmk : e m.succ ≤ k := by change m.1 + 1 ≤ k.1; omega
    have hmj : e m.succ ≤ j := le_trans hmk hkj
    simp only [ar1Cholesky, Matrix.transpose_apply, Matrix.of_apply, hm0, Fin.val_fin_le, hmk,
      hmj, ↓reduceIte]
    have hpow : (Real.sqrt (1 - ω ^ 2) * ω ^ (j.1 - (e m.succ : ℕ))) *
        (Real.sqrt (1 - ω ^ 2) * ω ^ (k.1 - (e m.succ : ℕ))) =
        (Real.sqrt (1 - ω ^ 2)) ^ 2 * ω ^ ((j.1 - (m.1 + 1)) + (k.1 - (m.1 + 1))) := by
      simp only [e, Fin.val_castLE, Fin.val_succ]; rw [pow_add]; ring
    rw [hpow, Real.sq_sqrt h1m]; congr 2; omega
  rw [h0, Finset.sum_congr rfl fun m _ ↦ hsucc m, Fin.sum_univ_eq_sum_range
    (fun t ↦ (1 - ω ^ 2) * ω ^ (d + 2 * (k.1 - 1 - t))),
    Finset.sum_range_reflect (fun t ↦ (1 - ω ^ 2) * ω ^ (d + 2 * t)) k.1,
    ar1_geom_telescope ω d k.1, ar1CorrMatrix_apply, show d = Int.natAbs ((j : ℤ) - (k : ℤ)) by
      dsimp only [d]; omega]

private lemma ar1CorrMatrix_eq_cholesky {n : ℕ} {ω : ℝ} (hω : |ω| ≤ 1) :
    ar1CorrMatrix n ω = ar1Cholesky n ω * (ar1Cholesky n ω)ᵀ := by
  ext j k; rcases le_total (k : ℕ) (j : ℕ) with hkj | hjk
  · exact (ar1Cholesky_mul_transpose_le hω hkj).symm
  · have hs1 : ar1CorrMatrix n ω j k = ar1CorrMatrix n ω k j := by
      simpa using congrFun (congrFun (ar1CorrMatrix_isHermitian n ω).eq k) j
    have hs2 : (ar1Cholesky n ω * (ar1Cholesky n ω)ᵀ) j k =
        (ar1Cholesky n ω * (ar1Cholesky n ω)ᵀ) k j := by simp [Matrix.mul_apply, mul_comm]
    rw [hs1, hs2, ar1Cholesky_mul_transpose_le hω hjk]

/-- For `|ω| ≤ 1`, `ar1CorrMatrix n ω` is positive semidefinite. -/
theorem ar1CorrMatrix_posSemidef {n : ℕ} {ω : ℝ} (hω : |ω| ≤ 1) :
    (ar1CorrMatrix n ω).PosSemidef := by
  rw [ar1CorrMatrix_eq_cholesky hω, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose (ar1Cholesky n ω)

/-- For `|ω| < 1`, `ar1CorrMatrix n ω` is strictly positive definite. -/
theorem ar1CorrMatrix_posDef {n : ℕ} {ω : ℝ} (hω : |ω| < 1) :
    (ar1CorrMatrix n ω).PosDef := by
  have h1m : 0 < 1 - ω ^ 2 := by nlinarith [abs_lt.mp hω]
  have hltri : (ar1Cholesky n ω).IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := hij
    have hj0 : (j : ℕ) ≠ 0 := by omega
    simp [ar1Cholesky, hj0, not_le.mpr hij']
  have hdiag_ne : ∀ j : Fin n, (ar1Cholesky n ω).diag j ≠ 0 := fun j ↦ by
    simp only [Matrix.diag_apply, ar1Cholesky, Matrix.of_apply, le_refl, Nat.sub_self, pow_zero,
      mul_one, ↓reduceIte]
    split_ifs with hj0
    · rw [hj0]; norm_num
    · exact (Real.sqrt_pos.mpr h1m).ne'
  have hinj : Function.Injective (ar1Cholesky n ω).vecMul := fun x y hxy ↦ by
    have hmul := congrArg (fun v ↦ (ar1Cholesky n ω)⁻¹.vecMul v) hxy; dsimp only at hmul
    rwa [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hltri.det_ne_zero_iff.mpr hdiag_ne)),
      Matrix.vecMul_one, Matrix.vecMul_one] at hmul
  rw [ar1CorrMatrix_eq_cholesky hω.le, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.PosDef.mul_conjTranspose_self (ar1Cholesky n ω) hinj

end LocalizationAndAR1

/-! ### 2. Onn–Weissman Simplex Sampling and Scaling Discrepancy -/

section SimplexSampling

/-- Product uniform probability measure $\mathrm{Unif}([0, 1])^{\otimes n}$ on `Fin n → ℝ`. -/
noncomputable def unitCubeProbMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1

/-- Definitional unfolding of `unitCubeProbMeasure`. -/
theorem unitCubeProbMeasure_def (n : ℕ) :
    unitCubeProbMeasure n =
      Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1 := by rfl

/-- `unitCubeProbMeasure n` is a probability measure for every `n`. -/
instance isProbabilityMeasure_unitCubeProbMeasure (n : ℕ) :
    IsProbabilityMeasure (unitCubeProbMeasure n) := by
  rw [unitCubeProbMeasure_def]; infer_instance

/-- Unscaled logarithmic simplex mapping $\xi \mapsto (\ln \xi_j / \sum_k \ln \xi_k)_j$. -/
noncomputable def unscaledLogSimplex {n : ℕ} (ξ : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  TauCeti.Probability.dirichletNormalize (fun j ↦ Real.log (ξ j))

/-- Definitional unfolding of `unscaledLogSimplex`. -/
theorem unscaledLogSimplex_def {n : ℕ} (ξ : Fin n → ℝ) :
    unscaledLogSimplex ξ =
      TauCeti.Probability.dirichletNormalize (fun j ↦ Real.log (ξ j)) := by rfl

@[simp, grind =]
theorem unscaledLogSimplex_apply {n : ℕ} (ξ : Fin n → ℝ) (j : Fin n) :
    unscaledLogSimplex ξ j = Real.log (ξ j) / ∑ k, Real.log (ξ k) := by
  rw [unscaledLogSimplex_def, TauCeti.Probability.dirichletNormalize_apply]

/-- $n$-scaled logarithmic simplex mapping $\xi \mapsto n \cdot (\ln \xi_j / \sum_k \ln \xi_k)_j$.
-/
noncomputable def scaledLogSimplex {n : ℕ} (ξ : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  (n : ℝ) • unscaledLogSimplex ξ

/-- Definitional unfolding of `scaledLogSimplex`. -/
theorem scaledLogSimplex_def {n : ℕ} (ξ : Fin n → ℝ) :
    scaledLogSimplex ξ = (n : ℝ) • unscaledLogSimplex ξ := by rfl

@[simp, grind =]
theorem scaledLogSimplex_apply {n : ℕ} (ξ : Fin n → ℝ) (j : Fin n) :
    scaledLogSimplex ξ j = (n : ℝ) * (Real.log (ξ j) / ∑ k, Real.log (ξ k)) := by
  rw [scaledLogSimplex_def, PiLp.smul_apply, smul_eq_mul, unscaledLogSimplex_apply]

private lemma measurable_unscaledLogSimplex {n : ℕ} : Measurable (unscaledLogSimplex (n := n)) :=
  TauCeti.Probability.measurable_dirichletNormalize.comp
    (measurable_pi_iff.mpr fun j ↦ Real.measurable_log.comp (measurable_pi_apply j))

/-- Pushforward of $\mathrm{Unif}([0, 1])$ under $u \mapsto -\ln u$ is $\mathrm{Gamma}(1, 1)$. -/
theorem map_neg_log_uniformMeasure_zero_one :
    (TauCeti.Probability.uniformMeasure 0 1).map (fun u ↦ -Real.log u) =
      ProbabilityTheory.gammaMeasure 1 1 := by
  have hmeas : Measurable (fun u : ℝ ↦ -Real.log u) := Real.measurable_log.neg
  have _ : IsProbabilityMeasure
      ((TauCeti.Probability.uniformMeasure 0 1).map (fun u ↦ -Real.log u)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure 1 1) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  have hexp_eq : ProbabilityTheory.gammaMeasure 1 1 = ProbabilityTheory.expMeasure 1 := by
    rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi,
      TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi]; congr 1
  apply Measure.eq_of_cdf; ext x
  have hcdf_rhs : ProbabilityTheory.cdf (ProbabilityTheory.gammaMeasure 1 1) x =
      if 0 ≤ x then 1 - Real.exp (-x) else 0 := by
    rw [hexp_eq]; simpa only [one_mul] using ProbabilityTheory.cdf_expMeasure_eq zero_lt_one x
  rw [hcdf_rhs, ProbabilityTheory.cdf_eq_real, Measure.real_def,
    Measure.map_apply hmeas measurableSet_Iic, TauCeti.Probability.uniformMeasure_apply]
  simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
  split_ifs with hx
  · have hset : (fun u : ℝ ↦ -Real.log u) ⁻¹' Set.Iic x ∩ Set.Ioc 0 1 =
        Set.Icc (Real.exp (-x)) 1 := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc, Set.mem_Icc]
      refine ⟨fun ⟨hlog, hu0, hu1⟩ ↦ ⟨(Real.le_log_iff_exp_le hu0).mp (by linarith), hu1⟩,
        fun ⟨hexp, hu1⟩ ↦ ?_⟩
      have hu0 : 0 < u := (Real.exp_pos (-x)).trans_le hexp
      exact ⟨by linarith [(Real.le_log_iff_exp_le hu0).mpr hexp], hu0, hu1⟩
    rw [hset, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (by linarith)))]
  · have hset : (fun u : ℝ ↦ -Real.log u) ⁻¹' Set.Iic x ∩ Set.Ioc 0 1 = ∅ := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨hlog, hu0, hu1⟩; linarith [Real.log_nonpos hu0.le hu1]
    rw [hset, measure_empty, ENNReal.toReal_zero]

/-- For `0 < n`, `unscaledLogSimplex` pushes `unitCubeProbMeasure n` forward to
$\mathrm{Dirichlet}(1, \dots, 1)$. -/
theorem unscaledLogSimplex_map_eq_dirichletMeasure {n : ℕ} (hn : 0 < n) :
    (unitCubeProbMeasure n).map unscaledLogSimplex =
      TauCeti.Probability.dirichletMeasure (fun _ : Fin n ↦ (1 : ℝ)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hmeas1 : Measurable (fun u : ℝ ↦ -Real.log u) := Real.measurable_log.neg
  have hg : Measurable (fun ξ : Fin n → ℝ ↦ fun j ↦ -Real.log (ξ j)) :=
    measurable_pi_iff.mpr fun j ↦ hmeas1.comp (measurable_pi_apply j)
  have _ : SigmaFinite ((TauCeti.Probability.uniformMeasure 0 1).map (fun u ↦ -Real.log u)) := by
    rw [map_neg_log_uniformMeasure_zero_one]; infer_instance
  have hpi : (unitCubeProbMeasure n).map (fun ξ : Fin n → ℝ ↦ fun j ↦ -Real.log (ξ j)) =
      Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gammaMeasure 1 1 := by
    rw [unitCubeProbMeasure_def, Measure.pi_map_pi (fun _ ↦ hmeas1.aemeasurable)]
    simp_rw [map_neg_log_uniformMeasure_zero_one]
  have hcomp : TauCeti.Probability.dirichletNormalize ∘
      (fun ξ : Fin n → ℝ ↦ fun j ↦ -Real.log (ξ j)) = unscaledLogSimplex := by
    funext ξ; simp only [Function.comp_apply, unscaledLogSimplex_def]
    rw [show (fun j : Fin n ↦ -Real.log (ξ j)) = fun j ↦ (-1 : ℝ) * Real.log (ξ j) by
      funext j; ring, TauCeti.Probability.dirichletNormalize_const_mul (by norm_num)]
  rw [TauCeti.Probability.dirichletMeasure_of_pos (fun _ : Fin n ↦ zero_lt_one), ← hpi,
    Measure.map_map TauCeti.Probability.measurable_dirichletNormalize hg, hcomp]

/-- Repaired Onn–Weissman sampling law: for `0 < n`, `scaledLogSimplex` pushes
`unitCubeProbMeasure n` forward to `simplexProbMeasure n`. -/
theorem scaledLogSimplex_map_eq_simplexProbMeasure {n : ℕ} (hn : 0 < n) :
    (unitCubeProbMeasure n).map scaledLogSimplex = simplexProbMeasure n := by
  rw [simplexProbMeasure_def, ← unscaledLogSimplex_map_eq_dirichletMeasure hn,
    Measure.map_map (continuous_const_smul (n : ℝ)).measurable measurable_unscaledLogSimplex]; rfl

/-- Discrepancy witness for unscaled logarithmic simplex sampling when `2 ≤ n`. -/
theorem erratum2_counterexample {n : ℕ} (hn : 2 ≤ n) :
    (∀ᵐ ξ ∂unitCubeProbMeasure n,
        (∀ j, 0 < unscaledLogSimplex ξ j) ∧ ∑ j, unscaledLogSimplex ξ j = 1) ∧
      ((unitCubeProbMeasure n).map unscaledLogSimplex)
        {lam | (∀ j, 0 < lam j) ∧ ∑ j, lam j = (n : ℝ)} = 0 ∧
      (simplexProbMeasure n)
        {lam | (∀ j, 0 < lam j) ∧ ∑ j, lam j = (n : ℝ)} = 1 ∧
      (unitCubeProbMeasure n).map unscaledLogSimplex ≠ simplexProbMeasure n := by
  have hn0 : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have hmeas_sum : ∀ c : ℝ,
      MeasurableSet {lam : Vec n | (∀ j, 0 < lam j) ∧ ∑ j, lam j = c} := fun c ↦ by
    have ho : IsOpen {lam : Vec n | ∀ j, 0 < lam j} := by
      rw [show {lam : Vec n | ∀ j, 0 < lam j} = ⋂ j : Fin n, {lam : Vec n | 0 < lam j} by
        ext lam; simp]
      exact isOpen_iInter_of_finite fun j ↦
        isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
    exact ho.measurableSet.inter (isClosed_eq
      (continuous_finsetSum _ fun j _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)
      continuous_const).measurableSet
  have hae_dir : ∀ᵐ lam ∂((unitCubeProbMeasure n).map unscaledLogSimplex),
      (∀ j, 0 < lam j) ∧ ∑ j, lam j = 1 := by
    rw [unscaledLogSimplex_map_eq_dirichletMeasure hn0]
    filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure (a := fun _ : Fin n ↦ (1 : ℝ)),
      TauCeti.Probability.ae_sum_eq_one_dirichletMeasure (a := fun _ : Fin n ↦ (1 : ℝ))]
      with lam hpos hsum using ⟨hpos, hsum⟩
  have hzero_Sn : ((unitCubeProbMeasure n).map unscaledLogSimplex)
      {lam | (∀ j, 0 < lam j) ∧ ∑ j, lam j = (n : ℝ)} = 0 := by
    refine measure_mono_null (fun lam hlam ↦ ?_) (ae_iff.mp hae_dir)
    rintro ⟨_, h1⟩
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [hlam.2.symm.trans h1]
  have hone_Sn : (simplexProbMeasure n) {lam | (∀ j, 0 < lam j) ∧ ∑ j, lam j = (n : ℝ)} = 1 :=
    (prob_compl_eq_zero_iff (hmeas_sum (n : ℝ))).mp (ae_iff.mp (ae_mem_scaledSimplex hn0))
  refine ⟨(ae_map_iff measurable_unscaledLogSimplex.aemeasurable (hmeas_sum 1)).mp hae_dir,
    hzero_Sn, hone_Sn, fun heq ↦ zero_ne_one (by rw [← hzero_Sn, heq, hone_Sn])⟩

end SimplexSampling

/-! ### 3. Matrix Discrepancy Metrics $\Delta_2$ and $\Delta_\infty$ -/

section DiscrepancyMetrics

/-- Normalized Frobenius covariance discrepancy $\Delta_2(\Sigma^{\mathrm{ko}})$. -/
noncomputable def frobDiscrepancy {n : ℕ} (covKo : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / (n : ℝ)) *
    Real.sqrt (∑ j : Fin n, ∑ k : Fin n, (covKo j k - (1 : Matrix (Fin n) (Fin n) ℝ) j k) ^ 2)

/-- Definitional unfolding of `frobDiscrepancy`. -/
theorem frobDiscrepancy_def {n : ℕ} (covKo : Matrix (Fin n) (Fin n) ℝ) :
    frobDiscrepancy covKo = (1 / (n : ℝ)) * Real.sqrt
      (∑ j : Fin n, ∑ k : Fin n, (covKo j k - (1 : Matrix (Fin n) (Fin n) ℝ) j k) ^ 2) := by rfl

/-- Maximum entrywise covariance discrepancy $\Delta_\infty(\Sigma^{\mathrm{ko}})$. -/
noncomputable def maxEntryDiscrepancy {n : ℕ} [NeZero n]
    (covKo : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun p : Fin n × Fin n ↦ |covKo p.1 p.2 - (1 : Matrix (Fin n) (Fin n) ℝ) p.1 p.2|)

/-- Definitional unfolding of `maxEntryDiscrepancy`. -/
theorem maxEntryDiscrepancy_def {n : ℕ} [NeZero n] (covKo : Matrix (Fin n) (Fin n) ℝ) :
    maxEntryDiscrepancy covKo = Finset.univ.sup' Finset.univ_nonempty
      (fun p : Fin n × Fin n ↦ |covKo p.1 p.2 - (1 : Matrix (Fin n) (Fin n) ℝ) p.1 p.2|) := by rfl

private lemma frobDiscrepancy_sq_randomAnomalyCov {n : ℕ}
    (p : Matrix.orthogonalGroup (Fin n) ℝ × Vec n) :
    (frobDiscrepancy (randomAnomalyCov p.1 p.2)) ^ 2 =
      (1 / (n : ℝ) ^ 2) *
        ((randomAnomalyCov p.1 p.2 - 1) * (randomAnomalyCov p.1 p.2 - 1)).trace := by
  have hsymm : (randomAnomalyCov p.1 p.2 - 1).IsHermitian := by
    ext j k
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sub_apply, Matrix.one_apply,
      randomAnomalyCov_apply, eq_comm]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [frobDiscrepancy_def, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), trace_mul_self_of_isHermitian hsymm]
  simp only [Matrix.sub_apply, one_pow, div_pow]

/-- Exact mean-squared Frobenius discrepancy for `1 ≤ n`:
$\mathbb{E}[\Delta_2(\Sigma^{\mathrm{ko}})^2] = \frac{n - 1}{n(n + 1)}$. -/
theorem expected_frobDiscrepancy_sq {n : ℕ} (hn : 1 ≤ n) :
    ∫ p, (frobDiscrepancy (randomAnomalyCov p.1 p.2)) ^ 2 ∂randomAnomalyLaw n =
      ((n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) + 1)) := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [frobDiscrepancy_sq_randomAnomalyCov]
  rw [integral_const_mul, expected_trace_sq_sub_one hn]; field_simp [hne]

private lemma frobDiscrepancy_prob_bound {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    (randomAnomalyLaw m).real {p | ε ≤ frobDiscrepancy (randomAnomalyCov p.1 p.2)} ≤
      1 / (((m : ℝ) + 1) * ε ^ 2) := by
  have : NeZero m := ⟨by omega⟩
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hae : ∀ᵐ p ∂randomAnomalyLaw 1, frobDiscrepancy (randomAnomalyCov p.1 p.2) = 0 := by
      filter_upwards [randomAnomalyCov_trace_ae zero_lt_one] with p htr
      have h1 : randomAnomalyCov p.1 p.2 = 1 := by
        ext j k; rw [Fin.eq_zero j, Fin.eq_zero k]
        rw [Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply, Nat.cast_one] at htr
        rw [htr, Matrix.one_apply_eq]
      rw [frobDiscrepancy_def, h1]; simp
    have hnull : randomAnomalyLaw 1 {p | ε ≤ frobDiscrepancy (randomAnomalyCov p.1 p.2)} = 0 := by
      refine measure_mono_null (fun _ hp ↦ ?_) (ae_iff.mp hae)
      intro h0; change ε ≤ _ at hp; linarith
    rw [Measure.real_def, hnull, ENNReal.toReal_zero]; positivity
  · have hexp := expected_frobDiscrepancy_sq hm
    have hint : Integrable (fun p ↦ (frobDiscrepancy (randomAnomalyCov p.1 p.2)) ^ 2)
        (randomAnomalyLaw m) := by
      by_contra hnot
      have hm_gt : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm2
      linarith [integral_undef hnot, hexp,
        div_pos (sub_pos.mpr hm_gt) (by positivity : 0 < (m : ℝ) * ((m : ℝ) + 1))]
    let Y : Matrix.orthogonalGroup (Fin m) ℝ × Vec m → ℝ :=
      fun p ↦ frobDiscrepancy (randomAnomalyCov p.1 p.2)
    have hsub : {p | ε ≤ Y p} ⊆ {p | ε ^ 2 ≤ (Y p) ^ 2} := fun p (hp : ε ≤ Y p) ↦
      show ε ^ 2 ≤ (Y p) ^ 2 from pow_le_pow_left₀ hε.le hp 2
    have hmono : (randomAnomalyLaw m).real {p | ε ≤ Y p} ≤
        (randomAnomalyLaw m).real {p | ε ^ 2 ≤ (Y p) ^ 2} := by
      rw [Measure.real_def, Measure.real_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun p ↦ sq_nonneg (Y p))
      hint (ε ^ 2)
    have hle_exp : ∫ p, (Y p) ^ 2 ∂randomAnomalyLaw m ≤ 1 / ((m : ℝ) + 1) := by
      change ∫ p, (frobDiscrepancy (randomAnomalyCov p.1 p.2)) ^ 2 ∂randomAnomalyLaw m ≤ _
      rw [hexp]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      rw [div_le_div_iff₀ (mul_pos hm_pos hm1_pos) hm1_pos]; nlinarith
    calc (randomAnomalyLaw m).real {p | ε ≤ Y p}
        ≤ (randomAnomalyLaw m).real {p | ε ^ 2 ≤ (Y p) ^ 2} := hmono
      _ ≤ (∫ p, (Y p) ^ 2 ∂randomAnomalyLaw m) / ε ^ 2 := (le_div_iff₀' hε2).mpr hmarkov
      _ ≤ (1 / ((m : ℝ) + 1)) / ε ^ 2 := div_le_div_of_nonneg_right hle_exp hε2.le
      _ = 1 / (((m : ℝ) + 1) * ε ^ 2) := div_div _ _ _

/-- Convergence in probability $\Delta_2(\Sigma^{\mathrm{ko}}) \to 0$ as $n \to \infty$. -/
theorem frobDiscrepancy_tendsto_in_probability {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n ↦ (randomAnomalyLaw (n + 1)).real
        {p | ε ≤ frobDiscrepancy (randomAnomalyCov p.1 p.2)})
      Filter.atTop (nhds 0) := by
  have hden : Filter.Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) + 1) * ε ^ 2)
      Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop
    exact (h1.atTop_mul_const (sq_pos_of_pos hε)).congr fun n ↦ by push_cast; ring
  exact squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun n ↦ frobDiscrepancy_prob_bound (Nat.le_add_left 1 n) hε)
    (tendsto_const_nhds.div_atTop hden)

end DiscrepancyMetrics

/-! ### 4. Principal Component Compression (`PCC`) and Empirical Distinguishability -/

section PCCAndEmpirical

/-- Coordinate orthogonal projection matrix onto the first `m` principal coordinates of `Fin n`. -/
def pccProjMat (n m : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun j : Fin n ↦ if (j : ℕ) < m then 1 else 0)

/-- Definitional unfolding of `pccProjMat`. -/
theorem pccProjMat_def (n m : ℕ) :
    pccProjMat n m = Matrix.diagonal (fun j : Fin n ↦ if (j : ℕ) < m then 1 else 0) := by rfl

@[simp, grind =]
theorem pccProjMat_apply (n m : ℕ) (i j : Fin n) :
    pccProjMat n m i j = if i = j then (if (i : ℕ) < m then 1 else 0) else 0 := by
  rw [pccProjMat_def, Matrix.diagonal_apply]

/-- Deterministic Markov encoder kernel for Principal Component Compression (`PCC`). -/
noncomputable def pccEncoderKernel (n m : ℕ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  ProbabilityTheory.Kernel.deterministic
    ((pccProjMat n m).toEuclideanLin.toContinuousLinearMap) (by fun_prop)

/-- Definitional unfolding of `pccEncoderKernel`. -/
theorem pccEncoderKernel_def (n m : ℕ) :
    pccEncoderKernel n m = ProbabilityTheory.Kernel.deterministic
      ((pccProjMat n m).toEuclideanLin.toContinuousLinearMap) (by fun_prop) := by rfl

/-- `pccEncoderKernel n m` is a Markov kernel. -/
instance isMarkovKernel_pccEncoderKernel (n m : ℕ) :
    ProbabilityTheory.IsMarkovKernel (pccEncoderKernel n m) := by
  rw [pccEncoderKernel_def]; infer_instance

private lemma isHermitian_pccProjMat (n m : ℕ) : (pccProjMat n m).IsHermitian := by
  rw [pccProjMat_def]; exact Matrix.isHermitian_diagonal_of_self_adjoint _ rfl

/-- Marginal distribution of an anomalous Gaussian source under `pccEncoderKernel n m`. -/
theorem pcc_anomalous_marginal {n : ℕ} (m : ℕ) {covKo : Matrix (Fin n) (Fin n) ℝ}
    (hcovKo : covKo.PosSemidef) :
    (ProbabilityTheory.multivariateGaussian 0 covKo ⊗ₘ pccEncoderKernel n m).snd =
      ProbabilityTheory.multivariateGaussian 0 (pccProjMat n m * covKo * pccProjMat n m) := by
  set P := pccProjMat n m
  set L := P.toEuclideanLin.toContinuousLinearMap
  have hP_herm := isHermitian_pccProjMat n m
  have hpsd_out : (P * covKo * P).PosSemidef := by
    have h := hcovKo.mul_mul_conjTranspose_same P; rwa [hP_herm.eq] at h
  rw [pccEncoderKernel_def, Measure.snd_compProd, Measure.deterministic_comp_eq_map]
  apply Measure.ext_of_charFun; ext t
  rw [charFun_apply, integral_map L.measurable.aemeasurable (by fun_prop)]
  have hsymm : ∀ x : Vec n, ⟪L x, t⟫ = ⟪x, L t⟫ := fun x ↦ by
    simp only [L, LinearMap.coe_toContinuousLinearMap', PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, P, pccProjMat_def, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hsymm]
  change charFun (ProbabilityTheory.multivariateGaussian 0 covKo) (L t) = _
  rw [charFun_multivariateGaussian hcovKo, charFun_multivariateGaussian hpsd_out]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]; congr 1
  have hquad : (L t) ⬝ᵥ covKo *ᵥ (L t) = t ⬝ᵥ (P * covKo * P) *ᵥ t := by
    have hLt : (L t).ofLp = P.mulVec t.ofLp := by
      simpa only [L, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply] using
        Matrix.ofLp_toLpLin (p := 2) (q := 2) P t
    have hPT : Pᵀ = P := by simpa using hP_herm.eq
    change (L t).ofLp ⬝ᵥ covKo *ᵥ (L t).ofLp = t.ofLp ⬝ᵥ (P * covKo * P) *ᵥ t.ofLp
    rw [hLt]; nth_rw 1 [← hPT]
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [show (((L t) ⬝ᵥ covKo *ᵥ (L t) : ℝ) : ℂ) = ((t ⬝ᵥ (P * covKo * P) *ᵥ t : ℝ) : ℂ) by
    exact_mod_cast hquad]

/-- Marginal distribution of a normal Gaussian source under `pccEncoderKernel n m`. -/
theorem pcc_normal_marginal {n : ℕ} (m : ℕ) {lamOk : Fin n → ℝ} (hlam : ∀ j, 0 ≤ lamOk j) :
    (ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal lamOk) ⊗ₘ
        pccEncoderKernel n m).snd =
      ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal lamOk * pccProjMat n m) := by
  rw [pcc_anomalous_marginal m (Matrix.PosSemidef.diagonal hlam)]; congr 1
  rw [pccProjMat_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij; simp only [Matrix.diagonal_apply_eq]; split_ifs <;> ring
  · simp [hij]

/-- Expected squared distortion of `pccEncoderKernel n m` on
$\mathcal{N}(0, \mathrm{diag}(\lambda^{\mathrm{ok}}))$ equals the tail eigenvalue sum
$\sum_{j : m \le j} \lambda_j^{\mathrm{ok}}$. -/
theorem pcc_channel_distortion {n : ℕ} (m : ℕ) {lamOk : Fin n → ℝ} (hlam : ∀ j, 0 ≤ lamOk j) :
    meanSqDistortion
        (ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal lamOk) ⊗ₘ
          pccEncoderKernel n m) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m ≤ (j : ℕ)), lamOk j := by
  set μ := ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal lamOk)
  set L := (pccProjMat n m).toEuclideanLin.toContinuousLinearMap
  have hmem : ∀ j : Fin n, MemLp (fun x : Vec n ↦ x.ofLp j) 2 μ := fun j ↦
    (IsGaussian.memLp_two_id).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) j)
  have hprod_meas : Measurable (fun x : Vec n ↦ (x, L x)) := measurable_id.prodMk L.measurable
  have hmap : μ ⊗ₘ pccEncoderKernel n m = μ.map (fun x ↦ (x, L x)) := by
    ext s hs
    rw [pccEncoderKernel_def, Measure.compProd_apply hs, Measure.map_apply hprod_meas hs,
      ← lintegral_indicator_one (hs.preimage hprod_meas)]
    refine lintegral_congr fun a ↦ ?_
    rw [ProbabilityTheory.Kernel.deterministic_apply,
      Measure.dirac_apply' _ (hs.preimage (show Measurable (Prod.mk a) from
        measurable_const.prodMk measurable_id))]; rfl
  have hpt : ∀ x : Vec n, ‖x - L x‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ m ≤ (j : ℕ)), (x.ofLp j) ^ 2 := fun x ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [L, LinearMap.coe_toContinuousLinearMap', PiLp.sub_apply, pccProjMat_def,
      Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    by_cases hjm : (j : ℕ) < m <;> simp [hjm, Nat.not_le.mpr, Nat.not_lt.mp]
  rw [meanSqDistortion_def, hmap, integral_map hprod_meas.aemeasurable (by fun_prop)]
  dsimp only; simp_rw [hpt]
  rw [integral_finsetSum _ fun j _ ↦ (hmem j).integrable_sq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hvar := variance_eval_multivariateGaussian (μ := 0) (Matrix.PosSemidef.diagonal hlam) j
  rw [Matrix.diagonal_apply_eq, variance_eq_sub (hmem j),
    TauCeti.Probability.integral_eval_multivariateGaussian] at hvar
  simpa using hvar

/-- Active $m$-dimensional normal covariance matrix under `PCC` (`hmn : m ≤ n`). -/
def pccCovOkHat {n m : ℕ} (lamOk : Fin n → ℝ) (hmn : m ≤ n) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun i : Fin m ↦ lamOk (Fin.castLE hmn i))

/-- Definitional unfolding of `pccCovOkHat`. -/
theorem pccCovOkHat_def {n m : ℕ} (lamOk : Fin n → ℝ) (hmn : m ≤ n) :
    pccCovOkHat lamOk hmn = Matrix.diagonal (fun i : Fin m ↦ lamOk (Fin.castLE hmn i)) := by rfl

/-- Active $m$-dimensional anomalous covariance matrix under `PCC` (`hmn : m ≤ n`). -/
def pccCovKoHat {n m : ℕ} (covKo : Matrix (Fin n) (Fin n) ℝ) (hmn : m ≤ n) :
    Matrix (Fin m) (Fin m) ℝ :=
  covKo.submatrix (Fin.castLE hmn) (Fin.castLE hmn)

/-- Definitional unfolding of `pccCovKoHat`. -/
theorem pccCovKoHat_def {n m : ℕ} (covKo : Matrix (Fin n) (Fin n) ℝ) (hmn : m ≤ n) :
    pccCovKoHat covKo hmn = covKo.submatrix (Fin.castLE hmn) (Fin.castLE hmn) := by rfl

/-- `pccCovKoHat` coincides with the leading `m × m` submatrix of `pccProjMat * covKo * pccProjMat`.
-/
theorem pccCovKoHat_eq_submatrix_proj {n m : ℕ} (covKo : Matrix (Fin n) (Fin n) ℝ) (hmn : m ≤ n) :
    pccCovKoHat covKo hmn =
      (pccProjMat n m * covKo * pccProjMat n m).submatrix (Fin.castLE hmn) (Fin.castLE hmn) := by
  ext i j
  simp [pccCovKoHat_def, pccProjMat_def, Matrix.mul_diagonal, Matrix.diagonal_mul, i.isLt, j.isLt]

/-- Active-subspace covariance ratio matrix under `PCC`. -/
noncomputable def pccCovRatioMat {n m : ℕ} (lamOk : Fin n → ℝ)
    (covKo : Matrix (Fin n) (Fin n) ℝ) (hmn : m ≤ n) : Matrix (Fin m) (Fin m) ℝ :=
  (pccCovOkHat lamOk hmn)⁻¹ * pccCovKoHat covKo hmn

/-- Definitional unfolding of `pccCovRatioMat`. -/
theorem pccCovRatioMat_def {n m : ℕ} (lamOk : Fin n → ℝ) (covKo : Matrix (Fin n) (Fin n) ℝ)
    (hmn : m ≤ n) :
    pccCovRatioMat lamOk covKo hmn = (pccCovOkHat lamOk hmn)⁻¹ * pccCovKoHat covKo hmn := by rfl

/-- Anomaly-agnostic distinguishability $\zeta$ on the active $m$-dimensional `PCC` subspace. -/
noncomputable def pccZetaAgnostic {n m : ℕ} (lamOk : Fin n → ℝ)
    (covKo : Matrix (Fin n) (Fin n) ℝ) (hmn : m ≤ n) : ℝ :=
  crossEntropyMeasBits (ProbabilityTheory.multivariateGaussian 0 (pccCovKoHat covKo hmn))
      (ProbabilityTheory.multivariateGaussian 0 (pccCovOkHat lamOk hmn)) -
    crossEntropyMeasBits (ProbabilityTheory.multivariateGaussian 0 (pccCovOkHat lamOk hmn))
      (ProbabilityTheory.multivariateGaussian 0 (pccCovOkHat lamOk hmn))

/-- Definitional unfolding of `pccZetaAgnostic`. -/
theorem pccZetaAgnostic_def {n m : ℕ} (lamOk : Fin n → ℝ) (covKo : Matrix (Fin n) (Fin n) ℝ)
    (hmn : m ≤ n) :
    pccZetaAgnostic lamOk covKo hmn =
      crossEntropyMeasBits (ProbabilityTheory.multivariateGaussian 0 (pccCovKoHat covKo hmn))
          (ProbabilityTheory.multivariateGaussian 0 (pccCovOkHat lamOk hmn)) -
        crossEntropyMeasBits (ProbabilityTheory.multivariateGaussian 0 (pccCovOkHat lamOk hmn))
          (ProbabilityTheory.multivariateGaussian 0 (pccCovOkHat lamOk hmn)) := by rfl

/-- Anomaly-aware distinguishability $\kappa$ on the active $m$-dimensional `PCC` subspace. -/
noncomputable def pccKappaAware {n m : ℕ} (lamOk : Fin n → ℝ)
    (covKo : Matrix (Fin n) (Fin n) ℝ) (hmn : m ≤ n) : ℝ :=
  (InformationTheory.jeffreysDiv
      (ProbabilityTheory.multivariateGaussian 0 (pccCovKoHat covKo hmn))
      (ProbabilityTheory.multivariateGaussian 0 (pccCovOkHat lamOk hmn))).toReal / Real.log 2

/-- Definitional unfolding of `pccKappaAware`. -/
theorem pccKappaAware_def {n m : ℕ} (lamOk : Fin n → ℝ) (covKo : Matrix (Fin n) (Fin n) ℝ)
    (hmn : m ≤ n) :
    pccKappaAware lamOk covKo hmn =
      (InformationTheory.jeffreysDiv
          (ProbabilityTheory.multivariateGaussian 0 (pccCovKoHat covKo hmn))
          (ProbabilityTheory.multivariateGaussian 0 (pccCovOkHat lamOk hmn))).toReal /
        Real.log 2 := by rfl

/-- Closed-form trace formula for `pccZetaAgnostic` on the active $m$-dimensional subspace. -/
theorem pccZetaAgnostic_eq_trace {n m : ℕ} {lamOk : Fin n → ℝ}
    {covKo : Matrix (Fin n) (Fin n) ℝ} {hmn : m ≤ n}
    (hlam : ∀ i : Fin m, 0 < lamOk (Fin.castLE hmn i)) (hKo : (pccCovKoHat covKo hmn).PosDef) :
    pccZetaAgnostic lamOk covKo hmn =
      (1 / (2 * Real.log 2)) * (pccCovRatioMat lamOk covKo hmn - 1).trace := by
  have hOk : (pccCovOkHat lamOk hmn).PosDef := by
    rw [pccCovOkHat_def]; exact Matrix.PosDef.diagonal hlam
  have hinv : (pccCovOkHat lamOk hmn)⁻¹ * pccCovOkHat lamOk hmn = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hOk.det_pos.ne')
  rw [pccZetaAgnostic_def, lemma3_gaussian_crossEntropy_meas hKo hOk,
    lemma3_gaussian_crossEntropy_meas hOk hOk, hinv, pccCovRatioMat_def, Matrix.trace_sub]; ring

/-- Closed-form trace formula for `pccKappaAware` on the active $m$-dimensional subspace. -/
theorem pccKappaAware_eq_trace {n m : ℕ} {lamOk : Fin n → ℝ}
    {covKo : Matrix (Fin n) (Fin n) ℝ} {hmn : m ≤ n}
    (hlam : ∀ i : Fin m, 0 < lamOk (Fin.castLE hmn i)) (hKo : (pccCovKoHat covKo hmn).PosDef) :
    pccKappaAware lamOk covKo hmn =
      (1 / (2 * Real.log 2)) *
        (pccCovRatioMat lamOk covKo hmn + (pccCovRatioMat lamOk covKo hmn)⁻¹ - 2 • 1).trace := by
  have hOk : (pccCovOkHat lamOk hmn).PosDef := by
    rw [pccCovOkHat_def]; exact Matrix.PosDef.diagonal hlam
  have hinv : (pccCovRatioMat lamOk covKo hmn)⁻¹ =
      (pccCovKoHat covKo hmn)⁻¹ * pccCovOkHat lamOk hmn := by
    rw [pccCovRatioMat_def]; refine Matrix.inv_eq_right_inv ?_
    have h1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hKo.det_pos.ne')
    have h2 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hOk.det_pos.ne')
    calc ((pccCovOkHat lamOk hmn)⁻¹ * pccCovKoHat covKo hmn) *
          ((pccCovKoHat covKo hmn)⁻¹ * pccCovOkHat lamOk hmn)
        = (pccCovOkHat lamOk hmn)⁻¹ *
            ((pccCovKoHat covKo hmn * (pccCovKoHat covKo hmn)⁻¹) * pccCovOkHat lamOk hmn) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, Matrix.one_mul, h2]
  have htr2 : ((2 : ℕ) • (1 : Matrix (Fin m) (Fin m) ℝ)).trace = 2 * (m : ℝ) := by
    rw [show (2 : ℕ) • (1 : Matrix (Fin m) (Fin m) ℝ) = (2 : ℝ) • 1 from by
      ext i j; simp [Matrix.one_apply],
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  rw [pccKappaAware_def, InformationTheory.toReal_jeffreysDiv_multivariateGaussian 0 0 hKo hOk,
    sub_self, map_zero, inner_zero_right, add_zero, Fintype.card_fin, Matrix.trace_sub,
    Matrix.trace_add, hinv, pccCovRatioMat_def, htr2]; ring

/-- Matched-distortion two-dimensional witness (`lamOk = ![2, 1]`,
`covKo = Matrix.diagonal ![1 / 2, 3 / 2]`) where single-component `PCC` (`m = 1`, distortion `1`)
strictly exceeds `RDC` (`θ = 1 / 2`, distortion `1`) in `|ζ|`. -/
theorem pcc_can_exceed_rdc_zeta :
    meanSqDistortion (ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal ![2, 1]) ⊗ₘ
        pccEncoderKernel 2 1) = 1 ∧
      meanSqDistortion (ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal ![2, 1]) ⊗ₘ
        rdcEncoderKernel ![2, 1] (1 / 2)) = 1 ∧
      |zetaAgnostic ![2, 1] (Matrix.diagonal ![1 / 2, 3 / 2]) (1 / 2)| <
        |pccZetaAgnostic ![2, 1] (Matrix.diagonal ![1 / 2, 3 / 2]) (by decide : 1 ≤ 2)| := by
  let lamOk : Fin 2 → ℝ := ![2, 1]
  let covKo : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 3 / 2]
  have hlam0 : ∀ j : Fin 2, 0 ≤ lamOk j := fun j ↦ by fin_cases j <;> norm_num [lamOk]
  have hlam_pos : ∀ j : Fin 2, 0 < lamOk j := fun j ↦ by fin_cases j <;> norm_num [lamOk]
  have hko_pd : covKo.PosDef := Matrix.PosDef.diagonal fun j ↦ by fin_cases j <;> norm_num [covKo]
  have hpcc_dist : meanSqDistortion
      (ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal lamOk) ⊗ₘ
        pccEncoderKernel 2 1) = 1 := by
    rw [pcc_channel_distortion 1 hlam0, Finset.sum_filter, Fin.sum_univ_two]; norm_num [lamOk]
  have hrdc_dist : meanSqDistortion
      (ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal lamOk) ⊗ₘ
        rdcEncoderKernel lamOk (1 / 2)) = 1 := by
    rw [(rdc_channel_distortion (by norm_num : (0 : ℝ) ≤ 1 / 2) hlam0).2,
      rwfDistortion_def, Fin.sum_univ_two]; norm_num [lamOk]
  refine ⟨hpcc_dist, hrdc_dist, ?_⟩
  have hmn : 1 ≤ 2 := by decide
  have hpcc_ko_pd : (pccCovKoHat covKo hmn).PosDef := by
    rw [pccCovKoHat_def]; exact hko_pd.submatrix (Fin.castLE_injective hmn)
  have hpcc_val : pccZetaAgnostic lamOk covKo hmn = (1 / (2 * Real.log 2)) * (-3 / 4) := by
    rw [pccZetaAgnostic_eq_trace (fun i ↦ hlam_pos (Fin.castLE hmn i)) hpcc_ko_pd]; congr 1
    have hinv1 : (pccCovOkHat lamOk hmn)⁻¹ = Matrix.diagonal (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) := by
      refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i; fin_cases j
      simp [pccCovOkHat_def, lamOk]
    rw [pccCovRatioMat_def, hinv1, Matrix.trace, Fin.sum_univ_one]
    simp only [Matrix.diag_apply, Matrix.sub_apply, Matrix.diagonal_mul, pccCovKoHat_def,
      Matrix.submatrix_apply, Fin.castLE_zero, Matrix.one_apply_eq, covKo,
      Matrix.diagonal_apply_eq, Matrix.cons_val_zero]; norm_num
  have hrdc_val : zetaAgnostic lamOk covKo (1 / 2) = (1 / (2 * Real.log 2)) * (-5 / 16) := by
    have hlt : ∀ j : Fin 2, (1 / 2 : ℝ) < lamOk j := fun j ↦ by fin_cases j <;> norm_num [lamOk]
    have hdim : activeDim lamOk (1 / 2) = 2 := activeDim_eq_n_of_lt hlt
    have hanti : Antitone lamOk := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [lamOk]
    have hinv_ok : (Matrix.diagonal lamOk)⁻¹ = Matrix.diagonal ![(1 / 2 : ℝ), 1] := by
      refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [lamOk]
    rw [zetaAgnostic_eq_trace (by norm_num : (0 : ℝ) < 1 / 2) hko_pd.posSemidef,
      covRatioMat_eq_activeSubmatrix covKo hlam_pos]; congr 1
    let i0 : Fin (activeDim lamOk (1 / 2)) := ⟨0, by omega⟩
    let i1 : Fin (activeDim lamOk (1 / 2)) := ⟨1, by omega⟩
    have hi0 : activeEmb lamOk (1 / 2) i0 = 0 := Fin.ext (activeEmb_eq_castLE hanti (1 / 2) i0)
    have hi1 : activeEmb lamOk (1 / 2) i1 = 1 := Fin.ext (activeEmb_eq_castLE hanti (1 / 2) i1)
    have hsum2 : ∀ f : Fin (activeDim lamOk (1 / 2)) → ℝ,
        ∑ i : Fin (activeDim lamOk (1 / 2)), f i = f i0 + f i1 := fun f ↦ by
      let e : Fin 2 ≃ Fin (activeDim lamOk (1 / 2)) := finCongr hdim.symm
      rw [← e.sum_comp, Fin.sum_univ_two]; rfl
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Matrix.trace, hsum2]
    simp only [Matrix.diag_apply, activeSubmatrix_apply, hi0, hi1, hinv_ok, covKo,
      rwfSurviveMat_def, rwfTauMat_def, Matrix.add_apply, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply_eq, rwfSurvive_apply, rwfTau_apply, lamOk]
    rw [hdim]; norm_num
  have hpos_c : 0 < 1 / (2 * Real.log 2) := by have := Real.log_pos one_lt_two; positivity
  rw [hrdc_val, hpcc_val, abs_mul, abs_mul, abs_of_pos hpos_c]
  exact mul_lt_mul_of_pos_left (by norm_num : |(-5 / 16 : ℝ)| < |(-3 / 4 : ℝ)|) hpos_c

/-- Area-Under-the-Curve (`AUC`) performance index with Fawcett `1 / 2` tie weight, defined
via `ProbabilityTheory.distributionalAuc (μKo.map score) (μOk.map score)`. -/
noncomputable def aucScore {α : Type*} [MeasurableSpace α]
    (μOk μKo : Measure α) (score : α → ℝ) : ℝ :=
  ProbabilityTheory.distributionalAuc (μKo.map score) (μOk.map score)

/-- Definitional unfolding of `aucScore`. -/
theorem aucScore_def {α : Type*} [MeasurableSpace α]
    (μOk μKo : Measure α) (score : α → ℝ) :
    aucScore μOk μKo score =
      ProbabilityTheory.distributionalAuc (μKo.map score) (μOk.map score) := by rfl

/-- For probability measures `μOk` and `μKo`, `aucScore μOk μKo score` lies in `[0, 1]`. -/
theorem aucScore_mem_Icc {α : Type*} [MeasurableSpace α]
    (μOk μKo : Measure α) [IsProbabilityMeasure μOk] [IsProbabilityMeasure μKo]
    (score : α → ℝ) : aucScore μOk μKo score ∈ Set.Icc 0 1 := by
  rw [aucScore_def]
  exact ProbabilityTheory.distributionalAuc_mem_Icc _ _

/-- When the normal and anomalous distributions coincide (including Dirac collapse at maximum
compression), `aucScore μ μ score = 1 / 2`. -/
theorem aucScore_self {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (score : α → ℝ) :
    aucScore μ μ score = 1 / 2 := by
  rw [aucScore_def]
  exact ProbabilityTheory.distributionalAuc_self _

/-- Negating a measurable score maps `aucScore` to `1 - aucScore` without any tie-freeness
assumption. -/
theorem aucScore_neg {α : Type*} [MeasurableSpace α]
    (μOk μKo : Measure α) [IsProbabilityMeasure μOk] [IsProbabilityMeasure μKo]
    {score : α → ℝ} (hscore : Measurable score) :
    aucScore μOk μKo (fun x ↦ -score x) = 1 - aucScore μOk μKo score := by
  set P₁ := μKo.map score
  set P₀ := μOk.map score
  let negFun : ℝ → ℝ := fun a ↦ -a
  have hneg : Measurable negFun := continuous_neg.measurable
  have hanti : StrictAnti negFun := fun _ _ hab ↦ neg_lt_neg hab
  have hmap₁ : μKo.map (fun x ↦ -score x) = P₁.map negFun :=
    (Measure.map_map hneg hscore).symm
  have hmap₀ : μOk.map (fun x ↦ -score x) = P₀.map negFun :=
    (Measure.map_map hneg hscore).symm
  have hprod : (P₁.map negFun).prod (P₀.map negFun) =
      (P₁.prod P₀).map (Prod.map negFun negFun) :=
    Measure.map_prod_map P₁ P₀ hneg hneg
  rw [aucScore_def, aucScore_def, hmap₁, hmap₀, ProbabilityTheory.distributionalAuc_def,
    ProbabilityTheory.distributionalAuc_def, hprod,
    integral_map (hneg.prodMap hneg).aemeasurable
      ProbabilityTheory.measurable_rocIndicator.aestronglyMeasurable]
  have hpt : (fun p : ℝ × ℝ ↦ ProbabilityTheory.rocIndicator (negFun p.1) (negFun p.2)) =
      fun p ↦ 1 - ProbabilityTheory.rocIndicator p.1 p.2 :=
    funext fun p ↦ ProbabilityTheory.rocIndicator_comp_strictAnti hanti p.1 p.2
  change ∫ p : ℝ × ℝ, ProbabilityTheory.rocIndicator (negFun p.1) (negFun p.2) ∂(P₁.prod P₀) = _
  rw [hpt, integral_sub (integrable_const 1) (ProbabilityTheory.integrable_rocIndicator P₁ P₀),
    integral_const, probReal_univ, one_smul]

/-- When score ties have probability zero, `aucScore` reduces to the strict-inequality
probability `(μOk.prod μKo).real {p | score p.1 < score p.2}`. -/
theorem aucScore_eq_measureReal_lt_of_ae_ne {α : Type*} [MeasurableSpace α]
    (μOk μKo : Measure α) [IsProbabilityMeasure μOk] [IsProbabilityMeasure μKo]
    {score : α → ℝ} (hscore : Measurable score)
    (htie : ∀ᵐ p ∂μOk.prod μKo, score p.1 ≠ score p.2) :
    aucScore μOk μKo score = (μOk.prod μKo).real {p : α × α | score p.1 < score p.2} := by
  set P₁ := μKo.map score
  set P₀ := μOk.map score
  have hprod_swap : P₁.prod P₀ = ((μOk.prod μKo).map Prod.swap).map (Prod.map score score) := by
    rw [Measure.prod_swap, ← Measure.map_prod_map μKo μOk hscore hscore]
  have hprod_comp : P₁.prod P₀ = (μOk.prod μKo).map (fun p ↦ (score p.2, score p.1)) := by
    rw [hprod_swap, Measure.map_map (hscore.prodMap hscore) measurable_swap]
    rfl
  have hlt_meas : MeasurableSet {q : ℝ × ℝ | q.2 < q.1} :=
    measurableSet_lt measurable_snd measurable_fst
  have heq_meas : MeasurableSet {q : ℝ × ℝ | q.2 = q.1} :=
    measurableSet_eq_fun measurable_snd measurable_fst
  have hm_pair : Measurable (fun p : α × α ↦ (score p.2, score p.1)) :=
    (hscore.comp measurable_snd).prodMk (hscore.comp measurable_fst)
  rw [aucScore_def, ProbabilityTheory.distributionalAuc_eq_measureReal_lt_add_half_eq P₁ P₀,
    hprod_comp, Measure.real_def, Measure.map_apply hm_pair hlt_meas,
    Measure.real_def, Measure.map_apply hm_pair heq_meas]
  have hnull : (μOk.prod μKo) ((fun p : α × α ↦ (score p.2, score p.1)) ⁻¹'
      {q : ℝ × ℝ | q.2 = q.1}) = 0 :=
    measure_mono_null (fun _ (hp : score _ = score _) ↦ not_not.mpr hp) (ae_iff.mp htie)
  rw [hnull, ENNReal.toReal_zero, mul_zero, add_zero]
  rfl

/-- Empirical distinguishability index
$\psi(\mathrm{AUC}) = \max\{\mathrm{AUC}, 1 - \mathrm{AUC}\}$. -/
noncomputable def empiricalDistinguishability (auc : ℝ) : ℝ :=
  if 1 / 2 ≤ auc then auc else 1 - auc

/-- Definitional unfolding of `empiricalDistinguishability`. -/
theorem empiricalDistinguishability_def (auc : ℝ) :
    empiricalDistinguishability auc = if 1 / 2 ≤ auc then auc else 1 - auc := by rfl

/-- `empiricalDistinguishability auc` equals `max auc (1 - auc)`. -/
theorem empiricalDistinguishability_eq_max (auc : ℝ) :
    empiricalDistinguishability auc = max auc (1 - auc) := by
  rw [empiricalDistinguishability_def]; split_ifs with h
  · exact (max_eq_left (by linarith)).symm
  · exact (max_eq_right (by linarith)).symm

/-- For `auc ∈ [0, 1]`, `empiricalDistinguishability auc` lies in `[1 / 2, 1]`. -/
theorem empiricalDistinguishability_mem_Icc {auc : ℝ} (h : auc ∈ Set.Icc 0 1) :
    empiricalDistinguishability auc ∈ Set.Icc (1 / 2) 1 := by
  rcases h with ⟨h0, h1⟩; rw [empiricalDistinguishability_def]
  split_ifs with h2 <;> exact ⟨by linarith, by linarith⟩

/-- Score-reversal symmetry $\psi(1 - \mathrm{AUC}) = \psi(\mathrm{AUC})$. -/
theorem empiricalDistinguishability_one_sub (auc : ℝ) :
    empiricalDistinguishability (1 - auc) = empiricalDistinguishability auc := by
  rw [empiricalDistinguishability_eq_max, empiricalDistinguishability_eq_max, sub_sub_cancel,
    max_comm]

/-- `empiricalDistinguishability auc = 1 / 2` iff `auc = 1 / 2` (coin tossing). -/
theorem empiricalDistinguishability_eq_half_iff (auc : ℝ) :
    empiricalDistinguishability auc = 1 / 2 ↔ auc = 1 / 2 := by
  rw [empiricalDistinguishability_def]; split_ifs with h <;> constructor <;> intro heq <;> linarith

/-- Under identical normal and anomalous laws (such as Dirac-collapsed outputs at maximum
distortion), `empiricalDistinguishability (aucScore μ μ score) = 1 / 2`. -/
theorem empiricalDistinguishability_aucScore_self {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (score : α → ℝ) :
    empiricalDistinguishability (aucScore μ μ score) = 1 / 2 := by
  rw [aucScore_self μ score, empiricalDistinguishability_eq_half_iff]

end PCCAndEmpirical

end Papers.arxiv_2110_02579
