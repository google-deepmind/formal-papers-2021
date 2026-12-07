module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinpeng Li, Gaofeng Zong, "On the necessary
   and sufficient conditions for Peng's law of large numbers under sublinear expectations",
   arXiv:2106.00902, https://arxiv.org/abs/2106.00902. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00902.CanonicalTruncMean

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Martingale-Difference Chebyshev Bound and Truncated Second-Moment Layer-Cake Estimate

This module formalizes the martingale-difference decomposition, Chebyshev tail bound, truncation
mismatch union bound, and layer-cake Cesàro estimate used in the proof of Theorem 3.1
(equation `(3.1)`) of Li and Zong (`arXiv:2106.00902`).

## Main declarations

* `Papers.arxiv_2106_00902.truncMartingaleDiff`,
  `Papers.arxiv_2106_00902.truncMartingaleDiff_def`,
  `Papers.arxiv_2106_00902.truncMartingaleDiff_apply`: truncated martingale-difference sequence
  `D_{n,i} := truncRV n (X_i) - E_P[truncRV n (X_i) | ℱ_i]`.
* `Papers.arxiv_2106_00902.continuous_canonicalPartialSum`: continuity of `canonicalPartialSum n`.
* `Papers.arxiv_2106_00902.measureReal_abs_sum_truncMartingaleDiff_div_ge_le`:
  Chebyshev tail bound for the normalized sum of truncated martingale differences.
* `Papers.arxiv_2106_00902.measureReal_canonicalPartialSum_ne_trunc_le`: union bound
  `P(S_n ≠ T_n) ≤ n * V(|X_0| ≥ n)`.
* `Papers.arxiv_2106_00902.tendsto_div_mul_upperExpectation_truncRV_sq`: vanishing of
  `(1 / n) * 𝔼^𝓟[truncRV n (X_0)^2]` as `n → ∞` under `n * V(|X_0| ≥ n) → 0`.

## Source correspondence

Reference: `main.tex` (Section 3, lines 446–480).

* Theorem 3.1 (eq. `(3.1)`): `truncMartingaleDiff`,
  `measureReal_abs_sum_truncMartingaleDiff_div_ge_le`,
  `measureReal_canonicalPartialSum_ne_trunc_le`, `tendsto_div_mul_upperExpectation_truncRV_sq`.

## Formalization Notes

None.
-/

public section

open Finset Function MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2106_00902

/-! ### 1. Truncated Martingale Differences and Continuity of Partial Sums -/

section MartingaleChebyshevAndLayercake

/-- Martingale difference `D_{n,i}(ω) := truncRV n (ω i) - E_P[truncRV n (X_i) | ℱ_i](ω)`. -/
noncomputable def truncMartingaleDiff (P : Measure CanonicalSpace) (n i : ℕ)
    (ω : CanonicalSpace) : ℝ :=
  truncRV n (canonicalRV i ω) -
    MeasureTheory.condExp (canonicalFiltration i) P (fun ω' ↦ truncRV n (canonicalRV i ω')) ω

/-- Function-level unfolding of `truncMartingaleDiff P n i`. -/
theorem truncMartingaleDiff_def (P : Measure CanonicalSpace) (n i : ℕ) :
    truncMartingaleDiff P n i = fun ω ↦
      truncRV n (canonicalRV i ω) -
        MeasureTheory.condExp (canonicalFiltration i) P
          (fun ω' ↦ truncRV n (canonicalRV i ω')) ω := by
  rfl

/-- Pointwise evaluation of `truncMartingaleDiff P n i ω`. -/
@[simp, grind =] theorem truncMartingaleDiff_apply (P : Measure CanonicalSpace) (n i : ℕ)
    (ω : CanonicalSpace) :
    truncMartingaleDiff P n i ω =
      truncRV n (canonicalRV i ω) -
        MeasureTheory.condExp (canonicalFiltration i) P
          (fun ω' ↦ truncRV n (canonicalRV i ω')) ω := by
  rfl

/-- Continuity of the canonical partial sum `canonicalPartialSum n : CanonicalSpace → ℝ`. -/
theorem continuous_canonicalPartialSum (n : ℕ) :
    Continuous (canonicalPartialSum n) := by
  induction n with
  | zero =>
    have h0 : canonicalPartialSum 0 = fun _ : CanonicalSpace ↦ (0 : ℝ) := by
      ext ω; simp [canonicalPartialSum_eq_sum_canonicalRV]
    rw [h0]
    exact continuous_const
  | succ m ih =>
    have hs : canonicalPartialSum (m + 1) =
        fun ω : CanonicalSpace ↦ canonicalPartialSum m ω + ω m := by
      ext ω; simp [canonicalPartialSum_eq_sum_canonicalRV, canonicalRV_apply]
    rw [hs]
    exact ih.add (continuous_apply m)

private lemma integrable_finset_sum_fn {ι : Type*} (s : Finset ι) {f : ι → CanonicalSpace → ℝ}
    {P : Measure CanonicalSpace} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fn {ι : Type*} (s : Finset ι) {f : ι → CanonicalSpace → ℝ}
    {P : Measure CanonicalSpace} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [h1, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fn s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma measurable_truncRV_canonicalRV (n i : ℕ) :
    Measurable (fun ω : CanonicalSpace ↦ truncRV n (canonicalRV i ω)) :=
  (measurable_truncRV n).comp (measurable_canonicalRV i)

private lemma measurable_truncRV_canonicalRV_filtration (n i : ℕ) :
    Measurable[canonicalFiltration (i + 1)]
      (fun ω : CanonicalSpace ↦ truncRV n (canonicalRV i ω)) :=
  (measurable_truncRV n).comp (measurable_canonicalRV_canonicalFiltration i)

private lemma integrable_truncRV_canonicalRV (P : Measure CanonicalSpace) [IsProbabilityMeasure P]
    (n i : ℕ) :
    Integrable (fun ω : CanonicalSpace ↦ truncRV n (canonicalRV i ω)) P :=
  Integrable.of_bound (measurable_truncRV_canonicalRV n i).aestronglyMeasurable (n : ℝ)
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_truncRV_le n (canonicalRV i ω))

private lemma ae_abs_condExp_truncRV_le (P : Measure CanonicalSpace)
    (n i : ℕ) :
    ∀ᵐ ω ∂P, |MeasureTheory.condExp (canonicalFiltration i) P
      (fun ω' ↦ truncRV n (canonicalRV i ω')) ω| ≤ (n : ℝ) := by
  have hbdd : ∀ᵐ ω ∂P, |truncRV n (canonicalRV i ω)| ≤ (n : ℝ) :=
    Filter.Eventually.of_forall fun ω ↦ abs_truncRV_le n (canonicalRV i ω)
  exact MeasureTheory.ae_bdd_abs_condExp_of_ae_bdd_abs (m := canonicalFiltration i) hbdd

private lemma integrable_truncMartingaleDiff (P : Measure CanonicalSpace) [IsProbabilityMeasure P]
    (n i : ℕ) :
    Integrable (truncMartingaleDiff P n i) P :=
  (integrable_truncRV_canonicalRV P n i).sub integrable_condExp

private lemma ae_abs_truncMartingaleDiff_le (P : Measure CanonicalSpace)
    (n i : ℕ) :
    ∀ᵐ ω ∂P, |truncMartingaleDiff P n i ω| ≤ 2 * (n : ℝ) := by
  filter_upwards [ae_abs_condExp_truncRV_le P n i] with ω hω
  dsimp only [truncMartingaleDiff]
  have h1 := abs_truncRV_le n (canonicalRV i ω)
  calc |truncRV n (canonicalRV i ω) -
        MeasureTheory.condExp (canonicalFiltration i) P (fun ω' ↦ truncRV n (canonicalRV i ω')) ω|
    _ ≤ |truncRV n (canonicalRV i ω)| +
          |MeasureTheory.condExp (canonicalFiltration i) P
            (fun ω' ↦ truncRV n (canonicalRV i ω')) ω| := abs_sub _ _
    _ ≤ (n : ℝ) + (n : ℝ) := add_le_add h1 hω
    _ = 2 * (n : ℝ) := by ring

private lemma stronglyMeasurable_truncMartingaleDiff_of_lt
    (P : Measure CanonicalSpace) (n : ℕ) {i j : ℕ} (hij : i < j) :
    StronglyMeasurable[canonicalFiltration j] (truncMartingaleDiff P n i) := by
  have hm1 : StronglyMeasurable[canonicalFiltration j]
      (fun ω : CanonicalSpace ↦ truncRV n (canonicalRV i ω)) :=
    ((measurable_truncRV_canonicalRV_filtration n i).mono
      (canonicalFiltration_mono (Nat.succ_le_of_lt hij)) le_rfl).stronglyMeasurable
  have hm2 : StronglyMeasurable[canonicalFiltration j]
      (MeasureTheory.condExp (canonicalFiltration i) P (fun ω' ↦ truncRV n (canonicalRV i ω'))) :=
    stronglyMeasurable_condExp.mono (canonicalFiltration_mono hij.le)
  exact hm1.sub hm2

private lemma integrable_truncMartingaleDiff_mul
    (P : Measure CanonicalSpace) [IsProbabilityMeasure P] (n i j : ℕ) :
    Integrable (fun ω ↦ truncMartingaleDiff P n i ω * truncMartingaleDiff P n j ω) P := by
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ truncMartingaleDiff P n i ω * truncMartingaleDiff P n j ω) P :=
    (integrable_truncMartingaleDiff P n i).aestronglyMeasurable.mul
      (integrable_truncMartingaleDiff P n j).aestronglyMeasurable
  refine Integrable.of_bound hmeas ((2 * (n : ℝ)) * (2 * (n : ℝ))) ?_
  filter_upwards [ae_abs_truncMartingaleDiff_le P n i, ae_abs_truncMartingaleDiff_le P n j]
    with ω hi hj
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul hi hj (abs_nonneg _) (by positivity)

/-- Martingale difference orthogonality: for `i < j`, `E_P[D_{n,i} D_{n,j}] = 0`. -/
private lemma integral_truncMartingaleDiff_mul_eq_zero
    (P : Measure CanonicalSpace) [IsProbabilityMeasure P] (n : ℕ) {i j : ℕ} (hij : i < j) :
    ∫ ω, truncMartingaleDiff P n i ω * truncMartingaleDiff P n j ω ∂P = 0 := by
  let D_i := truncMartingaleDiff P n i
  let X_j : CanonicalSpace → ℝ := fun ω ↦ truncRV n (canonicalRV j ω)
  let M_j : CanonicalSpace → ℝ := MeasureTheory.condExp (canonicalFiltration j) P X_j
  have hD_meas : StronglyMeasurable[canonicalFiltration j] D_i :=
    stronglyMeasurable_truncMartingaleDiff_of_lt P n hij
  have hDX_int : Integrable (fun ω ↦ D_i ω * X_j ω) P := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ D_i ω * X_j ω) P :=
      (integrable_truncMartingaleDiff P n i).aestronglyMeasurable.mul
        (integrable_truncRV_canonicalRV P n j).aestronglyMeasurable
    refine Integrable.of_bound hmeas ((2 * (n : ℝ)) * (n : ℝ)) ?_
    filter_upwards [ae_abs_truncMartingaleDiff_le P n i] with ω hi
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hi (abs_truncRV_le n (canonicalRV j ω)) (abs_nonneg _) (by positivity)
  have hDM_int : Integrable (fun ω ↦ D_i ω * M_j ω) P := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ D_i ω * M_j ω) P :=
      (integrable_truncMartingaleDiff P n i).aestronglyMeasurable.mul
        integrable_condExp.aestronglyMeasurable
    refine Integrable.of_bound hmeas ((2 * (n : ℝ)) * (n : ℝ)) ?_
    filter_upwards [ae_abs_truncMartingaleDiff_le P n i, ae_abs_condExp_truncRV_le P n j]
      with ω hi hj
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hi hj (abs_nonneg _) (by positivity)
  have hpull : MeasureTheory.condExp (canonicalFiltration j) P (fun ω ↦ D_i ω * X_j ω) =ᵐ[P]
      fun ω ↦ D_i ω * M_j ω :=
    condExp_mul_of_stronglyMeasurable_left hD_meas hDX_int (integrable_truncRV_canonicalRV P n j)
  have hint_eq : ∫ ω, D_i ω * X_j ω ∂P = ∫ ω, D_i ω * M_j ω ∂P := by
    rw [← integral_condExp (canonicalFiltration_le j)]
    exact integral_congr_ae hpull
  have hsplit : (fun ω ↦ D_i ω * truncMartingaleDiff P n j ω) =
      fun ω ↦ D_i ω * X_j ω - D_i ω * M_j ω := by
    ext ω; dsimp only [truncMartingaleDiff, X_j, M_j]; ring
  rw [hsplit, integral_sub hDX_int hDM_int, hint_eq, sub_self]

/-- Conditional variance contraction: `E_P[D_{n,i}^2] ≤ E_P[truncRV n (X_i)^2]`. -/
private lemma integral_truncMartingaleDiff_sq_le
    (P : Measure CanonicalSpace) [IsProbabilityMeasure P] (n i : ℕ) :
    ∫ ω, (truncMartingaleDiff P n i ω) ^ 2 ∂P ≤
      ∫ ω, (truncRV n (canonicalRV i ω)) ^ 2 ∂P := by
  let X_i : CanonicalSpace → ℝ := fun ω ↦ truncRV n (canonicalRV i ω)
  let M_i : CanonicalSpace → ℝ := MeasureTheory.condExp (canonicalFiltration i) P X_i
  have hM_meas : StronglyMeasurable[canonicalFiltration i] M_i := stronglyMeasurable_condExp
  have hX2_int : Integrable (fun ω ↦ X_i ω ^ 2) P :=
    Integrable.of_bound ((measurable_truncRV_canonicalRV n i).pow_const 2).aestronglyMeasurable
      ((n : ℝ) ^ 2) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncRV_le n (canonicalRV i ω)) 2)
  have hMX_int : Integrable (fun ω ↦ M_i ω * X_i ω) P := by
    refine Integrable.of_bound
      (integrable_condExp.aestronglyMeasurable.mul
        (measurable_truncRV_canonicalRV n i).aestronglyMeasurable)
      ((n : ℝ) * (n : ℝ)) ?_
    filter_upwards [ae_abs_condExp_truncRV_le P n i] with ω hi
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hi (abs_truncRV_le n (canonicalRV i ω)) (abs_nonneg _) (Nat.cast_nonneg n)
  have hM2_int : Integrable (fun ω ↦ M_i ω ^ 2) P := by
    refine Integrable.of_bound (integrable_condExp.aestronglyMeasurable.pow 2) ((n : ℝ) ^ 2) ?_
    filter_upwards [ae_abs_condExp_truncRV_le P n i] with ω hi
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hi 2
  have hpull : MeasureTheory.condExp (canonicalFiltration i) P (fun ω ↦ M_i ω * X_i ω) =ᵐ[P]
      fun ω ↦ M_i ω * M_i ω :=
    condExp_mul_of_stronglyMeasurable_left hM_meas hMX_int (integrable_truncRV_canonicalRV P n i)
  have hint_MX : ∫ ω, M_i ω * X_i ω ∂P = ∫ ω, M_i ω ^ 2 ∂P := by
    rw [← integral_condExp (canonicalFiltration_le i)]
    refine integral_congr_ae ?_
    filter_upwards [hpull] with ω hω
    rw [hω, sq]
  have hD2_eq : (fun ω ↦ (truncMartingaleDiff P n i ω) ^ 2) =
      ((fun ω ↦ X_i ω ^ 2) - fun ω ↦ 2 * (M_i ω * X_i ω)) + fun ω ↦ M_i ω ^ 2 := by
    ext ω
    simp only [Pi.add_apply, Pi.sub_apply, truncMartingaleDiff, X_i, M_i]
    ring
  have hD2_int : Integrable (fun ω ↦ (truncMartingaleDiff P n i ω) ^ 2) P := by
    simpa [sq] using integrable_truncMartingaleDiff_mul P n i i
  have hM2_nonneg : 0 ≤ ∫ ω, M_i ω ^ 2 ∂P :=
    integral_nonneg fun ω ↦ sq_nonneg (M_i ω)
  rw [hD2_eq]
  change ∫ ω, (X_i ω ^ 2 - 2 * (M_i ω * X_i ω)) + M_i ω ^ 2 ∂P ≤ _
  have h1 : Integrable (fun ω ↦ X_i ω ^ 2 - 2 * (M_i ω * X_i ω)) P :=
    hX2_int.sub (hMX_int.const_mul 2)
  rw [integral_add h1 hM2_int,
    integral_sub hX2_int (hMX_int.const_mul 2), integral_const_mul, hint_MX]
  linarith

/-- Sum of squares identity for martingale differences:
`E_P[(∑_{i < n} D_{n,i})^2] ≤ ∑_{i < n} E_P[truncRV n (X_i)^2]`. -/
private lemma integral_sum_truncMartingaleDiff_sq_le
    (P : Measure CanonicalSpace) [IsProbabilityMeasure P] (n : ℕ) :
    ∫ ω, (∑ i ∈ Finset.range n, truncMartingaleDiff P n i ω) ^ 2 ∂P ≤
      ∑ i ∈ Finset.range n, ∫ ω, (truncRV n (canonicalRV i ω)) ^ 2 ∂P := by
  have h_orth : ∀ k : ℕ,
      ∫ ω, (∑ i ∈ Finset.range k, truncMartingaleDiff P n i ω) ^ 2 ∂P =
        ∑ i ∈ Finset.range k, ∫ ω, (truncMartingaleDiff P n i ω) ^ 2 ∂P := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      let S_m : CanonicalSpace → ℝ := fun ω ↦ ∑ i ∈ Finset.range m, truncMartingaleDiff P n i ω
      let D_m : CanonicalSpace → ℝ := truncMartingaleDiff P n m
      have hS_int : Integrable S_m P :=
        integrable_finset_sum_fn _ fun i _ ↦ integrable_truncMartingaleDiff P n i
      have hS2_int : Integrable (fun ω ↦ S_m ω ^ 2) P := by
        refine Integrable.of_bound (hS_int.aestronglyMeasurable.pow 2)
          (((m : ℝ) * (2 * (n : ℝ))) ^ 2) ?_
        have hae : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range m, |truncMartingaleDiff P n i ω| ≤ 2 * (n : ℝ) :=
          ae_ball_iff (Finset.countable_toSet _) |>.mpr fun i _ ↦
            ae_abs_truncMartingaleDiff_le P n i
        filter_upwards [hae] with ω hω
        rw [Real.norm_eq_abs, abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        calc |S_m ω|
          _ ≤ ∑ i ∈ Finset.range m, |truncMartingaleDiff P n i ω| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ ∈ Finset.range m, (2 * (n : ℝ)) := Finset.sum_le_sum hω
          _ = (m : ℝ) * (2 * (n : ℝ)) := by simp
      have hSD_int : Integrable (fun ω ↦ S_m ω * D_m ω) P := by
        have heq : (fun ω ↦ S_m ω * D_m ω) =
            fun ω ↦ ∑ i ∈ Finset.range m, truncMartingaleDiff P n i ω * D_m ω := by
          ext ω; simp only [S_m, Finset.sum_mul]
        rw [heq]
        exact integrable_finset_sum_fn _ fun i _ ↦ integrable_truncMartingaleDiff_mul P n i m
      have hD2_int : Integrable (fun ω ↦ D_m ω ^ 2) P := by
        have h := integrable_truncMartingaleDiff_mul P n m m
        simpa only [sq] using h
      have hcross : ∫ ω, S_m ω * D_m ω ∂P = 0 := by
        have heq : (fun ω ↦ S_m ω * D_m ω) =
            fun ω ↦ ∑ i ∈ Finset.range m, truncMartingaleDiff P n i ω * D_m ω := by
          ext ω; simp only [S_m, Finset.sum_mul]
        rw [heq, integral_finset_sum_fn _ fun i _ ↦ integrable_truncMartingaleDiff_mul P n i m]
        exact Finset.sum_eq_zero fun i hi ↦
          integral_truncMartingaleDiff_mul_eq_zero P n (Finset.mem_range.mp hi)
      have hexp : (fun ω ↦ (∑ i ∈ Finset.range (m + 1), truncMartingaleDiff P n i ω) ^ 2) =
          ((fun ω ↦ S_m ω ^ 2) + fun ω ↦ 2 * (S_m ω * D_m ω)) + fun ω ↦ D_m ω ^ 2 := by
        ext ω
        simp only [Pi.add_apply, S_m, D_m]
        rw [Finset.sum_range_succ]
        ring
      rw [hexp]
      change ∫ ω, (S_m ω ^ 2 + 2 * (S_m ω * D_m ω)) + D_m ω ^ 2 ∂P = _
      have h2 : Integrable (fun ω ↦ S_m ω ^ 2 + 2 * (S_m ω * D_m ω)) P :=
        hS2_int.add (hSD_int.const_mul 2)
      rw [integral_add h2 hD2_int,
        integral_add hS2_int (hSD_int.const_mul 2), integral_const_mul, hcross, mul_zero,
        add_zero, ih, Finset.sum_range_succ]
  rw [h_orth n]
  exact Finset.sum_le_sum fun i _ ↦ integral_truncMartingaleDiff_sq_le P n i

/-! ### 2. Chebyshev Tail Bound, Truncation Mismatch, and Layer-Cake Estimate -/

/-- Chebyshev bound for the normalized sum of martingale differences under
`P ∈ canonicalIIDLawSet 𝓟₀`. -/
theorem measureReal_abs_sum_truncMartingaleDiff_div_ge_le
    {𝓟₀ : Set (Measure ℝ)} (hne : 𝓟₀.Nonempty)
    (hprob : ∀ ν ∈ 𝓟₀, IsProbabilityMeasure ν)
    {P : Measure CanonicalSpace} (hP : P ∈ canonicalIIDLawSet 𝓟₀)
    {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | δ ≤ |(∑ i ∈ Finset.range n, truncMartingaleDiff P n i ω) / (n : ℝ)|} ≤
      (1 / ((n : ℝ) * δ ^ 2)) *
        ProbabilityTheory.upperExpectation (canonicalIIDLawSet 𝓟₀)
          (fun ω ↦ (truncRV n (canonicalRV 0 ω)) ^ 2) := by
  let 𝓟 := canonicalIIDLawSet 𝓟₀
  have h𝓟_prob : ∀ Q ∈ 𝓟, IsProbabilityMeasure Q := fun Q hQ ↦ by
    dsimp only [𝓟] at hQ; rw [canonicalIIDLawSet_def] at hQ
    exact isProbabilityMeasure_of_mem_canonicalLawSet hQ
  have : IsProbabilityMeasure P := h𝓟_prob P hP
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let S_D : CanonicalSpace → ℝ := fun ω ↦ ∑ i ∈ Finset.range n, truncMartingaleDiff P n i ω
  have hS_int : Integrable S_D P :=
    integrable_finset_sum_fn _ fun i _ ↦ integrable_truncMartingaleDiff P n i
  have hS2_int : Integrable (fun ω ↦ (S_D ω - 0) ^ 2) P := by
    refine Integrable.of_bound ((hS_int.sub (integrable_const 0)).aestronglyMeasurable.pow 2)
      (((n : ℝ) * (2 * (n : ℝ))) ^ 2) ?_
    have hae : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range n, |truncMartingaleDiff P n i ω| ≤ 2 * (n : ℝ) :=
      ae_ball_iff (Finset.countable_toSet _) |>.mpr fun i _ ↦
        ae_abs_truncMartingaleDiff_le P n i
    filter_upwards [hae] with ω hω
    rw [Real.norm_eq_abs, abs_pow, sub_zero]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    calc |S_D ω|
      _ ≤ ∑ i ∈ Finset.range n, |truncMartingaleDiff P n i ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range n, (2 * (n : ℝ)) := Finset.sum_le_sum hω
      _ = (n : ℝ) * (2 * (n : ℝ)) := by simp
  have hsub_set : {ω | δ ≤ |S_D ω / (n : ℝ)|} ⊆ {ω | (n : ℝ) * δ ≤ |S_D ω - 0|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, sub_zero] at hω ⊢
    rw [abs_div, abs_of_pos hn_pos, le_div_iff₀ hn_pos] at hω
    linarith
  have hcheb := ProbabilityTheory.upperProb_sub_ge_le_upperExpectation_sq_div
    (𝓟 := {P}) (Set.singleton_nonempty P) (mul_pos hn_pos hδ) 0
    (by
      intro Q hQ
      rw [Set.mem_singleton_iff] at hQ
      subst hQ
      exact hS2_int)
    (by
      refine ⟨∫ ω, (S_D ω - 0) ^ 2 ∂P, ?_⟩
      rintro _ ⟨Q, hQ, rfl⟩
      rw [Set.mem_singleton_iff] at hQ
      subst hQ
      exact le_rfl)
  rw [ProbabilityTheory.upperProb_singleton, ProbabilityTheory.upperExpectation_singleton] at hcheb
  let ψ2 : ℝ →ᵇ ℝ := (truncRVBCF n) ^ 2
  have hsum_le : ∫ ω, (S_D ω - 0) ^ 2 ∂P ≤
      (n : ℝ) * ProbabilityTheory.upperExpectation 𝓟
        (fun ω ↦ (truncRV n (canonicalRV 0 ω)) ^ 2) := by
    simp only [sub_zero]
    calc ∫ ω, S_D ω ^ 2 ∂P
      _ ≤ ∑ i ∈ Finset.range n, ∫ ω, (truncRV n (canonicalRV i ω)) ^ 2 ∂P :=
          integral_sum_truncMartingaleDiff_sq_le P n
      _ ≤ ∑ _ ∈ Finset.range n, ProbabilityTheory.upperExpectation 𝓟
            (fun ω ↦ (truncRV n (canonicalRV 0 ω)) ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 := upperExpectation_canonicalIIDLawSet_comp_canonicalRV hne hprob ψ2 i
          have h0 := upperExpectation_canonicalIIDLawSet_comp_canonicalRV hne hprob ψ2 0
          have hbdd_i : BddAbove ((fun Q : Measure CanonicalSpace ↦
              ∫ ω, (truncRV n (canonicalRV i ω)) ^ 2 ∂Q) '' 𝓟) := by
            refine ⟨‖ψ2‖, ?_⟩
            rintro _ ⟨Q, hQ, rfl⟩
            dsimp only
            have := h𝓟_prob Q hQ
            have hconti : Continuous (canonicalRV i) := by
              rw [canonicalRV_def]; exact continuous_apply i
            let φQ : CanonicalSpace →ᵇ ℝ := ψ2.compContinuous ⟨canonicalRV i, hconti⟩
            have h2 : ∫ ω, (truncRV n (canonicalRV i ω)) ^ 2 ∂Q = ∫ ω, φQ ω ∂Q := rfl
            rw [h2]
            exact (le_abs_self _).trans ((abs_integral_bcf_le_norm Q φQ).trans
              (BoundedContinuousFunction.norm_compContinuous_le _ _))
          calc ∫ ω, (truncRV n (canonicalRV i ω)) ^ 2 ∂P
            _ ≤ ProbabilityTheory.upperExpectation 𝓟
                  (fun ω ↦ (truncRV n (canonicalRV i ω)) ^ 2) :=
                le_upperExpectation_of_mem hbdd_i hP
            _ = ProbabilityTheory.upperExpectation 𝓟
                  (fun ω ↦ (truncRV n (canonicalRV 0 ω)) ^ 2) := h1.trans h0.symm
      _ = (n : ℝ) * ProbabilityTheory.upperExpectation 𝓟
            (fun ω ↦ (truncRV n (canonicalRV 0 ω)) ^ 2) := by simp
  calc P.real {ω | δ ≤ |S_D ω / (n : ℝ)|}
    _ ≤ P.real {ω | (n : ℝ) * δ ≤ |S_D ω - 0|} := measureReal_mono hsub_set
    _ ≤ (∫ ω, (S_D ω - 0) ^ 2 ∂P) / ((n : ℝ) * δ) ^ 2 := hcheb
    _ ≤ ((n : ℝ) * ProbabilityTheory.upperExpectation 𝓟
          (fun ω ↦ (truncRV n (canonicalRV 0 ω)) ^ 2)) / ((n : ℝ) * δ) ^ 2 :=
        div_le_div_of_nonneg_right hsum_le (sq_nonneg _)
    _ = (1 / ((n : ℝ) * δ ^ 2)) *
          ProbabilityTheory.upperExpectation 𝓟
            (fun ω ↦ (truncRV n (canonicalRV 0 ω)) ^ 2) := by
        field_simp [hn_pos.ne', hδ.ne']

/-- Truncation mismatch union bound: `P(S_n ≠ T_n) ≤ n * V(|X₀| ≥ n)`. -/
theorem measureReal_canonicalPartialSum_ne_trunc_le
    {𝓟₀ : Set (Measure ℝ)} (hne : 𝓟₀.Nonempty)
    (hprob : ∀ ν ∈ 𝓟₀, IsProbabilityMeasure ν)
    {P : Measure CanonicalSpace} (hP : P ∈ canonicalIIDLawSet 𝓟₀) (n : ℕ) :
    P.real {ω | canonicalPartialSum n ω ≠
      ∑ i ∈ Finset.range n, truncRV n (canonicalRV i ω)} ≤
      (n : ℝ) * ProbabilityTheory.upperProb (canonicalIIDLawSet 𝓟₀)
        {ω | (n : ℝ) ≤ |canonicalRV 0 ω|} := by
  let 𝓟 := canonicalIIDLawSet 𝓟₀
  have h𝓟_prob : ∀ Q ∈ 𝓟, IsProbabilityMeasure Q := fun Q hQ ↦ by
    dsimp only [𝓟] at hQ; rw [canonicalIIDLawSet_def] at hQ
    exact isProbabilityMeasure_of_mem_canonicalLawSet hQ
  have : IsProbabilityMeasure P := h𝓟_prob P hP
  have hsub : {ω : CanonicalSpace | canonicalPartialSum n ω ≠
      ∑ i ∈ Finset.range n, truncRV n (canonicalRV i ω)} ⊆
      ⋃ i ∈ Finset.range n, {ω : CanonicalSpace | (n : ℝ) ≤ |canonicalRV i ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, ne_eq, canonicalPartialSum_eq_sum_canonicalRV] at hω
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    apply hω
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact (truncRV_eq_of_abs_le (hnot i hi).le).symm
  have hB : MeasurableSet {x : ℝ | (n : ℝ) ≤ |x|} :=
    measurableSet_le measurable_const measurable_norm
  have hunion_le : ∀ k : ℕ,
      P.real (⋃ i ∈ Finset.range k, {ω | (n : ℝ) ≤ |canonicalRV i ω|}) ≤
        ∑ i ∈ Finset.range k, P.real {ω | (n : ℝ) ≤ |canonicalRV i ω|} := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.range_add_one, Finset.set_biUnion_insert,
        Finset.sum_insert Finset.notMem_range_self]
      exact (measureReal_union_le _ _).trans (add_le_add_right ih _)
  calc P.real {ω | canonicalPartialSum n ω ≠
        ∑ i ∈ Finset.range n, truncRV n (canonicalRV i ω)}
    _ ≤ P.real (⋃ i ∈ Finset.range n, {ω | (n : ℝ) ≤ |canonicalRV i ω|}) :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ i ∈ Finset.range n, P.real {ω | (n : ℝ) ≤ |canonicalRV i ω|} := hunion_le n
    _ ≤ ∑ _ ∈ Finset.range n, ProbabilityTheory.upperProb 𝓟
          {ω | (n : ℝ) ≤ |canonicalRV 0 ω|} := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi := upperProb_canonicalIIDLawSet_canonicalRV_mem hne hprob hB i
        have h0 := upperProb_canonicalIIDLawSet_canonicalRV_mem hne hprob hB 0
        exact (le_upperProb_of_mem h𝓟_prob hP _).trans_eq (hi.trans h0.symm)
    _ = (n : ℝ) * ProbabilityTheory.upperProb 𝓟 {ω | (n : ℝ) ≤ |canonicalRV 0 ω|} := by simp

/-- Layer-cake bound for the truncated second moment:
`(1 / n) * 𝔼^𝓟[truncRV n (X₀)^2] ≤ (2 / n) * ∫_{0}^{n} t V(|X₀| > t) dt + n V(|X₀| ≥ n)`. -/
private lemma div_mul_upperExpectation_truncRV_sq_le_layercake
    {𝓟₀ : Set (Measure ℝ)} (hne : 𝓟₀.Nonempty)
    (hprob : ∀ ν ∈ 𝓟₀, IsProbabilityMeasure ν) {n : ℕ} (hn : 0 < n) :
    (1 / (n : ℝ)) * ProbabilityTheory.upperExpectation (canonicalIIDLawSet 𝓟₀)
      (fun ω ↦ (truncRV n (canonicalRV 0 ω)) ^ 2) ≤
      (2 / (n : ℝ)) * (∫ t in Set.Ioc 0 (n : ℝ),
        t * ProbabilityTheory.upperProb (canonicalIIDLawSet 𝓟₀)
          {ω | t < |canonicalRV 0 ω|}) +
      (n : ℝ) * ProbabilityTheory.upperProb (canonicalIIDLawSet 𝓟₀)
        {ω | (n : ℝ) ≤ |canonicalRV 0 ω|} := by
  let 𝓟 := canonicalIIDLawSet 𝓟₀
  have h𝓟_ne : 𝓟.Nonempty := by
    dsimp only [𝓟]; rw [canonicalIIDLawSet_def]
    exact nonempty_canonicalLawSet (fun _ ↦ hne) (fun _ ↦ hprob)
  have h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P := fun P hP ↦ by
    dsimp only [𝓟] at hP; rw [canonicalIIDLawSet_def] at hP
    exact isProbabilityMeasure_of_mem_canonicalLawSet hP
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := hn_pos.le
  let g_up : ℝ → ℝ := fun t ↦
    t * ProbabilityTheory.upperProb 𝓟 {ω | t < |canonicalRV 0 ω|}
  have hg_anti : Antitone (fun t : ℝ ↦ ProbabilityTheory.upperProb 𝓟 {ω | t < |canonicalRV 0 ω|}) :=
    fun s t hst ↦ upperProb_mono_set h𝓟_ne h𝓟_prob fun _ hω ↦ lt_of_le_of_lt hst hω
  have hg_up_meas : Measurable g_up := measurable_id.mul hg_anti.measurable
  have hg_up_int : IntegrableOn g_up (Set.Ioc 0 (n : ℝ)) := by
    refine Integrable.of_bound hg_up_meas.aestronglyMeasurable (n : ℝ) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    have ht0 : 0 ≤ t := ht.1.le
    have hV0 : 0 ≤ ProbabilityTheory.upperProb 𝓟 {ω | t < |canonicalRV 0 ω|} :=
      upperProb_nonneg h𝓟_ne h𝓟_prob _
    have hV1 : ProbabilityTheory.upperProb 𝓟 {ω | t < |canonicalRV 0 ω|} ≤ 1 :=
      upperProb_le_one h𝓟_ne h𝓟_prob _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0 hV0)]
    calc t * ProbabilityTheory.upperProb 𝓟 {ω | t < |canonicalRV 0 ω|}
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left hV1 ht0
      _ = t := mul_one t
      _ ≤ (n : ℝ) := ht.2
  have h_sup_le : ProbabilityTheory.upperExpectation 𝓟
      (fun ω ↦ (truncRV n (canonicalRV 0 ω)) ^ 2) ≤
      2 * (∫ t in Set.Ioc 0 (n : ℝ), g_up t) +
      (n : ℝ) ^ 2 * ProbabilityTheory.upperProb 𝓟 {ω | (n : ℝ) ≤ |canonicalRV 0 ω|} := by
    rw [ProbabilityTheory.upperExpectation_apply]
    refine csSup_le (h𝓟_ne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    dsimp only
    have := h𝓟_prob P hP
    let A_lt : Set ℝ := {y : ℝ | |y| < (n : ℝ)}
    let A_ge : Set ℝ := {y : ℝ | (n : ℝ) ≤ |y|}
    have hA_lt : MeasurableSet A_lt := measurableSet_lt measurable_norm measurable_const
    have hA_ge : MeasurableSet A_ge := measurableSet_le measurable_const measurable_norm
    let f1 : CanonicalSpace → ℝ := fun ω ↦ A_lt.indicator (fun y ↦ y ^ 2) (canonicalRV 0 ω)
    let f2 : CanonicalSpace → ℝ := fun ω ↦ (n : ℝ) ^ 2 * A_ge.indicator 1 (canonicalRV 0 ω)
    have hf1_meas : Measurable f1 :=
      (Measurable.indicator (measurable_id.pow_const 2) hA_lt).comp (measurable_canonicalRV 0)
    have hf2_meas : Measurable f2 :=
      ((Measurable.indicator measurable_const hA_ge).const_mul ((n : ℝ) ^ 2)).comp
        (measurable_canonicalRV 0)
    have hf1_int : Integrable f1 P := by
      refine Integrable.of_bound hf1_meas.aestronglyMeasurable ((n : ℝ) ^ 2) ?_
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      dsimp only [f1]
      by_cases hω : canonicalRV 0 ω ∈ A_lt
      · rw [Set.indicator_of_mem hω, Real.norm_eq_abs, abs_pow]
        have hlt : |canonicalRV 0 ω| < (n : ℝ) := hω
        exact pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
      · rw [Set.indicator_of_notMem hω, norm_zero]
        exact sq_nonneg (n : ℝ)
    have hf2_int : Integrable f2 P := by
      refine Integrable.of_bound hf2_meas.aestronglyMeasurable ((n : ℝ) ^ 2) ?_
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      dsimp only [f2]
      by_cases hω : canonicalRV 0 ω ∈ A_ge
      · rw [Set.indicator_of_mem hω, Pi.one_apply, mul_one, Real.norm_eq_abs, abs_pow,
          abs_of_nonneg (Nat.cast_nonneg n)]
      · rw [Set.indicator_of_notMem hω, mul_zero, norm_zero]
        exact sq_nonneg (n : ℝ)
    have hpt : ∀ ω, (truncRV n (canonicalRV 0 ω)) ^ 2 ≤ f1 ω + f2 ω := fun ω ↦ by
      dsimp only [f1, f2, A_lt, A_ge]
      by_cases hω : |canonicalRV 0 ω| < (n : ℝ)
      · have hmem : canonicalRV 0 ω ∈ {y : ℝ | |y| < (n : ℝ)} := hω
        have hnmem : canonicalRV 0 ω ∉ {y : ℝ | (n : ℝ) ≤ |y|} := not_le.mpr hω
        rw [truncRV_eq_of_abs_le hω.le, Set.indicator_of_mem hmem,
          Set.indicator_of_notMem hnmem, mul_zero, add_zero]
      · push Not at hω
        have hnmem : canonicalRV 0 ω ∉ {y : ℝ | |y| < (n : ℝ)} := not_lt.mpr hω
        have hmem : canonicalRV 0 ω ∈ {y : ℝ | (n : ℝ) ≤ |y|} := hω
        rw [Set.indicator_of_notMem hnmem, Set.indicator_of_mem hmem, Pi.one_apply, mul_one,
          zero_add]
        have habs : |truncRV n (canonicalRV 0 ω)| ≤ (n : ℝ) :=
          abs_truncRV_le n (canonicalRV 0 ω)
        simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hf1_nonneg : 0 ≤ᵐ[P] f1 := Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [f1]
      exact Set.indicator_nonneg (fun y _ ↦ sq_nonneg y) _
    have hlc := hf1_int.integral_eq_integral_meas_lt hf1_nonneg
    have hlc_ioc : ∫ ω, f1 ω ∂P = ∫ s in Set.Ioc 0 ((n : ℝ) ^ 2), P.real {ω | s < f1 ω} := by
      rw [hlc]
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero nullMeasurableSet_Ioi
        Set.Ioc_subset_Ioi_self (Filter.Eventually.of_forall fun s hs ↦ ?_)
      have hs_gt : (n : ℝ) ^ 2 < s := by
        simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ioc, not_and, not_le] at hs
        exact hs.2 hs.1
      have hemp : {ω : CanonicalSpace | s < f1 ω} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, f1]
        by_cases hω : canonicalRV 0 ω ∈ A_lt
        · rw [Set.indicator_of_mem hω]
          have hlt : |canonicalRV 0 ω| < (n : ℝ) := hω
          have hsq : canonicalRV 0 ω ^ 2 ≤ (n : ℝ) ^ 2 := by
            simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
          exact hsq.trans hs_gt.le
        · rw [Set.indicator_of_notMem hω]
          exact (sq_nonneg (n : ℝ)).trans hs_gt.le
      rw [hemp]
      simp
    have hcov : ∫ s in Set.Ioc 0 ((n : ℝ) ^ 2), P.real {ω | s < f1 ω} =
        ∫ t in Set.Ioc 0 (n : ℝ), P.real {ω | t ^ 2 < f1 ω} * (2 * t) := by
      rw [← intervalIntegral.integral_of_le (sq_nonneg (n : ℝ)),
        ← intervalIntegral.integral_of_le hn_nonneg]
      have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
        (a := (0 : ℝ)) (b := (n : ℝ))
        (f := fun t : ℝ ↦ t ^ 2) (f' := fun t : ℝ ↦ 2 * t)
        (g := fun s : ℝ ↦ P.real {ω | s < f1 ω})
        (continuous_pow 2).continuousOn
        (fun t _ ↦ by simpa using (hasDerivAt_pow 2 t))
        (fun t ht ↦ by
          rw [min_eq_left hn_nonneg, max_eq_right hn_nonneg] at ht
          linarith [ht.1])
      simpa using hsub.symm
    have hsub_t : ∀ t ∈ Set.Ioc 0 (n : ℝ), {ω | t ^ 2 < f1 ω} ⊆ {ω | t < |canonicalRV 0 ω|} := by
      intro t ht ω hω
      simp only [Set.mem_ofPred_eq, f1] at hω ⊢
      by_cases hlt : canonicalRV 0 ω ∈ A_lt
      · rw [Set.indicator_of_mem hlt] at hω
        have habs_sq : t ^ 2 < |canonicalRV 0 ω| ^ 2 := by simpa [sq_abs] using hω
        nlinarith [ht.1, abs_nonneg (canonicalRV 0 ω)]
      · rw [Set.indicator_of_notMem hlt] at hω
        nlinarith [ht.1]
    have h_int_f1 : ∫ ω, f1 ω ∂P ≤ 2 * ∫ t in Set.Ioc 0 (n : ℝ), g_up t := by
      rw [hlc_ioc, hcov, ← integral_const_mul]
      let lhs_fn : ℝ → ℝ := fun t ↦ P.real {ω | (max t 0) ^ 2 < f1 ω} * (2 * t)
      have hmeas_lhs : Measurable lhs_fn := by
        have hanti_lhs : Antitone (fun t : ℝ ↦ P.real {ω | (max t 0) ^ 2 < f1 ω}) := by
          intro s t hst
          have hmax : max s 0 ≤ max t 0 := max_le_max_right 0 hst
          have hsq : (max s 0) ^ 2 ≤ (max t 0) ^ 2 := by
            nlinarith [le_max_right s 0, le_max_right t 0]
          exact measureReal_mono fun _ hω ↦ lt_of_le_of_lt hsq hω
        exact hanti_lhs.measurable.mul (measurable_const.mul measurable_id)
      have hint_lhs : IntegrableOn lhs_fn (Set.Ioc 0 (n : ℝ)) := by
        refine Integrable.of_bound hmeas_lhs.aestronglyMeasurable (2 * (n : ℝ)) ?_
        rw [ae_restrict_iff' measurableSet_Ioc]
        refine Filter.Eventually.of_forall fun t ht ↦ ?_
        dsimp only [lhs_fn]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg measureReal_nonneg (by linarith [ht.1]))]
        have hprob1 : P.real {ω | (max t 0) ^ 2 < f1 ω} ≤ 1 :=
          (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
        nlinarith [ht.1, ht.2]
      have hcongr_lhs : ∫ t in Set.Ioc 0 (n : ℝ), P.real {ω | t ^ 2 < f1 ω} * (2 * t) =
          ∫ t in Set.Ioc 0 (n : ℝ), lhs_fn t := by
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        dsimp only [lhs_fn]
        rw [max_eq_left ht.1.le]
      rw [hcongr_lhs]
      refine setIntegral_mono_on hint_lhs (hg_up_int.const_mul 2) measurableSet_Ioc
        fun t ht ↦ ?_
      dsimp only [g_up, lhs_fn]
      rw [max_eq_left ht.1.le]
      have hle_V : P.real {ω | t ^ 2 < f1 ω} ≤
          ProbabilityTheory.upperProb 𝓟 {ω | t < |canonicalRV 0 ω|} :=
        (measureReal_mono (hsub_t t ht)).trans (le_upperProb_of_mem h𝓟_prob hP _)
      nlinarith [ht.1]
    have h_int_f2 : ∫ ω, f2 ω ∂P ≤
        (n : ℝ) ^ 2 * ProbabilityTheory.upperProb 𝓟 {ω | (n : ℝ) ≤ |canonicalRV 0 ω|} := by
      have : ∫ ω, f2 ω ∂P = (n : ℝ) ^ 2 * P.real {ω | (n : ℝ) ≤ |canonicalRV 0 ω|} := by
        dsimp only [f2]
        rw [integral_const_mul]
        congr 1
        have hcomp_ind : (fun ω : CanonicalSpace ↦ A_ge.indicator (1 : ℝ → ℝ) (canonicalRV 0 ω)) =
            (canonicalRV 0 ⁻¹' A_ge).indicator 1 := by
          ext ω
          simp only [Set.indicator_apply]
          rfl
        rw [hcomp_ind, integral_indicator_one (hA_ge.preimage (measurable_canonicalRV 0))]
        rfl
      rw [this]
      exact mul_le_mul_of_nonneg_left (le_upperProb_of_mem h𝓟_prob hP _) (sq_nonneg (n : ℝ))
    have h_int_sq : Integrable (fun ω ↦ (truncRV n (canonicalRV 0 ω)) ^ 2) P :=
      Integrable.of_bound
        ((measurable_truncRV_canonicalRV n 0).pow_const 2).aestronglyMeasurable
        ((n : ℝ) ^ 2)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncRV_le n (canonicalRV 0 ω)) 2)
    calc ∫ ω, (truncRV n (canonicalRV 0 ω)) ^ 2 ∂P
      _ ≤ ∫ ω, (f1 ω + f2 ω) ∂P := integral_mono h_int_sq (hf1_int.add hf2_int) hpt
      _ = (∫ ω, f1 ω ∂P) + (∫ ω, f2 ω ∂P) := integral_add hf1_int hf2_int
      _ ≤ 2 * (∫ t in Set.Ioc 0 (n : ℝ), g_up t) +
            (n : ℝ) ^ 2 * ProbabilityTheory.upperProb 𝓟 {ω | (n : ℝ) ≤ |canonicalRV 0 ω|} :=
          add_le_add h_int_f1 h_int_f2
  calc (1 / (n : ℝ)) * ProbabilityTheory.upperExpectation 𝓟
        (fun ω ↦ (truncRV n (canonicalRV 0 ω)) ^ 2)
    _ ≤ (1 / (n : ℝ)) * (2 * (∫ t in Set.Ioc 0 (n : ℝ), g_up t) +
          (n : ℝ) ^ 2 * ProbabilityTheory.upperProb 𝓟 {ω | (n : ℝ) ≤ |canonicalRV 0 ω|}) :=
        mul_le_mul_of_nonneg_left h_sup_le (by positivity)
    _ = (2 / (n : ℝ)) * (∫ t in Set.Ioc 0 (n : ℝ), g_up t) +
          (n : ℝ) * ProbabilityTheory.upperProb 𝓟 {ω | (n : ℝ) ≤ |canonicalRV 0 ω|} := by
        field_simp [hn_pos.ne']

/-- Vanishing of `(1 / n) * 𝔼^𝓟[truncRV n (X₀)^2]` as `n → ∞` under `n * V(|X₀| ≥ n) → 0`. -/
theorem tendsto_div_mul_upperExpectation_truncRV_sq
    {𝓟₀ : Set (Measure ℝ)} (hne : 𝓟₀.Nonempty)
    (hprob : ∀ ν ∈ 𝓟₀, IsProbabilityMeasure ν)
    (htail : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) *
      ProbabilityTheory.upperProb (canonicalIIDLawSet 𝓟₀)
        {ω | (n : ℝ) ≤ |canonicalRV 0 ω|}) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) *
      ProbabilityTheory.upperExpectation (canonicalIIDLawSet 𝓟₀)
        (fun ω ↦ (truncRV n (canonicalRV 0 ω)) ^ 2)) Filter.atTop (𝓝 0) := by
  let 𝓟 := canonicalIIDLawSet 𝓟₀
  have h𝓟_ne : 𝓟.Nonempty := by
    dsimp only [𝓟]; rw [canonicalIIDLawSet_def]
    exact nonempty_canonicalLawSet (fun _ ↦ hne) (fun _ ↦ hprob)
  have h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P := fun P hP ↦ by
    dsimp only [𝓟] at hP; rw [canonicalIIDLawSet_def] at hP
    exact isProbabilityMeasure_of_mem_canonicalLawSet hP
  let g_up : ℝ → ℝ := fun t ↦
    t * ProbabilityTheory.upperProb 𝓟 {ω | t < |canonicalRV 0 ω|}
  have hg_cont_lim : Filter.Tendsto g_up Filter.atTop (𝓝 0) := by
    have hfloor_lim : Filter.Tendsto (fun t : ℝ ↦ ⌊t⌋₊) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨(N : ℝ), fun t ht ↦ Nat.le_floor ht⟩
    have h2 : Filter.Tendsto (fun t : ℝ ↦ 2 * ((⌊t⌋₊ : ℝ) *
        ProbabilityTheory.upperProb 𝓟 {ω | (⌊t⌋₊ : ℝ) ≤ |canonicalRV 0 ω|}))
        Filter.atTop (𝓝 0) := by
      simpa using (htail.comp hfloor_lim).const_mul 2
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    have hm_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
    have ht_lt : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
    have h1m : (1 : ℝ) ≤ (⌊t⌋₊ : ℝ) := by
      exact_mod_cast Nat.succ_le_iff.mpr (Nat.floor_pos.mpr ht)
    have hsub : {ω : CanonicalSpace | t < |canonicalRV 0 ω|} ⊆
        {ω : CanonicalSpace | (⌊t⌋₊ : ℝ) ≤ |canonicalRV 0 ω|} :=
      fun _ hω ↦ hm_le.trans hω.le
    have hV_nonneg : 0 ≤ ProbabilityTheory.upperProb 𝓟 {ω | t < |canonicalRV 0 ω|} :=
      upperProb_nonneg h𝓟_ne h𝓟_prob _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0 hV_nonneg)]
    calc t * ProbabilityTheory.upperProb 𝓟 {ω | t < |canonicalRV 0 ω|}
      _ ≤ (2 * (⌊t⌋₊ : ℝ)) *
            ProbabilityTheory.upperProb 𝓟 {ω | (⌊t⌋₊ : ℝ) ≤ |canonicalRV 0 ω|} :=
          mul_le_mul (by linarith) (upperProb_mono_set h𝓟_ne h𝓟_prob hsub) hV_nonneg (by positivity)
      _ = 2 * ((⌊t⌋₊ : ℝ) *
            ProbabilityTheory.upperProb 𝓟 {ω | (⌊t⌋₊ : ℝ) ≤ |canonicalRV 0 ω|}) := by ring
  have hcesaro : Filter.Tendsto (fun n : ℕ ↦ (2 / (n : ℝ)) * ∫ t in Set.Ioc 0 (n : ℝ), g_up t)
      Filter.atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hg_cont_lim ⊢
    intro η hη
    obtain ⟨M₀, hM₀⟩ := hg_cont_lim (η / 4) (by positivity)
    let M : ℝ := max M₀ 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
    have hg_anti :
        Antitone (fun t : ℝ ↦ ProbabilityTheory.upperProb 𝓟 {ω | t < |canonicalRV 0 ω|}) :=
      fun s t hst ↦ upperProb_mono_set h𝓟_ne h𝓟_prob fun _ hω ↦ lt_of_le_of_lt hst hω
    have hg_meas : Measurable g_up := measurable_id.mul hg_anti.measurable
    have hg_int_on : ∀ b : ℝ, 0 ≤ b → IntegrableOn g_up (Set.Ioc 0 b) := fun b hb ↦ by
      refine Integrable.of_bound hg_meas.aestronglyMeasurable b ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun t ht ↦ ?_
      have ht0 : 0 ≤ t := ht.1.le
      have hV0 : 0 ≤ ProbabilityTheory.upperProb 𝓟 {ω | t < |canonicalRV 0 ω|} :=
        upperProb_nonneg h𝓟_ne h𝓟_prob _
      have hV1 : ProbabilityTheory.upperProb 𝓟 {ω | t < |canonicalRV 0 ω|} ≤ 1 :=
        upperProb_le_one h𝓟_ne h𝓟_prob _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0 hV0)]
      nlinarith [ht.2]
    obtain ⟨N, hN⟩ := exists_nat_gt (max M (4 * M ^ 2 / η))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_gt : max M (4 * M ^ 2 / η) < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
    have hM_lt_n : M < (n : ℝ) := (le_max_left _ _).trans_lt hn_gt
    have h4M_lt_n : 4 * M ^ 2 / η < (n : ℝ) := (le_max_right _ _).trans_lt hn_gt
    have hn_pos : (0 : ℝ) < (n : ℝ) := hM_pos.trans hM_lt_n
    have hunion : Set.Ioc 0 (n : ℝ) = Set.Ioc 0 M ∪ Set.Ioc M (n : ℝ) :=
      (Set.Ioc_union_Ioc_eq_Ioc hM_pos.le hM_lt_n.le).symm
    have hdisj : Disjoint (Set.Ioc 0 M) (Set.Ioc M (n : ℝ)) :=
      Set.Ioc_disjoint_Ioc_of_le le_rfl
    have hsplit_int : ∫ t in Set.Ioc 0 (n : ℝ), g_up t =
        (∫ t in Set.Ioc 0 M, g_up t) + (∫ t in Set.Ioc M (n : ℝ), g_up t) := by
      rw [hunion]
      exact setIntegral_union hdisj measurableSet_Ioc (hg_int_on M hM_pos.le)
        ((hg_int_on (n : ℝ) hn_pos.le).mono_set (Set.Ioc_subset_Ioc_left hM_pos.le))
    have hpart1 : ∫ t in Set.Ioc 0 M, g_up t ≤ M ^ 2 := by
      calc ∫ t in Set.Ioc 0 M, g_up t
        _ ≤ ∫ _ in Set.Ioc 0 M, M := by
            refine setIntegral_mono_on (hg_int_on M hM_pos.le) (integrableOn_const (by simp))
              measurableSet_Ioc fun t ht ↦ ?_
            dsimp only [g_up]
            have hV1 : ProbabilityTheory.upperProb 𝓟 {ω | t < |canonicalRV 0 ω|} ≤ 1 :=
              upperProb_le_one h𝓟_ne h𝓟_prob _
            nlinarith [ht.1, ht.2]
        _ = M ^ 2 := by
            rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal hM_pos.le, smul_eq_mul]
            ring
    have hpart2 : ∫ t in Set.Ioc M (n : ℝ), g_up t ≤ (n : ℝ) * (η / 4) := by
      calc ∫ t in Set.Ioc M (n : ℝ), g_up t
        _ ≤ ∫ _ in Set.Ioc M (n : ℝ), (η / 4) := by
            refine setIntegral_mono_on
              ((hg_int_on (n : ℝ) hn_pos.le).mono_set (Set.Ioc_subset_Ioc_left hM_pos.le))
              (integrableOn_const (by simp)) measurableSet_Ioc fun t ht ↦ ?_
            have hM0_le : M₀ ≤ t := (le_max_left M₀ 1).trans ht.1.le
            have hdist := hM₀ t hM0_le
            rw [Real.dist_eq, sub_zero] at hdist
            exact (le_abs_self _).trans hdist.le
        _ = ((n : ℝ) - M) * (η / 4) := by
            rw [setIntegral_const, Measure.real, Real.volume_Ioc,
              ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
        _ ≤ (n : ℝ) * (η / 4) := by nlinarith
    have hint_nonneg : 0 ≤ ∫ t in Set.Ioc 0 (n : ℝ), g_up t := by
      refine setIntegral_nonneg measurableSet_Ioc fun t ht ↦ ?_
      exact mul_nonneg ht.1.le (upperProb_nonneg h𝓟_ne h𝓟_prob _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) hint_nonneg), hsplit_int]
    have hterm1 : (2 / (n : ℝ)) * (∫ t in Set.Ioc 0 M, g_up t) < η / 2 := by
      have h1 : (2 / (n : ℝ)) * (∫ t in Set.Ioc 0 M, g_up t) ≤ (2 / (n : ℝ)) * M ^ 2 :=
        mul_le_mul_of_nonneg_left hpart1 (by positivity)
      have h2 : 4 * M ^ 2 < (n : ℝ) * η := (div_lt_iff₀ hη).mp h4M_lt_n
      have h3 : (2 / (n : ℝ)) * M ^ 2 < η / 2 := by
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ hn_pos zero_lt_two]
        linarith
      exact h1.trans_lt h3
    have hterm2 : (2 / (n : ℝ)) * (∫ t in Set.Ioc M (n : ℝ), g_up t) ≤ η / 2 := by
      calc (2 / (n : ℝ)) * (∫ t in Set.Ioc M (n : ℝ), g_up t)
        _ ≤ (2 / (n : ℝ)) * ((n : ℝ) * (η / 4)) :=
            mul_le_mul_of_nonneg_left hpart2 (by positivity)
        _ = η / 2 := by field_simp [hn_pos.ne']; ring
    linarith [mul_add (2 / (n : ℝ)) (∫ t in Set.Ioc 0 M, g_up t) (∫ t in Set.Ioc M (n : ℝ), g_up t)]
  have htail' : Filter.Tendsto (fun n : ℕ ↦
      (n : ℝ) * ProbabilityTheory.upperProb 𝓟 {ω | (n : ℝ) ≤ |canonicalRV 0 ω|})
      Filter.atTop (𝓝 0) := htail
  have h_sum_lim : Filter.Tendsto (fun n : ℕ ↦
      (2 / (n : ℝ)) * (∫ t in Set.Ioc 0 (n : ℝ), g_up t) +
      (n : ℝ) * ProbabilityTheory.upperProb 𝓟 {ω | (n : ℝ) ≤ |canonicalRV 0 ω|})
      Filter.atTop (𝓝 0) := by
    simpa using hcesaro.add htail'
  refine squeeze_zero_norm' ?_ h_sum_lim
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hnonneg_sq : 0 ≤ ProbabilityTheory.upperExpectation 𝓟
      (fun ω ↦ (truncRV n (canonicalRV 0 ω)) ^ 2) := by
    refine upperExpectation_nonneg h𝓟_ne (fun ω ↦ sq_nonneg _) ?_
    let ψ2 : ℝ →ᵇ ℝ := (truncRVBCF n) ^ 2
    refine ⟨‖ψ2‖, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    dsimp only
    have := h𝓟_prob Q hQ
    have hcont0 : Continuous (canonicalRV 0) := by
      rw [canonicalRV_def]; exact continuous_apply 0
    let φQ : CanonicalSpace →ᵇ ℝ := ψ2.compContinuous ⟨canonicalRV 0, hcont0⟩
    have h1 : ∫ ω, (truncRV n (canonicalRV 0 ω)) ^ 2 ∂Q = ∫ ω, φQ ω ∂Q := rfl
    rw [h1]
    exact (le_abs_self _).trans ((abs_integral_bcf_le_norm Q φQ).trans
      (BoundedContinuousFunction.norm_compContinuous_le _ _))
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hnonneg_sq)]
  exact div_mul_upperExpectation_truncRV_sq_le_layercake hne hprob (by lia)

end MartingaleChebyshevAndLayercake

end Papers.arxiv_2106_00902

end
