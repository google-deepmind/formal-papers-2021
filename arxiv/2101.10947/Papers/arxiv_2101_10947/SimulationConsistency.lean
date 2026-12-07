module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hampus Engsner, "Least Squares Monte Carlo
   applied to Dynamic Monetary Utility Functions", arXiv:2101.10947 (v2),
   https://arxiv.org/abs/2101.10947. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2101_10947.GeneralConsistency

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw

/-!
# Simulation Stability and Sample LSM Convergence (`arXiv:2101.10947v2`, Section 3.1)

This module formalizes the Monte Carlo simulation consistency results of Section 3.1 of
Hampus Engsner, *Least Squares Monte Carlo applied to Dynamic Monetary Utility Functions*
(`arXiv:2101.10947v2`):

1. **Sample Gram and cross-moment convergence in probability**:
   `tendstoInMeasure_sampleGram_of_iIndep` and `tendstoInMeasure_sampleCrossVec_of_condMom`
   (deriving cross-vector convergence from Eq. (18) via SLLN,
   Cauchy–Schwarz, and conditional Markov bounds).
2. **Single-step sample projection stability**:
   `tendstoInMeasure_sampleProjection_and_beta` and `tendstoInMeasure_sampleProjection_of_iIndep`
   (Lemma 2).
3. **Multi-period sample LSM convergence in probability**:
   `tendstoInMeasure_condL2Norm_idealLsmValue_sub_lsmValue` and
   `tendstoInMeasure_condL2Norm_idealLsmValue_sub_lsmValue_byStep`
   (Theorem 1; see `ConstInitConsistency.lean` for the constant-$S_0$
   companion `tendstoInMeasure_condL2Norm_idealLsmValue_const_init`).

## Main declarations

* `Papers.arxiv_2101_10947.tendstoInMeasure_sampleGram_of_iIndep`
* `Papers.arxiv_2101_10947.tendstoInMeasure_sampleCrossVec_of_condMom`
* `Papers.arxiv_2101_10947.tendstoInMeasure_sampleProjection_and_beta`
* `Papers.arxiv_2101_10947.tendstoInMeasure_sampleProjection_of_iIndep`
* `Papers.arxiv_2101_10947.tendstoInMeasure_condL2Norm_idealLsmValue_sub_lsmValue_byStep`
* `Papers.arxiv_2101_10947.tendstoInMeasure_condL2Norm_idealLsmValue_sub_lsmValue`

## Source correspondence

Source file: `HampusEngsner_20210412.tex` (`arXiv:2101.10947v2`):

* Lemma 2 (Eq. (18)):
  `tendstoInMeasure_sampleGram_of_iIndep`, `tendstoInMeasure_sampleCrossVec_of_condMom`,
  `tendstoInMeasure_sampleProjection_and_beta`, `tendstoInMeasure_sampleProjection_of_iIndep`.
* Theorem 1:
  `tendstoInMeasure_condL2Norm_idealLsmValue_sub_lsmValue_byStep`,
  `tendstoInMeasure_condL2Norm_idealLsmValue_sub_lsmValue` (with constant-$S_0$ companion
  `tendstoInMeasure_condL2Norm_idealLsmValue_const_init` in `ConstInitConsistency.lean`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2101_10947

/-! ### Private Measure-Convergence and Linear-Algebra Helpers -/

section PrivateSimHelpers

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

private lemma integrable_sq_of_memLp_two {P : Measure Ω} {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    Integrable (fun ω ↦ (Z ω) ^ 2) P := by
  simpa [Real.norm_eq_abs, sq_abs] using hZ.integrable_norm_rpow (by norm_num) (by norm_num)

private lemma memLp_finset_sum' {ι : Type*} {P : Measure Ω} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : MemLp (f a) 2 P := hf a (Finset.mem_insert_self a s)
    have h2 : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [heq]
    exact h1.add h2

private lemma inCondL2_finset_sum' {ι : Type*} {P : Measure Ω} {mG : MeasurableSpace Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, InCondL2 P mG (f i)) :
    InCondL2 P mG (fun ω ↦ ∑ i ∈ s, f i ω) := by
  classical
  refine ⟨?_, memLp_finset_sum' s fun i hi ↦ (hf i hi).2⟩
  induction s using Finset.induction_on with
  | empty => simp [aestronglyMeasurable_const]
  | @insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).1.add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum' {ι : Type*} {P : Measure Ω} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {ι : Type*} {P : Measure Ω} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma markov_nonneg_sq_le {P : Measure Ω} {f : Ω → ℝ}
    (hf : Integrable (fun ω ↦ (f ω) ^ 2) P) {c : ℝ} (hc : 0 < c) :
    P {ω | c ≤ |f ω|} ≤ ENNReal.ofReal ((∫ ω, (f ω) ^ 2 ∂P) / c ^ 2) := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hnonneg : 0 ≤ᵐ[P] fun ω ↦ (f ω) ^ 2 := ae_of_all P fun _ ↦ sq_nonneg _
  have hsub : {ω | c ≤ |f ω|} ⊆ {ω | ENNReal.ofReal (c ^ 2) ≤ ENNReal.ofReal ((f ω) ^ 2)} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs (f ω)]
    exact sq_le_sq.mpr (by rw [abs_of_pos hc, abs_abs]; exact hω)
  have hlint :
      ENNReal.ofReal (c ^ 2) * P {ω | ENNReal.ofReal (c ^ 2) ≤ ENNReal.ofReal ((f ω) ^ 2)} ≤
        ∫⁻ ω, ENNReal.ofReal ((f ω) ^ 2) ∂P :=
    mul_meas_ge_le_lintegral₀ hf.aemeasurable.ennreal_ofReal (ENNReal.ofReal (c ^ 2))
  rw [← ofReal_integral_eq_lintegral_ofReal hf hnonneg] at hlint
  rw [ENNReal.ofReal_div_of_pos hc2,
    ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hc2).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans hlint

private lemma tendstoInMeasure_const_real (P : Measure Ω) (c : ℝ) :
    TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) ↦ c) atTop (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  simp [hε.not_ge]

private lemma tendstoInMeasure_add_real {P : Measure Ω} {X Y : ℕ → Ω → ℝ} {a b : ℝ}
    (hX : TendstoInMeasure P X atTop (fun _ ↦ a))
    (hY : TendstoInMeasure P Y atTop (fun _ ↦ b)) :
    TendstoInMeasure P (fun M ω ↦ X M ω + Y M ω) atTop (fun _ ↦ a + b) := by
  rw [tendstoInMeasure_iff_dist] at hX hY ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε)))
    (fun _ ↦ bot_le) fun M ↦ ?_
  have hsub : {ω | ε ≤ dist (X M ω + Y M ω) (a + b)} ⊆
      {ω | ε / 2 ≤ dist (X M ω) a} ∪ {ω | ε / 2 ≤ dist (Y M ω) b} := by
    intro ω hω
    simp only [mem_ofPred_eq, Set.mem_union, Real.dist_eq] at hω ⊢
    by_contra hnot
    push Not at hnot
    have htri : |X M ω + Y M ω - (a + b)| ≤ |X M ω - a| + |Y M ω - b| := by
      have : X M ω + Y M ω - (a + b) = (X M ω - a) + (Y M ω - b) := by ring
      rw [this]; exact abs_add_le _ _
    linarith
  simpa using (measure_mono hsub).trans (measure_union_le _ _)

private lemma tendstoInMeasure_const_mul_real {P : Measure Ω} (c : ℝ) {X : ℕ → Ω → ℝ} {a : ℝ}
    (hX : TendstoInMeasure P X atTop (fun _ ↦ a)) :
    TendstoInMeasure P (fun M ω ↦ c * X M ω) atTop (fun _ ↦ c * a) := by
  by_cases hc : c = 0
  · subst hc; simpa using tendstoInMeasure_const_real P 0
  · rw [tendstoInMeasure_iff_dist] at hX ⊢
    intro ε hε
    have hcpos : 0 < |c| := abs_pos.mpr hc
    have heq : ∀ M : ℕ, {ω | ε ≤ dist (c * X M ω) (c * a)} =
        {ω | ε / |c| ≤ dist (X M ω) a} := by
      intro M; ext ω
      simp only [mem_ofPred_eq, Real.dist_eq, ← mul_sub, abs_mul, div_le_iff₀ hcpos, mul_comm]
    simp_rw [heq]
    exact hX (ε / |c|) (div_pos hε hcpos)

private lemma tendstoInMeasure_mul_real {P : Measure Ω} {X Y : ℕ → Ω → ℝ} {a b : ℝ}
    (hX : TendstoInMeasure P X atTop (fun _ ↦ a))
    (hY : TendstoInMeasure P Y atTop (fun _ ↦ b)) :
    TendstoInMeasure P (fun M ω ↦ X M ω * Y M ω) atTop (fun _ ↦ a * b) := by
  rw [tendstoInMeasure_iff_dist] at hX hY ⊢
  intro ε hε
  let δ : ℝ := min 1 (min (ε / 3) (min (ε / (3 * (|b| + 1))) (ε / (3 * (|a| + 1)))))
  have hδpos : 0 < δ :=
    lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hX δ hδpos).add (hY δ hδpos)) (fun _ ↦ bot_le) fun M ↦ ?_
  have hsub : {ω | ε ≤ dist (X M ω * Y M ω) (a * b)} ⊆
      {ω | δ ≤ dist (X M ω) a} ∪ {ω | δ ≤ dist (Y M ω) b} := by
    intro ω hω
    simp only [mem_ofPred_eq, Set.mem_union, Real.dist_eq] at hω ⊢
    by_contra hnot
    push Not at hnot
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδ2 : δ ≤ ε / 3 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ3 : δ ≤ ε / (3 * (|b| + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hδ4 : δ ≤ ε / (3 * (|a| + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h1 : |X M ω - a| * |Y M ω - b| < ε / 3 := by
      have : |X M ω - a| * |Y M ω - b| < δ * 1 := mul_lt_mul'' hnot.1 (hnot.2.trans_le hδ1)
        (abs_nonneg _) (abs_nonneg _)
      linarith
    have h2 : |b| * |X M ω - a| ≤ ε / 3 := by
      have hm : |b| * |X M ω - a| ≤ (|b| + 1) * (ε / (3 * (|b| + 1))) :=
        mul_le_mul (by linarith) (hnot.1.le.trans hδ3) (abs_nonneg _) (by positivity)
      have hcancel : (|b| + 1) * (ε / (3 * (|b| + 1))) = ε / 3 := by
        have hne : |b| + 1 ≠ 0 := by positivity
        field_simp
      linarith
    have h3 : |a| * |Y M ω - b| ≤ ε / 3 := by
      have hm : |a| * |Y M ω - b| ≤ (|a| + 1) * (ε / (3 * (|a| + 1))) :=
        mul_le_mul (by linarith) (hnot.2.le.trans hδ4) (abs_nonneg _) (by positivity)
      have hcancel : (|a| + 1) * (ε / (3 * (|a| + 1))) = ε / 3 := by
        have hne : |a| + 1 ≠ 0 := by positivity
        field_simp
      linarith
    have hdecomp : X M ω * Y M ω - a * b =
        (X M ω - a) * (Y M ω - b) + b * (X M ω - a) + a * (Y M ω - b) := by ring
    have htri : |X M ω * Y M ω - a * b| ≤
        |X M ω - a| * |Y M ω - b| + |b| * |X M ω - a| + |a| * |Y M ω - b| := by
      rw [hdecomp]
      calc |(X M ω - a) * (Y M ω - b) + b * (X M ω - a) + a * (Y M ω - b)|
          ≤ |(X M ω - a) * (Y M ω - b) + b * (X M ω - a)| + |a * (Y M ω - b)| := abs_add_le _ _
        _ ≤ |(X M ω - a) * (Y M ω - b)| + |b * (X M ω - a)| + |a * (Y M ω - b)| := by
            linarith [abs_add_le ((X M ω - a) * (Y M ω - b)) (b * (X M ω - a))]
        _ = |X M ω - a| * |Y M ω - b| + |b| * |X M ω - a| + |a| * |Y M ω - b| := by
            simp [abs_mul]
    linarith
  simpa using (measure_mono hsub).trans (measure_union_le _ _)

private lemma tendstoInMeasure_inv_real {P : Measure Ω} {X : ℕ → Ω → ℝ} {a : ℝ} (ha : a ≠ 0)
    (hX : TendstoInMeasure P X atTop (fun _ ↦ a)) :
    TendstoInMeasure P (fun M ω ↦ (X M ω)⁻¹) atTop (fun _ ↦ a⁻¹) := by
  rw [tendstoInMeasure_iff_dist] at hX ⊢
  intro ε hε
  have hapos : 0 < |a| := abs_pos.mpr ha
  let δ : ℝ := min (|a| / 2) (ε * |a| ^ 2 / 2)
  have hδpos : 0 < δ := lt_min (by positivity) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hX δ hδpos)
    (fun _ ↦ bot_le) fun M ↦ ?_
  refine measure_mono fun ω hω ↦ ?_
  simp only [mem_ofPred_eq, Real.dist_eq] at hω ⊢
  by_contra hlt
  push Not at hlt
  have h1 : |X M ω - a| < |a| / 2 := hlt.trans_le (min_le_left _ _)
  have h2 : |X M ω - a| < ε * |a| ^ 2 / 2 := hlt.trans_le (min_le_right _ _)
  have hXge : |a| / 2 < |X M ω| := by
    have := abs_sub_abs_le_abs_sub a (X M ω)
    rw [abs_sub_comm] at this
    linarith
  have hXne : X M ω ≠ 0 := abs_pos.mp (by linarith)
  have hinv : |(X M ω)⁻¹ - a⁻¹| = |X M ω - a| / (|X M ω| * |a|) := by
    rw [inv_sub_inv hXne ha, abs_div, abs_mul, abs_sub_comm]
  have hbound : |X M ω - a| / (|X M ω| * |a|) < ε := by
    rw [div_lt_iff₀ (mul_pos (by linarith) hapos)]
    have hmul : ε * (|a| / 2 * |a|) ≤ ε * (|X M ω| * |a|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hXge.le hapos.le) hε.le
    have hlin : ε * (|a| / 2 * |a|) = ε * |a| ^ 2 / 2 := by ring
    linarith
  linarith

private lemma tendstoInMeasure_finset_sum_real {ι : Type*} {P : Measure Ω} (s : Finset ι)
    {X : ι → ℕ → Ω → ℝ} {a : ι → ℝ}
    (hX : ∀ i ∈ s, TendstoInMeasure P (X i) atTop (fun _ ↦ a i)) :
    TendstoInMeasure P (fun M ω ↦ ∑ i ∈ s, X i M ω) atTop (fun _ ↦ ∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using tendstoInMeasure_const_real P 0
  | @insert i s hi ih =>
    have hstep1 : (fun M ω ↦ ∑ j ∈ insert i s, X j M ω) =
        fun M ω ↦ X i M ω + ∑ j ∈ s, X j M ω := by
      ext M ω; exact Finset.sum_insert hi
    have hstep2 : (fun _ : Ω ↦ ∑ j ∈ insert i s, a j) =
        fun _ : Ω ↦ a i + ∑ j ∈ s, a j := by
      ext _; exact Finset.sum_insert hi
    rw [hstep1, hstep2]
    exact tendstoInMeasure_add_real (hX i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hX j (Finset.mem_insert_of_mem hj))

private lemma tendstoInMeasure_finset_prod_real {ι : Type*} {P : Measure Ω} (s : Finset ι)
    {X : ι → ℕ → Ω → ℝ} {a : ι → ℝ}
    (hX : ∀ i ∈ s, TendstoInMeasure P (X i) atTop (fun _ ↦ a i)) :
    TendstoInMeasure P (fun M ω ↦ ∏ i ∈ s, X i M ω) atTop (fun _ ↦ ∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using tendstoInMeasure_const_real P 1
  | @insert i s hi ih =>
    have hstep1 : (fun M ω ↦ ∏ j ∈ insert i s, X j M ω) =
        fun M ω ↦ X i M ω * ∏ j ∈ s, X j M ω := by
      ext M ω; exact Finset.prod_insert hi
    have hstep2 : (fun _ : Ω ↦ ∏ j ∈ insert i s, a j) =
        fun _ : Ω ↦ a i * ∏ j ∈ s, a j := by
      ext _; exact Finset.prod_insert hi
    rw [hstep1, hstep2]
    exact tendstoInMeasure_mul_real (hX i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hX j (Finset.mem_insert_of_mem hj))

private lemma tendstoInMeasure_matrix_det {P : Measure Ω} {n : ℕ}
    {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ j k : Fin n, TendstoInMeasure P (fun M ω ↦ A M ω j k) atTop (fun _ ↦ G j k)) :
    TendstoInMeasure P (fun M ω ↦ (A M ω).det) atTop (fun _ ↦ G.det) := by
  have hdet1 : (fun M ω ↦ (A M ω).det) =
      fun M ω ↦ ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, A M ω (σ i) i := by
    ext M ω
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  have hdet2 : (fun _ : Ω ↦ G.det) =
      fun _ : Ω ↦ ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, G (σ i) i := by
    ext _
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hdet1, hdet2]
  refine tendstoInMeasure_finset_sum_real Finset.univ fun σ _ ↦ ?_
  exact tendstoInMeasure_const_mul_real _
    (tendstoInMeasure_finset_prod_real Finset.univ fun i _ ↦ hA (σ i) i)

private lemma tendstoInMeasure_matrix_adjugate_entry {P : Measure Ω} {n : ℕ}
    {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ j k : Fin n, TendstoInMeasure P (fun M ω ↦ A M ω j k) atTop (fun _ ↦ G j k))
    (j k : Fin n) :
    TendstoInMeasure P (fun M ω ↦ (A M ω).adjugate j k) atTop (fun _ ↦ G.adjugate j k) := by
  have hadj1 : (fun M ω ↦ (A M ω).adjugate j k) =
      fun M ω ↦ ((A M ω).updateRow k (Pi.single (M := fun _ ↦ ℝ) j 1)).det := by
    ext M ω
    rw [Matrix.adjugate_apply]
  have hadj2 : (fun _ : Ω ↦ G.adjugate j k) =
      fun _ : Ω ↦ (G.updateRow k (Pi.single (M := fun _ ↦ ℝ) j 1)).det := by
    ext _
    rw [Matrix.adjugate_apply]
  rw [hadj1, hadj2]
  refine tendstoInMeasure_matrix_det fun r c ↦ ?_
  by_cases hr : r = k
  · subst hr
    simp only [Matrix.updateRow_self]
    exact tendstoInMeasure_const_real P ((Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ)) c)
  · simp only [Matrix.updateRow_ne hr]
    exact hA r c

private lemma finset_sum_mul_sq_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx]
    have hcs : 2 * (a x * b x) * (∑ i ∈ s, a i * b i) ≤
        a x ^ 2 * (∑ i ∈ s, b i ^ 2) + (∑ i ∈ s, a i ^ 2) * b x ^ 2 := by
      have hsum : ∑ i ∈ s, 2 * (a x * b x) * (a i * b i) ≤
          ∑ i ∈ s, (a x ^ 2 * b i ^ 2 + a i ^ 2 * b x ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (a x * b i - a i * b x)]
      simpa [Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib] using hsum
    nlinarith

private lemma abs_mean_mul_le_sqrt_mul_sqrt {M : ℕ} (hM : 0 < M) (a b : Fin M → ℝ) :
    |(1 / (M : ℝ)) * ∑ i : Fin M, a i * b i| ≤
      Real.sqrt ((1 / (M : ℝ)) * ∑ i : Fin M, a i ^ 2) *
        Real.sqrt ((1 / (M : ℝ)) * ∑ i : Fin M, b i ^ 2) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hcs := finset_sum_mul_sq_le Finset.univ a b
  have hdiv : ((1 / (M : ℝ)) * ∑ i : Fin M, a i * b i) ^ 2 ≤
      ((1 / (M : ℝ)) * ∑ i : Fin M, a i ^ 2) * ((1 / (M : ℝ)) * ∑ i : Fin M, b i ^ 2) := by
    have hsq : ((1 / (M : ℝ)) * ∑ i : Fin M, a i * b i) ^ 2 =
        (1 / (M : ℝ) ^ 2) * (∑ i : Fin M, a i * b i) ^ 2 := by ring
    have hrhs : ((1 / (M : ℝ)) * ∑ i : Fin M, a i ^ 2) * ((1 / (M : ℝ)) * ∑ i : Fin M, b i ^ 2) =
        (1 / (M : ℝ) ^ 2) * ((∑ i : Fin M, a i ^ 2) * (∑ i : Fin M, b i ^ 2)) := by ring
    rw [hsq, hrhs]
    exact mul_le_mul_of_nonneg_left hcs (by positivity)
  have hnonneg1 : 0 ≤ (1 / (M : ℝ)) * ∑ i : Fin M, a i ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hnonneg1]
  exact Real.sqrt_le_sqrt hdiv

end PrivateSimHelpers

/-! ### Lemma 2 and
Theorem 1 -/

section SimulationConvergence

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- **Weak Law of Large Numbers for sample Gram matrix entries
(Lemma 2, part 1)**: if sample paths
`(S^{(i)})_{i \in \mathbb{N}}` are i.i.d. with marginal law `P.map St` and basis functions are in
`L^2(P)`, then the sample Gram matrix entries converge in probability to
`idealGramMatrix P Φt St N`. -/
theorem tendstoInMeasure_sampleGram_of_iIndep {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ) (St : Ω → Fin d → ℝ) (N : ℕ)
    (S_seq : ℕ → Ω → Fin d → ℝ)
    (hindep : iIndepFun S_seq P)
    (hident : ∀ i : ℕ, IdentDistrib (S_seq i) St P P)
    (hbasis_meas : ∀ j : Fin (N + 1), Measurable (fun s : Fin d → ℝ ↦ basisVec Φt N s j))
    (hbasis_L2 : ∀ j : Fin (N + 1), MemLp (fun ω ↦ basisVec Φt N (St ω) j) 2 P)
    (j k : Fin (N + 1)) :
    TendstoInMeasure P
      (fun (M : ℕ) (ω : Ω) ↦ (1 / (M : ℝ)) *
        ∑ i ∈ Finset.range M, basisVec Φt N (S_seq i ω) j * basisVec Φt N (S_seq i ω) k)
      atTop (fun _ ↦ idealGramMatrix P Φt St N j k) := by
  let g : (Fin d → ℝ) → ℝ := fun s ↦ basisVec Φt N s j * basisVec Φt N s k
  have hg_meas : Measurable g := (hbasis_meas j).mul (hbasis_meas k)
  have hg_int : Integrable (fun ω ↦ g (St ω)) P := (hbasis_L2 j).integrable_mul (hbasis_L2 k)
  have hcomp_indep : iIndepFun (fun i ω ↦ g (S_seq i ω)) P :=
    hindep.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hcomp_ident : ∀ i : ℕ, IdentDistrib (fun ω ↦ g (S_seq i ω)) (fun ω ↦ g (St ω)) P P :=
    fun i ↦ (hident i).comp hg_meas
  have hg_int0 : Integrable (fun ω ↦ g (S_seq 0 ω)) P :=
    ((hcomp_ident 0).symm.integrable_iff).mp hg_int
  have hslln := strong_law_ae (fun i ω ↦ g (S_seq i ω)) hg_int0
    (fun _ _ hij ↦ hcomp_indep.indepFun hij)
    (fun i ↦ (hcomp_ident i).trans (hcomp_ident 0).symm)
  have hmean0 : ∫ x, g (S_seq 0 x) ∂P = idealGramMatrix P Φt St N j k :=
    (hcomp_ident 0).integral_eq
  rw [hmean0] at hslln
  have hae_lim : ∀ᵐ ω ∂P, Tendsto (fun M : ℕ ↦ (1 / (M : ℝ)) *
      ∑ i ∈ Finset.range M, basisVec Φt N (S_seq i ω) j * basisVec Φt N (S_seq i ω) k)
      atTop (𝓝 (idealGramMatrix P Φt St N j k)) := by
    filter_upwards [hslln] with ω hω
    simpa [g, one_div] using hω
  exact tendstoInMeasure_of_tendsto_ae
    (fun M ↦ ((Finset.aemeasurable_fun_sum (Finset.range M) fun i _ ↦
      hg_meas.comp_aemeasurable (hident i).aemeasurable_fst).const_mul _).aestronglyMeasurable)
    hae_lim

private lemma tendstoInMeasure_slln_comp {P : Measure Ω} [IsProbabilityMeasure P]
    {α : Type*} [MeasurableSpace α]
    (S_seq : ℕ → Ω → α) (St : Ω → α)
    (hindep : iIndepFun S_seq P)
    (hident : ∀ i : ℕ, IdentDistrib (S_seq i) St P P)
    {g : α → ℝ} (hg_meas : Measurable g) (hg_int : Integrable (fun ω ↦ g (St ω)) P) :
    TendstoInMeasure P
      (fun (M : ℕ) (ω : Ω) ↦ (1 / (M : ℝ)) * ∑ i ∈ Finset.range M, g (S_seq i ω))
      atTop (fun _ ↦ ∫ x, g (St x) ∂P) := by
  have hcomp_indep : iIndepFun (fun i ω ↦ g (S_seq i ω)) P :=
    hindep.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hcomp_ident : ∀ i : ℕ, IdentDistrib (fun ω ↦ g (S_seq i ω)) (fun ω ↦ g (St ω)) P P :=
    fun i ↦ (hident i).comp hg_meas
  have hg_int0 : Integrable (fun ω ↦ g (S_seq 0 ω)) P :=
    ((hcomp_ident 0).symm.integrable_iff).mp hg_int
  have hslln := strong_law_ae (fun i ω ↦ g (S_seq i ω)) hg_int0
    (fun _ _ hij ↦ hcomp_indep.indepFun hij)
    (fun i ↦ (hcomp_ident i).trans (hcomp_ident 0).symm)
  have hmean0 : ∫ x, g (S_seq 0 x) ∂P = ∫ x, g (St x) ∂P :=
    (hcomp_ident 0).integral_eq
  rw [hmean0] at hslln
  have hae_lim : ∀ᵐ ω ∂P, Tendsto (fun M : ℕ ↦
      (1 / (M : ℝ)) * ∑ i ∈ Finset.range M, g (S_seq i ω)) atTop
      (𝓝 (∫ x, g (St x) ∂P)) := by
    filter_upwards [hslln] with ω hω
    simpa [one_div] using hω
  exact tendstoInMeasure_of_tendsto_ae
    (fun M ↦ ((Finset.aemeasurable_fun_sum (Finset.range M) fun i _ ↦
      hg_meas.comp_aemeasurable (hident i).aemeasurable_fst).const_mul _).aestronglyMeasurable)
    hae_lim

private lemma tendstoInMeasure_sampleCrossVec_err_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ) (St : Ω → Fin d → ℝ) (N : ℕ)
    (zt : (Fin d → ℝ) → ℝ)
    (ZM : ℕ → Ω → ℝ)
    (S_seq : ℕ → Ω → Fin d → ℝ)
    (Z_sample : (M : ℕ) → Ω → Fin M → ℝ)
    (hindep : iIndepFun S_seq P)
    (hident : ∀ i : ℕ, IdentDistrib (S_seq i) St P P)
    (hbasis_meas : ∀ j : Fin (N + 1), Measurable (fun s : Fin d → ℝ ↦ basisVec Φt N s j))
    (hbasis_L2 : ∀ j : Fin (N + 1), MemLp (fun ω ↦ basisVec Φt N (St ω) j) 2 P)
    {mH0 : MeasurableSpace Ω} (hmH0 : mH0 ≤ m0)
    {mFuture : MeasurableSpace Ω} (hmFut : mFuture ≤ mH0)
    (hcond_mom : ∀ (M : ℕ) (i : Fin M),
      MemLp (fun ω ↦ Z_sample M ω i - zt (S_seq i ω)) 2 P ∧
      P[fun ω' ↦ (Z_sample M ω' i - zt (S_seq i ω')) ^ 2 | mFuture] =ᵐ[P]
        P[fun ω' ↦ (ZM M ω' - zt (St ω')) ^ 2 | mFuture])
    (hZM_fut : ∀ M : ℕ,
      P[fun ω' ↦ (ZM M ω' - zt (St ω')) ^ 2 | mH0] =ᵐ[P]
        P[fun ω' ↦ (ZM M ω' - zt (St ω')) ^ 2 | mFuture])
    (hZ_conv : TendstoInMeasure P
      (fun M ↦ condL2Norm P mH0 ((fun ω ↦ zt (St ω)) - ZM M)) atTop 0)
    (j : Fin (N + 1)) :
    TendstoInMeasure P
      (fun (M : ℕ) (ω : Ω) ↦ (1 / (M : ℝ)) *
        ∑ i : Fin M, basisVec Φt N (S_seq i ω) j * (Z_sample M ω i - zt (S_seq i ω)))
      atTop 0 := by
  let Zt : Ω → ℝ := fun ω ↦ zt (St ω)
  let F1 : ℕ → Ω → ℝ := fun M ω ↦
    Real.sqrt ((1 / (M : ℝ)) * ∑ i ∈ Finset.range M, (basisVec Φt N (S_seq i ω) j) ^ 2)
  let F2 : ℕ → Ω → ℝ := fun M ω ↦
    Real.sqrt ((1 / (M : ℝ)) * ∑ i : Fin M, (Z_sample M ω i - zt (S_seq i ω)) ^ 2)
  have hF1_conv : TendstoInMeasure P F1 atTop
      (fun _ ↦ Real.sqrt (∫ x, (basisVec Φt N (St x) j) ^ 2 ∂P)) := by
    have hsq := tendstoInMeasure_slln_comp S_seq St hindep hident
      ((hbasis_meas j).pow_const 2) (integrable_sq_of_memLp_two (hbasis_L2 j))
    rw [tendstoInMeasure_iff_dist] at hsq ⊢
    intro ε hε
    let I0 : ℝ := ∫ x, (basisVec Φt N (St x) j) ^ 2 ∂P
    have hI0_nonneg : 0 ≤ I0 := integral_nonneg fun _ ↦ sq_nonneg _
    let δ : ℝ := ε ^ 2
    have hδ_pos : 0 < δ := sq_pos_of_pos hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hsq δ hδ_pos)
      (fun _ ↦ bot_le) (fun M ↦ measure_mono fun ω hω ↦ ?_)
    simp only [mem_ofPred_eq, Real.dist_eq] at hω ⊢
    let u : ℝ := (1 / (M : ℝ)) * ∑ i ∈ Finset.range M, (basisVec Φt N (S_seq i ω) j) ^ 2
    have hu_nonneg : 0 ≤ u := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hmul : |Real.sqrt u - Real.sqrt I0| * (Real.sqrt u + Real.sqrt I0) = |u - I0| := by
      have hdiff_sq : (Real.sqrt u - Real.sqrt I0) * (Real.sqrt u + Real.sqrt I0) = u - I0 := by
        calc (Real.sqrt u - Real.sqrt I0) * (Real.sqrt u + Real.sqrt I0)
            = (Real.sqrt u) ^ 2 - (Real.sqrt I0) ^ 2 := by ring
          _ = u - I0 := by rw [Real.sq_sqrt hu_nonneg, Real.sq_sqrt hI0_nonneg]
      calc |Real.sqrt u - Real.sqrt I0| * (Real.sqrt u + Real.sqrt I0)
          = |Real.sqrt u - Real.sqrt I0| * |Real.sqrt u + Real.sqrt I0| := by
              rw [abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
        _ = |(Real.sqrt u - Real.sqrt I0) * (Real.sqrt u + Real.sqrt I0)| := (abs_mul _ _).symm
        _ = |u - I0| := by rw [hdiff_sq]
    have hω' : ε ≤ |Real.sqrt u - Real.sqrt I0| := hω
    have hle_sum : |Real.sqrt u - Real.sqrt I0| ≤ Real.sqrt u + Real.sqrt I0 := by
      calc |Real.sqrt u - Real.sqrt I0|
          ≤ |Real.sqrt u| + |Real.sqrt I0| := abs_sub _ _
        _ = Real.sqrt u + Real.sqrt I0 := by
            rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    calc δ = ε * ε := sq ε
      _ ≤ |Real.sqrt u - Real.sqrt I0| * (Real.sqrt u + Real.sqrt I0) :=
          mul_le_mul hω' (hω'.trans hle_sum) hε.le (abs_nonneg _)
      _ = |u - I0| := hmul
  have hF2_conv : TendstoInMeasure P F2 atTop 0 := by
    rw [tendstoInMeasure_iff_dist]
    intro δ hδ
    rw [ENNReal.tendsto_atTop_zero]
    intro η hη
    by_cases hη_top : η = ⊤
    · subst hη_top; exact ⟨0, fun _ _ ↦ le_top⟩
    have hηpos : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_top
    let r : ℝ := Real.sqrt (η.toReal * δ ^ 2 / 2)
    have hrpos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hZ_sub := (tendstoInMeasure_iff_dist.mp hZ_conv) r hrpos
    obtain ⟨M1, hM1⟩ := ENNReal.tendsto_atTop_zero.mp hZ_sub (η / 2) (ENNReal.half_pos hη.ne')
    refine ⟨max M1 1, fun M hM ↦ ?_⟩
    have hM_ge1 : 1 ≤ M := le_trans (le_max_right M1 1) hM
    have hM_geM1 : M1 ≤ M := le_trans (le_max_left M1 1) hM
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    let A : Set Ω := {ω | condL2Norm P mFuture (Zt - ZM M) ω < r}
    have hA_meas : @MeasurableSet Ω mFuture A :=
      (stronglyMeasurable_condL2Norm P mFuture (Zt - ZM M)).measurable measurableSet_Iio
    have hmFut0 : mFuture ≤ m0 := hmFut.trans hmH0
    have hsq_diff : (fun ω' ↦ (ZM M ω' - Zt ω') ^ 2) = fun ω' ↦ ((Zt - ZM M) ω') ^ 2 := by
      ext ω'; simp only [Pi.sub_apply]; ring
    have hnorm_ae : condL2Norm P mH0 (Zt - ZM M) =ᵐ[P] condL2Norm P mFuture (Zt - ZM M) := by
      have hfut : P[fun ω' ↦ (ZM M ω' - Zt ω') ^ 2 | mH0] =ᵐ[P]
          P[fun ω' ↦ (ZM M ω' - Zt ω') ^ 2 | mFuture] := hZM_fut M
      rw [hsq_diff] at hfut
      filter_upwards [hfut] with ω hω
      rw [condL2Norm_apply, condL2Norm_apply, hω]
    have hAc_eq : P Aᶜ = P {ω | r ≤ dist (condL2Norm P mH0 (Zt - ZM M) ω) 0} := by
      refine measure_congr ?_
      filter_upwards [hnorm_ae] with ω hω
      simp only [Set.mem_compl_iff, A, Set.mem_ofPred_eq, not_lt,
        Real.dist_eq, sub_zero, hω, abs_of_nonneg (condL2Norm_nonneg P mFuture (Zt - ZM M) ω)]
    have hPAc : P Aᶜ ≤ η / 2 := by
      rw [hAc_eq]
      exact hM1 M hM_geM1
    let E : Set Ω := {ω | δ ≤ dist (F2 M ω) 0}
    let g_err : Ω → ℝ := fun ω ↦
      (1 / (M : ℝ)) * ∑ i : Fin M, (Z_sample M ω i - zt (S_seq i ω)) ^ 2
    have hg_int : Integrable g_err P :=
      (integrable_finset_sum' Finset.univ fun i _ ↦
        integrable_sq_of_memLp_two (hcond_mom M i).1).const_mul _
    have hg_nonneg : 0 ≤ᵐ[P.restrict A] g_err := ae_of_all _ fun ω ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hEA_sub : E ∩ A ⊆ {ω | ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal (g_err ω)} := by
      rintro ω ⟨hE, _⟩
      simp only [E, mem_ofPred_eq, Real.dist_eq, sub_zero] at hE
      simp only [mem_ofPred_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : δ ^ 2 ≤ (F2 M ω) ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_pos hδ]; exact hE)
      have hF2_sq : (F2 M ω) ^ 2 = g_err ω :=
        Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      rwa [hF2_sq] at hsq
    have hmarkov_A : (P.restrict A) {ω | ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal (g_err ω)} ≤
        ENNReal.ofReal ((∫ ω in A, g_err ω ∂P) / δ ^ 2) := by
      have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
      have hlint := mul_meas_ge_le_lintegral₀ (μ := P.restrict A)
        hg_int.restrict.aemeasurable.ennreal_ofReal (ENNReal.ofReal (δ ^ 2))
      rw [← ofReal_integral_eq_lintegral_ofReal hg_int.restrict hg_nonneg] at hlint
      rw [ENNReal.ofReal_div_of_pos hδ2,
        ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hδ2).ne')
          (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact hlint
    have hint_A_le : ∫ ω in A, g_err ω ∂P ≤ r ^ 2 := by
      have hsum_int : ∫ ω in A, g_err ω ∂P =
          (1 / (M : ℝ)) * ∑ i : Fin M, ∫ ω in A, (Z_sample M ω i - zt (S_seq i ω)) ^ 2 ∂P := by
        dsimp [g_err]
        rw [integral_const_mul, integral_finset_sum' Finset.univ
          fun i _ ↦ (integrable_sq_of_memLp_two (hcond_mom M i).1).restrict]
      rw [hsum_int]
      have hterm_le : ∀ i : Fin M,
          ∫ ω in A, (Z_sample M ω i - zt (S_seq i ω)) ^ 2 ∂P ≤ r ^ 2 := by
        intro i
        have hce1 := setIntegral_condExp hmFut0
          (integrable_sq_of_memLp_two (hcond_mom M i).1) hA_meas
        have hce2 :
            ∫ ω in A,
              P[fun ω' ↦ (Z_sample M ω' i - zt (S_seq i ω')) ^ 2 | mFuture] ω ∂P =
            ∫ ω in A, P[fun ω' ↦ (ZM M ω' - Zt ω') ^ 2 | mFuture] ω ∂P :=
          setIntegral_congr_ae (hmFut0 _ hA_meas)
            ((hcond_mom M i).2.mono fun ω hω _ ↦ hω)
        have hae_r2 : ∀ᵐ ω ∂(P.restrict A),
            P[fun ω' ↦ (ZM M ω' - Zt ω') ^ 2 | mFuture] ω ≤ r ^ 2 := by
          rw [ae_restrict_iff' (hmFut0 _ hA_meas)]
          filter_upwards [sq_condL2Norm_ae_eq (P := P) (mH0 := mFuture) (Z := Zt - ZM M)]
            with ω hsq hωA
          rw [hsq_diff, ← hsq]
          have hlt : condL2Norm P mFuture (Zt - ZM M) ω < r := hωA
          exact sq_le_sq.mpr (by
            rw [abs_of_nonneg (condL2Norm_nonneg _ _ _ _), abs_of_pos hrpos]
            exact hlt.le)
        have hPA_le : P.real A ≤ 1 := by
          have h1 : P.real A ≤ P.real (Set.univ : Set Ω) := measureReal_mono (Set.subset_univ A)
          simpa only [probReal_univ] using h1
        calc ∫ ω in A, (Z_sample M ω i - zt (S_seq i ω)) ^ 2 ∂P
            = ∫ ω in A,
                P[fun ω' ↦ (Z_sample M ω' i - zt (S_seq i ω')) ^ 2 | mFuture] ω ∂P := hce1.symm
          _ = ∫ ω in A, P[fun ω' ↦ (ZM M ω' - Zt ω') ^ 2 | mFuture] ω ∂P := hce2
          _ ≤ ∫ _ in A, r ^ 2 ∂P :=
              setIntegral_mono_ae_restrict integrable_condExp.restrict
                (integrableOn_const (hs := measure_ne_top P A)) hae_r2
          _ = r ^ 2 * P.real A := by simp [smul_eq_mul, mul_comm]
          _ ≤ r ^ 2 * 1 := mul_le_mul_of_nonneg_left hPA_le (sq_nonneg r)
          _ = r ^ 2 := mul_one _
      calc (1 / (M : ℝ)) * ∑ i : Fin M, ∫ ω in A, (Z_sample M ω i - zt (S_seq i ω)) ^ 2 ∂P
          ≤ (1 / (M : ℝ)) * ∑ _ : Fin M, r ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm_le i) (by positivity)
        _ = r ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hMpos.ne']
    have hPEA : P (E ∩ A) ≤ η / 2 := by
      have hres : P (E ∩ A) = (P.restrict A) (E ∩ A) := by
        rw [Measure.restrict_apply' (hmFut0 _ hA_meas)]
        congr 1
        ext ω
        simp
      rw [hres]
      calc (P.restrict A) (E ∩ A)
          ≤ (P.restrict A) {ω | ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal (g_err ω)} :=
            measure_mono hEA_sub
        _ ≤ ENNReal.ofReal ((∫ ω in A, g_err ω ∂P) / δ ^ 2) := hmarkov_A
        _ ≤ ENNReal.ofReal (r ^ 2 / δ ^ 2) :=
            ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hint_A_le (sq_nonneg δ))
        _ = η / 2 := by
            have hr_sq : r ^ 2 = η.toReal * δ ^ 2 / 2 := Real.sq_sqrt (by positivity)
            rw [hr_sq]
            have hdiv : η.toReal * δ ^ 2 / 2 / δ ^ 2 = η.toReal / 2 := by
              field_simp [hδ.ne']
            rw [hdiv, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_toReal hη_top]
            norm_num
    have hE_sub : E ⊆ Aᶜ ∪ (E ∩ A) := by
      intro ω hω
      by_cases hA : ω ∈ A
      · exact Or.inr ⟨hω, hA⟩
      · exact Or.inl hA
    calc P E ≤ P (Aᶜ ∪ (E ∩ A)) := measure_mono hE_sub
      _ ≤ P Aᶜ + P (E ∩ A) := measure_union_le _ _
      _ ≤ η / 2 + η / 2 := add_le_add hPAc hPEA
      _ = η := ENNReal.add_halves η
  have hprod_conv : TendstoInMeasure P (fun M ω ↦ F1 M ω * F2 M ω) atTop 0 := by
    have hm := tendstoInMeasure_mul_real hF1_conv hF2_conv
    convert hm using 1
    ext ω
    exact (mul_zero _).symm
  rw [tendstoInMeasure_iff_dist] at hprod_conv ⊢
  intro ε hε
  have hp := hprod_conv ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
    (fun _ ↦ bot_le) ?_
  intro M
  by_cases hM0 : M = 0
  · subst hM0
    simp [hε.not_ge]
  · refine measure_mono fun ω hω ↦ ?_
    simp only [mem_ofPred_eq, Pi.zero_apply, Real.dist_eq, sub_zero] at hω ⊢
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    refine hω.trans ?_
    have hcs := abs_mean_mul_le_sqrt_mul_sqrt (Nat.pos_of_ne_zero hM0)
      (fun i : Fin M ↦ basisVec Φt N (S_seq i ω) j)
      (fun i : Fin M ↦ Z_sample M ω i - zt (S_seq i ω))
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (basisVec Φt N (S_seq i ω) j) ^ 2)] at hcs
    exact hcs

/-- **Sample cross-moment convergence (Lemma 2, cross-vector
step)**: under i.i.d. simulated trajectories `(S^{(i)})_{i \in \mathbb{N}}`, conditional
second-moment invariance Eq. (18), and
`‖Z_t - Z_{M,t}‖_2 →^P 0`, the normalized sample cross-moment vector
`M⁻¹ (Φ^{(M)}_{t,N})ᵀ Z_t^{(M)}` converges in probability to `idealCrossVec P Φt St N Zt`. -/
theorem tendstoInMeasure_sampleCrossVec_of_condMom {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ) (St : Ω → Fin d → ℝ) (N : ℕ)
    (zt : (Fin d → ℝ) → ℝ) (hzt_meas : Measurable zt)
    (ZM : ℕ → Ω → ℝ)
    (S_seq : ℕ → Ω → Fin d → ℝ)
    (Z_sample : (M : ℕ) → Ω → Fin M → ℝ)
    (hindep : iIndepFun S_seq P)
    (hident : ∀ i : ℕ, IdentDistrib (S_seq i) St P P)
    (hbasis_meas : ∀ j : Fin (N + 1), Measurable (fun s : Fin d → ℝ ↦ basisVec Φt N s j))
    (hbasis_L2 : ∀ j : Fin (N + 1), MemLp (fun ω ↦ basisVec Φt N (St ω) j) 2 P)
    (hZt_L2 : MemLp (fun ω ↦ zt (St ω)) 2 P)
    {mH0 : MeasurableSpace Ω} (hmH0 : mH0 ≤ m0)
    {mFuture : MeasurableSpace Ω} (hmFut : mFuture ≤ mH0)
    (hcond_mom : ∀ (M : ℕ) (i : Fin M),
      MemLp (fun ω ↦ Z_sample M ω i - zt (S_seq i ω)) 2 P ∧
      P[fun ω' ↦ (Z_sample M ω' i - zt (S_seq i ω')) ^ 2 | mFuture] =ᵐ[P]
        P[fun ω' ↦ (ZM M ω' - zt (St ω')) ^ 2 | mFuture])
    (hZM_fut : ∀ M : ℕ,
      P[fun ω' ↦ (ZM M ω' - zt (St ω')) ^ 2 | mH0] =ᵐ[P]
        P[fun ω' ↦ (ZM M ω' - zt (St ω')) ^ 2 | mFuture])
    (hZ_conv : TendstoInMeasure P
      (fun M ↦ condL2Norm P mH0 ((fun ω ↦ zt (St ω)) - ZM M)) atTop 0)
    (j : Fin (N + 1)) :
    TendstoInMeasure P
      (fun (M : ℕ) (ω : Ω) ↦ ((1 / (M : ℝ)) •
        ((sampleDesignMatrix Φt N M (fun i : Fin M ↦ S_seq i ω))ᵀ *ᵥ Z_sample M ω)) j)
      atTop (fun _ ↦ idealCrossVec P Φt St N (fun ω ↦ zt (St ω)) j) := by
  let term1 : ℕ → Ω → ℝ := fun M ω ↦ (1 / (M : ℝ)) *
    ∑ i ∈ Finset.range M, basisVec Φt N (S_seq i ω) j * zt (S_seq i ω)
  let term2 : ℕ → Ω → ℝ := fun M ω ↦ (1 / (M : ℝ)) *
    ∑ i : Fin M, basisVec Φt N (S_seq i ω) j * (Z_sample M ω i - zt (S_seq i ω))
  have hdecomp : ∀ (M : ℕ) (ω : Ω),
      ((1 / (M : ℝ)) •
        ((sampleDesignMatrix Φt N M (fun i : Fin M ↦ S_seq i ω))ᵀ *ᵥ Z_sample M ω)) j =
      term1 M ω + term2 M ω := by
    intro M ω
    dsimp only [term1, term2]
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ basisVec Φt N (S_seq i ω) j * zt (S_seq i ω))]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      sampleDesignMatrix_apply, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_sub_cancel]
  have hterm1_conv : TendstoInMeasure P term1 atTop
      (fun _ ↦ idealCrossVec P Φt St N (fun ω ↦ zt (St ω)) j) := by
    have hraw := tendstoInMeasure_slln_comp S_seq St hindep hident
      (g := fun s ↦ basisVec Φt N s j * zt s)
      ((hbasis_meas j).mul hzt_meas) ((hbasis_L2 j).integrable_mul hZt_L2)
    have hcross_eq :
        (fun _ : Ω ↦ ∫ x, basisVec Φt N (St x) j * zt (St x) ∂P) =
        fun _ : Ω ↦ idealCrossVec P Φt St N (fun ω ↦ zt (St ω)) j := rfl
    rwa [hcross_eq] at hraw
  have hterm2_conv : TendstoInMeasure P term2 atTop 0 :=
    tendstoInMeasure_sampleCrossVec_err_zero Φt St N zt ZM S_seq Z_sample
      hindep hident hbasis_meas hbasis_L2 hmH0 hmFut hcond_mom hZM_fut hZ_conv j
  have hsum_conv := tendstoInMeasure_add_real (b := (0 : ℝ)) hterm1_conv hterm2_conv
  have heq_fn :
      (fun (M : ℕ) (ω : Ω) ↦ ((1 / (M : ℝ)) •
        ((sampleDesignMatrix Φt N M (fun i : Fin M ↦ S_seq i ω))ᵀ *ᵥ Z_sample M ω)) j) =
      fun M ω ↦ term1 M ω + term2 M ω := by
    ext M ω
    exact hdecomp M ω
  rw [heq_fn]
  have hlim_eq :
      (fun _ : Ω ↦ idealCrossVec P Φt St N (fun ω ↦ zt (St ω)) j + (0 : ℝ)) =
      fun _ : Ω ↦ idealCrossVec P Φt St N (fun ω ↦ zt (St ω)) j := by
    ext _; exact add_zero _
  rwa [hlim_eq] at hsum_conv

/-- **Lemma 2**: if the normalized sample Gram
matrix converges in probability to the positive-definite population Gram matrix
`idealGramMatrix P Φt St N` and the normalized sample cross-moment vector converges in
probability to `idealCrossVec P Φt St N Zt`, then `sampleOlsBeta →^P idealBeta` and
`‖idealProjection - sampleProjection‖_2 →^P 0` as `M → ∞`. -/
theorem tendstoInMeasure_sampleProjection_and_beta {P : Measure Ω} [IsProbabilityMeasure P]
    {mH0 : MeasurableSpace Ω} (hmH0 : mH0 ≤ m0)
    {d : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ) (St : Ω → Fin d → ℝ) (N : ℕ) (Zt : Ω → ℝ)
    (S_sample : (M : ℕ) → Ω → Fin M → Fin d → ℝ)
    (Z_sample : (M : ℕ) → Ω → Fin M → ℝ)
    (hbasis_L2 : ∀ j : Fin (N + 1), MemLp (fun ω ↦ basisVec Φt N (St ω) j) 2 P)
    (hsample_meas : ∀ (M : ℕ) (j : Fin (N + 1)),
      StronglyMeasurable[mH0] (fun ω ↦ sampleOlsBeta Φt N M (S_sample M ω) (Z_sample M ω) j))
    (hterm_L2 : ∀ (M : ℕ) (j : Fin (N + 1)),
      MemLp (fun ω ↦ (idealBeta P Φt St N Zt j -
        sampleOlsBeta Φt N M (S_sample M ω) (Z_sample M ω) j) *
        basisVec Φt N (St ω) j) 2 P)
    (hpos : (idealGramMatrix P Φt St N).PosDef)
    (hgram_conv : ∀ j k : Fin (N + 1),
      TendstoInMeasure P
        (fun (M : ℕ) (ω : Ω) ↦ ((1 / (M : ℝ)) •
          ProbabilityTheory.gramMatrix (sampleDesignMatrix Φt N M (S_sample M ω))) j k)
        atTop (fun _ ↦ idealGramMatrix P Φt St N j k))
    (hcross_conv : ∀ j : Fin (N + 1),
      TendstoInMeasure P
        (fun (M : ℕ) (ω : Ω) ↦ ((1 / (M : ℝ)) •
          ((sampleDesignMatrix Φt N M (S_sample M ω))ᵀ *ᵥ Z_sample M ω)) j)
        atTop (fun _ ↦ idealCrossVec P Φt St N Zt j)) :
    (∀ j : Fin (N + 1),
      TendstoInMeasure P
        (fun (M : ℕ) (ω : Ω) ↦ sampleOlsBeta Φt N M (S_sample M ω) (Z_sample M ω) j)
        atTop (fun _ ↦ idealBeta P Φt St N Zt j)) ∧
    TendstoInMeasure P
      (fun M : ℕ ↦ condL2Norm P mH0
        (idealProjection P Φt St N Zt -
          fun ω ↦ sampleProjection Φt St N M (S_sample M ω) (Z_sample M ω) ω))
      atTop 0 := by
  let G := idealGramMatrix P Φt St N
  let c := idealCrossVec P Φt St N Zt
  let β := idealBeta P Φt St N Zt
  let Ghat : ℕ → Ω → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := fun M ω ↦
    (1 / (M : ℝ)) • ProbabilityTheory.gramMatrix (sampleDesignMatrix Φt N M (S_sample M ω))
  let chat : ℕ → Ω → Fin (N + 1) → ℝ := fun M ω ↦
    (1 / (M : ℝ)) • ((sampleDesignMatrix Φt N M (S_sample M ω))ᵀ *ᵥ Z_sample M ω)
  have hunit : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit
  have hβ_eq : ∀ (M : ℕ) (ω : Ω), 1 ≤ M →
      sampleOlsBeta Φt N M (S_sample M ω) (Z_sample M ω) = (Ghat M ω)⁻¹ *ᵥ chat M ω := by
    intro M ω hM
    have hMpos : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let GM := ProbabilityTheory.gramMatrix (sampleDesignMatrix Φt N M (S_sample M ω))
    let vM := (sampleDesignMatrix Φt N M (S_sample M ω))ᵀ *ᵥ Z_sample M ω
    let α : ℝ := 1 / (M : ℝ)
    have hα : α ≠ 0 := one_div_ne_zero hMpos
    have hinv_smul : (α • GM)⁻¹ = α⁻¹ • GM⁻¹ := by
      rw [Matrix.inv_def, Matrix.inv_def, Matrix.det_smul, Fintype.card_fin,
        Matrix.adjugate_smul, Fintype.card_fin, Nat.add_sub_cancel,
        Ring.inverse_eq_inv', mul_inv_rev, smul_smul, smul_smul]
      congr 1
      have hαN : α ^ N ≠ 0 := pow_ne_zero N hα
      calc GM.det⁻¹ * (α ^ (N + 1))⁻¹ * α ^ N
          = GM.det⁻¹ * (α⁻¹ * (α ^ N)⁻¹) * α ^ N := by rw [pow_succ', mul_inv]
        _ = (α⁻¹ * GM.det⁻¹) * ((α ^ N)⁻¹ * α ^ N) := by ring
        _ = α⁻¹ * GM.det⁻¹ := by rw [inv_mul_cancel₀ hαN, mul_one]
    dsimp [Ghat, chat]
    change GM⁻¹ *ᵥ vM = (α • GM)⁻¹ *ᵥ (α • vM)
    rw [hinv_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hα, one_smul]
  have hdet_tend : TendstoInMeasure P (fun M ω ↦ (Ghat M ω).det) atTop (fun _ ↦ G.det) :=
    tendstoInMeasure_matrix_det hgram_conv
  have hdet_inv_tend : TendstoInMeasure P
      (fun M ω ↦ ((Ghat M ω).det)⁻¹) atTop (fun _ ↦ (G.det)⁻¹) :=
    tendstoInMeasure_inv_real hunit.ne_zero hdet_tend
  have hGinv_entry : ∀ j k : Fin (N + 1),
      TendstoInMeasure P (fun M ω ↦ (Ghat M ω)⁻¹ j k) atTop (fun _ ↦ G⁻¹ j k) := by
    intro j k
    have heq1 : (fun M ω ↦ (Ghat M ω)⁻¹ j k) =
        fun M ω ↦ ((Ghat M ω).det)⁻¹ * (Ghat M ω).adjugate j k := by
      ext M ω
      rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
    have heq2 : (fun _ : Ω ↦ G⁻¹ j k) = fun _ : Ω ↦ (G.det)⁻¹ * G.adjugate j k := by
      ext _
      rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
    rw [heq1, heq2]
    exact tendstoInMeasure_mul_real
      hdet_inv_tend (tendstoInMeasure_matrix_adjugate_entry hgram_conv j k)
  have hprod_entry : ∀ j : Fin (N + 1),
      TendstoInMeasure P (fun M ω ↦ ((Ghat M ω)⁻¹ *ᵥ chat M ω) j) atTop (fun _ ↦ β j) := by
    intro j
    have heq1 : (fun M ω ↦ ((Ghat M ω)⁻¹ *ᵥ chat M ω) j) =
        fun M ω ↦ ∑ k : Fin (N + 1), (Ghat M ω)⁻¹ j k * chat M ω k := by
      ext M ω; simp [Matrix.mulVec, dotProduct]
    have heq2 : (fun _ : Ω ↦ β j) = fun _ : Ω ↦ ∑ k : Fin (N + 1), G⁻¹ j k * c k := by
      ext _; simp [β, idealBeta_def, G, c, Matrix.mulVec, dotProduct]
    rw [heq1, heq2]
    exact tendstoInMeasure_finset_sum_real Finset.univ fun k _ ↦
      tendstoInMeasure_mul_real (hGinv_entry j k) (hcross_conv k)
  have hβ_conv : ∀ j : Fin (N + 1),
      TendstoInMeasure P
        (fun (M : ℕ) (ω : Ω) ↦ sampleOlsBeta Φt N M (S_sample M ω) (Z_sample M ω) j)
        atTop (fun _ ↦ β j) := by
    intro j
    have hj := hprod_entry j
    rw [tendstoInMeasure_iff_dist] at hj ⊢
    intro ε hε
    have hev : ∀ᶠ M in atTop,
        P {ω | ε ≤ dist (((Ghat M ω)⁻¹ *ᵥ chat M ω) j) (β j)} =
          P {ω | ε ≤ dist (sampleOlsBeta Φt N M (S_sample M ω) (Z_sample M ω) j) (β j)} := by
      filter_upwards [eventually_ge_atTop 1] with M hM
      congr 1; ext ω; simp [hβ_eq M ω hM]
    exact (hj ε hε).congr' hev
  refine ⟨hβ_conv, ?_⟩
  have hterm_norm : ∀ (M : ℕ) (j : Fin (N + 1)),
      condL2Norm P mH0 (fun ω ↦ (β j - sampleOlsBeta Φt N M (S_sample M ω) (Z_sample M ω) j) *
        basisVec Φt N (St ω) j) =ᵐ[P]
      fun ω ↦ |β j - sampleOlsBeta Φt N M (S_sample M ω) (Z_sample M ω) j| *
        condL2Norm P mH0 (fun ω' ↦ basisVec Φt N (St ω') j) ω := by
    intro M j
    let d_coeff : Ω → ℝ := fun ω ↦ β j - sampleOlsBeta Φt N M (S_sample M ω) (Z_sample M ω) j
    have hd_sm : StronglyMeasurable[mH0] d_coeff :=
      stronglyMeasurable_const.sub (hsample_meas M j)
    have hsq_eq : (fun ω ↦ (d_coeff ω * basisVec Φt N (St ω) j) ^ 2) =
        d_coeff ^ 2 * fun ω ↦ (basisVec Φt N (St ω) j) ^ 2 := by
      ext ω; simp only [Pi.mul_apply, Pi.pow_apply]; ring
    have hint_term : Integrable (d_coeff ^ 2 * fun ω ↦ (basisVec Φt N (St ω) j) ^ 2) P :=
      (integrable_sq_of_memLp_two (hterm_L2 M j)).congr (EventuallyEq.of_eq hsq_eq)
    have hpull := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := mH0)
      (hd_sm.pow 2) hint_term (integrable_sq_of_memLp_two (hbasis_L2 j))
    filter_upwards [hpull] with ω hω
    rw [condL2Norm_apply, condL2Norm_apply, hsq_eq, hω]
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have hsum_tri : ∀ (s : Finset (Fin (N + 1))) (f : Fin (N + 1) → Ω → ℝ),
      (∀ j ∈ s, MemLp (f j) 2 P) →
      condL2Norm P mH0 (∑ j ∈ s, f j) ≤ᵐ[P] ∑ j ∈ s, condL2Norm P mH0 (f j) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro f _
      simp only [Finset.sum_empty, condL2Norm_zero]
      exact ae_of_all P fun _ ↦ le_rfl
    | @insert a s ha ih =>
      intro f hf
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hmem_s : MemLp (∑ j ∈ s, f j) 2 P := by
        have hsum_eq : (∑ j ∈ s, f j) = fun ω ↦ ∑ j ∈ s, f j ω := by ext ω; simp
        rw [hsum_eq]
        exact memLp_finset_sum' s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      have h1 := condL2Norm_add_le (mH0 := mH0)
        (hf a (Finset.mem_insert_self a s)) hmem_s
      have h2 := ih (f := f) fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      filter_upwards [h1, h2] with ω hω1 hω2
      simp only [Pi.add_apply, Finset.sum_apply] at hω1 hω2 ⊢
      linarith
  have hdiff_bound : ∀ M : ℕ, condL2Norm P mH0
      (idealProjection P Φt St N Zt -
        fun ω ↦ sampleProjection Φt St N M (S_sample M ω) (Z_sample M ω) ω) ≤ᵐ[P]
      fun ω ↦ ∑ j : Fin (N + 1),
        |β j - sampleOlsBeta Φt N M (S_sample M ω) (Z_sample M ω) j| *
          condL2Norm P mH0 (fun ω' ↦ basisVec Φt N (St ω') j) ω := by
    intro M
    have hsum_eq : (idealProjection P Φt St N Zt -
        fun ω ↦ sampleProjection Φt St N M (S_sample M ω) (Z_sample M ω) ω) =
        ∑ j : Fin (N + 1),
          (fun ω ↦ (β j - sampleOlsBeta Φt N M (S_sample M ω) (Z_sample M ω) j) *
            basisVec Φt N (St ω) j) := by
      ext ω
      simp only [idealProjection_apply, sampleProjection_apply, β, Pi.sub_apply, Finset.sum_apply,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_eq]
    have htri := hsum_tri Finset.univ _ fun j _ ↦ hterm_L2 M j
    have hall : ∀ᵐ ω ∂P, ∀ j : Fin (N + 1),
        condL2Norm P mH0 (fun ω' ↦ (β j - sampleOlsBeta Φt N M (S_sample M ω') (Z_sample M ω') j) *
          basisVec Φt N (St ω') j) ω =
        |β j - sampleOlsBeta Φt N M (S_sample M ω) (Z_sample M ω) j| *
          condL2Norm P mH0 (fun ω' ↦ basisVec Φt N (St ω') j) ω :=
      ae_all_iff.mpr fun j ↦ hterm_norm M j
    filter_upwards [htri, hall] with ω hω1 hω2
    simp only [Finset.sum_apply] at hω1 ⊢
    exact le_trans hω1 (Finset.sum_le_sum fun j _ ↦ (hω2 j).le)
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  let δ : ℝ := ε / ((N + 1 : ℝ) + 1)
  have hδpos : 0 < δ := div_pos hε (by positivity)
  have hterm_tend : ∀ j : Fin (N + 1),
      Tendsto (fun M : ℕ ↦ P {ω | δ ≤ |β j - sampleOlsBeta Φt N M (S_sample M ω) (Z_sample M ω) j| *
        condL2Norm P mH0 (fun ω' ↦ basisVec Φt N (St ω') j) ω}) atTop (𝓝 0) := by
    intro j
    rw [ENNReal.tendsto_atTop_zero]
    intro η hη
    by_cases hη_top : η = ⊤
    · subst hη_top; exact ⟨0, fun _ _ ↦ le_top⟩
    let B : ℝ := Real.sqrt (2 * ((∫ ω, (basisVec Φt N (St ω) j) ^ 2 ∂P) + 1) / η.toReal) + 1
    have hBpos : 0 < B := by dsimp [B]; positivity
    have hmarkov_B : P {ω | B ≤ condL2Norm P mH0 (fun ω' ↦ basisVec Φt N (St ω') j) ω} ≤ η / 2 := by
      have hB2 : 0 < B ^ 2 := sq_pos_of_pos hBpos
      have hint : Integrable
          (fun ω ↦ (condL2Norm P mH0 (fun ω' ↦ basisVec Φt N (St ω') j) ω) ^ 2) P :=
        integrable_condExp.congr sq_condL2Norm_ae_eq.symm
      have hset : {ω | B ≤ condL2Norm P mH0 (fun ω' ↦ basisVec Φt N (St ω') j) ω} =
          {ω | B ≤ |condL2Norm P mH0 (fun ω' ↦ basisVec Φt N (St ω') j) ω|} := by
        ext ω
        simp only [mem_ofPred_eq, abs_of_nonneg (condL2Norm_nonneg _ _ _ _)]
      rw [hset]
      have hm := markov_nonneg_sq_le hint hBpos
      rw [integral_sq_condL2Norm_eq hmH0] at hm
      refine hm.trans ?_
      have hηpos : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_top
      have hint_nonneg : 0 ≤ ∫ ω, (basisVec Φt N (St ω) j) ^ 2 ∂P :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hB_sq_ge : 2 * ((∫ ω, (basisVec Φt N (St ω) j) ^ 2 ∂P) + 1) / η.toReal ≤ B ^ 2 := by
        have hsqrt_le : Real.sqrt
            (2 * ((∫ ω, (basisVec Φt N (St ω) j) ^ 2 ∂P) + 1) / η.toReal) ≤ B := by
          dsimp [B]; linarith
        calc 2 * ((∫ ω, (basisVec Φt N (St ω) j) ^ 2 ∂P) + 1) / η.toReal
            = (Real.sqrt (2 * ((∫ ω, (basisVec Φt N (St ω) j) ^ 2 ∂P) + 1) / η.toReal)) ^ 2 :=
              (Real.sq_sqrt (by positivity)).symm
          _ ≤ B ^ 2 := sq_le_sq.mpr (by
              rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hBpos]; exact hsqrt_le)
      have hdiv_le : (∫ ω, (basisVec Φt N (St ω) j) ^ 2 ∂P) / B ^ 2 ≤ η.toReal / 2 := by
        rw [div_le_div_iff₀ hB2 two_pos]
        have hmul_B : 2 * ((∫ ω, (basisVec Φt N (St ω) j) ^ 2 ∂P) + 1) ≤ B ^ 2 * η.toReal := by
          rwa [div_le_iff₀ hηpos] at hB_sq_ge
        nlinarith
      calc ENNReal.ofReal ((∫ ω, (basisVec Φt N (St ω) j) ^ 2 ∂P) / B ^ 2)
          ≤ ENNReal.ofReal (η.toReal / 2) := ENNReal.ofReal_le_ofReal hdiv_le
        _ = η / 2 := by
            rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_toReal hη_top]
            norm_num
    have hβj := (tendstoInMeasure_iff_dist.mp (hβ_conv j)) (δ / B) (div_pos hδpos hBpos)
    obtain ⟨M0, hM0⟩ := ENNReal.tendsto_atTop_zero.mp hβj (η / 2) (ENNReal.half_pos hη.ne')
    refine ⟨M0, fun M hM ↦ ?_⟩
    have hsplit : {ω | δ ≤ |β j - sampleOlsBeta Φt N M (S_sample M ω) (Z_sample M ω) j| *
        condL2Norm P mH0 (fun ω' ↦ basisVec Φt N (St ω') j) ω} ⊆
        {ω | B ≤ condL2Norm P mH0 (fun ω' ↦ basisVec Φt N (St ω') j) ω} ∪
        {ω | δ / B ≤ dist (sampleOlsBeta Φt N M (S_sample M ω) (Z_sample M ω) j) (β j)} := by
      intro ω hω
      by_cases hBω : B ≤ condL2Norm P mH0 (fun ω' ↦ basisVec Φt N (St ω') j) ω
      · exact Or.inl hBω
      · push Not at hBω
        refine Or.inr ?_
        simp only [mem_ofPred_eq, Real.dist_eq] at hω ⊢
        rw [div_le_iff₀ hBpos, abs_sub_comm]
        calc δ ≤ |β j - sampleOlsBeta Φt N M (S_sample M ω) (Z_sample M ω) j| *
              condL2Norm P mH0 (fun ω' ↦ basisVec Φt N (St ω') j) ω := hω
          _ ≤ |β j - sampleOlsBeta Φt N M (S_sample M ω) (Z_sample M ω) j| * B :=
              mul_le_mul_of_nonneg_left hBω.le (abs_nonneg _)
    calc P {ω | δ ≤ _}
        ≤ P ({ω | B ≤ _} ∪ {ω | δ / B ≤ _}) := measure_mono hsplit
      _ ≤ P {ω | B ≤ _} + P {ω | δ / B ≤ _} := measure_union_le _ _
      _ ≤ η / 2 + η / 2 := add_le_add hmarkov_B (hM0 M hM)
      _ = η := ENNReal.add_halves η
  have hsum_tend : Tendsto (fun M : ℕ ↦ ∑ j : Fin (N + 1),
      P {ω | δ ≤ |β j - sampleOlsBeta Φt N M (S_sample M ω) (Z_sample M ω) j| *
        condL2Norm P mH0 (fun ω' ↦ basisVec Φt N (St ω') j) ω}) atTop (𝓝 0) := by
    have hsum_aux : ∀ s : Finset (Fin (N + 1)),
        Tendsto (fun M : ℕ ↦ ∑ j ∈ s,
          P {ω | δ ≤ |β j - sampleOlsBeta Φt N M (S_sample M ω) (Z_sample M ω) j| *
            condL2Norm P mH0 (fun ω' ↦ basisVec Φt N (St ω') j) ω}) atTop (𝓝 0) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hstep : (fun M : ℕ ↦ ∑ j ∈ insert a s,
            P {ω | δ ≤ |β j - sampleOlsBeta Φt N M (S_sample M ω) (Z_sample M ω) j| *
              condL2Norm P mH0 (fun ω' ↦ basisVec Φt N (St ω') j) ω}) =
            fun M : ℕ ↦
              P {ω | δ ≤ |β a - sampleOlsBeta Φt N M (S_sample M ω) (Z_sample M ω) a| *
                condL2Norm P mH0 (fun ω' ↦ basisVec Φt N (St ω') a) ω} +
              ∑ j ∈ s, P {ω | δ ≤ |β j - sampleOlsBeta Φt N M (S_sample M ω) (Z_sample M ω) j| *
                condL2Norm P mH0 (fun ω' ↦ basisVec Φt N (St ω') j) ω} := by
          ext M; exact Finset.sum_insert ha
        rw [hstep]
        simpa using (hterm_tend a).add ih
    exact hsum_aux Finset.univ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tend
    (fun _ ↦ bot_le) (fun M ↦ ?_)
  have hae_sub : ∀ᵐ ω ∂P,
      ε ≤ dist (condL2Norm P mH0 (idealProjection P Φt St N Zt -
        fun ω' ↦ sampleProjection Φt St N M (S_sample M ω') (Z_sample M ω') ω') ω) 0 →
      ∃ j : Fin (N + 1), δ ≤ |β j - sampleOlsBeta Φt N M (S_sample M ω) (Z_sample M ω) j| *
        condL2Norm P mH0 (fun ω' ↦ basisVec Φt N (St ω') j) ω := by
    filter_upwards [hdiff_bound M] with ω hω hdist
    simp only [Real.dist_eq, sub_zero, abs_of_nonneg (condL2Norm_nonneg _ _ _ _)] at hdist
    by_contra hnot
    push Not at hnot
    have hsum_lt : (∑ j : Fin (N + 1),
        |β j - sampleOlsBeta Φt N M (S_sample M ω) (Z_sample M ω) j| *
          condL2Norm P mH0 (fun ω' ↦ basisVec Φt N (St ω') j) ω) ≤ (N + 1 : ℝ) * δ := by
      calc ∑ j : Fin (N + 1), _
          ≤ ∑ _ : Fin (N + 1), δ := Finset.sum_le_sum fun j _ ↦ (hnot j).le
        _ = (N + 1 : ℝ) * δ := by simp
    have hδ_lt : (N + 1 : ℝ) * δ < ε := by
      dsimp [δ]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  let E_set : Fin (N + 1) → Set Ω := fun j ↦
    {ω | δ ≤ |β j - sampleOlsBeta Φt N M (S_sample M ω) (Z_sample M ω) j| *
      condL2Norm P mH0 (fun ω' ↦ basisVec Φt N (St ω') j) ω}
  calc P {ω | ε ≤ dist (condL2Norm P mH0 _ ω) 0}
      ≤ P (⋃ j : Fin (N + 1), E_set j) := by
        refine measure_mono_ae ?_
        filter_upwards [hae_sub] with ω hω hmem
        obtain ⟨j, hj⟩ := hω hmem
        exact mem_iUnion.mpr ⟨j, hj⟩
    _ ≤ ∑ j : Fin (N + 1), P (E_set j) := measure_iUnion_fintype_le P E_set

/-- **Lemma 2 (complete form)**: under i.i.d.
simulated state draws `(S_t^{(i)})_{i \in \mathbb{N}}`, Markov representation `Z_t = z_t(S_t)`,
and conditional second-moment invariance Eq. (18),
`‖Z_t - Z_{M,t}‖_2 →^P 0` implies `sampleOlsBeta →^P idealBeta` and
`‖idealProjection - sampleProjection‖_2 →^P 0` as `M → ∞`. -/
theorem tendstoInMeasure_sampleProjection_of_iIndep {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ) (St : Ω → Fin d → ℝ) (N : ℕ)
    (zt : (Fin d → ℝ) → ℝ) (hzt_meas : Measurable zt)
    (ZM : ℕ → Ω → ℝ)
    (S_seq : ℕ → Ω → Fin d → ℝ)
    (Z_sample : (M : ℕ) → Ω → Fin M → ℝ)
    (hindep : iIndepFun S_seq P)
    (hident : ∀ i : ℕ, IdentDistrib (S_seq i) St P P)
    (hbasis_meas : ∀ j : Fin (N + 1), Measurable (fun s : Fin d → ℝ ↦ basisVec Φt N s j))
    (hbasis_L2 : ∀ j : Fin (N + 1), MemLp (fun ω ↦ basisVec Φt N (St ω) j) 2 P)
    (hZt_L2 : MemLp (fun ω ↦ zt (St ω)) 2 P)
    {mH0 : MeasurableSpace Ω} (hmH0 : mH0 ≤ m0)
    {mFuture : MeasurableSpace Ω} (hmFut : mFuture ≤ mH0)
    (hpos : (idealGramMatrix P Φt St N).PosDef)
    (hsample_meas : ∀ (M : ℕ) (j : Fin (N + 1)),
      StronglyMeasurable[mH0]
        (fun ω ↦ sampleOlsBeta Φt N M (fun i : Fin M ↦ S_seq i ω) (Z_sample M ω) j))
    (hterm_L2 : ∀ (M : ℕ) (j : Fin (N + 1)),
      MemLp (fun ω ↦ (idealBeta P Φt St N (fun ω' ↦ zt (St ω')) j -
        sampleOlsBeta Φt N M (fun i : Fin M ↦ S_seq i ω) (Z_sample M ω) j) *
        basisVec Φt N (St ω) j) 2 P)
    (hcond_mom : ∀ (M : ℕ) (i : Fin M),
      MemLp (fun ω ↦ Z_sample M ω i - zt (S_seq i ω)) 2 P ∧
      P[fun ω' ↦ (Z_sample M ω' i - zt (S_seq i ω')) ^ 2 | mFuture] =ᵐ[P]
        P[fun ω' ↦ (ZM M ω' - zt (St ω')) ^ 2 | mFuture])
    (hZM_fut : ∀ M : ℕ,
      P[fun ω' ↦ (ZM M ω' - zt (St ω')) ^ 2 | mH0] =ᵐ[P]
        P[fun ω' ↦ (ZM M ω' - zt (St ω')) ^ 2 | mFuture])
    (hZ_conv : TendstoInMeasure P
      (fun M ↦ condL2Norm P mH0 ((fun ω ↦ zt (St ω)) - ZM M)) atTop 0) :
    (∀ j : Fin (N + 1),
      TendstoInMeasure P
        (fun (M : ℕ) (ω : Ω) ↦ sampleOlsBeta Φt N M (fun i : Fin M ↦ S_seq i ω) (Z_sample M ω) j)
        atTop (fun _ ↦ idealBeta P Φt St N (fun ω ↦ zt (St ω)) j)) ∧
    TendstoInMeasure P
      (fun M : ℕ ↦ condL2Norm P mH0
        (idealProjection P Φt St N (fun ω ↦ zt (St ω)) -
          fun ω ↦ sampleProjection Φt St N M (fun i : Fin M ↦ S_seq i ω) (Z_sample M ω) ω))
      atTop 0 := by
  have hgram_conv : ∀ j k : Fin (N + 1),
      TendstoInMeasure P
        (fun (M : ℕ) (ω : Ω) ↦ ((1 / (M : ℝ)) •
          ProbabilityTheory.gramMatrix (sampleDesignMatrix Φt N M (fun i : Fin M ↦ S_seq i ω))) j k)
        atTop (fun _ ↦ idealGramMatrix P Φt St N j k) := by
    intro j k
    have hgm := tendstoInMeasure_sampleGram_of_iIndep Φt St N S_seq hindep hident
      hbasis_meas hbasis_L2 j k
    have heq : (fun (M : ℕ) (ω : Ω) ↦ ((1 / (M : ℝ)) •
        ProbabilityTheory.gramMatrix (sampleDesignMatrix Φt N M (fun i : Fin M ↦ S_seq i ω))) j k) =
        fun (M : ℕ) (ω : Ω) ↦ (1 / (M : ℝ)) *
          ∑ i ∈ Finset.range M, basisVec Φt N (S_seq i ω) j * basisVec Φt N (S_seq i ω) k := by
      ext M ω
      rw [← Fin.sum_univ_eq_sum_range]
      simp [ProbabilityTheory.gramMatrix_apply, sampleDesignMatrix_apply]
    rwa [heq]
  have hcross_conv : ∀ j : Fin (N + 1),
      TendstoInMeasure P
        (fun (M : ℕ) (ω : Ω) ↦ ((1 / (M : ℝ)) •
          ((sampleDesignMatrix Φt N M (fun i : Fin M ↦ S_seq i ω))ᵀ *ᵥ Z_sample M ω)) j)
        atTop (fun _ ↦ idealCrossVec P Φt St N (fun ω ↦ zt (St ω)) j) :=
    fun j ↦ tendstoInMeasure_sampleCrossVec_of_condMom Φt St N zt hzt_meas ZM S_seq
      Z_sample hindep hident hbasis_meas hbasis_L2 hZt_L2 hmH0 hmFut hcond_mom hZM_fut hZ_conv j
  exact tendstoInMeasure_sampleProjection_and_beta hmH0 Φt St N (fun ω ↦ zt (St ω))
    (fun M ω i ↦ S_seq i ω) Z_sample hbasis_L2 hsample_meas hterm_L2 hpos hgram_conv hcross_conv

end SimulationConvergence

section SimulationConvergenceTotal

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- **Theorem 1 (per-step basis-count form)**: sample LSM convergence in probability for general
$L^2$-continuous valuation operators `φ t` with a step-dependent basis count `N_step t`. -/
theorem tendstoInMeasure_condL2Norm_idealLsmValue_sub_lsmValue_byStep {P : Measure Ω}
    [IsProbabilityMeasure P]
    {T d : ℕ} {H : Fin (T + 1) → MeasurableSpace Ω}
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (S_seq : ℕ → Ω → Fin (T + 1) → Fin d → ℝ)
    (evalSample : (M : ℕ) → Fin T → Ω → Fin M → (Ω → ℝ) → ℝ)
    (φ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ) (N_step : Fin T → ℕ)
    (hindep_seq : iIndepFun S_seq P)
    (hident_seq : ∀ (i : ℕ) (t : Fin (T + 1)), IdentDistrib (fun ω ↦ S_seq i ω t) (S t) P P)
    (mH0 : MeasurableSpace Ω) (hmH0 : mH0 ≤ m0)
    (mFuture : Fin T → MeasurableSpace Ω) (hmFut : ∀ t : Fin T, mFuture t ≤ mH0)
    (hbasis_meas : ∀ (t : Fin T) (j : Fin (N_step t + 1)),
      Measurable (fun s : Fin d → ℝ ↦ basisVec (Φ t) (N_step t) s j))
    (hbasis_L2 : ∀ (t : Fin T) (j : Fin (N_step t + 1)),
      InCondL2 P (H t.castSucc) (fun ω ↦ basisVec (Φ t) (N_step t) (S t.castSucc ω) j))
    (hgram_pos : ∀ t : Fin T, (idealGramMatrix P (Φ t) (S t.castSucc) (N_step t)).PosDef)
    (hL : ∀ t : Fin T, InCondL2 P (H t.succ) (L t))
    (hφ_L2 : ∀ (t : Fin T) {Z : Ω → ℝ}, InCondL2 P (H t.succ) Z → InCondL2 P (H t.castSucc) (φ t Z))
    (hφ_cont : ∀ t : Fin T, IsL2Continuous P (H t.succ) mH0 (φ t))
    (hmarkov_ideal : ∀ t : Fin T, ∃ zt : (Fin d → ℝ) → ℝ,
      Measurable zt ∧
        φ t (L t + idealLsmValueByStep P Φ S φ L N_step t.succ) = fun ω ↦ zt (S t.castSucc ω))
    (hsample_meas : ∀ (M : ℕ) (t : Fin T) (j : Fin (N_step t + 1)),
      StronglyMeasurable[mH0]
        (fun ω ↦ sampleOlsBeta (Φ t) (N_step t) M (fun i : Fin M ↦ S_seq i ω t.castSucc)
          (fun i : Fin M ↦ evalSample M t ω i
            (φ t (L t + lsmValueByStep Φ S (fun s ω' i' ↦ S_seq i' ω' s.castSucc)
              (evalSample M) φ L N_step t.succ))) j))
    (hsample_prod_L2 : ∀ (M : ℕ) (t : Fin T) (j : Fin (N_step t + 1)),
      InCondL2 P (H t.castSucc)
        (fun ω ↦ sampleOlsBeta (Φ t) (N_step t) M (fun i : Fin M ↦ S_seq i ω t.castSucc)
          (fun i : Fin M ↦ evalSample M t ω i
            (φ t (L t + lsmValueByStep Φ S (fun s ω' i' ↦ S_seq i' ω' s.castSucc)
              (evalSample M) φ L N_step t.succ))) j *
          basisVec (Φ t) (N_step t) (S t.castSucc ω) j))
    (hcond_mom_step : ∀ (M : ℕ) (t : Fin T) (zt : (Fin d → ℝ) → ℝ),
      (φ t (L t + idealLsmValueByStep P Φ S φ L N_step t.succ) =
        fun ω ↦ zt (S t.castSucc ω)) →
      ∀ i : Fin M,
        MemLp (fun ω ↦ evalSample M t ω i
          (φ t (L t + lsmValueByStep Φ S (fun s ω' k ↦ S_seq k ω' s.castSucc)
            (evalSample M) φ L N_step t.succ)) - zt (S_seq i ω t.castSucc)) 2 P ∧
        P[fun ω' ↦ (evalSample M t ω' i
          (φ t (L t + lsmValueByStep Φ S (fun s ω'' k ↦ S_seq k ω'' s.castSucc)
            (evalSample M) φ L N_step t.succ)) - zt (S_seq i ω' t.castSucc)) ^ 2 | mFuture t] =ᵐ[P]
          P[fun ω' ↦ (φ t (L t + lsmValueByStep Φ S (fun s ω'' k ↦ S_seq k ω'' s.castSucc)
            (evalSample M) φ L N_step t.succ) ω' -
            φ t (L t + idealLsmValueByStep P Φ S φ L N_step t.succ) ω') ^ 2 | mFuture t])
    (hZM_fut : ∀ (M : ℕ) (t : Fin T),
      P[fun ω' ↦ (φ t (L t + lsmValueByStep Φ S (fun s ω'' k ↦ S_seq k ω'' s.castSucc)
          (evalSample M) φ L N_step t.succ) ω' -
          φ t (L t + idealLsmValueByStep P Φ S φ L N_step t.succ) ω') ^ 2 | mH0] =ᵐ[P]
        P[fun ω' ↦ (φ t (L t + lsmValueByStep Φ S (fun s ω'' k ↦ S_seq k ω'' s.castSucc)
          (evalSample M) φ L N_step t.succ) ω' -
          φ t (L t + idealLsmValueByStep P Φ S φ L N_step t.succ) ω') ^ 2 | mFuture t]) :
    ∀ t : Fin (T + 1),
      TendstoInMeasure P
        (fun M : ℕ ↦ condL2Norm P mH0
          (idealLsmValueByStep P Φ S φ L N_step t -
            lsmValueByStep Φ S (fun s ω i ↦ S_seq i ω s.castSucc) (evalSample M) φ L N_step t))
        atTop 0 := by
  let D_sample : (M : ℕ) → Fin T → Ω → Fin M → Fin d → ℝ :=
    fun M s ω i ↦ S_seq i ω s.castSucc
  have hV_ideal_L2 :
      ∀ t : Fin (T + 1), InCondL2 P (H t) (idealLsmValueByStep P Φ S φ L N_step t) := by
    intro t
    induction t using Fin.reverseInduction with
    | last =>
      rw [idealLsmValueByStep_terminal]
      exact inCondL2_zero P (H (Fin.last T))
    | cast t _ =>
      rw [idealLsmValueByStep_step]
      have hsum_eq : idealProjection P (Φ t) (S t.castSucc) (N_step t)
          (φ t (L t + idealLsmValueByStep P Φ S φ L N_step t.succ)) =
          fun ω ↦ ∑ j : Fin (N_step t + 1),
            idealBeta P (Φ t) (S t.castSucc) (N_step t)
              (φ t (L t + idealLsmValueByStep P Φ S φ L N_step t.succ)) j *
              basisVec (Φ t) (N_step t) (S t.castSucc ω) j := by
        ext ω; simp [idealProjection_apply]
      rw [hsum_eq]
      exact inCondL2_finset_sum' Finset.univ fun j _ ↦
        ⟨(hbasis_L2 t j).1.const_mul _, (hbasis_L2 t j).2.const_mul _⟩
  have hV_lsm_L2 : ∀ (M : ℕ) (t : Fin (T + 1)),
      InCondL2 P (H t) (lsmValueByStep Φ S (D_sample M) (evalSample M) φ L N_step t) := by
    intro M t
    induction t using Fin.reverseInduction with
    | last =>
      rw [lsmValueByStep_terminal]
      exact inCondL2_zero P (H (Fin.last T))
    | cast t _ =>
      have hstep : lsmValueByStep Φ S (D_sample M) (evalSample M) φ L N_step t.castSucc =
          fun ω ↦ ∑ j : Fin (N_step t + 1),
            sampleOlsBeta (Φ t) (N_step t) M (D_sample M t ω)
              (fun i : Fin M ↦ evalSample M t ω i
                (φ t (L t + lsmValueByStep Φ S (D_sample M) (evalSample M) φ L N_step t.succ))) j *
              basisVec (Φ t) (N_step t) (S t.castSucc ω) j := by
        ext ω; rw [lsmValueByStep_step]; simp [sampleProjection_apply]
      rw [hstep]
      exact inCondL2_finset_sum' Finset.univ fun j _ ↦ hsample_prod_L2 M t j
  intro t
  induction t using Fin.reverseInduction with
  | last =>
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    simp [idealLsmValueByStep_terminal, lsmValueByStep_terminal, hε.not_ge]
  | cast t ih =>
    let Zt : Ω → ℝ := φ t (L t + idealLsmValueByStep P Φ S φ L N_step t.succ)
    let ZM : ℕ → Ω → ℝ := fun M ↦
      φ t (L t + lsmValueByStep Φ S (D_sample M) (evalSample M) φ L N_step t.succ)
    have hZt_L2 : InCondL2 P (H t.castSucc) Zt := hφ_L2 t ((hL t).add (hV_ideal_L2 t.succ))
    have harg_diff : ∀ M : ℕ,
        (L t + idealLsmValueByStep P Φ S φ L N_step t.succ) -
          (L t + lsmValueByStep Φ S (D_sample M) (evalSample M) φ L N_step t.succ) =
        idealLsmValueByStep P Φ S φ L N_step t.succ -
          lsmValueByStep Φ S (D_sample M) (evalSample M) φ L N_step t.succ := by
      intro M; ext ω; simp
    have harg_tend : TendstoInMeasure P
        (fun M : ℕ ↦ condL2Norm P mH0
          ((L t + idealLsmValueByStep P Φ S φ L N_step t.succ) -
            (L t + lsmValueByStep Φ S (D_sample M) (evalSample M) φ L N_step t.succ))) atTop 0 := by
      simpa only [harg_diff] using ih
    have hZ_tend : TendstoInMeasure P (fun M : ℕ ↦ condL2Norm P mH0 (Zt - ZM M)) atTop 0 :=
      hφ_cont t _ _ ((hL t).add (hV_ideal_L2 t.succ))
        (fun M ↦ (hL t).add (hV_lsm_L2 M t.succ)) harg_tend
    obtain ⟨zt, hzt_meas, hzt_eq⟩ := hmarkov_ideal t
    have hZt_fun : Zt = fun ω ↦ zt (S t.castSucc ω) := hzt_eq
    have hindep_t : iIndepFun (fun i ω ↦ S_seq i ω t.castSucc) P :=
      hindep_seq.comp (fun _ X ↦ X t.castSucc) (fun _ ↦ measurable_pi_apply t.castSucc)
    have hident_t : ∀ i : ℕ,
        @IdentDistrib Ω Ω (Fin d → ℝ) m0 m0 inferInstance
          (fun ω ↦ S_seq i ω t.castSucc) (S t.castSucc) P P :=
      fun i ↦ hident_seq i t.castSucc
    have hterm_t : ∀ (M : ℕ) (j : Fin (N_step t + 1)),
        MemLp (fun ω ↦ (idealBeta P (Φ t) (S t.castSucc) (N_step t)
          (fun ω' ↦ zt (S t.castSucc ω')) j -
          sampleOlsBeta (Φ t) (N_step t) M (D_sample M t ω)
            (fun i : Fin M ↦ evalSample M t ω i (ZM M)) j) *
          basisVec (Φ t) (N_step t) (S t.castSucc ω) j) 2 P := by
      intro M j
      have hdiff_eq : (fun ω ↦ (idealBeta P (Φ t) (S t.castSucc) (N_step t)
          (fun ω' ↦ zt (S t.castSucc ω')) j -
          sampleOlsBeta (Φ t) (N_step t) M (D_sample M t ω)
            (fun i : Fin M ↦ evalSample M t ω i (ZM M)) j) *
          basisVec (Φ t) (N_step t) (S t.castSucc ω) j) =
          (fun ω ↦ idealBeta P (Φ t) (S t.castSucc) (N_step t) (fun ω' ↦ zt (S t.castSucc ω')) j *
            basisVec (Φ t) (N_step t) (S t.castSucc ω) j) -
          (fun ω ↦ sampleOlsBeta (Φ t) (N_step t) M (D_sample M t ω)
            (fun i : Fin M ↦ evalSample M t ω i (ZM M)) j *
            basisVec (Φ t) (N_step t) (S t.castSucc ω) j) := by
        ext ω; simp only [Pi.sub_apply]; ring
      rw [hdiff_eq]
      exact ((hbasis_L2 t j).2.const_mul _).sub (hsample_prod_L2 M t j).2
    have hstab_t := (tendstoInMeasure_sampleProjection_of_iIndep (Φ t) (S t.castSucc) (N_step t)
      zt hzt_meas ZM (fun i ω ↦ S_seq i ω t.castSucc)
      (fun M ω i ↦ evalSample M t ω i (ZM M)) hindep_t hident_t
      (hbasis_meas t) (fun j ↦ (hbasis_L2 t j).2) (hZt_fun ▸ hZt_L2.2) hmH0 (hmFut t)
      (hgram_pos t) (fun M j ↦ hsample_meas M t j) hterm_t
      (fun M i ↦ by
        have hstep_i := hcond_mom_step M t zt hzt_eq i
        rw [hzt_eq] at hstep_i
        exact hstep_i)
      (fun M ↦ by
        have hfut := hZM_fut M t
        rw [hzt_eq] at hfut
        exact hfut)
      (hZt_fun ▸ hZ_tend)).2
    have hstep_eq : ∀ (M : ℕ) (ω : Ω),
        idealLsmValueByStep P Φ S φ L N_step t.castSucc ω -
          lsmValueByStep Φ S (D_sample M) (evalSample M) φ L N_step t.castSucc ω =
        idealProjection P (Φ t) (S t.castSucc) (N_step t) (fun ω' ↦ zt (S t.castSucc ω')) ω -
          sampleProjection (Φ t) (S t.castSucc) (N_step t) M (D_sample M t ω)
            (fun i : Fin M ↦ evalSample M t ω i (ZM M)) ω := by
      intro M ω
      rw [idealLsmValueByStep_step, lsmValueByStep_step]
      change idealProjection P (Φ t) (S t.castSucc) (N_step t) Zt ω - _ = _
      rw [hZt_fun]
    convert hstab_t using 2
    ext ω
    exact congrArg (condL2Norm P mH0 · ω) (funext (hstep_eq _))

/-- **Theorem 1**: if `(φ_t)_{t=0}^{T-1}` are
$L^2$-continuous and law invariant under the i.i.d. simulated state trajectories
`(S^{(i)})_{i \in \mathbb{N}}`, then `‖\widehat{V}_{N,t}(L) - \widehat{V}^{(M)}_{N,t}(L)‖_2 → 0`
in probability as `M → ∞`. -/
theorem tendstoInMeasure_condL2Norm_idealLsmValue_sub_lsmValue {P : Measure Ω}
    [IsProbabilityMeasure P]
    {T d : ℕ} {H : Fin (T + 1) → MeasurableSpace Ω}
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (S_seq : ℕ → Ω → Fin (T + 1) → Fin d → ℝ)
    (evalSample : (M : ℕ) → Fin T → Ω → Fin M → (Ω → ℝ) → ℝ)
    (φ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ) (N : ℕ)
    (hindep_seq : iIndepFun S_seq P)
    (hident_seq : ∀ (i : ℕ) (t : Fin (T + 1)), IdentDistrib (fun ω ↦ S_seq i ω t) (S t) P P)
    (mH0 : MeasurableSpace Ω) (hmH0 : mH0 ≤ m0)
    (mFuture : Fin T → MeasurableSpace Ω) (hmFut : ∀ t : Fin T, mFuture t ≤ mH0)
    (hbasis_meas : ∀ (t : Fin T) (j : Fin (N + 1)),
      Measurable (fun s : Fin d → ℝ ↦ basisVec (Φ t) N s j))
    (hbasis_L2 : ∀ (t : Fin T) (j : Fin (N + 1)),
      InCondL2 P (H t.castSucc) (fun ω ↦ basisVec (Φ t) N (S t.castSucc ω) j))
    (hgram_pos : ∀ t : Fin T, (idealGramMatrix P (Φ t) (S t.castSucc) N).PosDef)
    (hL : ∀ t : Fin T, InCondL2 P (H t.succ) (L t))
    (hφ_L2 : ∀ (t : Fin T) {Z : Ω → ℝ}, InCondL2 P (H t.succ) Z → InCondL2 P (H t.castSucc) (φ t Z))
    (hφ_cont : ∀ t : Fin T, IsL2Continuous P (H t.succ) mH0 (φ t))
    (hmarkov_ideal : ∀ t : Fin T, ∃ zt : (Fin d → ℝ) → ℝ,
      Measurable zt ∧ φ t (L t + idealLsmValue P Φ S φ L N t.succ) = fun ω ↦ zt (S t.castSucc ω))
    (hsample_meas : ∀ (M : ℕ) (t : Fin T) (j : Fin (N + 1)),
      StronglyMeasurable[mH0]
        (fun ω ↦ sampleOlsBeta (Φ t) N M (fun i : Fin M ↦ S_seq i ω t.castSucc)
          (fun i : Fin M ↦ evalSample M t ω i
            (φ t (L t + lsmValue Φ S (fun s ω' i' ↦ S_seq i' ω' s.castSucc)
              (evalSample M) φ L N t.succ))) j))
    (hsample_prod_L2 : ∀ (M : ℕ) (t : Fin T) (j : Fin (N + 1)),
      InCondL2 P (H t.castSucc)
        (fun ω ↦ sampleOlsBeta (Φ t) N M (fun i : Fin M ↦ S_seq i ω t.castSucc)
          (fun i : Fin M ↦ evalSample M t ω i
            (φ t (L t + lsmValue Φ S (fun s ω' i' ↦ S_seq i' ω' s.castSucc)
              (evalSample M) φ L N t.succ))) j *
          basisVec (Φ t) N (S t.castSucc ω) j))
    (hcond_mom_step : ∀ (M : ℕ) (t : Fin T) (zt : (Fin d → ℝ) → ℝ),
      (φ t (L t + idealLsmValue P Φ S φ L N t.succ) = fun ω ↦ zt (S t.castSucc ω)) →
      ∀ i : Fin M,
        MemLp (fun ω ↦ evalSample M t ω i
          (φ t (L t + lsmValue Φ S (fun s ω' k ↦ S_seq k ω' s.castSucc)
            (evalSample M) φ L N t.succ)) - zt (S_seq i ω t.castSucc)) 2 P ∧
        P[fun ω' ↦ (evalSample M t ω' i
          (φ t (L t + lsmValue Φ S (fun s ω'' k ↦ S_seq k ω'' s.castSucc)
            (evalSample M) φ L N t.succ)) - zt (S_seq i ω' t.castSucc)) ^ 2 | mFuture t] =ᵐ[P]
          P[fun ω' ↦ (φ t (L t + lsmValue Φ S (fun s ω'' k ↦ S_seq k ω'' s.castSucc)
            (evalSample M) φ L N t.succ) ω' -
            φ t (L t + idealLsmValue P Φ S φ L N t.succ) ω') ^ 2 | mFuture t])
    (hZM_fut : ∀ (M : ℕ) (t : Fin T),
      P[fun ω' ↦ (φ t (L t + lsmValue Φ S (fun s ω'' k ↦ S_seq k ω'' s.castSucc)
          (evalSample M) φ L N t.succ) ω' -
          φ t (L t + idealLsmValue P Φ S φ L N t.succ) ω') ^ 2 | mH0] =ᵐ[P]
        P[fun ω' ↦ (φ t (L t + lsmValue Φ S (fun s ω'' k ↦ S_seq k ω'' s.castSucc)
          (evalSample M) φ L N t.succ) ω' -
          φ t (L t + idealLsmValue P Φ S φ L N t.succ) ω') ^ 2 | mFuture t]) :
    ∀ t : Fin (T + 1),
      TendstoInMeasure P
        (fun M : ℕ ↦ condL2Norm P mH0
          (idealLsmValue P Φ S φ L N t -
            lsmValue Φ S (fun s ω i ↦ S_seq i ω s.castSucc) (evalSample M) φ L N t))
        atTop 0 :=
  tendstoInMeasure_condL2Norm_idealLsmValue_sub_lsmValue_byStep
    Φ S S_seq evalSample φ L (fun _ ↦ N) hindep_seq hident_seq mH0 hmH0 mFuture hmFut
    hbasis_meas hbasis_L2 hgram_pos hL hφ_L2 hφ_cont hmarkov_ideal hsample_meas
    hsample_prod_L2 hcond_mom_step hZM_fut

end SimulationConvergenceTotal

end Papers.arxiv_2101_10947
