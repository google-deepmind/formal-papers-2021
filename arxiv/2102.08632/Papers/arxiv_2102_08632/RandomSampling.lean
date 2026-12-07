module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Goyal, Dhiraj Patel, Sivananthan
   Sampath, "Random Sampling in Reproducing Kernel Subspace of Mixed Lebesgue Spaces",
   arXiv:2102.08632 (v2), https://arxiv.org/abs/2102.08632, DOI: https://doi.org/10.1002/mma.8821.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08632.CompactnessCovering
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Moments.Bernstein

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Random Sampling Concentration Bounds

Centered random sampling variables `Z_{i, j}(f)`, mixed sequence/cube norm inequalities (Lemma
4.1), variance and supremum bounds for `Z_{i, j}(f)` and `Z_{i, j}(f) - Z_{i, j}(g)` (Lemma 4.2),
and Bernstein's inequality (Theorem 4.3) (`Random.tex`, Section 4).

## Main declarations

* `Papers.«arxiv-2102.08632».centeredSampleRV`: centered sampling variable
  `Z_{i, j}(f) = |f(x_i, y_j)| - (R^n S)⁻¹ ∫_{C_{R, S}} |f|`.
* `Papers.«arxiv-2102.08632».lemma4_1_1`, `Papers.«arxiv-2102.08632».lemma4_1_2`,
  `Papers.«arxiv-2102.08632».lemma4_1_3_repaired`,
  `Papers.«arxiv-2102.08632».lemma4_1_3_unitConcentrated`:
  finite sequence-norm comparison and mixed-cube interpolation (`Random.tex:336-344`).
* `Papers.«arxiv-2102.08632».lemma4_2_a`, `Papers.«arxiv-2102.08632».lemma4_2_b`,
  `Papers.«arxiv-2102.08632».lemma4_2_c`, `Papers.«arxiv-2102.08632».lemma4_2_d_repaired`:
  moment and supremum estimates for `Z_{i, j}` (`Random.tex:346-394`).
* `Papers.«arxiv-2102.08632».thm4_3_bernstein`: Bernstein's inequality on `Fin l × Fin m`
  (`Random.tex:398-401`).

## Source correspondence

* Section 4 (`Random.tex:327-401`): Lemma 4.1, Lemma 4.2, Theorem 4.3.

## Formalization notes

* Lemma 4.1(3) (`Random.tex:342`): repaired swapped exponents `R^{n(q-1)} S^{p-1}` replacing
  `R^{(p-1)n} S^{q-1}` (`lemma4_1_3_repaired`, `lemma4_1_3_unitConcentrated`).
* Lemma 4.2(d) (`Random.tex:355`): repaired factor `2` in `2 ‖f - g‖_{L^{∞, ∞}(C_{R, S})}`
  (`lemma4_2_d_repaired`).
-/

public section

namespace Papers.arxiv_2102_08632

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

private abbrev Pt (n : ℕ) := (Fin n → ℝ) × ℝ
private noncomputable abbrev measR (n : ℕ) : Measure (Pt n) :=
  (volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)

section CenteredVariableAndUniform

/-- Centered random variable `Z(f)(ω) = |f (W ω)| - (R ^ n * S₀)⁻¹ * ∫ z in C_{R, S₀}, |f z|`
for a random sample `W : Ω → (Fin n → ℝ) × ℝ` uniformly distributed on `cube n R S₀`. -/
noncomputable def centeredSampleRV {Ω : Type*} (n : ℕ) (R S₀ : ℝ)
    (W : Ω → (Fin n → ℝ) × ℝ) (f : (Fin n → ℝ) × ℝ → ℝ) (ω : Ω) : ℝ :=
  |f (W ω)| -
    (R ^ n * S₀)⁻¹ * ∫ z in cube n R S₀, |f z| ∂((volume : Measure (Fin n → ℝ)).prod volume)

theorem centeredSampleRV_def {Ω : Type*} (n : ℕ) (R S₀ : ℝ)
    (W : Ω → (Fin n → ℝ) × ℝ) (f : (Fin n → ℝ) × ℝ → ℝ) (ω : Ω) :
    centeredSampleRV n R S₀ W f ω =
      |f (W ω)| -
        (R ^ n * S₀)⁻¹ * ∫ z in cube n R S₀, |f z| ∂((volume : Measure (Fin n → ℝ)).prod volume) :=
  by rfl

private lemma volume_cube_ne_zero {n : ℕ} {R S₀ : ℝ} (hR : 0 < R) (hS₀ : 0 < S₀) :
    measR n (cube n R S₀) ≠ 0 := by
  rw [volume_cube hR.le]
  exact (ENNReal.ofReal_pos.2 (mul_pos (pow_pos hR n) hS₀)).ne'

private lemma volume_cube_ne_top {n : ℕ} {R S₀ : ℝ} (hR : 0 ≤ R) :
    measR n (cube n R S₀) ≠ ∞ := by
  rw [volume_cube hR]
  exact ENNReal.ofReal_ne_top

private lemma ae_mem_cube_of_isUniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {R S₀ : ℝ} {W : Ω → Pt n}
    (hu : pdf.IsUniform W (cube n R S₀) P (measR n)) :
    ∀ᵐ ω ∂P, W ω ∈ cube n R S₀ := by
  rw [ae_iff]
  change P (W ⁻¹' (cube n R S₀)ᶜ) = 0
  rw [hu.measure_preimage (measurableSet_cube n R S₀).compl, Set.inter_compl_self, measure_empty,
    ENNReal.zero_div]

private lemma cond_cube_ac_restrict {n : ℕ} (R S₀ : ℝ) :
    (measR n)[|cube n R S₀] ≪ (measR n).restrict (cube n R S₀) :=
  Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    simp [ProbabilityTheory.cond, hs]

private lemma aestronglyMeasurable_comp_of_isUniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {R S₀ : ℝ} {W : Ω → Pt n} (hu : pdf.IsUniform W (cube n R S₀) P (measR n))
    {g : Pt n → ℝ} (hg : AEStronglyMeasurable g ((measR n).restrict (cube n R S₀))) :
    AEStronglyMeasurable (fun ω ↦ g (W ω)) P :=
  (hg.mono_ac (hu.map_eq.symm ▸ cond_cube_ac_restrict R S₀)).comp_aemeasurable hu.aemeasurable

private lemma integrable_comp_of_isUniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {R S₀ : ℝ} (hR : 0 < R) (hS₀ : 0 < S₀) {W : Ω → Pt n}
    (hu : pdf.IsUniform W (cube n R S₀) P (measR n)) {g : Pt n → ℝ}
    (hg : IntegrableOn g (cube n R S₀) (measR n)) :
    Integrable (fun ω ↦ g (W ω)) P := by
  have hg_cond : Integrable g (P.map W) := by
    rw [hu.map_eq, ProbabilityTheory.cond]
    exact hg.integrable.smul_measure
      (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 (volume_cube_ne_zero hR hS₀))).ne
  exact (integrable_map_measure (hg_cond.aestronglyMeasurable) hu.aemeasurable).1 hg_cond

private lemma integral_comp_of_isUniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {R S₀ : ℝ} (hR : 0 < R) (hS₀ : 0 < S₀) {W : Ω → Pt n}
    (hu : pdf.IsUniform W (cube n R S₀) P (measR n)) {g : Pt n → ℝ}
    (hg : AEStronglyMeasurable g ((measR n).restrict (cube n R S₀))) :
    ∫ ω, g (W ω) ∂P = (R ^ n * S₀)⁻¹ * ∫ z in cube n R S₀, g z ∂measR n := by
  have hgm : AEStronglyMeasurable g (P.map W) :=
    hg.mono_ac (hu.map_eq.symm ▸ cond_cube_ac_restrict R S₀)
  rw [← integral_map hu.aemeasurable hgm, hu.map_eq]
  change ∫ z, g z ∂(((measR n) (cube n R S₀))⁻¹ • (measR n).restrict (cube n R S₀)) = _
  rw [integral_smul_measure, smul_eq_mul, volume_cube hR.le,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (mul_pos (pow_pos hR n) hS₀).le]

/-- Expectation of `centeredSampleRV n R S₀ W f` is `0` when `W` is uniformly distributed on
`cube n R S₀`. -/
theorem centeredSampleRV_mean_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {R S₀ : ℝ} (hR : 0 < R) (hS₀ : 0 < S₀) {W : Ω → (Fin n → ℝ) × ℝ}
    (hu : pdf.IsUniform W (cube n R S₀) P ((volume : Measure (Fin n → ℝ)).prod volume))
    {f : (Fin n → ℝ) × ℝ → ℝ}
    (hf : IntegrableOn f (cube n R S₀) ((volume : Measure (Fin n → ℝ)).prod volume)) :
    P[centeredSampleRV n R S₀ W f] = 0 := by
  have : IsProbabilityMeasure P :=
    hu.isProbabilityMeasure (volume_cube_ne_zero hR hS₀) (volume_cube_ne_top hR.le)
  have hfm : IntegrableOn (fun z ↦ |f z|) (cube n R S₀) (measR n) := hf.norm
  have hint : Integrable (fun ω ↦ |f (W ω)|) P :=
    integrable_comp_of_isUniform hR hS₀ hu hfm
  have hconst : Integrable (fun _ : Ω ↦ (R ^ n * S₀)⁻¹ * ∫ z in cube n R S₀, |f z| ∂measR n) P :=
    integrable_const _
  simp only [centeredSampleRV_def]
  rw [integral_sub hint hconst, integral_comp_of_isUniform hR hS₀ hu hfm.aestronglyMeasurable,
    integral_const, probReal_univ, one_smul, sub_self]

end CenteredVariableAndUniform

section Lemma4_1

private lemma eLpNorm_count_le_sum_enorm {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (g : ι → ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm g p Measure.count ≤ ∑ i : ι, ‖g i‖ₑ := by
  rcases eq_or_ne p ∞ with rfl | hptop
  · rw [eLpNorm_count_top]
    exact iSup_le fun i ↦
      Finset.single_le_sum (f := fun j ↦ ‖g j‖ₑ) (fun _ _ ↦ bot_le) (Finset.mem_univ i)
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hpR : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp
    have hpow : 0 ≤ 1 / p.toReal ∧ 1 / p.toReal ≤ 1 :=
      ⟨by positivity, div_le_one_of_le₀ hpR (by positivity)⟩
    rw [eLpNorm_count_eq_tsum hp0 hptop, tsum_fintype]
    have hsum : ∀ s : Finset ι,
        (∑ i ∈ s, ‖g i‖ₑ ^ p.toReal) ^ (1 / p.toReal) ≤ ∑ i ∈ s, ‖g i‖ₑ := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        simp [zero_lt_one.trans_le hpR]
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        refine (ENNReal.rpow_add_le_add_rpow _ _ hpow.1 hpow.2).trans (add_le_add ?_ ih)
        rw [← ENNReal.rpow_mul, mul_one_div_cancel (zero_lt_one.trans_le hpR).ne', ENNReal.rpow_one]
    exact hsum Finset.univ

private lemma sum_enorm_le_eLpNorm_count_mul {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (g : ι → ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∑ i : ι, ‖g i‖ₑ ≤ eLpNorm g p Measure.count * (Fintype.card ι : ℝ≥0∞) ^ (1 - 1 / p.toReal) := by
  have h1 : ∑ i : ι, ‖g i‖ₑ = eLpNorm g 1 Measure.count := by
    rw [eLpNorm_count_eq_tsum one_ne_zero ENNReal.one_ne_top]
    simp [tsum_fintype]
  have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (f := g) (μ := Measure.count) hp
    AEMeasurable.of_discrete.aestronglyMeasurable
  have hcount : (Measure.count (Set.univ : Set ι)) = (Fintype.card ι : ℝ≥0∞) := by
    rw [← Finset.coe_univ, Measure.count_apply_finset Finset.univ, Finset.card_univ]
  simpa [h1, hcount, ENNReal.toReal_one, one_div] using hcomp

private lemma eLpNorm_count_ne_top_finite {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    (g : ι → ε) (hg : ∀ i, ‖g i‖ₑ ≠ ∞) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm g p Measure.count ≠ ∞ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rcases eq_or_ne p ∞ with rfl | hptop
  · rw [eLpNorm_count_top, ne_eq, iSup_eq_top]
    push Not
    obtain ⟨M, hM⟩ : ∃ M : ℝ≥0∞, M < ∞ ∧ ∀ i : ι, ‖g i‖ₑ ≤ M := by
      refine ⟨∑ i : ι, ‖g i‖ₑ, ?_, fun i ↦
        Finset.single_le_sum (f := fun j ↦ ‖g j‖ₑ) (fun _ _ ↦ bot_le) (Finset.mem_univ i)⟩
      exact ENNReal.sum_lt_top.2 fun i _ ↦ lt_top_iff_ne_top.2 (hg i)
    exact ⟨M, hM.1, hM.2⟩
  · rw [eLpNorm_count_eq_tsum hp0 hptop, tsum_fintype]
    exact (ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ENNReal.sum_lt_top.2 fun i _ ↦ (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
        (hg i))).ne).ne

/-- Mixed sequence norm equivalence on finite index sets `ι₁, ι₂` for `1 ≤ p, q ≤ ∞`:
`‖c‖_{ℓ^{p, q}} ≤ ∑ j, ∑ i, |c (i, j)| ≤ |ι₁|^{1 - 1/p} |ι₂|^{1 - 1/q} ‖c‖_{ℓ^{p, q}}`. -/
theorem lemma4_1_1 {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [MeasurableSpace ι₁]
    [MeasurableSpace ι₂] [MeasurableSingletonClass ι₁] [MeasurableSingletonClass ι₂]
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (c : ι₁ × ι₂ → ℝ) :
    mixedSeqNorm c p q ≤ ∑ j : ι₂, ∑ i : ι₁, |c (i, j)| ∧
      ∑ j : ι₂, ∑ i : ι₁, |c (i, j)| ≤
        (Fintype.card ι₁ : ℝ) ^ (1 - 1 / p.toReal) *
          (Fintype.card ι₂ : ℝ) ^ (1 - 1 / q.toReal) * mixedSeqNorm c p q := by
  have hrow_fin (j : ι₂) : eLpNorm (fun i ↦ c (i, j)) p Measure.count ≠ ∞ :=
    eLpNorm_count_ne_top_finite _ (fun i ↦ eNorm_ne_top) hp
  have hseq_fin : eMixedSeqNorm c p q ≠ ∞ := by
    rw [eMixedSeqNorm_def, eMixedLpNorm_def]
    exact eLpNorm_count_ne_top_finite _ (fun j ↦ by simp [hrow_fin j]) hq
  have hsum_eq : ∑ j : ι₂, ∑ i : ι₁, |c (i, j)| =
      (∑ j : ι₂, ∑ i : ι₁, ‖c (i, j)‖ₑ).toReal := by
    rw [ENNReal.toReal_sum (fun j _ ↦ (ENNReal.sum_lt_top.2 fun i _ ↦ eNorm_lt_top).ne)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.toReal_sum (fun i _ ↦ eNorm_lt_top.ne)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]
  have hleft_en : eMixedSeqNorm c p q ≤ ∑ j : ι₂, ∑ i : ι₁, ‖c (i, j)‖ₑ := by
    rw [eMixedSeqNorm_def, eMixedLpNorm_def]
    have houter : eLpNorm (fun j : ι₂ ↦ eLpNorm (fun i : ι₁ ↦ c (i, j)) p Measure.count) q
        Measure.count ≤ ∑ j : ι₂, ‖eLpNorm (fun i : ι₁ ↦ c (i, j)) p Measure.count‖ₑ := by
      rcases eq_or_ne q ∞ with rfl | hqtop
      · rw [eLpNorm_count_top]
        exact iSup_le fun j ↦
          Finset.single_le_sum (f := fun j' ↦ ‖eLpNorm (fun i : ι₁ ↦ c (i, j')) p Measure.count‖ₑ)
            (fun _ _ ↦ bot_le) (Finset.mem_univ j)
      · have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
        have hqR : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqtop hq
        have hpow : 0 ≤ 1 / q.toReal ∧ 1 / q.toReal ≤ 1 :=
          ⟨by positivity, div_le_one_of_le₀ hqR (by positivity)⟩
        rw [eLpNorm_count_eq_tsum hq0 hqtop, tsum_fintype]
        have hsum : ∀ s : Finset ι₂,
            (∑ j ∈ s, ‖eLpNorm (fun i : ι₁ ↦ c (i, j)) p Measure.count‖ₑ ^ q.toReal) ^
              (1 / q.toReal) ≤
            ∑ j ∈ s, ‖eLpNorm (fun i : ι₁ ↦ c (i, j)) p Measure.count‖ₑ := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp [zero_lt_one.trans_le hqR]
          | cons a s ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons]
            refine (ENNReal.rpow_add_le_add_rpow _ _ hpow.1 hpow.2).trans (add_le_add ?_ ih)
            rw [← ENNReal.rpow_mul, mul_one_div_cancel (zero_lt_one.trans_le hqR).ne',
              ENNReal.rpow_one]
        exact hsum Finset.univ
    refine houter.trans (Finset.sum_le_sum fun j _ ↦ ?_)
    simpa only [eNorm_eq_self] using eLpNorm_count_le_sum_enorm (fun i ↦ c (i, j)) hp
  have hright_en : ∑ j : ι₂, ∑ i : ι₁, ‖c (i, j)‖ₑ ≤
      (Fintype.card ι₁ : ℝ≥0∞) ^ (1 - 1 / p.toReal) *
        (Fintype.card ι₂ : ℝ≥0∞) ^ (1 - 1 / q.toReal) * eMixedSeqNorm c p q := by
    have hrow : ∀ j : ι₂, ∑ i : ι₁, ‖c (i, j)‖ₑ ≤
        (Fintype.card ι₁ : ℝ≥0∞) ^ (1 - 1 / p.toReal) *
          eLpNorm (fun i ↦ c (i, j)) p Measure.count := fun j ↦ by
      rw [mul_comm]; exact sum_enorm_le_eLpNorm_count_mul (fun i ↦ c (i, j)) hp
    have hcol : ∑ j : ι₂, eLpNorm (fun i ↦ c (i, j)) p Measure.count ≤
        eMixedSeqNorm c p q * (Fintype.card ι₂ : ℝ≥0∞) ^ (1 - 1 / q.toReal) := by
      have h1 : ∑ j : ι₂, eLpNorm (fun i ↦ c (i, j)) p Measure.count =
          eLpNorm (fun j ↦ (eLpNorm (fun i : ι₁ ↦ c (i, j)) p Measure.count).toReal) 1
            Measure.count := by
        rw [eLpNorm_count_eq_tsum one_ne_zero ENNReal.one_ne_top, tsum_fintype]
        simp only [ENNReal.toReal_one, ENNReal.rpow_one, div_one]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hrow_fin j)]
      have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (f := fun j ↦ (eLpNorm (fun i : ι₁ ↦ c (i, j)) p Measure.count).toReal)
        (μ := Measure.count) hq AEMeasurable.of_discrete.aestronglyMeasurable
      have hcount : (Measure.count (Set.univ : Set ι₂)) = (Fintype.card ι₂ : ℝ≥0∞) := by
        rw [← Finset.coe_univ, Measure.count_apply_finset Finset.univ, Finset.card_univ]
      have hnorm : eLpNorm (fun j ↦ (eLpNorm (fun i : ι₁ ↦ c (i, j)) p Measure.count).toReal) q
          Measure.count = eMixedSeqNorm c p q := by
        rw [eMixedSeqNorm_def, eMixedLpNorm_def]
        refine eLpNorm_congr_eNorm_ae AEMeasurable.of_discrete.aestronglyMeasurable
          AEMeasurable.of_discrete.aestronglyMeasurable (Eventually.of_forall fun j ↦ ?_)
        rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hrow_fin j),
          eNorm_eq_self]
      simpa [h1, hcount, hnorm, ENNReal.toReal_one, one_div] using hcomp
    calc ∑ j : ι₂, ∑ i : ι₁, ‖c (i, j)‖ₑ
        ≤ ∑ j : ι₂, (Fintype.card ι₁ : ℝ≥0∞) ^ (1 - 1 / p.toReal) *
            eLpNorm (fun i ↦ c (i, j)) p Measure.count := Finset.sum_le_sum fun j _ ↦ hrow j
      _ = (Fintype.card ι₁ : ℝ≥0∞) ^ (1 - 1 / p.toReal) *
            ∑ j : ι₂, eLpNorm (fun i ↦ c (i, j)) p Measure.count := by rw [Finset.mul_sum]
      _ ≤ (Fintype.card ι₁ : ℝ≥0∞) ^ (1 - 1 / p.toReal) *
            (eMixedSeqNorm c p q * (Fintype.card ι₂ : ℝ≥0∞) ^ (1 - 1 / q.toReal)) :=
          mul_le_mul_of_nonneg_left hcol bot_le
      _ = (Fintype.card ι₁ : ℝ≥0∞) ^ (1 - 1 / p.toReal) *
            (Fintype.card ι₂ : ℝ≥0∞) ^ (1 - 1 / q.toReal) * eMixedSeqNorm c p q := by ring
  refine ⟨?_, ?_⟩
  · rw [mixedSeqNorm_def, mixedLpNorm_def, ← eMixedSeqNorm_def, hsum_eq]
    exact ENNReal.toReal_mono (ENNReal.sum_lt_top.2 fun j _ ↦
      ENNReal.sum_lt_top.2 fun i _ ↦ eNorm_lt_top).ne hleft_en
  · have hfin_rhs : (Fintype.card ι₁ : ℝ≥0∞) ^ (1 - 1 / p.toReal) *
        (Fintype.card ι₂ : ℝ≥0∞) ^ (1 - 1 / q.toReal) * eMixedSeqNorm c p q ≠ ∞ := by
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_) hseq_fin
      · refine (ENNReal.rpow_lt_top_of_nonneg ?_ (ENNReal.natCast_ne_top _)).ne
        rcases eq_or_ne p ∞ with rfl | hptop
        · simp
        · have : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp
          exact sub_nonneg.2 (div_le_one_of_le₀ this (by positivity))
      · refine (ENNReal.rpow_lt_top_of_nonneg ?_ (ENNReal.natCast_ne_top _)).ne
        rcases eq_or_ne q ∞ with rfl | hqtop
        · simp
        · have : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqtop hq
          exact sub_nonneg.2 (div_le_one_of_le₀ this (by positivity))
    have htr := ENNReal.toReal_mono hfin_rhs hright_en
    rw [← hsum_eq, ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      ← ENNReal.toReal_rpow, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at htr
    simpa only [mixedSeqNorm_def, mixedLpNorm_def, ← eMixedSeqNorm_def] using htr

private lemma eMixedCubeNorm_one_one_le {n : ℕ} {R S₀ : ℝ} (hR : 0 ≤ R) (hS₀ : 0 ≤ S₀)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) {f : Pt n → ℝ}
    (hf : AEStronglyMeasurable f
      ((volume.restrict (boxSpace n R)).prod (volume.restrict (boxTime S₀)))) :
    eMixedCubeNorm n R S₀ f 1 1 ≤
      ENNReal.ofReal (R ^ ((n : ℝ) - (n : ℝ) / p.toReal) * S₀ ^ (1 - 1 / q.toReal)) *
        eMixedCubeNorm n R S₀ f p q := by
  have hx_univ : (volume.restrict (boxSpace n R)) Set.univ = ENNReal.ofReal (R ^ n) := by
    rw [Measure.restrict_apply_univ, volume_boxSpace hR]
  have hy_univ : (volume.restrict (boxTime S₀)) Set.univ = ENNReal.ofReal S₀ := by
    rw [Measure.restrict_apply_univ, volume_boxTime S₀]
  have hp_sub : 0 ≤ 1 - 1 / p.toReal := by
    rcases eq_or_ne p ∞ with rfl | hptop
    · simp
    · have : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp
      exact sub_nonneg.2 (div_le_one_of_le₀ this (by positivity))
  have hq_sub : 0 ≤ 1 - 1 / q.toReal := by
    rcases eq_or_ne q ∞ with rfl | hqtop
    · simp
    · have : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqtop hq
      exact sub_nonneg.2 (div_le_one_of_le₀ this (by positivity))
  have hsec : ∀ᵐ y ∂(volume.restrict (boxTime S₀)),
      eLpNorm (fun x ↦ f (x, y)) 1 (volume.restrict (boxSpace n R)) ≤
        eLpNorm (fun x ↦ f (x, y)) p (volume.restrict (boxSpace n R)) *
          ((volume.restrict (boxSpace n R)) Set.univ) ^ (1 - 1 / p.toReal) := by
    filter_upwards [hf.prodMk_right] with y hy
    simpa [ENNReal.toReal_one, one_div] using eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hy
  have houter_in :
      eLpNorm (fun y ↦ eLpNorm (fun x ↦ f (x, y)) 1 (volume.restrict (boxSpace n R))) 1
          (volume.restrict (boxTime S₀)) ≤
        eLpNorm (fun y ↦ eLpNorm (fun x ↦ f (x, y)) p (volume.restrict (boxSpace n R)) *
            ((volume.restrict (boxSpace n R)) Set.univ) ^ (1 - 1 / p.toReal)) 1
          (volume.restrict (boxTime S₀)) := by
    refine eLpNorm_mono_eNorm_ae (hf.eLpNorm_prod_left (q := 1)) ?_
    filter_upwards [hsec] with y hy
    simpa only [eNorm_eq_self] using hy
  have hmul :
      eLpNorm (fun y ↦ eLpNorm (fun x ↦ f (x, y)) p (volume.restrict (boxSpace n R)) *
            ((volume.restrict (boxSpace n R)) Set.univ) ^ (1 - 1 / p.toReal)) 1
          (volume.restrict (boxTime S₀)) =
        ((volume.restrict (boxSpace n R)) Set.univ) ^ (1 - 1 / p.toReal) *
          eLpNorm (fun y ↦ eLpNorm (fun x ↦ f (x, y)) p (volume.restrict (boxSpace n R))) 1
            (volume.restrict (boxTime S₀)) := by
    simp_rw [mul_comm _ (((volume.restrict (boxSpace n R)) Set.univ) ^ (1 - 1 / p.toReal))]
    exact eLpNorm_const_mul_ennreal (hf.eLpNorm_prod_left (q := p))
  have hcomp :
      eLpNorm (fun y ↦ eLpNorm (fun x ↦ f (x, y)) p (volume.restrict (boxSpace n R))) 1
          (volume.restrict (boxTime S₀)) ≤
        eLpNorm (fun y ↦ eLpNorm (fun x ↦ f (x, y)) p (volume.restrict (boxSpace n R))) q
            (volume.restrict (boxTime S₀)) *
          ((volume.restrict (boxTime S₀)) Set.univ) ^ (1 - 1 / q.toReal) := by
    simpa [ENNReal.toReal_one, one_div] using
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq (hf.eLpNorm_prod_left (q := p))
  have hvol_eq :
      ((volume.restrict (boxSpace n R)) Set.univ) ^ (1 - 1 / p.toReal) *
          ((volume.restrict (boxTime S₀)) Set.univ) ^ (1 - 1 / q.toReal) =
        ENNReal.ofReal (R ^ ((n : ℝ) - (n : ℝ) / p.toReal) * S₀ ^ (1 - 1 / q.toReal)) := by
    rw [hx_univ, hy_univ, ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hR n) hp_sub,
      ENNReal.ofReal_rpow_of_nonneg hS₀ hq_sub,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (pow_nonneg hR n) _), ← Real.rpow_natCast R n,
      ← Real.rpow_mul hR]
    congr 2
    ring_nf
  rw [eMixedCubeNorm_def, eMixedLpNorm_def, eMixedCubeNorm_def, eMixedLpNorm_def]
  calc eLpNorm (fun y ↦ eLpNorm (fun x ↦ f (x, y)) 1 (volume.restrict (boxSpace n R))) 1
          (volume.restrict (boxTime S₀))
      ≤ ((volume.restrict (boxSpace n R)) Set.univ) ^ (1 - 1 / p.toReal) *
          eLpNorm (fun y ↦ eLpNorm (fun x ↦ f (x, y)) p (volume.restrict (boxSpace n R))) 1
            (volume.restrict (boxTime S₀)) := houter_in.trans_eq hmul
    _ ≤ ((volume.restrict (boxSpace n R)) Set.univ) ^ (1 - 1 / p.toReal) *
          (eLpNorm (fun y ↦ eLpNorm (fun x ↦ f (x, y)) p (volume.restrict (boxSpace n R))) q
              (volume.restrict (boxTime S₀)) *
            ((volume.restrict (boxTime S₀)) Set.univ) ^ (1 - 1 / q.toReal)) :=
          mul_le_mul_of_nonneg_left hcomp bot_le
    _ = (((volume.restrict (boxSpace n R)) Set.univ) ^ (1 - 1 / p.toReal) *
            ((volume.restrict (boxTime S₀)) Set.univ) ^ (1 - 1 / q.toReal)) *
          eLpNorm (fun y ↦ eLpNorm (fun x ↦ f (x, y)) p (volume.restrict (boxSpace n R))) q
            (volume.restrict (boxTime S₀)) := by ring_nf
    _ = ENNReal.ofReal (R ^ ((n : ℝ) - (n : ℝ) / p.toReal) * S₀ ^ (1 - 1 / q.toReal)) *
          eLpNorm (fun y ↦ eLpNorm (fun x ↦ f (x, y)) p (volume.restrict (boxSpace n R))) q
            (volume.restrict (boxTime S₀)) := by rw [hvol_eq]

/-- Cube norm comparison for `1 ≤ p, q ≤ ∞`: `‖f‖_{L^{1, 1}(C_{R, S})} ≤ R^{n - n/p} S^{1 - 1/q}
‖f‖_{L^{p, q}(C_{R, S})}`, guarded by finiteness `eMixedCubeNorm ≠ ∞`. -/
theorem lemma4_1_2 {n : ℕ} {R S₀ : ℝ} (hR : 0 ≤ R) (hS₀ : 0 ≤ S₀) {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {f : (Fin n → ℝ) × ℝ → ℝ}
    (hf : AEStronglyMeasurable f
      ((volume.restrict (boxSpace n R)).prod (volume.restrict (boxTime S₀))))
    (hfin : eMixedCubeNorm n R S₀ f p q ≠ ∞) :
    mixedCubeNorm n R S₀ f 1 1 ≤
      R ^ ((n : ℝ) - (n : ℝ) / p.toReal) * S₀ ^ (1 - 1 / q.toReal) *
        mixedCubeNorm n R S₀ f p q := by
  have he := eMixedCubeNorm_one_one_le hR hS₀ hp hq hf
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) he
  have hnn : 0 ≤ R ^ ((n : ℝ) - (n : ℝ) / p.toReal) * S₀ ^ (1 - 1 / q.toReal) :=
    mul_nonneg (Real.rpow_nonneg hR _) (Real.rpow_nonneg hS₀ _)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn] at htr
  simpa only [mixedCubeNorm_def, mixedLpNorm_def, ← eMixedCubeNorm_def] using htr

private lemma eMixedCubeNorm_rpow_le_repaired {n : ℕ} {R S₀ : ℝ} (hR : 0 ≤ R) (hS₀ : 0 ≤ S₀)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hptop : p ≠ ∞) (hqtop : q ≠ ∞)
    {f : Pt n → ℝ}
    (hf : AEStronglyMeasurable f
      ((volume.restrict (boxSpace n R)).prod (volume.restrict (boxTime S₀)))) :
    eMixedCubeNorm n R S₀ f p q ^ (p.toReal * q.toReal) ≤
      ENNReal.ofReal (R ^ ((n : ℝ) * (q.toReal - 1)) * S₀ ^ (p.toReal - 1)) *
        eMixedCubeNorm n R S₀ f ∞ ∞ ^ (p.toReal * q.toReal - 1) *
        eMixedCubeNorm n R S₀ f 1 1 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hpR : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp
  have hqR : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqtop hq
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hpR
  have hq_pos : 0 < q.toReal := zero_lt_one.trans_le hqR
  set M : ℝ≥0∞ := eMixedCubeNorm n R S₀ f ∞ ∞
  have hM_eq :
      M = eLpNormEssSup f
        ((volume.restrict (boxSpace n R)).prod (volume.restrict (boxTime S₀))) := by
    dsimp only [M]
    rw [eMixedCubeNorm_def, eMixedLpNorm_eq_eLpNorm_prod hf ∞, eLpNorm_exponent_top hf]
  have hae_M : ∀ᵐ y ∂(volume.restrict (boxTime S₀)),
      ∀ᵐ x ∂(volume.restrict (boxSpace n R)), ‖f (x, y)‖ₑ ≤ M := by
    rw [hM_eq]
    have hsw :
        ∀ᵐ z ∂((volume.restrict (boxTime S₀)).prod (volume.restrict (boxSpace n R))),
          ‖f z.swap‖ₑ ≤ eLpNormEssSup f
            ((volume.restrict (boxSpace n R)).prod (volume.restrict (boxTime S₀))) :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae ae_le_eLpNormEssSup
    filter_upwards [Measure.ae_ae_of_ae_prod hsw] with y hy
    simpa [Prod.swap_prod_mk] using hy
  have hx_univ : (volume.restrict (boxSpace n R)) Set.univ = ENNReal.ofReal (R ^ n) := by
    rw [Measure.restrict_apply_univ, volume_boxSpace hR]
  have hy_univ : (volume.restrict (boxTime S₀)) Set.univ = ENNReal.ofReal S₀ := by
    rw [Measure.restrict_apply_univ, volume_boxTime S₀]
  let Ip : ℝ → ℝ≥0∞ := fun y ↦ eLpNorm (fun x ↦ f (x, y)) p (volume.restrict (boxSpace n R))
  let I1 : ℝ → ℝ≥0∞ := fun y ↦ ∫⁻ x, ‖f (x, y)‖ₑ ∂(volume.restrict (boxSpace n R))
  have hIp_m : AEStronglyMeasurable Ip (volume.restrict (boxTime S₀)) :=
    hf.eLpNorm_prod_left (q := p)
  have hIp_bd : ∀ᵐ y ∂(volume.restrict (boxTime S₀)),
      Ip y ≤ M * ((volume.restrict (boxSpace n R)) Set.univ) ^ (1 / p.toReal) := by
    filter_upwards [hf.prodMk_right, hae_M] with y hy_m hy_le
    have h := eLpNorm_le_of_ae_eNorm_bound (p := p) hy_m hy_le
    simpa [Ip, one_div, ENNReal.smul_def, smul_eq_mul] using h
  have hIp_p_le : ∀ᵐ y ∂(volume.restrict (boxTime S₀)),
      Ip y ^ p.toReal ≤ M ^ (p.toReal - 1) * I1 y := by
    filter_upwards [hf.prodMk_right, hae_M] with y hy_m hy_le
    dsimp only [Ip]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hy_m, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
      ← lintegral_const_mul'' _ hy_m.aemeasurable.eNorm]
    refine lintegral_mono_ae ?_
    filter_upwards [hy_le] with x hx
    calc ‖f (x, y)‖ₑ ^ p.toReal = ‖f (x, y)‖ₑ ^ ((p.toReal - 1) + 1) := by ring_nf
      _ = ‖f (x, y)‖ₑ ^ (p.toReal - 1) * ‖f (x, y)‖ₑ ^ (1 : ℝ) :=
          ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 hpR) zero_le_one
      _ = ‖f (x, y)‖ₑ ^ (p.toReal - 1) * ‖f (x, y)‖ₑ := by simp
      _ ≤ M ^ (p.toReal - 1) * ‖f (x, y)‖ₑ := by gcongr
  have hLHS_eq : eMixedCubeNorm n R S₀ f p q ^ (p.toReal * q.toReal) =
      (∫⁻ y, Ip y ^ q.toReal ∂(volume.restrict (boxTime S₀))) ^ p.toReal := by
    rw [eMixedCubeNorm_def, eMixedLpNorm_def,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hIp_m]
    simp only [eNorm_eq_self]
    rw [← ENNReal.rpow_mul, mul_comm p.toReal q.toReal, ← mul_assoc,
      one_div_mul_cancel hq_pos.ne', one_mul]
  have hstep1 : ∫⁻ y, Ip y ^ q.toReal ∂(volume.restrict (boxTime S₀)) ≤
      (M * ((volume.restrict (boxSpace n R)) Set.univ) ^ (1 / p.toReal)) ^ (q.toReal - 1) *
        ∫⁻ y, Ip y ∂(volume.restrict (boxTime S₀)) := by
    rw [← lintegral_const_mul'' _ hIp_m.aemeasurable]
    refine lintegral_mono_ae ?_
    filter_upwards [hIp_bd] with y hy
    calc Ip y ^ q.toReal = Ip y ^ ((q.toReal - 1) + 1) := by ring_nf
      _ = Ip y ^ (q.toReal - 1) * Ip y ^ (1 : ℝ) :=
          ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 hqR) zero_le_one
      _ = Ip y ^ (q.toReal - 1) * Ip y := by simp
      _ ≤ (M * ((volume.restrict (boxSpace n R)) Set.univ) ^ (1 / p.toReal)) ^ (q.toReal - 1) *
            Ip y := by gcongr
  have hstep2 : (∫⁻ y, Ip y ^ q.toReal ∂(volume.restrict (boxTime S₀))) ^ p.toReal ≤
      M ^ (p.toReal * (q.toReal - 1)) *
        ((volume.restrict (boxSpace n R)) Set.univ) ^ (q.toReal - 1) *
        (∫⁻ y, Ip y ∂(volume.restrict (boxTime S₀))) ^ p.toReal := by
    have hp1 := ENNReal.rpow_le_rpow hstep1 hp_pos.le
    have hpow_eq : 1 / p.toReal * ((q.toReal - 1) * p.toReal) = q.toReal - 1 := by field_simp
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
      ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.2 hqR),
      ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, hpow_eq, mul_comm (q.toReal - 1) p.toReal] at hp1
    exact hp1
  have hstep3 : (∫⁻ y, Ip y ∂(volume.restrict (boxTime S₀))) ^ p.toReal ≤
      ((volume.restrict (boxTime S₀)) Set.univ) ^ (p.toReal - 1) *
        ∫⁻ y, Ip y ^ p.toReal ∂(volume.restrict (boxTime S₀)) := by
    have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hIp_m
    rw [eLpNorm_one_eq_lintegral_eNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hIp_m]
      at hcomp
    · simp only [eNorm_eq_self, ENNReal.toReal_one, one_div, inv_one] at hcomp
      have hpow := ENNReal.rpow_le_rpow hcomp hp_pos.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul,
        inv_mul_cancel₀ hp_pos.ne', ENNReal.rpow_one, ← ENNReal.rpow_mul,
        sub_mul, one_mul, inv_mul_cancel₀ hp_pos.ne'] at hpow
      exact hpow.trans_eq (mul_comm _ _)
    · exact hIp_m
  have hstep4 : ∫⁻ y, Ip y ^ p.toReal ∂(volume.restrict (boxTime S₀)) ≤
      M ^ (p.toReal - 1) * eMixedCubeNorm n R S₀ f 1 1 := by
    have h11 : ∫⁻ y, I1 y ∂(volume.restrict (boxTime S₀)) = eMixedCubeNorm n R S₀ f 1 1 := by
      rw [eMixedCubeNorm_def, eMixedLpNorm_def, eLpNorm_one_eq_lintegral_eNorm]
      · refine lintegral_congr_ae ?_
        filter_upwards [hf.prodMk_right] with y hy
        dsimp only [I1]
        rw [eNorm_eq_self, eLpNorm_one_eq_lintegral_eNorm]
        exact hy
      · exact hf.eLpNorm_prod_left (q := 1)
    have hI1_m : AEMeasurable I1 (volume.restrict (boxTime S₀)) := by
      have h1 : (fun y ↦ eLpNorm (fun x ↦ f (x, y)) 1 (volume.restrict (boxSpace n R))) =ᵐ[
          volume.restrict (boxTime S₀)] I1 := by
        filter_upwards [hf.prodMk_right] with y hy
        dsimp only [I1]
        rw [eLpNorm_one_eq_lintegral_eNorm]
        exact hy
      exact (hf.eLpNorm_prod_left (q := 1)).aemeasurable.congr h1
    rw [← h11, ← lintegral_const_mul'' _ hI1_m]
    exact lintegral_mono_ae hIp_p_le
  have hM_comb : M ^ (p.toReal * (q.toReal - 1)) * M ^ (p.toReal - 1) =
      M ^ (p.toReal * q.toReal - 1) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hp_pos.le (sub_nonneg.2 hqR))
      (sub_nonneg.2 hpR)]
    congr 1; ring
  have hvol_eq : ((volume.restrict (boxSpace n R)) Set.univ) ^ (q.toReal - 1) *
      ((volume.restrict (boxTime S₀)) Set.univ) ^ (p.toReal - 1) =
      ENNReal.ofReal (R ^ ((n : ℝ) * (q.toReal - 1)) * S₀ ^ (p.toReal - 1)) := by
    rw [hx_univ, hy_univ, ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hR n) (sub_nonneg.2 hqR),
      ENNReal.ofReal_rpow_of_nonneg hS₀ (sub_nonneg.2 hpR),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (pow_nonneg hR n) _), ← Real.rpow_natCast R n,
      ← Real.rpow_mul hR]
  rw [hLHS_eq]
  calc (∫⁻ y, Ip y ^ q.toReal ∂(volume.restrict (boxTime S₀))) ^ p.toReal
      ≤ M ^ (p.toReal * (q.toReal - 1)) *
          ((volume.restrict (boxSpace n R)) Set.univ) ^ (q.toReal - 1) *
          (((volume.restrict (boxTime S₀)) Set.univ) ^ (p.toReal - 1) *
            ∫⁻ y, Ip y ^ p.toReal ∂(volume.restrict (boxTime S₀))) :=
        hstep2.trans (mul_le_mul_of_nonneg_left hstep3 bot_le)
    _ ≤ M ^ (p.toReal * (q.toReal - 1)) *
          ((volume.restrict (boxSpace n R)) Set.univ) ^ (q.toReal - 1) *
          (((volume.restrict (boxTime S₀)) Set.univ) ^ (p.toReal - 1) *
            (M ^ (p.toReal - 1) * eMixedCubeNorm n R S₀ f 1 1)) := by
        gcongr
    _ = (((volume.restrict (boxSpace n R)) Set.univ) ^ (q.toReal - 1) *
            ((volume.restrict (boxTime S₀)) Set.univ) ^ (p.toReal - 1)) *
          (M ^ (p.toReal * (q.toReal - 1)) * M ^ (p.toReal - 1)) *
          eMixedCubeNorm n R S₀ f 1 1 := by ring
    _ = ENNReal.ofReal (R ^ ((n : ℝ) * (q.toReal - 1)) * S₀ ^ (p.toReal - 1)) *
          M ^ (p.toReal * q.toReal - 1) * eMixedCubeNorm n R S₀ f 1 1 := by
        rw [hvol_eq, hM_comb]

/-- Mixed-norm cube interpolation `‖f‖_{L^{p, q}(C_{R, S})}^{p q} ≤ R^{n(q - 1)} S^{p - 1}
‖f‖_{L^{∞, ∞}(C_{R, S})}^{p q - 1} ‖f‖_{L^{1, 1}(C_{R, S})}` for `1 ≤ p, q < ∞`, guarded by
`eMixedCubeNorm n R S₀ f ∞ ∞ ≠ ∞`. -/
theorem lemma4_1_3_repaired {n : ℕ} {R S₀ : ℝ} (hR : 0 ≤ R) (hS₀ : 0 ≤ S₀)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hptop : p ≠ ∞) (hqtop : q ≠ ∞)
    {f : (Fin n → ℝ) × ℝ → ℝ}
    (hf : AEStronglyMeasurable f
      ((volume.restrict (boxSpace n R)).prod (volume.restrict (boxTime S₀))))
    (hfin : eMixedCubeNorm n R S₀ f ∞ ∞ ≠ ∞) :
    mixedCubeNorm n R S₀ f p q ^ (p.toReal * q.toReal) ≤
      R ^ ((n : ℝ) * (q.toReal - 1)) * S₀ ^ (p.toReal - 1) *
        mixedCubeNorm n R S₀ f ∞ ∞ ^ (p.toReal * q.toReal - 1) *
        mixedCubeNorm n R S₀ f 1 1 := by
  have he := eMixedCubeNorm_rpow_le_repaired hR hS₀ hp hq hptop hqtop hf
  have h11_fin : eMixedCubeNorm n R S₀ f 1 1 ≠ ∞ := by
    have h1 := eMixedCubeNorm_one_one_le hR hS₀ (p := ∞) (q := ∞) le_top le_top hf
    exact (h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 hfin))).ne
  have hpq1 : 0 ≤ p.toReal * q.toReal - 1 := by
    have hpR : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp
    have hqR : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqtop hq
    nlinarith
  have hfin_rhs : ENNReal.ofReal (R ^ ((n : ℝ) * (q.toReal - 1)) * S₀ ^ (p.toReal - 1)) *
      eMixedCubeNorm n R S₀ f ∞ ∞ ^ (p.toReal * q.toReal - 1) *
      eMixedCubeNorm n R S₀ f 1 1 ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_lt_top_of_nonneg hpq1 hfin).ne) h11_fin
  have htr := ENNReal.toReal_mono hfin_rhs he
  have hnn : 0 ≤ R ^ ((n : ℝ) * (q.toReal - 1)) * S₀ ^ (p.toReal - 1) := by
    have hpR : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp
    have hqR : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqtop hq
    exact mul_nonneg (Real.rpow_nonneg hR _) (Real.rpow_nonneg hS₀ _)
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn,
    ← ENNReal.toReal_rpow] at htr
  simpa only [mixedCubeNorm_def, mixedLpNorm_def, ← eMixedCubeNorm_def] using htr

/-- Mixed-norm cube lower bound specialized to `f ∈ unitConcentratedSet n K p q R S₀ δ`:
`(1 - δ)^{p q} ≤ R^{n(q - 1)} S₀^{p - 1} D^{p q - 1} ‖f‖_{L^{1, 1}(C_{R, S₀})}`. -/
theorem lemma4_1_3_unitConcentrated {n : ℕ}
    {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hptop : p ≠ ∞) (hqtop : q ≠ ∞)
    {c α β : ℝ} (hdec : HasKernelDecay n K p q c α β) (hreg : IsRegularKernel n K)
    {R S₀ δ : ℝ} (hR : 0 ≤ R) (hS₀ : 0 ≤ S₀) (hδ : δ < 1) {f : (Fin n → ℝ) × ℝ → ℝ}
    (hf : f ∈ unitConcentratedSet n K p q R S₀ δ) :
    let D := sSup ((fun z ↦ mixedFunNorm n (K z) (conjExp p) (conjExp q)) '' cube n R S₀) /
      (1 - δ)
    (1 - δ) ^ (p.toReal * q.toReal) ≤
      R ^ ((n : ℝ) * (q.toReal - 1)) * S₀ ^ (p.toReal - 1) *
        D ^ (p.toReal * q.toReal - 1) * mixedCubeNorm n R S₀ f 1 1 := by
  intro D
  have hconc := ((mem_unitConcentratedSet_iff n K p q R S₀ δ).1 hf).1
  have hfV := ((mem_concentratedSet_iff n K p q R S₀ δ).1 hconc).1
  have h1 := ((mem_unitConcentratedSet_iff n K p q R S₀ δ).1 hf).2
  have hfm : AEStronglyMeasurable f
      ((volume.restrict (boxSpace n R)).prod (volume.restrict (boxTime S₀))) :=
    ((memMixedFun_iff _ _ _ _).1 hfV.1).1.mono_measure
      (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
  have hlem33 : mixedCubeNorm n R S₀ f ∞ ∞ ≤ D := by
    have h := lemma3_3_repaired hp hq hdec hreg hδ hconc
    have hm1 : mixedCubeNorm n R S₀ f p q ≤ 1 := by
      simpa [h1] using mixedCubeNorm_le_mixedFunNorm hfV.1
    obtain ⟨M, hM, hKz⟩ := (sup_kernel_mixedNorm_lt_top hp hq hdec hreg).1
    have hD_nn : 0 ≤ D := by
      refine div_nonneg ?_ (sub_pos.2 hδ).le
      by_cases hne :
          ((fun z ↦ mixedFunNorm n (K z) (conjExp p) (conjExp q)) '' cube n R S₀).Nonempty
      · obtain ⟨_, ⟨z, hz, rfl⟩⟩ := hne
        exact le_trans (mixedFunNorm_nonneg _ _ _ _) (le_csSup ⟨M.toReal, by
          rintro _ ⟨w, _, rfl⟩
          dsimp only
          rw [mixedFunNorm_def, mixedLpNorm_def, ← eMixedFunNorm_def]
          exact ENNReal.toReal_mono hM.ne (hKz w).2⟩ ⟨z, hz, rfl⟩)
      · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
    exact h.trans (mul_le_of_le_one_right hD_nn hm1)
  have hfin_top : eMixedCubeNorm n R S₀ f ∞ ∞ ≠ ∞ := by
    obtain ⟨M_unif, hM_nn, hUnif⟩ := abs_integralOp_le_uniform hp hq hdec hreg
    have hbd : ∀ z ∈ cube n R S₀, |f z| ≤ M_unif := fun z _ ↦ by
      rw [← hfV.2 z]
      simpa [h1] using hUnif f hfV.1 z
    rw [eMixedCubeNorm_def, eMixedLpNorm_eq_eLpNorm_prod hfm ∞]
    have hle : eLpNorm f ∞ ((volume.restrict (boxSpace n R)).prod (volume.restrict (boxTime S₀))) ≤
        ENNReal.ofReal M_unif := by
      simpa using eLpNorm_le_of_ae_eNorm_bound (p := ∞) (C := ENNReal.ofReal M_unif) hfm (by
        rw [Measure.prod_restrict, ← cube_def]
        filter_upwards [ae_restrict_mem (measurableSet_cube n R S₀)] with z hz
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (hbd z hz))
    exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
  have h3 := lemma4_1_3_repaired hR hS₀ hp hq hptop hqtop hfm hfin_top
  have hlow : (1 - δ) ^ (p.toReal * q.toReal) ≤
      mixedCubeNorm n R S₀ f p q ^ (p.toReal * q.toReal) := by
    refine Real.rpow_le_rpow (sub_pos.2 hδ).le ?_ (by positivity)
    simpa [h1] using ((mem_concentratedSet_iff n K p q R S₀ δ).1 hconc).2
  have hpq1 : 0 ≤ p.toReal * q.toReal - 1 := by
    have hpR : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp
    have hqR : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqtop hq
    nlinarith
  have hDpow : mixedCubeNorm n R S₀ f ∞ ∞ ^ (p.toReal * q.toReal - 1) ≤
      D ^ (p.toReal * q.toReal - 1) :=
    Real.rpow_le_rpow (mixedCubeNorm_nonneg _ _ _ _ _ _) hlem33 hpq1
  refine (hlow.trans h3).trans ?_
  have hnn : 0 ≤ R ^ ((n : ℝ) * (q.toReal - 1)) * S₀ ^ (p.toReal - 1) :=
    mul_nonneg (Real.rpow_nonneg hR _) (Real.rpow_nonneg hS₀ _)
  have hmul : R ^ ((n : ℝ) * (q.toReal - 1)) * S₀ ^ (p.toReal - 1) *
      mixedCubeNorm n R S₀ f ∞ ∞ ^ (p.toReal * q.toReal - 1) ≤
      R ^ ((n : ℝ) * (q.toReal - 1)) * S₀ ^ (p.toReal - 1) * D ^ (p.toReal * q.toReal - 1) :=
    mul_le_mul_of_nonneg_left hDpow hnn
  exact mul_le_mul_of_nonneg_right hmul (mixedCubeNorm_nonneg _ _ _ _ _ _)

end Lemma4_1

section Lemma4_2AndBernstein

private lemma mixedCubeNorm_one_one_eq_integral {n : ℕ} {R S₀ : ℝ} {f : Pt n → ℝ}
    (hf : IntegrableOn f (cube n R S₀) (measR n)) :
    mixedCubeNorm n R S₀ f 1 1 = ∫ z in cube n R S₀, |f z| ∂measR n := by
  have hf_int : Integrable f
      ((volume.restrict (boxSpace n R)).prod (volume.restrict (boxTime S₀))) := by
    rw [Measure.prod_restrict, ← cube_def]
    exact hf
  have hfm : AEStronglyMeasurable f
      ((volume.restrict (boxSpace n R)).prod (volume.restrict (boxTime S₀))) :=
    hf_int.aestronglyMeasurable
  rw [mixedCubeNorm_def, mixedLpNorm_def, ← eMixedCubeNorm_def,
    show eMixedCubeNorm n R S₀ f 1 1 =
      eLpNorm f 1 ((volume.restrict (boxSpace n R)).prod (volume.restrict (boxTime S₀))) from
        eMixedLpNorm_eq_eLpNorm_prod hfm 1,
    eLpNorm_one_eq_lintegral_eNorm hfm,
    ← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm hf_int,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
    Measure.prod_restrict, ← cube_def]
  simp only [Real.norm_eq_abs]

private lemma abs_le_of_mem_reproducing {n : ℕ} {K : Pt n → Pt n → ℝ} {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {c α β : ℝ} (hdec : HasKernelDecay n K p q c α β)
    (hreg : IsRegularKernel n K) {k : ℝ}
    (hk : ∀ z, mixedFunNorm n (K z) (conjExp p) (conjExp q) ≤ k)
    {f : Pt n → ℝ} (hf : f ∈ reproducingSubspace n K p q) (hf1 : mixedFunNorm n f p q = 1)
    (z : Pt n) : |f z| ≤ k := by
  obtain ⟨_, _, hKz⟩ := (sup_kernel_mixedNorm_lt_top hp hq hdec hreg).1
  rw [← hf.2 z, integralOp_def]
  have hpair := @abs_integral_mul_le_mixedLpNorm_mul (Fin n → ℝ) ℝ _ _ volume volume _ _
    (conjExp p) p (conjExp q) q (holderConjugate_conjExp hp).symm
    (holderConjugate_conjExp hq).symm (K z) f
    ((memMixedFun_iff _ _ _ _).1 (hKz z).1) ((memMixedFun_iff _ _ _ _).1 hf.1)
  rw [← mixedFunNorm_def (f := K z), ← mixedFunNorm_def (f := f), hf1, mul_one] at hpair
  exact hpair.trans (hk z)

/-- Variance bound for the centered sample variable: `Var(Z(f)) ≤ k / (R^{n/p} S^{1/q})` for
`f ∈ reproducingSubspace n K p q` with `‖f‖_{L^{p, q}} = 1`. -/
theorem lemma4_2_a {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 0 < n) {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hptop : p ≠ ∞) (hqtop : q ≠ ∞)
    {c α β : ℝ} (hsym : IsSymmetricKernel n K) (hdec : HasKernelDecay n K p q c α β)
    (hreg : IsRegularKernel n K) (hIdem : IsIdempotentKernel n K p q)
    {k : ℝ} (hk : ∀ z, mixedFunNorm n (K z) (conjExp p) (conjExp q) ≤ k)
    {R S₀ : ℝ} (hR : 0 < R) (hS₀ : 0 < S₀) {W : Ω → (Fin n → ℝ) × ℝ}
    (hu : pdf.IsUniform W (cube n R S₀) P ((volume : Measure (Fin n → ℝ)).prod volume))
    {f : (Fin n → ℝ) × ℝ → ℝ} (hf : f ∈ reproducingSubspace n K p q)
    (hf1 : mixedFunNorm n f p q = 1) :
    variance (centeredSampleRV n R S₀ W f) P ≤
      k / (R ^ ((n : ℝ) / p.toReal) * S₀ ^ (1 / q.toReal)) := by
  have : IsProbabilityMeasure P :=
    hu.isProbabilityMeasure (volume_cube_ne_zero hR hS₀) (volume_cube_ne_top hR.le)
  have hf_cont := continuous_of_mem_reproducingSubspace hn hp hq hptop hqtop hsym hdec hreg hIdem hf
  have hfz : ∀ z, |f z| ≤ k := abs_le_of_mem_reproducing hp hq hdec hreg hk hf hf1
  have hk_nn : 0 ≤ k := (abs_nonneg (f (0, 0))).trans (hfz (0, 0))
  have hfW_am : AEStronglyMeasurable (fun ω ↦ |f (W ω)|) P :=
    aestronglyMeasurable_comp_of_isUniform hu hf_cont.abs.aestronglyMeasurable
  let m₀ : ℝ := (R ^ n * S₀)⁻¹ * ∫ z in cube n R S₀, |f z| ∂measR n
  have hm₀ : P[fun ω ↦ |f (W ω)|] = m₀ :=
    integral_comp_of_isUniform hR hS₀ hu hf_cont.abs.aestronglyMeasurable
  have hf_int : IntegrableOn f (cube n R S₀) (measR n) :=
    hf_cont.continuousOn.integrableOn_compact (isCompact_cube n R S₀)
  have hmean : P[centeredSampleRV n R S₀ W f] = 0 := centeredSampleRV_mean_zero hR hS₀ hu hf_int
  have hZ_am : AEStronglyMeasurable (centeredSampleRV n R S₀ W f) P :=
    hfW_am.sub aestronglyMeasurable_const
  have hvar_eq : variance (centeredSampleRV n R S₀ W f) P = variance (fun ω ↦ |f (W ω)|) P := by
    rw [variance_eq_integral hZ_am.aemeasurable, hmean,
      variance_eq_integral hfW_am.aemeasurable, hm₀]
    simp only [sub_zero, centeredSampleRV_def]
    rfl
  have hvar_le : variance (fun ω ↦ |f (W ω)|) P ≤ ∫ ω, |f (W ω)| ^ 2 ∂P := by
    simpa [Pi.pow_apply] using variance_le_expectation_sq hfW_am
  have hsq_eq : ∫ ω, |f (W ω)| ^ 2 ∂P =
      (R ^ n * S₀)⁻¹ * ∫ z in cube n R S₀, |f z| ^ 2 ∂measR n :=
    integral_comp_of_isUniform hR hS₀ hu (hf_cont.abs.pow 2).aestronglyMeasurable
  have hsq_int_le : ∫ z in cube n R S₀, |f z| ^ 2 ∂measR n ≤
      k * ∫ z in cube n R S₀, |f z| ∂measR n := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ?_ ?_ (measurableSet_cube n R S₀) fun z _ ↦ ?_
    · exact (hf_cont.abs.pow 2).continuousOn.integrableOn_compact (isCompact_cube n R S₀)
    · exact (continuous_const.mul hf_cont.abs).continuousOn.integrableOn_compact
        (isCompact_cube n R S₀)
    · calc |f z| ^ 2 = |f z| * |f z| := sq _
        _ ≤ k * |f z| := mul_le_mul_of_nonneg_right (hfz z) (abs_nonneg _)
  have h11_eq : ∫ z in cube n R S₀, |f z| ∂measR n = mixedCubeNorm n R S₀ f 1 1 :=
    (mixedCubeNorm_one_one_eq_integral hf_int).symm
  have h11_le : mixedCubeNorm n R S₀ f 1 1 ≤
      R ^ ((n : ℝ) - (n : ℝ) / p.toReal) * S₀ ^ (1 - 1 / q.toReal) := by
    have hfm_p : AEStronglyMeasurable f
        ((volume.restrict (boxSpace n R)).prod (volume.restrict (boxTime S₀))) := by
      rw [Measure.prod_restrict, ← cube_def]
      exact hf_cont.aestronglyMeasurable
    have hfin_p : eMixedCubeNorm n R S₀ f p q ≠ ∞ := by
      have h1 : eMixedCubeNorm n R S₀ f p q ≤ eMixedFunNorm n f p q := by
        rw [eMixedCubeNorm_def, eMixedFunNorm_def]
        exact eMixedLpNorm_mono_measure hfm_p Measure.restrict_le_self Measure.restrict_le_self p q
      exact (h1.trans_lt ((memMixedFun_iff _ _ _ _).1 hf.1).2).ne
    have h := lemma4_1_2 hR.le hS₀.le hp hq hfm_p hfin_p
    have hm1 : mixedCubeNorm n R S₀ f p q ≤ 1 := by
      simpa [hf1] using mixedCubeNorm_le_mixedFunNorm hf.1
    exact h.trans (mul_le_of_le_one_right
      (mul_nonneg (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg hS₀.le _)) hm1)
  have hrhs_eq : (R ^ n * S₀)⁻¹ * (k * (R ^ ((n : ℝ) - (n : ℝ) / p.toReal) *
      S₀ ^ (1 - 1 / q.toReal))) =
      k / (R ^ ((n : ℝ) / p.toReal) * S₀ ^ (1 / q.toReal)) := by
    rw [Real.rpow_sub hR, Real.rpow_sub hS₀, Real.rpow_natCast, Real.rpow_one]
    field_simp
  refine (hvar_eq ▸ hvar_le).trans ?_
  rw [hsq_eq]
  calc (R ^ n * S₀)⁻¹ * ∫ z in cube n R S₀, |f z| ^ 2 ∂measR n
      ≤ (R ^ n * S₀)⁻¹ * (k * ∫ z in cube n R S₀, |f z| ∂measR n) :=
        mul_le_mul_of_nonneg_left hsq_int_le (inv_nonneg.2 (mul_pos (pow_pos hR n) hS₀).le)
    _ = (R ^ n * S₀)⁻¹ * (k * mixedCubeNorm n R S₀ f 1 1) := by rw [h11_eq]
    _ ≤ (R ^ n * S₀)⁻¹ * (k * (R ^ ((n : ℝ) - (n : ℝ) / p.toReal) * S₀ ^ (1 - 1 / q.toReal))) := by
        gcongr
    _ = k / (R ^ ((n : ℝ) / p.toReal) * S₀ ^ (1 / q.toReal)) := hrhs_eq

/-- Pointwise bound `|Z(f) ω| ≤ k` for `f ∈ reproducingSubspace n K p q` with
`‖f‖_{L^{p, q}} = 1`. -/
theorem lemma4_2_b {n : ℕ} {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {c α β : ℝ} (hdec : HasKernelDecay n K p q c α β) (hreg : IsRegularKernel n K)
    {k : ℝ} (hk : ∀ z, mixedFunNorm n (K z) (conjExp p) (conjExp q) ≤ k)
    {R S₀ : ℝ} (hR : 0 < R) (hS₀ : 0 < S₀)
    {Ω : Type*} (W : Ω → (Fin n → ℝ) × ℝ)
    {f : (Fin n → ℝ) × ℝ → ℝ} (hf : f ∈ reproducingSubspace n K p q)
    (hf1 : mixedFunNorm n f p q = 1) (ω : Ω) :
    |centeredSampleRV n R S₀ W f ω| ≤ k := by
  have hfz : ∀ z, |f z| ≤ k := abs_le_of_mem_reproducing hp hq hdec hreg hk hf hf1
  have hk_nn : 0 ≤ k := (abs_nonneg (f (0, 0))).trans (hfz (0, 0))
  have hm_nn : 0 ≤ (R ^ n * S₀)⁻¹ * ∫ z in cube n R S₀, |f z| ∂measR n :=
    mul_nonneg (inv_nonneg.2 (mul_pos (pow_pos hR n) hS₀).le)
      (setIntegral_nonneg (measurableSet_cube n R S₀) fun z _ ↦ abs_nonneg _)
  have hm_le : (R ^ n * S₀)⁻¹ * ∫ z in cube n R S₀, |f z| ∂measR n ≤ k := by
    have hint_le : ∫ z in cube n R S₀, |f z| ∂measR n ≤ (R ^ n * S₀) * k := by
      have h1 : ∫ z in cube n R S₀, |f z| ∂measR n ≤ ∫ _ in cube n R S₀, k ∂measR n := by
        refine setIntegral_mono_on ?_ ?_ (measurableSet_cube n R S₀) fun z _ ↦ hfz z
        · exact (IntegrableOn.of_bound (by rw [volume_cube hR.le]; exact ENNReal.ofReal_lt_top)
            ((memMixedFun_iff _ _ _ _).1 hf.1).1.restrict k
            (Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hfz z)).norm
        · exact integrableOn_const (hs := by rw [volume_cube hR.le]; exact ENNReal.ofReal_lt_top.ne)
      refine h1.trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_cube hR.le,
        ENNReal.toReal_ofReal (mul_pos (pow_pos hR n) hS₀).le]
    calc (R ^ n * S₀)⁻¹ * ∫ z in cube n R S₀, |f z| ∂measR n
        ≤ (R ^ n * S₀)⁻¹ * ((R ^ n * S₀) * k) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.2 (mul_pos (pow_pos hR n) hS₀).le)
      _ = k := inv_mul_cancel_left₀ (mul_pos (pow_pos hR n) hS₀).ne' k
  rw [centeredSampleRV_def, abs_le]
  have hW := hfz (W ω)
  exact ⟨by linarith [abs_nonneg (f (W ω))], by linarith [abs_nonneg (f (W ω))]⟩

/-- Variance bound for centered sample differences:
`Var(Z(f) - Z(g)) ≤ 2 / (R^{n/p} S^{1/q}) * ‖f - g‖_{L^{∞, ∞}(C_{R, S})}`. -/
theorem lemma4_2_c {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 0 < n) {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hptop : p ≠ ∞) (hqtop : q ≠ ∞)
    {c α β : ℝ} (hsym : IsSymmetricKernel n K) (hdec : HasKernelDecay n K p q c α β)
    (hreg : IsRegularKernel n K) (hIdem : IsIdempotentKernel n K p q)
    {R S₀ : ℝ} (hR : 0 < R) (hS₀ : 0 < S₀) {W : Ω → (Fin n → ℝ) × ℝ}
    (hu : pdf.IsUniform W (cube n R S₀) P ((volume : Measure (Fin n → ℝ)).prod volume))
    {f g : (Fin n → ℝ) × ℝ → ℝ} (hf : f ∈ reproducingSubspace n K p q)
    (hf1 : mixedFunNorm n f p q = 1) (hg : g ∈ reproducingSubspace n K p q)
    (hg1 : mixedFunNorm n g p q = 1) :
    variance (fun ω ↦ centeredSampleRV n R S₀ W f ω - centeredSampleRV n R S₀ W g ω) P ≤
      2 / (R ^ ((n : ℝ) / p.toReal) * S₀ ^ (1 / q.toReal)) *
        mixedCubeNorm n R S₀ (f - g) ∞ ∞ := by
  have : IsProbabilityMeasure P :=
    hu.isProbabilityMeasure (volume_cube_ne_zero hR hS₀) (volume_cube_ne_top hR.le)
  have hf_cont := continuous_of_mem_reproducingSubspace hn hp hq hptop hqtop hsym hdec hreg hIdem hf
  have hg_cont := continuous_of_mem_reproducingSubspace hn hp hq hptop hqtop hsym hdec hreg hIdem hg
  let diffAbs : Pt n → ℝ := fun z ↦ |f z| - |g z|
  have hdiff_cont : Continuous diffAbs := hf_cont.abs.sub hg_cont.abs
  have hf_int : IntegrableOn f (cube n R S₀) (measR n) :=
    hf_cont.continuousOn.integrableOn_compact (isCompact_cube n R S₀)
  have hg_int : IntegrableOn g (cube n R S₀) (measR n) :=
    hg_cont.continuousOn.integrableOn_compact (isCompact_cube n R S₀)
  have hmean : P[fun ω ↦ centeredSampleRV n R S₀ W f ω - centeredSampleRV n R S₀ W g ω] = 0 := by
    have hfZ : Integrable (centeredSampleRV n R S₀ W f) P :=
      (integrable_comp_of_isUniform hR hS₀ hu hf_int.norm).sub (integrable_const _)
    have hgZ : Integrable (centeredSampleRV n R S₀ W g) P :=
      (integrable_comp_of_isUniform hR hS₀ hu hg_int.norm).sub (integrable_const _)
    rw [integral_sub hfZ hgZ, centeredSampleRV_mean_zero hR hS₀ hu hf_int,
      centeredSampleRV_mean_zero hR hS₀ hu hg_int, sub_zero]
  have hm_diff : P[fun ω ↦ diffAbs (W ω)] =
      (R ^ n * S₀)⁻¹ * ∫ z in cube n R S₀, diffAbs z ∂measR n :=
    integral_comp_of_isUniform hR hS₀ hu hdiff_cont.aestronglyMeasurable
  have hint_sub : ∫ z in cube n R S₀, diffAbs z ∂measR n =
      (∫ z in cube n R S₀, |f z| ∂measR n) - ∫ z in cube n R S₀, |g z| ∂measR n :=
    integral_sub hf_int.norm hg_int.norm
  have hdW_am : AEStronglyMeasurable (fun ω ↦ diffAbs (W ω)) P :=
    aestronglyMeasurable_comp_of_isUniform hu hdiff_cont.aestronglyMeasurable
  have hZ_am : AEStronglyMeasurable
      (fun ω ↦ centeredSampleRV n R S₀ W f ω - centeredSampleRV n R S₀ W g ω) P :=
    (aestronglyMeasurable_comp_of_isUniform hu hf_cont.abs.aestronglyMeasurable |>.sub
      aestronglyMeasurable_const).sub
    (aestronglyMeasurable_comp_of_isUniform hu hg_cont.abs.aestronglyMeasurable |>.sub
      aestronglyMeasurable_const)
  have hvar_eq :
      variance (fun ω ↦ centeredSampleRV n R S₀ W f ω - centeredSampleRV n R S₀ W g ω) P =
        variance (fun ω ↦ diffAbs (W ω)) P := by
    rw [variance_eq_integral hZ_am.aemeasurable, hmean, variance_eq_integral hdW_am.aemeasurable,
      hm_diff, hint_sub]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp only [sub_zero, centeredSampleRV_def, diffAbs]
    ring_nf
  have hvar_le : variance (fun ω ↦ diffAbs (W ω)) P ≤ ∫ ω, diffAbs (W ω) ^ 2 ∂P := by
    simpa [Pi.pow_apply] using variance_le_expectation_sq hdW_am
  have hsq_eq : ∫ ω, diffAbs (W ω) ^ 2 ∂P =
      (R ^ n * S₀)⁻¹ * ∫ z in cube n R S₀, diffAbs z ^ 2 ∂measR n :=
    integral_comp_of_isUniform hR hS₀ hu (hdiff_cont.pow 2).aestronglyMeasurable
  set M_inf : ℝ := mixedCubeNorm n R S₀ (f - g) ∞ ∞
  have htop_eq : M_inf = sSup ((fun z ↦ |(f - g) z|) '' cube n R S₀) :=
    mixedCubeNorm_top_top_eq_sSup hR hS₀ (hf_cont.sub hg_cont)
  have him_bdd : BddAbove ((fun z ↦ |(f - g) z|) '' cube n R S₀) :=
    ((isCompact_cube n R S₀).image (hf_cont.sub hg_cont).abs).bddAbove
  have hpt_bd : ∀ z ∈ cube n R S₀, diffAbs z ^ 2 ≤ M_inf * (|f z| + |g z|) := by
    intro z hz
    have hfg_z : |f z - g z| ≤ M_inf := by
      rw [htop_eq]
      exact le_csSup him_bdd ⟨z, hz, rfl⟩
    have h1 : |diffAbs z| ≤ M_inf := (abs_abs_sub_abs_le_abs_sub (f z) (g z)).trans hfg_z
    have h2 : |diffAbs z| ≤ |f z| + |g z| := abs_sub_le (|f z|) 0 (|g z|) |>.trans (by simp)
    calc diffAbs z ^ 2 = |diffAbs z| * |diffAbs z| := (sq_abs _).symm.trans (sq _)
      _ ≤ M_inf * (|f z| + |g z|) :=
          mul_le_mul h1 h2 (abs_nonneg _) (mixedCubeNorm_nonneg _ _ _ _ _ _)
  have hsq_int_le : ∫ z in cube n R S₀, diffAbs z ^ 2 ∂measR n ≤
      M_inf * (mixedCubeNorm n R S₀ f 1 1 + mixedCubeNorm n R S₀ g 1 1) := by
    have hf_abs : IntegrableOn (fun z ↦ |f z|) (cube n R S₀) (measR n) := hf_int.norm
    have hg_abs : IntegrableOn (fun z ↦ |g z|) (cube n R S₀) (measR n) := hg_int.norm
    have hadd_eq : (∫ z in cube n R S₀, |f z| ∂measR n) + ∫ z in cube n R S₀, |g z| ∂measR n =
        mixedCubeNorm n R S₀ f 1 1 + mixedCubeNorm n R S₀ g 1 1 := by
      rw [mixedCubeNorm_one_one_eq_integral hf_int, mixedCubeNorm_one_one_eq_integral hg_int]
    rw [← hadd_eq, ← integral_add hf_abs hg_abs, ← integral_const_mul]
    refine setIntegral_mono_on ?_ ?_ (measurableSet_cube n R S₀) hpt_bd
    · exact (hdiff_cont.pow 2).continuousOn.integrableOn_compact (isCompact_cube n R S₀)
    · exact (hf_abs.add hg_abs).const_mul M_inf
  have h11_bd (u : Pt n → ℝ) (hu_sub : u ∈ reproducingSubspace n K p q)
      (hu1 : mixedFunNorm n u p q = 1) :
      mixedCubeNorm n R S₀ u 1 1 ≤
        R ^ ((n : ℝ) - (n : ℝ) / p.toReal) * S₀ ^ (1 - 1 / q.toReal) := by
    have hum : AEStronglyMeasurable u
        ((volume.restrict (boxSpace n R)).prod (volume.restrict (boxTime S₀))) :=
      ((memMixedFun_iff _ _ _ _).1 hu_sub.1).1.mono_measure
        (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
    have hfin_u : eMixedCubeNorm n R S₀ u p q ≠ ∞ := by
      have h1 : eMixedCubeNorm n R S₀ u p q ≤ eMixedFunNorm n u p q := by
        rw [eMixedCubeNorm_def, eMixedFunNorm_def]
        exact eMixedLpNorm_mono_measure hum Measure.restrict_le_self Measure.restrict_le_self p q
      exact (h1.trans_lt ((memMixedFun_iff _ _ _ _).1 hu_sub.1).2).ne
    have h := lemma4_1_2 hR.le hS₀.le hp hq hum hfin_u
    have hm1 : mixedCubeNorm n R S₀ u p q ≤ 1 := by
      simpa [hu1] using mixedCubeNorm_le_mixedFunNorm hu_sub.1
    exact h.trans (mul_le_of_le_one_right
      (mul_nonneg (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg hS₀.le _)) hm1)
  have hrhs_eq : (R ^ n * S₀)⁻¹ * (M_inf * (2 * (R ^ ((n : ℝ) - (n : ℝ) / p.toReal) *
      S₀ ^ (1 - 1 / q.toReal)))) =
      2 / (R ^ ((n : ℝ) / p.toReal) * S₀ ^ (1 / q.toReal)) * M_inf := by
    rw [Real.rpow_sub hR, Real.rpow_sub hS₀, Real.rpow_natCast, Real.rpow_one]
    field_simp
  refine (hvar_eq ▸ hvar_le).trans ?_
  rw [hsq_eq]
  calc (R ^ n * S₀)⁻¹ * ∫ z in cube n R S₀, diffAbs z ^ 2 ∂measR n
      ≤ (R ^ n * S₀)⁻¹ * (M_inf * (mixedCubeNorm n R S₀ f 1 1 + mixedCubeNorm n R S₀ g 1 1)) :=
        mul_le_mul_of_nonneg_left hsq_int_le (inv_nonneg.2 (mul_pos (pow_pos hR n) hS₀).le)
    _ ≤ (R ^ n * S₀)⁻¹ * (M_inf * (2 * (R ^ ((n : ℝ) - (n : ℝ) / p.toReal) *
          S₀ ^ (1 - 1 / q.toReal)))) := by
        gcongr
        · exact mixedCubeNorm_nonneg _ _ _ _ _ _
        · linarith [h11_bd f hf hf1, h11_bd g hg hg1]
    _ = 2 / (R ^ ((n : ℝ) / p.toReal) * S₀ ^ (1 / q.toReal)) * M_inf := hrhs_eq

/-- Almost-sure difference bound `|Z(f) - Z(g)| ≤ 2 ‖f - g‖_{L^{∞, ∞}(C_{R, S})}` for
`f, g ∈ reproducingSubspace n K p q`. -/
theorem lemma4_2_d_repaired {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 0 < n) {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hptop : p ≠ ∞) (hqtop : q ≠ ∞)
    {c α β : ℝ} (hsym : IsSymmetricKernel n K) (hdec : HasKernelDecay n K p q c α β)
    (hreg : IsRegularKernel n K) (hIdem : IsIdempotentKernel n K p q)
    {R S₀ : ℝ} (hR : 0 < R) (hS₀ : 0 < S₀) {W : Ω → (Fin n → ℝ) × ℝ}
    (hu : pdf.IsUniform W (cube n R S₀) P ((volume : Measure (Fin n → ℝ)).prod volume))
    {f g : (Fin n → ℝ) × ℝ → ℝ} (hf : f ∈ reproducingSubspace n K p q)
    (hg : g ∈ reproducingSubspace n K p q) :
    ∀ᵐ ω ∂P, |centeredSampleRV n R S₀ W f ω - centeredSampleRV n R S₀ W g ω| ≤
      2 * mixedCubeNorm n R S₀ (f - g) ∞ ∞ := by
  have hf_cont := continuous_of_mem_reproducingSubspace hn hp hq hptop hqtop hsym hdec hreg hIdem hf
  have hg_cont := continuous_of_mem_reproducingSubspace hn hp hq hptop hqtop hsym hdec hreg hIdem hg
  set M_inf : ℝ := mixedCubeNorm n R S₀ (f - g) ∞ ∞
  have htop_eq : M_inf = sSup ((fun z ↦ |(f - g) z|) '' cube n R S₀) :=
    mixedCubeNorm_top_top_eq_sSup hR hS₀ (hf_cont.sub hg_cont)
  have him_bdd : BddAbove ((fun z ↦ |(f - g) z|) '' cube n R S₀) :=
    ((isCompact_cube n R S₀).image (hf_cont.sub hg_cont).abs).bddAbove
  have hpt (z : Pt n) (hz : z ∈ cube n R S₀) : |(|f z| - |g z|)| ≤ M_inf :=
    (abs_abs_sub_abs_le_abs_sub (f z) (g z)).trans (htop_eq ▸ le_csSup him_bdd ⟨z, hz, rfl⟩)
  have hint_bd : |(R ^ n * S₀)⁻¹ * ((∫ z in cube n R S₀, |f z| ∂measR n) -
      ∫ z in cube n R S₀, |g z| ∂measR n)| ≤ M_inf := by
    have hf_int : IntegrableOn f (cube n R S₀) (measR n) :=
      hf_cont.continuousOn.integrableOn_compact (isCompact_cube n R S₀)
    have hg_int : IntegrableOn g (cube n R S₀) (measR n) :=
      hg_cont.continuousOn.integrableOn_compact (isCompact_cube n R S₀)
    have hf_abs : IntegrableOn (fun z ↦ |f z|) (cube n R S₀) (measR n) := hf_int.norm
    have hg_abs : IntegrableOn (fun z ↦ |g z|) (cube n R S₀) (measR n) := hg_int.norm
    rw [← integral_sub hf_abs hg_abs, abs_mul,
      abs_of_nonneg (inv_nonneg.2 (mul_pos (pow_pos hR n) hS₀).le)]
    have h1 : |∫ z in cube n R S₀, (|f z| - |g z|) ∂measR n| ≤
        ∫ z in cube n R S₀, |(|f z| - |g z|)| ∂measR n := abs_integral_le_integral_abs
    have h2 : ∫ z in cube n R S₀, |(|f z| - |g z|)| ∂measR n ≤
        ∫ _ in cube n R S₀, M_inf ∂measR n := by
      refine setIntegral_mono_on ?_ ?_ (measurableSet_cube n R S₀) hpt
      · exact (hf_int.norm.sub hg_int.norm).norm
      · exact integrableOn_const (hs := by rw [volume_cube hR.le]; exact ENNReal.ofReal_lt_top.ne)
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_cube hR.le,
      ENNReal.toReal_ofReal (mul_pos (pow_pos hR n) hS₀).le] at h2
    calc (R ^ n * S₀)⁻¹ * |∫ z in cube n R S₀, (|f z| - |g z|) ∂measR n|
        ≤ (R ^ n * S₀)⁻¹ * ((R ^ n * S₀) * M_inf) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.2 (mul_pos (pow_pos hR n) hS₀).le)
      _ = M_inf := inv_mul_cancel_left₀ (mul_pos (pow_pos hR n) hS₀).ne' M_inf
  filter_upwards [ae_mem_cube_of_isUniform hu] with ω hω
  have hrew : centeredSampleRV n R S₀ W f ω - centeredSampleRV n R S₀ W g ω =
      (|f (W ω)| - |g (W ω)|) -
        (R ^ n * S₀)⁻¹ * ((∫ z in cube n R S₀, |f z| ∂measR n) -
          ∫ z in cube n R S₀, |g z| ∂measR n) := by
    simp only [centeredSampleRV_def]; ring
  rw [hrew]
  exact (abs_sub _ _).trans (by linarith [hpt (W ω) hω])

/-- Bernstein's inequality for an `l × m` grid of independent zero-mean bounded random
variables. -/
theorem thm4_3_bernstein {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {l m : ℕ} {Y : Fin l × Fin m → Ω → ℝ} (h_indep : iIndepFun Y P)
    {σ M lambda : ℝ} (hY : ∀ idx, AEMeasurable (Y idx) P)
    (hmean : ∀ idx, P[Y idx] = 0)
    (hvar : ∀ idx, variance (Y idx) P ≤ σ ^ 2)
    (hb : ∀ idx, ∀ᵐ ω ∂P, |Y idx ω| ≤ M) (hlam : 0 ≤ lambda) :
    P.real {ω | lambda ≤ |∑ j : Fin m, ∑ i : Fin l, Y (i, j) ω|} ≤
      2 * Real.exp (-(lambda ^ 2) / (2 * (l * m : ℝ) * σ ^ 2 + (2 / 3 : ℝ) * M * lambda)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero, mul_one]
    exact measureReal_le_one.trans (by norm_num)
  rcases isEmpty_or_nonempty (Fin l × Fin m) with h_empty | ⟨⟨idx₀⟩⟩
  · have hsum0 (ω : Ω) : ∑ j : Fin m, ∑ i : Fin l, Y (i, j) ω = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ False.elim (h_empty.false (i, j))
    have hevt0 : {ω | lambda ≤ |∑ j : Fin m, ∑ i : Fin l, Y (i, j) ω|} = ∅ := by
      ext ω
      simp [hsum0 ω, hlam_pos]
    rw [hevt0, measureReal_empty]
    positivity
  have hM0 : 0 ≤ M := by
    obtain ⟨ω₀, hω₀⟩ := (hb idx₀).exists
    exact (abs_nonneg (Y idx₀ ω₀)).trans hω₀
  have hsum_eq (ω : Ω) :
      ∑ j : Fin m, ∑ i : Fin l, Y (i, j) ω = ∑ idx : Fin l × Fin m, Y idx ω := by
    rw [Fintype.sum_prod_type_right]
  have hset : {ω | lambda ≤ |∑ j : Fin m, ∑ i : Fin l, Y (i, j) ω|} =
      {ω | lambda ≤ |∑ idx ∈ Finset.univ, Y idx ω|} := by
    ext ω; simp [hsum_eq ω]
  rw [hset]
  set v : ℝ := ∑ idx : Fin l × Fin m, ∫ ω, Y idx ω ^ 2 ∂P
  have hv0 : 0 ≤ v := Finset.sum_nonneg fun idx _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
  have hv_le : v ≤ (l * m : ℝ) * σ ^ 2 := by
    calc v = ∑ idx : Fin l × Fin m, variance (Y idx) P := by
          refine Finset.sum_congr rfl fun idx _ ↦ ?_
          rw [variance_eq_integral (hY idx), hmean idx]
          simp only [sub_zero]
      _ ≤ ∑ _idx : Fin l × Fin m, σ ^ 2 := Finset.sum_le_sum fun idx _ ↦ hvar idx
      _ = (l * m : ℝ) * σ ^ 2 := by simp [Fintype.card_prod, mul_assoc]
  rcases (show 0 ≤ v + M * lambda / 3 by positivity).eq_or_lt with hd0 | hd_pos
  · have hv_zero : v = 0 := by nlinarith [mul_nonneg hM0 hlam_pos.le]
    have each_sq_zero (idx : Fin l × Fin m) : ∫ ω, Y idx ω ^ 2 ∂P = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg _)).1
        hv_zero idx (Finset.mem_univ idx)
    have each_ae_zero (idx : Fin l × Fin m) : ∀ᵐ ω ∂P, Y idx ω = 0 := by
      have hL2 : MemLp (Y idx) 2 P :=
        MemLp.of_bound (hY idx).aestronglyMeasurable M (by simpa using hb idx)
      have hsq : ∀ᵐ ω ∂P, Y idx ω ^ 2 = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun ω ↦ sq_nonneg _)
          hL2.integrable_sq).1 (each_sq_zero idx)
      filter_upwards [hsq] with ω hω using sq_eq_zero_iff.1 hω
    have hsum_ae0 : ∀ᵐ ω ∂P, ∑ idx ∈ Finset.univ, Y idx ω = 0 := by
      filter_upwards [(Filter.eventually_all_finset Finset.univ).2 fun idx _ ↦ each_ae_zero idx]
        with ω hω
      exact Finset.sum_eq_zero fun idx _ ↦ hω idx (Finset.mem_univ idx)
    have hnull : P.real {ω | lambda ≤ |∑ idx ∈ Finset.univ, Y idx ω|} = 0 := by
      rw [measureReal_eq_zero_iff]
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hsum_ae0)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      intro h0
      rw [h0, abs_zero] at hω
      linarith
    rw [hnull]
    positivity
  · have hbern := h_indep.measureReal_abs_sum_ge_le_of_abs_le (s := Finset.univ)
      (b := M) (ε := lambda) (fun idx _ ↦ hY idx) (fun idx _ ↦ hmean idx)
      (fun idx _ ↦ hb idx) hlam
    refine hbern.trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    have hden1 : 0 < 2 * (v + M * lambda / 3) := by positivity
    have hden2 : 2 * (v + M * lambda / 3) ≤
        2 * (l * m : ℝ) * σ ^ 2 + (2 / 3 : ℝ) * M * lambda := by
      linarith
    have hfrac : lambda ^ 2 / (2 * (l * m : ℝ) * σ ^ 2 + (2 / 3 : ℝ) * M * lambda) ≤
        lambda ^ 2 / (2 * (v + M * lambda / 3)) :=
      div_le_div_of_nonneg_left (sq_nonneg lambda) hden1 hden2
    linarith [show -lambda ^ 2 / (2 * (v + M * lambda / 3)) =
      -(lambda ^ 2 / (2 * (v + M * lambda / 3))) by ring,
      show -(lambda ^ 2) / (2 * (l * m : ℝ) * σ ^ 2 + (2 / 3 : ℝ) * M * lambda) =
        -(lambda ^ 2 / (2 * (l * m : ℝ) * σ ^ 2 + (2 / 3 : ℝ) * M * lambda)) by ring]

end Lemma4_2AndBernstein

end Papers.arxiv_2102_08632
