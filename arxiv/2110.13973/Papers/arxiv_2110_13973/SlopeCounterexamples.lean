module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dilip Arumugam, Benjamin Van Roy, "The
   Value of Information When Deciding What to Learn", arXiv:2110.13973 (v1),
   https://arxiv.org/abs/2110.13973. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13973.RateDistortionTheory

import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Genuine-Carrier Boundary Counterexamples for Rate-Distortion Slope Duality

Genuine-carrier boundary counterexamples at $D = D_{\min}$ showing that the forward Lagrangian
slope identity $\mathcal{R}(D) = \max_{\beta \ge 0} (\mathcal{F}(\beta) - \beta D)$ requires
Csiszár's interior strict-feasibility hypothesis $D > D_{\min}$:
1. Finite alphabets (`Bool`, `Bool`) with strictly positive threshold $D = D_{\min} = 1 / 2 > 0$
   and shifted Hamming distortion $d(e, x) = 1 / 2 + \mathbf{1}_{e \ne x}$, where
   $\mathcal{R}(D') \to 0$ as $D' \to \infty$ and $\mathcal{R}(1 / 2) = \log 2$, yet no finite
   $\beta \ge 0$ attains $\mathcal{F}(\beta) - \beta D = \mathcal{R}(D)$.
2. Finite alphabets (`Bool`, `Bool`) with zero threshold $D = D_{\min} = 0$ and unshifted Hamming
   distortion $d(e, x) = \mathbf{1}_{e \ne x}$ (two-armed bandit indicator regret), where no finite
   $\beta \ge 0$ attains $\mathcal{F}(\beta) - \beta \cdot 0 = \mathcal{R}(0) = \log 2$.
3. Countably infinite target alphabet (`Bool`, `Bool ⊕ ℕ`) with strictly positive threshold
   $D = D_{\min} = 1 > 0$, where $\mathcal{R}(D') = 0$ for all $D' > 1$ and
   $\mathcal{R}(1) = \log 2$, yet $\sup_{\beta \ge 0} (\mathcal{F}(\beta) - \beta D) = 0 < \log 2 =
   \mathcal{R}(D)$.

## Main declarations

- `Papers.arxiv_2110_13973.counterexample_rd_slope_max_unattained_pos_threshold`.
- `Papers.arxiv_2110_13973.counterexample_rd_slope_max_unattained_zero_threshold`.
- `Papers.arxiv_2110_13973.counterexample_rd_slope_sup_strict_lt_infinite_target`.

## Source correspondence

In `neurips_arxiv.tex` (`arXiv:2110.13973v1`):
- Section 2.3 (`Lemma 1`, lines 191–200) & Appendix C (`Lemma 1`, lines 457–490):
  boundary counterexamples at $D = D_{\min}$ accompanying `SlopeDuality.lean`.

## Formalization Notes

Documents the exact boundary failure modes at $D = D_{\min}$ when Csiszár's strict-feasibility
condition $D > D_{\min}$ is omitted in `Lemma 1` of `arXiv:2110.13973v1`; see
`README.md#formalization-notes` and `Papers/arxiv_2110_13973/SlopeDuality.lean`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2110_13973

section Counterexamples

private lemma uniformBoolMeasure_eq_toMeasure :
    InformationTheory.uniformBoolMeasure = (PMF.uniformFintype Bool).toMeasure := by
  ext s hs
  classical
  rw [← s.coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [InformationTheory.uniformBoolMeasure_singleton,
    PMF.toMeasure_apply_singleton _ b (measurableSet_singleton b), PMF.uniformFintype_apply]
  simp

private lemma dual_hamming_strict_lt_log_two {β : ℝ} (hβ : 0 ≤ β) :
    rdDualInf (PMF.uniformFintype Bool) (hammingDistortion Bool) β < Real.log 2 := by
  let ε : ℝ := 1 / (1 + Real.exp β)
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_le_half : ε ≤ 1 / 2 := by
    dsimp [ε]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Real.one_le_exp hβ]
  have hε_lt1 : ε < 1 := hε_le_half.trans_lt (by norm_num)
  let W := binarySymmetricChannel ε hε_pos.le hε_lt1.le
  have hle := rdDualInf_le (PMF.uniformFintype Bool) (hammingDistortion Bool) β W
  have hmi : channelMutualInfoNat (PMF.uniformFintype Bool) W =
      Real.log 2 - Real.binEntropy ε := by
    have hlog2 : (Real.log 2) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [channelMutualInfoNat_eq_log_two_mul_channelMutualInfo,
      channelMutualInfo_uniformFintype_binarySymmetricChannel ε hε_pos.le hε_lt1.le,
      Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two]
    field_simp [hlog2]
  have hlag : rdLagrangian (PMF.uniformFintype Bool) (hammingDistortion Bool) β W =
      Real.log 2 - Real.log (1 + Real.exp (-β)) := by
    rw [rdLagrangian_def, hmi, expectedDistortion_binarySymmetricChannel_hamming,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    dsimp only [Real.negMulLog]
    have h1_sub : 1 - ε = Real.exp β / (1 + Real.exp β) := by
      dsimp [ε]; field_simp [show (1 + Real.exp β) ≠ 0 by positivity]; ring
    have hdiv : ε / (1 - ε) = Real.exp (-β) := by
      rw [h1_sub, Real.exp_neg]; dsimp [ε]
      field_simp [show (1 + Real.exp β) ≠ 0 by positivity, (Real.exp_pos β).ne']
    have h1_sub_pos : 0 < 1 - ε := by linarith
    have hlog_ε : Real.log ε = -β + Real.log (1 - ε) := by
      have := Real.log_div hε_pos.ne' h1_sub_pos.ne'
      rw [hdiv, Real.log_exp] at this; linarith
    have hlog_1sub : Real.log (1 - ε) = -Real.log (1 + Real.exp (-β)) := by
      have heq : (1 - ε)⁻¹ = 1 + Real.exp (-β) := by
        rw [h1_sub, inv_div, add_div, div_self (Real.exp_pos β).ne', one_div, ← Real.exp_neg,
          add_comm]
      rw [← heq, Real.log_inv, neg_neg]
    rw [hlog_ε, hlog_1sub]; ring
  have hlog_pos : 0 < Real.log (1 + Real.exp (-β)) :=
    Real.log_pos (by linarith [Real.exp_pos (-β)])
  linarith

/-- Boundary non-attainment at a strictly positive threshold on finite alphabets: on `Θ = Bool`,
`Ξ = Bool`, `P_E = uniformBoolMeasure`, and shifted Hamming distortion
$d(e, x) = \frac{1}{2} + \mathbf{1}_{e \ne x}$ at $D = D_{\min} = \frac{1}{2} > 0$,
$\mathcal{R}(D') \to 0$ as $D' \to \infty$ and $\mathcal{R}(1 / 2) = \log 2$, yet no finite
$\beta \ge 0$ attains $\mathcal{F}(\beta) - \beta D = \mathcal{R}(D)$. -/
theorem counterexample_rd_slope_max_unattained_pos_threshold :
    let P_E : Measure Bool := InformationTheory.uniformBoolMeasure
    let d : Bool × Bool → ℝ := fun z ↦ (1 / 2 : ℝ) + hammingDistortion Bool z.1 z.2
    let D : ℝ := 1 / 2
    IsProbabilityMeasure P_E ∧ Measurable d ∧ (∀ z, 0 ≤ d z) ∧ 0 < D ∧
      Tendsto (fun D' ↦ measureRateDistortionReal P_E d D') atTop (nhds 0) ∧
      (rdConstrainedSet P_E d D).Nonempty ∧
      measureRateDistortionReal P_E d D = Real.log 2 ∧
      ¬ ∃ β : ℝ, 0 ≤ β ∧ rdDualObjectiveReal P_E d β - β * D =
        measureRateDistortionReal P_E d D := by
  intro P_E d D
  let u₂ := PMF.uniformFintype Bool
  let d_cur : Bool → Bool → ℝ := fun e x ↦ (1 / 2 : ℝ) + hammingDistortion Bool e x
  have hPE : P_E = u₂.toMeasure := uniformBoolMeasure_eq_toMeasure
  have hd_nn (z : Bool × Bool) : 0 ≤ d z :=
    add_nonneg (by norm_num) (hammingDistortion_nonneg Bool z.1 z.2)
  have hexp_shift (W : DiscreteChannel Bool Bool) :
      expectedDistortion u₂ W d_cur =
        (1 / 2 : ℝ) + expectedDistortion u₂ W (hammingDistortion Bool) := by
    rw [expectedDistortion_def, expectedDistortion_def]
    have hW (e : Bool) : ∑ x : Bool, (W e x).toReal * d_cur e x =
        1 / 2 + ∑ x : Bool, (W e x).toReal * hammingDistortion Bool e x := by
      simp_rw [d_cur, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (W e).sum_toReal_eq_one,
        one_mul]
    simp_rw [mul_assoc, ← Finset.mul_sum, hW, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      PMF.sum_toReal_eq_one, one_mul]
  have hfeas_eq (D' : ℝ) : rdFeasibleChannels u₂ d_cur D' =
      rdFeasibleChannels u₂ (hammingDistortion Bool) (D' - 1 / 2) := by
    ext W; simp only [mem_rdFeasibleChannels_iff, hexp_shift]; constructor <;> intro h <;> linarith
  have hRD_shift (D' : ℝ) : rateDistortion u₂ d_cur D' =
      rateDistortion u₂ (hammingDistortion Bool) (D' - 1 / 2) := by
    rw [rateDistortion_def, rateDistortion_def, hfeas_eq]
  have hRD_half : rateDistortion u₂ (hammingDistortion Bool) (1 / 2) = 0 := by
    rw [rateDistortion_uniformBool_hammingDistortion (by norm_num) le_rfl,
      Real.qaryEntropyBase_two_half, sub_self, mul_zero]
  have hfeas_half :
      (rdFeasibleChannels u₂ (hammingDistortion Bool) (1 / 2)).Nonempty :=
    ⟨binarySymmetricChannel (1 / 2) (by norm_num) (by norm_num), by
      rw [mem_rdFeasibleChannels_iff, expectedDistortion_binarySymmetricChannel_hamming]⟩
  have hzero_ge1 : ∀ D' : ℝ, 1 ≤ D' → measureRateDistortionReal P_E d D' = 0 := fun D' hD' ↦ by
    have hfeas' : (rdFeasibleChannels u₂ d_cur D').Nonempty := by
      rw [hfeas_eq]
      exact hfeas_half.mono (rdFeasibleChannels_mono u₂ _ (by linarith))
    rw [hPE, show d = (fun z : Bool × Bool ↦ d_cur z.1 z.2) from rfl,
      measureRateDistortionReal_toMeasure_eq_rateDistortion u₂ d_cur hfeas', hRD_shift]
    exact le_antisymm
      ((rateDistortion_anti u₂ _ hfeas_half (by linarith)).trans_eq hRD_half)
      (rateDistortion_nonneg (by rwa [← hfeas_eq]))
  have htend : Tendsto (fun D' ↦ measureRateDistortionReal P_E d D') atTop (nhds 0) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun D' hD' ↦ (hzero_ge1 D' hD').symm⟩)
  have hfeas_D : (rdFeasibleChannels u₂ d_cur D).Nonempty := by
    rw [hfeas_eq]; dsimp [D]; rw [sub_self]
    exact ⟨binarySymmetricChannel 0 le_rfl zero_le_one, by
      rw [mem_rdFeasibleChannels_iff, expectedDistortion_binarySymmetricChannel_hamming]⟩
  have hRD_D : measureRateDistortionReal P_E d D = Real.log 2 := by
    rw [hPE, show d = (fun z : Bool × Bool ↦ d_cur z.1 z.2) from rfl,
      measureRateDistortionReal_toMeasure_eq_rateDistortion u₂ d_cur hfeas_D, hRD_shift]
    dsimp [D]; rw [sub_self, rateDistortion_uniformBool_hammingDistortion le_rfl (by norm_num),
      Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two, Real.binEntropy_zero,
      zero_div, sub_zero, mul_one]
  have hne_D : (rdConstrainedSet P_E d D).Nonempty := by
    refine ⟨InformationTheory.diagonalBoolMeasure, ?_⟩
    rw [mem_rdConstrainedSet_iff]
    refine ⟨mem_rdJointSet_iff.mpr ⟨inferInstance, InformationTheory.fst_diagonalBoolMeasure⟩,
      Integrable.of_finite, ?_⟩
    rw [expectedDistortionMeasure_def, integral_fintype Integrable.of_finite]
    simp [Fintype.sum_prod_type, Measure.real,
      InformationTheory.diagonalBoolMeasure_singleton, d, D]
    norm_num
  refine ⟨inferInstance, Measurable.of_discrete, hd_nn, by norm_num, htend, hne_D, hRD_D, ?_⟩
  rintro ⟨β, hβ, heq⟩
  have hdual_shift : rdDualInf u₂ d_cur β =
      rdDualInf u₂ (hammingDistortion Bool) β + β * (1 / 2) := by
    have hlag_shift (W : DiscreteChannel Bool Bool) :
        rdLagrangian u₂ d_cur β W =
          rdLagrangian u₂ (hammingDistortion Bool) β W + β * (1 / 2) := by
      rw [rdLagrangian_def, rdLagrangian_def, hexp_shift]; ring
    obtain ⟨W₁, hW₁⟩ := rdDualInf_attained u₂ d_cur β
    obtain ⟨W₂, hW₂⟩ := rdDualInf_attained u₂ (hammingDistortion Bool) β
    have h1 := rdDualInf_le u₂ (hammingDistortion Bool) β W₁
    have h2 := rdDualInf_le u₂ d_cur β W₂
    linarith [hlag_shift W₁, hlag_shift W₂]
  rw [hRD_D, hPE, show d = (fun z : Bool × Bool ↦ d_cur z.1 z.2) from rfl,
    rdDualObjectiveReal_toMeasure_eq_rdDualInf u₂ (fun e x ↦ hd_nn (e, x)) hβ, hdual_shift] at heq
  dsimp [D] at heq
  linarith [dual_hamming_strict_lt_log_two hβ]

/-- Boundary non-attainment at zero threshold on finite alphabets: on `Θ = Bool`, `Ξ = Bool`,
`P_E = uniformBoolMeasure`, and Hamming distortion $d(e, x) = \mathbf{1}_{e \ne x}$ at $D = 0$,
$\mathcal{R}(D') \to 0$ as $D' \to \infty$ and $\mathcal{R}(0) = \log 2$, yet no finite
$\beta \ge 0$ attains $\mathcal{F}(\beta) - \beta \cdot 0 = \mathcal{R}(0)$. -/
theorem counterexample_rd_slope_max_unattained_zero_threshold :
    let P_E : Measure Bool := InformationTheory.uniformBoolMeasure
    let d : Bool × Bool → ℝ := fun z ↦ hammingDistortion Bool z.1 z.2
    let D : ℝ := 0
    IsProbabilityMeasure P_E ∧ Measurable d ∧ (∀ z, 0 ≤ d z) ∧ 0 ≤ D ∧
      Tendsto (fun D' ↦ measureRateDistortionReal P_E d D') atTop (nhds 0) ∧
      (rdConstrainedSet P_E d D).Nonempty ∧
      measureRateDistortionReal P_E d D = Real.log 2 ∧
      ¬ ∃ β : ℝ, 0 ≤ β ∧ rdDualObjectiveReal P_E d β - β * D =
        measureRateDistortionReal P_E d D := by
  intro P_E d D
  let u₂ := PMF.uniformFintype Bool
  have hPE : P_E = u₂.toMeasure := uniformBoolMeasure_eq_toMeasure
  have hd_nn (z : Bool × Bool) : 0 ≤ d z := hammingDistortion_nonneg Bool z.1 z.2
  have hfeas_half : (rdFeasibleChannels u₂ (hammingDistortion Bool) (1 / 2)).Nonempty :=
    ⟨binarySymmetricChannel (1 / 2) (by norm_num) (by norm_num), by
      rw [mem_rdFeasibleChannels_iff, expectedDistortion_binarySymmetricChannel_hamming]⟩
  have hRD_half : rateDistortion u₂ (hammingDistortion Bool) (1 / 2) = 0 := by
    rw [rateDistortion_uniformBool_hammingDistortion (by norm_num) le_rfl,
      Real.qaryEntropyBase_two_half, sub_self, mul_zero]
  have hzero_ge : ∀ D' : ℝ, 1 / 2 ≤ D' → measureRateDistortionReal P_E d D' = 0 := fun D' hD' ↦ by
    have hfeas' := hfeas_half.mono (rdFeasibleChannels_mono u₂ _ hD')
    rw [hPE, measureRateDistortionReal_toMeasure_eq_rateDistortion u₂ _ hfeas']
    exact le_antisymm ((rateDistortion_anti u₂ _ hfeas_half hD').trans_eq hRD_half)
      (rateDistortion_nonneg hfeas')
  have htend : Tendsto (fun D' ↦ measureRateDistortionReal P_E d D') atTop (nhds 0) :=
    tendsto_const_nhds.congr'
      (eventually_atTop.mpr ⟨1 / 2, fun D' hD' ↦ (hzero_ge D' hD').symm⟩)
  have hfeas_0 : (rdFeasibleChannels u₂ (hammingDistortion Bool) 0).Nonempty :=
    ⟨binarySymmetricChannel 0 le_rfl zero_le_one, by
      rw [mem_rdFeasibleChannels_iff, expectedDistortion_binarySymmetricChannel_hamming]⟩
  have hRD_0 : measureRateDistortionReal P_E d D = Real.log 2 := by
    dsimp [D]; rw [hPE, measureRateDistortionReal_toMeasure_eq_rateDistortion u₂ _ hfeas_0,
      rateDistortion_uniformBool_hammingDistortion le_rfl (by norm_num),
      Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two, Real.binEntropy_zero,
      zero_div, sub_zero, mul_one]
  have hne_0 : (rdConstrainedSet P_E d D).Nonempty := by
    refine ⟨InformationTheory.diagonalBoolMeasure, ?_⟩
    rw [mem_rdConstrainedSet_iff]
    refine ⟨mem_rdJointSet_iff.mpr ⟨inferInstance, InformationTheory.fst_diagonalBoolMeasure⟩,
      Integrable.of_finite, ?_⟩
    rw [expectedDistortionMeasure_def, integral_fintype Integrable.of_finite]
    simp [Fintype.sum_prod_type, Measure.real,
      InformationTheory.diagonalBoolMeasure_singleton, d, D]
  refine ⟨inferInstance, Measurable.of_discrete, hd_nn, le_rfl, htend, hne_0, hRD_0, ?_⟩
  rintro ⟨β, hβ, heq⟩
  rw [hRD_0, hPE, rdDualObjectiveReal_toMeasure_eq_rdDualInf u₂
    (hammingDistortion_nonneg Bool) hβ] at heq
  dsimp [D] at heq
  linarith [dual_hamming_strict_lt_log_two hβ]

/-- Strict duality gap at the boundary threshold on a countably infinite target alphabet: on
`Θ = Bool`, `Ξ = Bool ⊕ ℕ`, `P_E = uniformBoolMeasure`, with
$d(e, \mathrm{inl}(b)) = 1 + \mathbf{1}_{e \ne b}$ and $d(e, \mathrm{inr}(n)) = 1 + \frac{1}{n + 1}$
at $D = D_{\min} = 1 > 0$, $\mathcal{R}(D') = 0$ for all $D' > 1$ (hence $\mathcal{R}(D') \to 0$ as
$D' \to \infty$) and $\mathcal{R}(1) = \log 2$, yet $\mathcal{F}(\beta) - \beta \cdot 1 \le 0$ for
every $\beta \ge 0$, so $\sup_{\beta \ge 0} (\mathcal{F}(\beta) - \beta D) = 0 < \log 2 =
\mathcal{R}(D)$. -/
theorem counterexample_rd_slope_sup_strict_lt_infinite_target :
    let P_E : Measure Bool := InformationTheory.uniformBoolMeasure
    let d : Bool × (Bool ⊕ ℕ) → ℝ := fun z ↦ match z.2 with
      | Sum.inl b => if z.1 = b then 1 else 2
      | Sum.inr n => 1 + 1 / ((n : ℝ) + 1)
    let D : ℝ := 1
    IsProbabilityMeasure P_E ∧ Measurable d ∧ (∀ z, 0 ≤ d z) ∧ 0 < D ∧
      (∀ D' : ℝ, 1 < D' → measureRateDistortionReal P_E d D' = 0) ∧
      Tendsto (fun D' ↦ measureRateDistortionReal P_E d D') atTop (nhds 0) ∧
      (rdConstrainedSet P_E d D).Nonempty ∧
      measureRateDistortionReal P_E d D = Real.log 2 ∧
      (∀ β : ℝ, 0 ≤ β → rdDualObjectiveReal P_E d β - β * D ≤ 0) ∧
      sSup {v : ℝ | ∃ β : ℝ, 0 ≤ β ∧ v = rdDualObjectiveReal P_E d β - β * D} = 0 ∧
      sSup {v : ℝ | ∃ β : ℝ, 0 ≤ β ∧ v = rdDualObjectiveReal P_E d β - β * D} <
        measureRateDistortionReal P_E d D := by
  intro P_E d D
  have hd_meas : Measurable d := by
    let g (b₀ : Bool) : Bool ⊕ ℕ → ℝ :=
      Sum.elim (fun b ↦ if b₀ = b then 1 else 2) (fun n ↦ 1 + 1 / ((n : ℝ) + 1))
    have hg (b₀ : Bool) : Measurable (g b₀) :=
      Measurable.sumElim Measurable.of_discrete Measurable.of_discrete
    have hd_eq : d = fun z ↦ if z.1 = true then g true z.2 else g false z.2 := by
      ext ⟨e, b | n⟩ <;> cases e <;> rfl
    rw [hd_eq]
    exact Measurable.ite ((measurableSet_singleton true).preimage measurable_fst)
      ((hg true).comp measurable_snd) ((hg false).comp measurable_snd)
  have hd_ge1 : ∀ z : Bool × (Bool ⊕ ℕ), 1 ≤ d z := by
    rintro ⟨e, b | n⟩
    · dsimp [d]; split_ifs <;> norm_num
    · dsimp [d]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  have hd_nn (z : Bool × (Bool ⊕ ℕ)) : 0 ≤ d z := (zero_le_one : (0 : ℝ) ≤ 1).trans (hd_ge1 z)
  have hprod_inr (n : ℕ) :
      P_E.prod (Measure.dirac (Sum.inr n : Bool ⊕ ℕ)) ∈ rdJointSet P_E ∧
      Integrable d (P_E.prod (Measure.dirac (Sum.inr n))) ∧
      expectedDistortionMeasure (P_E.prod (Measure.dirac (Sum.inr n))) d =
        1 + 1 / ((n : ℝ) + 1) := by
    let ρn := P_E.prod (Measure.dirac (Sum.inr n : Bool ⊕ ℕ))
    have hmem : ρn ∈ rdJointSet P_E := by
      rw [mem_rdJointSet_iff]
      refine ⟨inferInstance, ?_⟩
      rw [Measure.fst, Measure.map_fst_prod, measure_univ, one_smul]
    have hint : Integrable d ρn := by
      refine (integrable_const 2).mono' hd_meas.aestronglyMeasurable (Filter.Eventually.of_forall
        fun ⟨e, y⟩ ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hd_nn (e, y))]
      rcases y with b | k
      · dsimp [d]; split_ifs <;> norm_num
      · dsimp [d]
        have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hk (by positivity)
        linarith
    have hexp : expectedDistortionMeasure ρn d = 1 + 1 / ((n : ℝ) + 1) := by
      have hm_inr : MeasurableSet ({Sum.inr n} : Set (Bool ⊕ ℕ)) := by
        rw [← Set.image_singleton]; exact (measurableSet_singleton n).inr_image
      have hae : d =ᵐ[ρn] fun _ ↦ 1 + 1 / ((n : ℝ) + 1) := by
        rw [EventuallyEq, ae_iff]
        refine measure_mono_null (t := Set.univ ×ˢ ({Sum.inr n} : Set (Bool ⊕ ℕ))ᶜ) ?_ ?_
        · rintro ⟨e, b | k⟩ hne
          · simp
          · refine ⟨trivial, fun hk ↦ hne ?_⟩
            rw [Set.mem_singleton_iff, Sum.inr.injEq] at hk
            subst hk; rfl
        · rw [Measure.prod_prod, Measure.dirac_apply' _ hm_inr.compl]
          simp
      rw [expectedDistortionMeasure_def, integral_congr_ae hae, integral_const, probReal_univ,
        one_smul]
    exact ⟨hmem, hint, hexp⟩
  have hzero_gt1 : ∀ D' : ℝ, 1 < D' → measureRateDistortionReal P_E d D' = 0 := fun D' hD' ↦ by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hD')
    obtain ⟨hmem, hint, hexp⟩ := hprod_inr n
    have hfeas : P_E.prod (Measure.dirac (Sum.inr n)) ∈ rdConstrainedSet P_E d D' :=
      mem_rdConstrainedSet_iff.mpr ⟨hmem, hint, by linarith⟩
    have hle0 : measureRateDistortion P_E d D' ≤ 0 := by
      rw [measureRateDistortion_def]
      exact (biInf_le _ hfeas).trans_eq (InformationTheory.mutualInfo_prod _ _)
    rw [measureRateDistortionReal_def, nonpos_iff_eq_zero.mp hle0, ENNReal.toReal_zero]
  have htend : Tendsto (fun D' ↦ measureRateDistortionReal P_E d D') atTop (nhds 0) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨2, fun D' hD' ↦
      (hzero_gt1 D' (by linarith)).symm⟩)
  let ρ_diag : Measure (Bool × (Bool ⊕ ℕ)) :=
    InformationTheory.diagonalBoolMeasure.map (Prod.map id Sum.inl)
  have hdiag_mem : ρ_diag ∈ rdConstrainedSet P_E d D := by
    have hfst : ρ_diag.fst = P_E := by
      rw [Measure.fst, Measure.map_map measurable_fst (measurable_id.prodMap measurable_inl),
        show Prod.fst ∘ Prod.map id (@Sum.inl Bool ℕ) = Prod.fst from rfl, ← Measure.fst,
        InformationTheory.fst_diagonalBoolMeasure]
    have hint : Integrable d ρ_diag := by
      rw [integrable_map_measure hd_meas.aestronglyMeasurable
        (measurable_id.prodMap measurable_inl).aemeasurable]
      exact Integrable.of_finite
    have hexp : expectedDistortionMeasure ρ_diag d = 1 := by
      rw [expectedDistortionMeasure_def,
        integral_map (measurable_id.prodMap measurable_inl).aemeasurable
          hd_meas.aestronglyMeasurable,
        integral_fintype Integrable.of_finite]
      simp [Fintype.sum_prod_type, Measure.real,
        InformationTheory.diagonalBoolMeasure_singleton, d]
      norm_num
    exact mem_rdConstrainedSet_iff.mpr
      ⟨mem_rdJointSet_iff.mpr ⟨inferInstance, hfst⟩, hint, hexp.le⟩
  let proj : Bool ⊕ ℕ → Bool := Sum.elim id (fun _ ↦ false)
  have hproj_meas : Measurable proj := Measurable.sumElim measurable_id measurable_const
  have hRD_1_enn : measureRateDistortion P_E d D = ENNReal.ofReal (Real.log 2) := by
    refine le_antisymm ?_ ?_
    · rw [measureRateDistortion_def]
      refine (biInf_le _ hdiag_mem).trans ?_
      exact (InformationTheory.mutualInfo_map_prodMap_le InformationTheory.diagonalBoolMeasure
        measurable_id measurable_inl).trans_eq InformationTheory.mutualInfo_diagonalBoolMeasure
    · rw [measureRateDistortion_def]
      refine le_iInf₂ fun ρ hρ ↦ ?_
      obtain ⟨hj, hint, hdist⟩ := mem_rdConstrainedSet_iff.mp hρ
      have _ : IsProbabilityMeasure ρ := (mem_rdJointSet_iff.mp hj).1
      have hfst : ρ.fst = P_E := (mem_rdJointSet_iff.mp hj).2
      have hsub_nn : ∀ z, 0 ≤ d z - 1 := fun z ↦ sub_nonneg.mpr (hd_ge1 z)
      have hint_sub : Integrable (fun z ↦ d z - 1) ρ := hint.sub (integrable_const 1)
      have hint0 : ∫ z, (d z - 1) ∂ρ = 0 := by
        have h1 : ∫ z, (d z - 1) ∂ρ ≤ 0 := by
          rw [integral_sub hint (integrable_const 1), integral_const, probReal_univ, one_smul,
            ← expectedDistortionMeasure_def]
          dsimp [D] at hdist; linarith
        exact le_antisymm h1 (integral_nonneg hsub_nn)
      have hae_eq1 : ∀ᵐ z ∂ρ, d z = 1 := by
        filter_upwards [(integral_eq_zero_iff_of_nonneg hsub_nn hint_sub).mp hint0] with z hz
        dsimp at hz; linarith
      have hae_diag : ∀ᵐ z ∂ρ, z.2 = Sum.inl z.1 := by
        filter_upwards [hae_eq1] with ⟨e, y⟩ h1
        rcases y with b | n
        · dsimp [d] at h1
          by_cases heb : e = b
          · simp [heb]
          · simp [heb] at h1
        · dsimp [d] at h1
          linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      have hmap_proj : ρ.map (Prod.map id proj) = InformationTheory.diagonalBoolMeasure := by
        have h1 : ρ.map (Prod.map id proj) = ρ.map (fun z ↦ (z.1, z.1)) := by
          refine Measure.map_congr ?_
          filter_upwards [hae_diag] with ⟨e, y⟩ hy
          dsimp at hy; subst hy; rfl
        have h2 : (fun z : Bool × (Bool ⊕ ℕ) ↦ (z.1, z.1)) = (fun b : Bool ↦ (b, b)) ∘ Prod.fst :=
          rfl
        rw [h1, h2, ← Measure.map_map (by fun_prop) measurable_fst, ← Measure.fst, hfst,
          ← InformationTheory.diagonalBoolMeasure_def]
      rw [← InformationTheory.mutualInfo_diagonalBoolMeasure, ← hmap_proj]
      exact InformationTheory.mutualInfo_map_prodMap_le ρ measurable_id hproj_meas
  have hRD_1 : measureRateDistortionReal P_E d D = Real.log 2 := by
    rw [measureRateDistortionReal_def, hRD_1_enn,
      ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)]
  have hdual_le : ∀ β : ℝ, 0 ≤ β → rdDualObjectiveReal P_E d β - β * D ≤ 0 := fun β hβ ↦ by
    have hF_le : rdDualObjective P_E d β ≤ ENNReal.ofReal β := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rcases eq_or_lt_of_le hβ with rfl | hβ_pos
      · obtain ⟨hmem, _, _⟩ := hprod_inr 0
        rw [rdDualObjective_def]
        refine (biInf_le _ hmem).trans ?_
        simp
      · let δ : ℝ := min 1 ((ENNReal.toReal (min 1 ε)) / (2 * β))
        have hmin_pos : 0 < (min (1 : ℝ≥0∞) ε).toReal :=
          ENNReal.toReal_pos (lt_min zero_lt_one hε).ne' (min_le_left 1 ε |>.trans_lt
            ENNReal.one_lt_top).ne
        have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hmin_pos (by positivity))
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ_pos
        obtain ⟨hmem, hint, hexp⟩ := hprod_inr n
        have hle1 : rdDualObjective P_E d β ≤
            ENNReal.ofReal (β * (1 + 1 / ((n : ℝ) + 1))) := by
          rw [rdDualObjective_def]
          refine (biInf_le _ hmem).trans ?_
          rw [InformationTheory.mutualInfo_prod, zero_add,
            expectedDistortionENNReal_eq_ofReal hint (Filter.Eventually.of_forall hd_nn), hexp,
            ← ENNReal.ofReal_mul hβ]
        have hmul_lt : β * (1 / ((n : ℝ) + 1)) ≤ (min (1 : ℝ≥0∞) ε).toReal := by
          have h1 : 1 / ((n : ℝ) + 1) ≤ (min (1 : ℝ≥0∞) ε).toReal / (2 * β) :=
            hn.le.trans (min_le_right _ _)
          have h2 := mul_le_mul_of_nonneg_left h1 hβ_pos.le
          have h3 : β * ((min (1 : ℝ≥0∞) ε).toReal / (2 * β)) =
              (min (1 : ℝ≥0∞) ε).toReal / 2 := by field_simp [hβ_pos.ne']
          linarith
        calc rdDualObjective P_E d β
            ≤ ENNReal.ofReal (β + β * (1 / ((n : ℝ) + 1))) := by
              simpa [mul_add, mul_one] using hle1
          _ = ENNReal.ofReal β + ENNReal.ofReal (β * (1 / ((n : ℝ) + 1))) :=
              ENNReal.ofReal_add hβ (by positivity)
          _ ≤ ENNReal.ofReal β + ENNReal.ofReal ((min (1 : ℝ≥0∞) ε).toReal) :=
              add_le_add_right (ENNReal.ofReal_le_ofReal hmul_lt) _
          _ ≤ ENNReal.ofReal β + ε := by
              rw [ENNReal.ofReal_toReal (min_le_left 1 ε |>.trans_lt ENNReal.one_lt_top).ne]
              exact add_le_add_right (min_le_right 1 ε) _
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hF_le
    rw [ENNReal.toReal_ofReal hβ, ← rdDualObjectiveReal_def] at htr
    dsimp [D]; linarith
  have hdual_zero : rdDualObjectiveReal P_E d 0 - 0 * D = 0 := by
    have h0 : rdDualObjective P_E d 0 = 0 := by
      refine le_antisymm ?_ zero_le
      obtain ⟨hmem, _, _⟩ := hprod_inr 0
      rw [rdDualObjective_def]
      exact (biInf_le _ hmem).trans_eq (by simp)
    rw [rdDualObjectiveReal_def, h0, ENNReal.toReal_zero, zero_mul, sub_zero]
  have hsSup_eq :
      sSup {v : ℝ | ∃ β : ℝ, 0 ≤ β ∧ v = rdDualObjectiveReal P_E d β - β * D} = 0 := by
    refine le_antisymm
      (csSup_le ⟨0, 0, le_rfl, hdual_zero.symm⟩ fun _ ⟨β, hβ, hrfl⟩ ↦ hrfl ▸ hdual_le β hβ) ?_
    exact le_csSup ⟨0, fun _ ⟨β, hβ, hrfl⟩ ↦ hrfl ▸ hdual_le β hβ⟩ ⟨0, le_rfl, hdual_zero.symm⟩
  exact ⟨inferInstance, hd_meas, hd_nn, zero_lt_one, hzero_gt1, htend, ⟨ρ_diag, hdiag_mem⟩,
    hRD_1, hdual_le, hsSup_eq, hsSup_eq.trans_lt (hRD_1 ▸ Real.log_pos one_lt_two)⟩

end Counterexamples

end Papers.arxiv_2110_13973

end

end
