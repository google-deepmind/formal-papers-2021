module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifu Tang, Claudia Kirch, Jeong Eun Lee,
   Renate Meyer, "Posterior consistency for the spectral density of non-Gaussian stationary time
   series", arXiv:2103.01357, https://arxiv.org/abs/2103.01357. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BernsteinSeries
public import PaperLib.Analysis.Toeplitz.SzegoLimit
public import PaperLib.Statistics.TimeSeries.YaskovQuadraticLLN
public import Papers.arxiv_2103_01357.GeneralConsistency
public import Papers.arxiv_2103_01357.ParameterSpace

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# Corrected Whittle Likelihood Proxy Model and Verification of Consistency Conditions

This module formalizes Sections 3.1, 3.2, and the verification of Assumptions 2.1--2.3 in
Section 5 of Tang, Kirch, Lee, and Meyer (`arXiv:2103.01357v3`):

- **Time-series regularity and spectral density (`Section 3.1`)**:
  `IsRegularProcess`, `isRegularProcess_of_trivial_pastTailSigma`, `autocovSeq`, `autocovNat`,
  `autocovMat`, `spectralDensityFromAutocov`, `TimeSeriesAssumptions`, and identification of the
  autocovariance Wiener symbol `wienerSymbol (autocovNat X P) (π * x) = 2 * π * φ₀ x`.
- **Corrected Whittle likelihood (`Section 3.2`)**:
  `WorkingModelAssumptions`, `workingAutocovNat`, `workingCovMat`, `freqDiagMat`,
  `correctionMat`, `correctedWhittleDensity` (`eq:3.2`), `correctedWhittleProxy`, and the
  classical Whittle reduction for a constant white-noise working model.
- **Verification of Assumptions 2.1--2.3 (`Section 5`)**:
  exact log-likelihood identity `logCorrectedWhittle_eq` (`eq:4.1`), Szegő/Gray log-determinant
  and trace limits yielding `limitRateH` (`eq:4.2`), Lipschitz continuity and boundedness of `h`,
  and `assumptions21_correctedWhittle`, `assumptions22_correctedWhittle`, and
  `assumptions23_correctedWhittle` (via Yaskov's quadratic-form LLN and Davidson's uniform LLN).

## Source correspondence

- `JTSA_arxiv.tex` (`arXiv:2103.01357v3`):
  - Section 3.1 (`\label{section:3.1}`): regularity (`\label{eq:3.1}`), spectral density
    $\varphi_0$, and lower bound (`\label{eq_beta_null}`).
  - Section 3.2 (`\label{section:3.2}`): corrected Whittle likelihood (`\label{eq:3.2}`),
    frequency-grid diagonal $D_n(\xi)$, correction matrix $C_n(\varphi)$, and white-noise case.
  - Section 5 (`\label{section:5}`): verification of Assumptions `\label{ass:2.1}`,
    `\label{ass:2.2}` (`\label{eq:4.1}`, `\label{eq:4.2}`), and `\label{ass:2.3}`
    (`\label{eq:4.3}`).

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal ProbabilityTheory Topology unitInterval
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2103_01357

/-! ### Section 3.1: Time-Series Regularity, Autocovariances, and Spectral Density -/

section TimeSeriesModel

/-- Conditional mean-zero and remote-past autocovariance ergodicity (`(3.1)`):
`E[X₀ | U_{-∞}] = 0` a.s. and `E[X₀ X_k | U_{-∞}] = E[X₀ X_k]` a.s. for all `k : ℤ`. -/
def IsRegularProcess {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) : Prop :=
  (P[X 0 | pastTailSigma X] =ᵐ[P] 0) ∧
    ∀ k : ℤ, P[fun ω ↦ X 0 ω * X k ω | pastTailSigma X] =ᵐ[P]
      fun _ ↦ ∫ ω, X 0 ω * X k ω ∂P

theorem isRegularProcess_def {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) :
    IsRegularProcess X P ↔
      (P[X 0 | pastTailSigma X] =ᵐ[P] 0) ∧
        ∀ k : ℤ, P[fun ω ↦ X 0 ω * X k ω | pastTailSigma X] =ᵐ[P]
          fun _ ↦ ∫ ω, X 0 ω * X k ω ∂P :=
  Iff.rfl

/-- If the past tail `σ`-algebra `pastTailSigma X` is `P`-trivial (every tail event has measure `0`
or `1`), then any square-integrable zero-mean process satisfies `(3.1)`. -/
theorem isRegularProcess_of_trivial_pastTailSigma {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hX_L2 : ∀ k, MemLp (X k) 2 P)
    (hmean : ∫ ω, X 0 ω ∂P = 0)
    (htriv : ∀ s : Set Ω, MeasurableSet[pastTailSigma X] s → P s = 0 ∨ P s = 1) :
    IsRegularProcess X P := by
  have hm_le : pastTailSigma X ≤ mΩ := pastTailSigma_le mΩ X hX_meas
  have hconst_ae : ∀ f : Ω → ℝ, Integrable f P →
      P[f | pastTailSigma X] =ᵐ[P] fun _ ↦ ∫ ω, f ω ∂P := by
    intro f hf
    let g : Ω → ℝ := P[f | pastTailSigma X]
    have hg_sm : StronglyMeasurable[pastTailSigma X] g := stronglyMeasurable_condExp
    have hg_int : Integrable g P := integrable_condExp
    let c : ℝ := ∫ ω, g ω ∂P
    have hc_eq : c = ∫ ω, f ω ∂P := integral_condExp hm_le
    have hae_le : ∀ᵐ ω ∂P, g ω ≤ c := by
      by_contra hnot
      rw [ae_iff] at hnot
      have hpos : 0 < P {ω | ¬ g ω ≤ c} := pos_iff_ne_zero.mpr hnot
      have hm_set : MeasurableSet[pastTailSigma X] {ω | c < g ω} :=
        hg_sm.measurable measurableSet_Ioi
      have heq_set : {ω | ¬ g ω ≤ c} = {ω | c < g ω} := by ext ω; simp
      rw [heq_set] at hpos
      have hP1 : P {ω | c < g ω} = 1 :=
        (htriv _ hm_set).resolve_left hpos.ne'
      have hae_gt : ∀ᵐ ω ∂P, c < g ω := by
        rw [ae_iff, show {ω | ¬ c < g ω} = {ω | c < g ω}ᶜ by rfl,
          prob_compl_eq_one_sub (hm_le _ hm_set), hP1]
        norm_num
      have hpos_int : 0 < ∫ ω, (g ω - c) ∂P := by
        refine (integral_pos_iff_support_of_nonneg_ae
          (hae_gt.mono fun _ h ↦ sub_nonneg.mpr h.le) (hg_int.sub (integrable_const c))).mpr ?_
        have hsupp : Function.support (fun ω ↦ g ω - c) = {ω | g ω ≠ c} := by
          ext ω; simp [Function.mem_support, sub_eq_zero]
        rw [hsupp]
        refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
        have hae0 : ∀ᵐ ω ∂P, g ω = c := by rw [ae_iff]; exact h0
        obtain ⟨ω, hlt, heq⟩ := (hae_gt.and hae0).exists
        linarith
      rw [integral_sub hg_int (integrable_const c), integral_const, probReal_univ, one_smul]
        at hpos_int
      linarith
    have hae_ge : ∀ᵐ ω ∂P, c ≤ g ω := by
      by_contra hnot
      rw [ae_iff] at hnot
      have hpos : 0 < P {ω | ¬ c ≤ g ω} := pos_iff_ne_zero.mpr hnot
      have hm_set : MeasurableSet[pastTailSigma X] {ω | g ω < c} :=
        hg_sm.measurable measurableSet_Iio
      have heq_set : {ω | ¬ c ≤ g ω} = {ω | g ω < c} := by ext ω; simp
      rw [heq_set] at hpos
      have hP1 : P {ω | g ω < c} = 1 :=
        (htriv _ hm_set).resolve_left hpos.ne'
      have hae_lt : ∀ᵐ ω ∂P, g ω < c := by
        rw [ae_iff, show {ω | ¬ g ω < c} = {ω | g ω < c}ᶜ by rfl,
          prob_compl_eq_one_sub (hm_le _ hm_set), hP1]
        norm_num
      have hpos_int : 0 < ∫ ω, (c - g ω) ∂P := by
        refine (integral_pos_iff_support_of_nonneg_ae
          (hae_lt.mono fun _ h ↦ sub_nonneg.mpr h.le) ((integrable_const c).sub hg_int)).mpr ?_
        have hsupp : Function.support (fun ω ↦ c - g ω) = {ω | g ω ≠ c} := by
          ext ω; simp only [Function.mem_support, ne_eq, sub_eq_zero, Set.mem_ofPred_eq]; tauto
        rw [hsupp]
        refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
        have hae0 : ∀ᵐ ω ∂P, g ω = c := by rw [ae_iff]; exact h0
        obtain ⟨ω, hlt, heq⟩ := (hae_lt.and hae0).exists
        linarith
      rw [integral_sub (integrable_const c) hg_int, integral_const, probReal_univ, one_smul]
        at hpos_int
      linarith
    filter_upwards [hae_le, hae_ge] with ω h1 h2
    rw [← hc_eq]
    exact le_antisymm h1 h2
  refine ⟨?_, fun k ↦ hconst_ae _ ((hX_L2 0).integrable_mul (hX_L2 k))⟩
  filter_upwards [hconst_ae (X 0) ((hX_L2 0).integrable one_le_two)] with ω hω
  simpa [hmean] using hω

/-- True autocovariance sequence `γ₀(k) = E[X₀ X_k]` at lag `k : ℤ`. -/
noncomputable def autocovSeq {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (k : ℤ) : ℝ :=
  ∫ ω, X 0 ω * X k ω ∂P

theorem autocovSeq_def {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (k : ℤ) :
    autocovSeq X P k = ∫ ω, X 0 ω * X k ω ∂P :=
  rfl

/-- One-sided true autocovariance sequence `γ₀(k)` indexed by `k : ℕ`. -/
noncomputable def autocovNat {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (k : ℕ) : ℝ :=
  autocovSeq X P k

theorem autocovNat_def {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (k : ℕ) :
    autocovNat X P k = autocovSeq X P k :=
  rfl

/-- Finite-sample `n × n` autocovariance Toeplitz matrix `Γₙ = (γ₀(|i - j|))_{i,j=1}^n`. -/
noncomputable def autocovMat {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.symmToeplitz n (autocovNat X P)

theorem autocovMat_def {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (n : ℕ) :
    autocovMat X P n = Matrix.symmToeplitz n (autocovNat X P) :=
  rfl

@[simp]
theorem autocovMat_apply {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (n : ℕ) (i j : Fin n) :
    autocovMat X P n i j = autocovSeq X P ((i.1 : ℤ) - (j.1 : ℤ)).natAbs :=
  rfl

/-- Symmetry `γ₀(-k) = γ₀(k)` for two-sided strictly stationary processes. -/
theorem autocovSeq_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℤ → Ω → ℝ} (hX : IsTwoSidedStationary X P) (k : ℤ) :
    autocovSeq X P (-k) = autocovSeq X P k := by
  let f : (ℤ → ℝ) → ℝ := fun path ↦ path 0 * path (-k)
  have hf : Measurable f := (measurable_pi_apply 0).mul (measurable_pi_apply (-k))
  have hid : IdentDistrib (fun ω ↦ f (fun s ↦ X (s + k) ω))
      (fun ω ↦ f (fun s ↦ X s ω)) P P := by
    refine ⟨(hf.comp (Measurable.of_eval fun s ↦ hX.1 (s + k))).aemeasurable,
      (hf.comp hX.measurable_path).aemeasurable, ?_⟩
    have hmap1 : Measure.map (fun ω ↦ f (fun s ↦ X (s + k) ω)) P =
        Measure.map f (Measure.map (fun ω s ↦ X (s + k) ω) P) :=
      (Measure.map_map hf (Measurable.of_eval fun s ↦ hX.1 (s + k))).symm
    have hmap2 : Measure.map (fun ω ↦ f (fun s ↦ X s ω)) P =
        Measure.map f (Measure.map (fun ω s ↦ X s ω) P) :=
      (Measure.map_map hf hX.measurable_path).symm
    rw [hmap1, hmap2, hX.2 k]
  have heq : (fun ω ↦ f (fun s ↦ X (s + k) ω)) = fun ω ↦ X 0 ω * X k ω := by
    funext ω; simp [f, mul_comm]
  rw [heq] at hid
  simpa [autocovSeq, f] using hid.integral_eq.symm

/-- Spectral density `(2π)⁻¹ ∑_{k ∈ ℤ} γ(k) cos(k π x)` rescaled to `x ∈ [0, 1]`. -/
noncomputable def spectralDensityFromAutocov (γ : ℤ → ℝ) (x : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∑' k : ℤ, γ k * Real.cos (k * Real.pi * x)

private theorem tsum_int_eq_zero_add_nat (f : ℤ → ℝ) (hf : Summable f) :
    ∑' k : ℤ, f k =
      f 0 + (∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)) + ∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ)) := by
  have h1 : Summable fun n : ℕ ↦ f (n : ℤ) := hf.comp_injective Nat.cast_injective
  have h2 : Summable fun n : ℕ ↦ f (-((n : ℤ) + 1)) :=
    hf.comp_injective fun a b hab ↦ by omega
  rw [tsum_of_nat_of_neg_add_one h1 h2, h1.tsum_eq_zero_add, Int.ofNat_zero]
  congr 1

/-- Standing assumptions on the observed time series `{X_k}_{k ∈ ℤ}` and its true rescaled
spectral density `φ₀ ∈ C([0, 1], ℝ)` (`Section 3.1`). -/
structure TimeSeriesAssumptions {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (φ₀ : C(I, ℝ)) : Prop where
  stationary : IsTwoSidedStationary X P
  memLp_sq : MemLp (X 0) 2 P
  regular : IsRegularProcess X P
  summable_autocov : Summable fun k : ℤ ↦ |autocovSeq X P k|
  spectral_eq : ∀ x : I, (φ₀ x : ℝ) = spectralDensityFromAutocov (autocovSeq X P) (x : ℝ)
  pos_lower : ∃ β : ℝ, 0 < β ∧ ∀ x : I, β ≤ φ₀ x
  lip : IsLip φ₀

theorem TimeSeriesAssumptions.summable_autocovNat {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} {φ₀ : C(I, ℝ)}
    (h : TimeSeriesAssumptions X P φ₀) :
    Summable fun k : ℕ ↦ |autocovNat X P k| :=
  h.summable_autocov.comp_injective Nat.cast_injective

theorem TimeSeriesAssumptions.wienerSymbol_autocovNat {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} {φ₀ : C(I, ℝ)}
    (h : TimeSeriesAssumptions X P φ₀) (x : I) :
    Matrix.wienerSymbol (autocovNat X P) (Real.pi * (x : ℝ)) = 2 * Real.pi * φ₀ x := by
  let g : ℤ → ℝ := fun k ↦ autocovSeq X P k * Real.cos (k * Real.pi * (x : ℝ))
  have hsum_int : Summable g := by
    refine Summable.of_norm_bounded h.summable_autocov fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hsplit := tsum_int_eq_zero_add_nat g hsum_int
  have hpos_term : (fun k : ℕ ↦ g ((k + 1 : ℕ) : ℤ)) =
      fun k : ℕ ↦ autocovNat X P (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * (Real.pi * (x : ℝ))) := by
    funext k; simp only [g, autocovNat, Int.cast_natCast, mul_assoc]
  have hneg_term : (fun k : ℕ ↦ g (-((k + 1 : ℕ) : ℤ))) =
      fun k : ℕ ↦ autocovNat X P (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * (Real.pi * (x : ℝ))) := by
    funext k
    dsimp only [g]
    rw [autocovSeq_neg h.stationary]
    simp only [autocovNat, Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg, mul_assoc]
  have hsum_pos : Summable fun k : ℕ ↦
      autocovNat X P (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * (Real.pi * (x : ℝ))) :=
    Matrix.summable_wienerSymbol_term h.summable_autocovNat (Real.pi * (x : ℝ))
  have htsum_eq : (∑' k : ℤ, g k) =
      Matrix.wienerSymbol (autocovNat X P) (Real.pi * (x : ℝ)) := by
    rw [hsplit, hpos_term, hneg_term, add_assoc, ← hsum_pos.tsum_add hsum_pos,
      Matrix.wienerSymbol_def, hsum_pos.tsum_add hsum_pos]
    simp only [g, autocovNat, Int.cast_zero, zero_mul, Real.cos_zero, mul_one]
    simp only [← two_mul, Int.ofNat_zero]
  rw [h.spectral_eq x, spectralDensityFromAutocov]
  change Matrix.wienerSymbol (autocovNat X P) (Real.pi * (x : ℝ)) =
    2 * Real.pi * ((2 * Real.pi)⁻¹ * ∑' k : ℤ, g k)
  rw [htsum_eq, mul_inv_cancel_left₀ (by positivity : 2 * Real.pi ≠ 0)]

end TimeSeriesModel

/-! ### Section 3.2: Parametric Working Model and Corrected Whittle Likelihood -/

section CorrectedWhittleModel

/-- Standing assumptions on the parametric working spectral density `φ_par ∈ C([0, 1], ℝ)`
(`Section 3.2`). -/
structure WorkingModelAssumptions (φ_par : C(I, ℝ)) : Prop where
  pos_lower : ∃ β_par : ℝ, 0 < β_par ∧ ∀ x : I, β_par ≤ φ_par x
  lip : IsLip φ_par

/-- One-sided working autocovariance sequence `γ_par(k) = 2π c_k(φ_par)` (`k : ℕ`). -/
noncomputable def workingAutocovNat (φ_par : C(I, ℝ)) (k : ℕ) : ℝ :=
  2 * Real.pi * Real.cosineFourierCoeff φ_par k

/-- Parametric working autocovariance Toeplitz matrix `Γ_{n,par}` of order `n`. -/
noncomputable def workingCovMat (φ_par : C(I, ℝ)) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.symmToeplitz n (workingAutocovNat φ_par)

theorem WorkingModelAssumptions.summable_workingAutocovNat {φ_par : C(I, ℝ)}
    (h : WorkingModelAssumptions φ_par) :
    Summable fun k : ℕ ↦ |workingAutocovNat φ_par k| := by
  obtain ⟨K, hK⟩ := (isLip_iff_exists_lipschitzWith φ_par).mp h.lip
  have hs := (Real.summable_abs_cosineFourierCoeff hK).comp_injective Nat.cast_injective
  refine (hs.mul_left (2 * Real.pi)).congr fun k ↦ ?_
  simp only [Function.comp_apply, workingAutocovNat, abs_mul,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)]

theorem WorkingModelAssumptions.wienerSymbol_workingAutocovNat {φ_par : C(I, ℝ)}
    (h : WorkingModelAssumptions φ_par) (x : I) :
    Matrix.wienerSymbol (workingAutocovNat φ_par) (Real.pi * (x : ℝ)) = 2 * Real.pi * φ_par x := by
  obtain ⟨K, hK⟩ := (isLip_iff_exists_lipschitzWith φ_par).mp h.lip
  have hhas := (Real.hasSum_cosineFourierCoeff hK x.2).tsum_eq
  let g : ℤ → ℝ := fun k ↦ Real.cosineFourierCoeff φ_par k * Real.cos (k * Real.pi * (x : ℝ))
  have hsum_int : Summable g := by
    refine Summable.of_norm_bounded (Real.summable_abs_cosineFourierCoeff hK) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hsplit := tsum_int_eq_zero_add_nat g hsum_int
  have hpos_term : (fun k : ℕ ↦ g ((k + 1 : ℕ) : ℤ)) =
      fun k : ℕ ↦ Real.cosineFourierCoeff φ_par (k + 1) *
        Real.cos (((k + 1 : ℕ) : ℝ) * (Real.pi * (x : ℝ))) := by
    funext k
    simp only [g, Int.cast_natCast, mul_assoc]
    congr 1
  have hneg_term : (fun k : ℕ ↦ g (-((k + 1 : ℕ) : ℤ))) =
      fun k : ℕ ↦ Real.cosineFourierCoeff φ_par (k + 1) *
        Real.cos (((k + 1 : ℕ) : ℝ) * (Real.pi * (x : ℝ))) := by
    funext k
    dsimp only [g]
    rw [Real.cosineFourierCoeff_neg]
    simp only [Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg, mul_assoc]
    congr 1
  have hsum_pos : Summable fun k : ℕ ↦ Real.cosineFourierCoeff φ_par (k + 1) *
      Real.cos (((k + 1 : ℕ) : ℝ) * (Real.pi * (x : ℝ))) := by
    refine ((summable_nat_add_iff 1).mpr
      (hsum_int.comp_injective Nat.cast_injective)).congr fun k ↦ ?_
    dsimp only [Function.comp_apply, g]
    simp only [Int.cast_natCast, mul_assoc]
    congr 1
  rw [hpos_term, hneg_term, add_assoc, ← hsum_pos.tsum_add hsum_pos] at hsplit
  simp only [g, Int.cast_zero, zero_mul, Real.cos_zero, mul_one] at hsplit
  rw [hsum_pos.tsum_add hsum_pos] at hsplit
  rw [Matrix.wienerSymbol_def, workingAutocovNat]
  have hterm : (fun k : ℕ ↦ workingAutocovNat φ_par (k + 1) *
      Real.cos (((k + 1 : ℕ) : ℝ) * (Real.pi * (x : ℝ)))) =
      fun k : ℕ ↦ (2 * Real.pi) * (Real.cosineFourierCoeff φ_par (k + 1) *
        Real.cos (((k + 1 : ℕ) : ℝ) * (Real.pi * (x : ℝ)))) := by
    funext k; simp only [workingAutocovNat]; push_cast; ring
  rw [hterm, tsum_mul_left, ← hhas, hsplit, ← two_mul, Int.ofNat_zero]
  ring

theorem WorkingModelAssumptions.posDef_workingCovMat {φ_par : C(I, ℝ)}
    (h : WorkingModelAssumptions φ_par) (n : ℕ) :
    (workingCovMat φ_par n).PosDef := by
  obtain ⟨β_par, hβ, hlow⟩ := h.pos_lower
  refine Matrix.posDef_symmToeplitz n h.summable_workingAutocovNat
    (by positivity : 0 < 2 * Real.pi * β_par) fun θ _ ↦ ?_
  have hcos : Real.cos θ ∈ Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  let u : ℝ := Real.arccos (Real.cos θ) / Real.pi
  have hu_mem : u ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le, ?_⟩
    rw [div_le_one Real.pi_pos]
    exact Real.arccos_le_pi _
  have hpi_u : Real.pi * u = Real.arccos (Real.cos θ) := mul_div_cancel₀ _ Real.pi_pos.ne'
  have hcos_eq : Real.cos (Real.pi * u) = Real.cos θ := by
    rw [hpi_u, Real.cos_arccos hcos.1 hcos.2]
  have hws_eq : Matrix.wienerSymbol (workingAutocovNat φ_par) θ =
      Matrix.wienerSymbol (workingAutocovNat φ_par) (Real.pi * u) := by
    simp only [Matrix.wienerSymbol_def]
    congr 2
    refine tsum_congr fun k ↦ ?_
    congr 1
    have hmul : ∀ m : ℕ, Real.cos ((m : ℝ) * (Real.pi * u)) = Real.cos ((m : ℝ) * θ) := by
      intro m
      obtain ⟨z, hz | hz⟩ := Real.cos_eq_cos_iff.mp hcos_eq.symm
      · have harg : (m : ℝ) * (Real.pi * u) = (m : ℝ) * θ + ((m : ℤ) * z : ℤ) * (2 * Real.pi) := by
          rw [hz]; push_cast; ring
        rw [harg, Real.cos_add_int_mul_two_pi]
      · have harg : (m : ℝ) * (Real.pi * u) =
            -((m : ℝ) * θ) + ((m : ℤ) * z : ℤ) * (2 * Real.pi) := by
          rw [hz]; push_cast; ring
        rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]
    exact (hmul (k + 1)).symm
  rw [hws_eq, h.wienerSymbol_workingAutocovNat ⟨u, hu_mem⟩]
  exact mul_le_mul_of_nonneg_left (hlow ⟨u, hu_mem⟩) (by positivity)

/-- Frequency-grid diagonal matrix `Dₙ(ξ)` (`Section 3.2`). -/
noncomputable def freqDiagMat (n : ℕ) (ξ : ℝ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.freqGridDiag n ξ

theorem freqDiagMat_def (n : ℕ) (ξ : ℝ → ℝ) :
    freqDiagMat n ξ = Matrix.freqGridDiag n ξ :=
  rfl

/-- Nonparametric frequency-domain correction matrix
`Cₙ(φ) = Fₙ' Dₙ(√(φ_par / φ)) Fₙ = circulantOfGrid n (√(φ_par / φ))` (`Section 3.2`). -/
noncomputable def correctionMat (φ_par φ : C(I, ℝ)) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.realDFT n)ᵀ *
    freqDiagMat n (fun x ↦ Real.sqrt (φ_par (projUnit x) / φ (projUnit x))) *
    Matrix.realDFT n

theorem correctionMat_def (φ_par φ : C(I, ℝ)) (n : ℕ) :
    correctionMat φ_par φ n =
      (Matrix.realDFT n)ᵀ *
        freqDiagMat n (fun x ↦ Real.sqrt (φ_par (projUnit x) / φ (projUnit x))) *
        Matrix.realDFT n :=
  rfl

theorem correctionMat_eq_circulantOfGrid (φ_par φ : C(I, ℝ)) (n : ℕ) :
    correctionMat φ_par φ n =
      Matrix.circulantOfGrid n (fun x ↦ Real.sqrt (φ_par (projUnit x) / φ (projUnit x))) :=
  rfl

@[simp]
theorem correctionMat_transpose (φ_par φ : C(I, ℝ)) (n : ℕ) :
    (correctionMat φ_par φ n)ᵀ = correctionMat φ_par φ n :=
  Matrix.circulantOfGrid_transpose n _

theorem correctionMat_sq (φ_par φ : C(I, ℝ)) (n : ℕ)
    (hpar : ∀ x : I, 0 ≤ φ_par x) (hφ : ∀ x : I, 0 ≤ φ x) :
    (correctionMat φ_par φ n) ^ 2 =
      Matrix.circulantOfGrid n (fun x ↦ φ_par (projUnit x) / φ (projUnit x)) := by
  rw [sq, correctionMat_eq_circulantOfGrid, ← Matrix.circulantOfGrid_mul]
  refine congrArg (Matrix.circulantOfGrid n) (funext fun x ↦ ?_)
  exact Real.mul_self_sqrt (div_nonneg (hpar _) (hφ _))

theorem posDef_correctionMat (φ_par φ : C(I, ℝ)) (n : ℕ)
    (hpar : ∀ x : I, 0 < φ_par x) (hφ : ∀ x : I, 0 < φ x) :
    (correctionMat φ_par φ n).PosDef := by
  rw [correctionMat_eq_circulantOfGrid]
  exact Matrix.posDef_circulantOfGrid n _ fun x _ ↦
    Real.sqrt_pos.mpr (div_pos (hpar _) (hφ _))

/-- Corrected Whittle likelihood density `f_φ(x₁ⁿ)` (`(3.2)`). -/
noncomputable def correctedWhittleDensity (φ_par φ : C(I, ℝ)) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(n : ℝ) / 2) *
    Real.sqrt ((workingCovMat φ_par n)⁻¹ * (correctionMat φ_par φ n) ^ 2).det *
    Real.exp (-(1 / 2 : ℝ) *
      realQuadForm
        (correctionMat φ_par φ n * (workingCovMat φ_par n)⁻¹ * correctionMat φ_par φ n) x)

theorem correctedWhittleDensity_def (φ_par φ : C(I, ℝ)) (n : ℕ) (x : Fin n → ℝ) :
    correctedWhittleDensity φ_par φ n x =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) *
        Real.sqrt ((workingCovMat φ_par n)⁻¹ * (correctionMat φ_par φ n) ^ 2).det *
        Real.exp (-(1 / 2 : ℝ) *
          realQuadForm
            (correctionMat φ_par φ n * (workingCovMat φ_par n)⁻¹ * correctionMat φ_par φ n) x) :=
  rfl

/-- Proxy model `Rₙ(φ, ω) = f_φ(X₁ⁿ(ω))` on `ParamSpace m M` (`Section 3.2`, `Section 5`). -/
noncomputable def correctedWhittleProxy {Ω : Type*} (φ_par : C(I, ℝ))
    (X : ℤ → Ω → ℝ) {m M : ℝ} (n : ℕ) (φ : ParamSpace m M) (ω : Ω) : ℝ :=
  proxyModel (fun k (ψ : ParamSpace m M) y ↦ correctedWhittleDensity φ_par ψ.1 k y)
    (fun k ω' ↦ X (k : ℤ) ω') n φ ω

theorem correctedWhittleProxy_def {Ω : Type*} (φ_par : C(I, ℝ))
    (X : ℤ → Ω → ℝ) {m M : ℝ} (n : ℕ) (φ : ParamSpace m M) (ω : Ω) :
    correctedWhittleProxy φ_par X n φ ω =
      proxyModel (fun k (ψ : ParamSpace m M) y ↦ correctedWhittleDensity φ_par ψ.1 k y)
        (fun k ω' ↦ X (k : ℤ) ω') n φ ω :=
  rfl

@[simp]
theorem correctedWhittleProxy_apply {Ω : Type*} (φ_par : C(I, ℝ))
    (X : ℤ → Ω → ℝ) {m M : ℝ} (n : ℕ) (φ : ParamSpace m M) (ω : Ω) :
    correctedWhittleProxy φ_par X n φ ω =
      correctedWhittleDensity φ_par φ.1 n (fun k : Fin n ↦ X ((k.1 + 1 : ℕ) : ℤ) ω) :=
  rfl

/-- **White-noise special case (`Section 3.2`)**: when `φ_par(x) = s² > 0` is constant,
`Γ_{n,par} = 2π s² Iₙ` and `f_φ(x₁ⁿ)` reduces to the original Whittle likelihood
`(2π)^{-n/2} det(Dₙ(2π φ))^{-1/2} exp(-½ x' Fₙ' Dₙ((2π φ)⁻¹) Fₙ x)`. -/
theorem correctedWhittleDensity_whiteNoise {s : ℝ} (hs : 0 < s)
    {φ : C(I, ℝ)} (hφ : ∀ x : I, 0 < φ x) (n : ℕ) (x : Fin n → ℝ) :
    let φ_par : C(I, ℝ) := ContinuousMap.const I (s ^ 2)
    correctedWhittleDensity φ_par φ n x =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) *
        Real.sqrt (freqDiagMat n (fun t ↦ 2 * Real.pi * φ (projUnit t))).det⁻¹ *
        Real.exp (-(1 / 2 : ℝ) *
          realQuadForm ((Matrix.realDFT n)ᵀ *
            freqDiagMat n (fun t ↦ (2 * Real.pi * φ (projUnit t))⁻¹) * Matrix.realDFT n) x) := by
  intro φ_par
  have hcoeff : workingAutocovNat φ_par =
      fun k ↦ if k = 0 then 2 * Real.pi * s ^ 2 else 0 := by
    funext k
    simp only [workingAutocovNat, φ_par]
    rcases k with _ | k
    · simp [Real.cosineFourierCoeff_def, intervalIntegral.integral_const]
    · simp only [Nat.succ_ne_zero, ↓reduceIte, mul_eq_zero]
      right
      rw [Real.cosineFourierCoeff_def]
      simp only [ContinuousMap.const_apply]
      have hconst : (fun t : ℝ ↦ s ^ 2 * Real.cos (((k + 1 : ℕ) : ℤ) * Real.pi * t)) =
          fun t : ℝ ↦ s ^ 2 * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * t) := by
        funext t; push_cast; ring
      rw [hconst, intervalIntegral.integral_const_mul]
      have hint0 : ∫ t in (0 : ℝ)..1, Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * t) = 0 := by
        have hc : ((k + 1 : ℕ) : ℝ) * Real.pi ≠ 0 := by positivity
        have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun r : ℝ ↦ Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * r) /
              (((k + 1 : ℕ) : ℝ) * Real.pi))
              (Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * t)) t := fun t _ ↦ by
          have h1 : HasDerivAt (fun r : ℝ ↦ ((k + 1 : ℕ) : ℝ) * Real.pi * r)
              (((k + 1 : ℕ) : ℝ) * Real.pi) t := by
            simpa using (hasDerivAt_id t).const_mul (((k + 1 : ℕ) : ℝ) * Real.pi)
          have h2 : HasDerivAt (fun r : ℝ ↦ Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * r) /
              (((k + 1 : ℕ) : ℝ) * Real.pi))
              (Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * t) * (((k + 1 : ℕ) : ℝ) * Real.pi) /
                (((k + 1 : ℕ) : ℝ) * Real.pi)) t :=
            ((Real.hasDerivAt_sin _).comp t h1).div_const _
          rwa [mul_div_cancel_right₀ _ hc] at h2
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (Continuous.intervalIntegrable (by fun_prop) 0 1)]
        simp only [mul_one, mul_zero, Real.sin_zero, zero_div, sub_zero, div_eq_zero_iff]
        exact Or.inl (Real.sin_nat_mul_pi (k + 1))
      rw [hint0, mul_zero]
  have hGamma : workingCovMat φ_par n =
      (2 * Real.pi * s ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    simp only [workingCovMat, Matrix.symmToeplitz_apply, hcoeff, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : ((i : ℤ) - j).natAbs ≠ 0 := by
        intro h0; exact hij (Fin.ext (by omega))
      simp [hij, hne]
  have hc_pos : 2 * Real.pi * s ^ 2 ≠ 0 := by positivity
  let : Invertible (2 * Real.pi * s ^ 2) := invertibleOfNonzero hc_pos
  have hGamma_inv : (workingCovMat φ_par n)⁻¹ =
      ((2 * Real.pi * s ^ 2)⁻¹) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hGamma, Matrix.inv_smul (1 : Matrix (Fin n) (Fin n) ℝ) (2 * Real.pi * s ^ 2) (by simp),
      inv_one, invOf_eq_inv]
  have hC_sq := correctionMat_sq φ_par φ n (fun _ ↦ sq_nonneg s) (fun t ↦ (hφ t).le)
  have hdet_eq : ((workingCovMat φ_par n)⁻¹ * (correctionMat φ_par φ n) ^ 2).det =
      (freqDiagMat n (fun t ↦ 2 * Real.pi * φ (projUnit t))).det⁻¹ := by
    rw [Matrix.det_mul, hGamma_inv, Matrix.det_smul, Matrix.det_one, mul_one, hC_sq]
    have hcirc : (Matrix.circulantOfGrid n (fun t ↦ φ_par (projUnit t) / φ (projUnit t))).det =
        ∏ i : Fin n, (s ^ 2 / φ (projUnit (Matrix.freqGridNode n i))) := by
      simp [Matrix.det_circulantOfGrid, φ_par]
    have hdiag : (freqDiagMat n (fun t ↦ 2 * Real.pi * φ (projUnit t))).det =
        ∏ i : Fin n, (2 * Real.pi * φ (projUnit (Matrix.freqGridNode n i))) := by
      simp [freqDiagMat, Matrix.freqGridDiag_def, Matrix.det_diagonal]
    have hpow : (2 * Real.pi * s ^ 2)⁻¹ ^ Fintype.card (Fin n) =
        ∏ _ : Fin n, (2 * Real.pi * s ^ 2)⁻¹ := by simp
    rw [hcirc, hdiag, hpow, ← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hφi : φ (projUnit (Matrix.freqGridNode n i)) ≠ 0 := (hφ _).ne'
    field_simp [hc_pos, hφi]
  have hquad_mat : correctionMat φ_par φ n * (workingCovMat φ_par n)⁻¹ * correctionMat φ_par φ n =
      (Matrix.realDFT n)ᵀ *
        freqDiagMat n (fun t ↦ (2 * Real.pi * φ (projUnit t))⁻¹) * Matrix.realDFT n := by
    rw [hGamma_inv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← sq, hC_sq,
      Matrix.circulantOfGrid_def, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 1; congr 1
    ext i j
    simp only [freqDiagMat, Matrix.freqGridDiag_def, Matrix.smul_apply, Matrix.diagonal_apply,
      smul_eq_mul, φ_par, ContinuousMap.const_apply]
    split_ifs with hij
    · have hφi : φ (projUnit (Matrix.freqGridNode n i)) ≠ 0 := (hφ _).ne'
      field_simp [hc_pos, hφi]
    · simp
  simp only [correctedWhittleDensity, hdet_eq, hquad_mat]

end CorrectedWhittleModel

/-! ### Section 5: Verification of Assumptions 2.1, 2.2, and 2.3 -/

section RateFunctional

/-- Every element of `ParamSpace m M` is strictly positive when `0 < m`. -/
theorem paramSpace_pos {m M : ℝ} (hm : 0 < m) (φ : ParamSpace m M) (x : I) :
    0 < φ.1 x :=
  hm.trans_le (φ.2.2 x)

/-- Every element of `ParamSpace m M` is bounded above by `M` when `0 ≤ M`. -/
theorem paramSpace_le_M {m M : ℝ} (hM : 0 ≤ M) (φ : ParamSpace m M) (x : I) :
    φ.1 x ≤ M := by
  have hnorm : ‖φ.1‖ ≤ M := (norm_le_lipNorm φ.1).trans (lipNorm_le_of_elipNorm_le hM φ.2.1)
  exact (le_abs_self _).trans ((ContinuousMap.norm_coe_le_norm φ.1 x).trans hnorm)

/-- Exact log-likelihood formula (`(4.1)`). -/
theorem logCorrectedWhittle_eq {φ_par φ : C(I, ℝ)} (hpar : WorkingModelAssumptions φ_par)
    (hφ : ∀ x : I, 0 < φ x) (n : ℕ) (x : Fin n → ℝ) :
    Real.log (correctedWhittleDensity φ_par φ n x) =
      -(n : ℝ) * Real.log (2 * Real.pi) / 2 +
        (1 / 2 : ℝ) * Real.log ((workingCovMat φ_par n)⁻¹ * (correctionMat φ_par φ n) ^ 2).det -
        (1 / 2 : ℝ) * realQuadForm
          (correctionMat φ_par φ n * (workingCovMat φ_par n)⁻¹ * correctionMat φ_par φ n) x := by
  obtain ⟨β_par, hβ_par, hpar_low⟩ := hpar.pos_lower
  have hGamma_pos : 0 < (workingCovMat φ_par n).det := (hpar.posDef_workingCovMat n).det_pos
  have hC_pos : 0 < (correctionMat φ_par φ n).det :=
    (posDef_correctionMat φ_par φ n (fun t ↦ hβ_par.trans_le (hpar_low t)) hφ).det_pos
  have hdet_pos : 0 < ((workingCovMat φ_par n)⁻¹ * (correctionMat φ_par φ n) ^ 2).det := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Matrix.det_pow]
    exact mul_pos (inv_pos.mpr hGamma_pos) (pow_pos hC_pos 2)
  rw [correctedWhittleDensity,
    Real.log_mul (mul_ne_zero (Real.rpow_pos_of_pos (by positivity) _).ne'
      (Real.sqrt_pos.mpr hdet_pos).ne') (Real.exp_ne_zero _),
    Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne' (Real.sqrt_pos.mpr hdet_pos).ne',
    Real.log_rpow (by positivity), Real.log_sqrt hdet_pos.le, Real.log_exp]
  ring

/-- Limit rate functional `h(φ)` (`(4.2)`). -/
noncomputable def limitRateH (φ₀ φ : C(I, ℝ)) : ℝ :=
  Real.log (2 * Real.pi) +
    (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, Real.log (φ₀ (projUnit x))) +
    (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1,
      (φ₀ (projUnit x) / φ (projUnit x) - Real.log (φ₀ (projUnit x) / φ (projUnit x))))

theorem limitRateH_def (φ₀ φ : C(I, ℝ)) :
    limitRateH φ₀ φ =
      Real.log (2 * Real.pi) +
        (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, Real.log (φ₀ (projUnit x))) +
        (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1,
          (φ₀ (projUnit x) / φ (projUnit x) - Real.log (φ₀ (projUnit x) / φ (projUnit x)))) :=
  rfl

/-- Elementary Mean Value Theorem bound `|(u - log u) - (v - log v)| ≤ ((b + 1) / a) |u - v|`
for `0 < a ≤ u, v ≤ b` (`Section 5`). -/
theorem abs_sub_log_sub_le {a b u v : ℝ} (ha : 0 < a) (hau : a ≤ u) (hub : u ≤ b)
    (hav : a ≤ v) (hvb : v ≤ b) :
    |(u - Real.log u) - (v - Real.log v)| ≤ ((b + 1) / a) * |u - v| := by
  have hb : 0 < b := ha.trans_le (hau.trans hub)
  have hderiv : ∀ w ∈ Set.Icc a b,
      HasDerivAt (fun t : ℝ ↦ t - Real.log t) (1 - w⁻¹) w := fun w hw ↦
    (hasDerivAt_id w).sub (Real.hasDerivAt_log (ha.trans_le hw.1).ne')
  have hbound : ∀ w ∈ Set.Icc a b, ‖1 - w⁻¹‖ ≤ (b + 1) / a := fun w hw ↦ by
    rw [Real.norm_eq_abs]
    have hw_pos : 0 < w := ha.trans_le hw.1
    have hinv_le : w⁻¹ ≤ a⁻¹ := inv_anti₀ ha hw.1
    calc |1 - w⁻¹| ≤ |1| + |w⁻¹| := abs_sub _ _
      _ = 1 + w⁻¹ := by rw [abs_one, abs_of_pos (inv_pos.mpr hw_pos)]
      _ ≤ 1 + a⁻¹ := add_le_add_right hinv_le 1
      _ = (a + 1) / a := by field_simp [ha.ne']
      _ ≤ (b + 1) / a := div_le_div_of_nonneg_right (by linarith [hw.1, hw.2]) ha.le
  simpa only [Real.norm_eq_abs] using
    (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw ↦ (hderiv w hw).hasDerivWithinAt) hbound ⟨hav, hvb⟩ ⟨hau, hub⟩

/-- Lipschitz continuity of `limitRateH φ₀` on `ParamSpace m M` (`Section 5`). -/
theorem abs_limitRateH_sub_le {m M : ℝ} (hm : 0 < m)
    {φ₀ : C(I, ℝ)} (hφ₀_low : ∀ x : I, m ≤ φ₀ x) (hφ₀_up : ∀ x : I, φ₀ x ≤ M)
    (ξ ψ : ParamSpace m M) :
    |limitRateH φ₀ ξ.1 - limitRateH φ₀ ψ.1| ≤
      (((M / m + 1) * M) / ((m / M) * m ^ 2)) * dist ξ ψ := by
  have hM : 0 < M := hm.trans_le ((hφ₀_low 0).trans (hφ₀_up 0))
  have hmM : m ≤ M := (hφ₀_low 0).trans (hφ₀_up 0)
  have ha_pos : 0 < m / M := div_pos hm hM
  have hb_pos : 0 < M / m := div_pos hM hm
  have hratio_bounds : ∀ (η : ParamSpace m M) (t : ℝ),
      m / M ≤ φ₀ (projUnit t) / η.1 (projUnit t) ∧
        φ₀ (projUnit t) / η.1 (projUnit t) ≤ M / m := by
    intro η t
    have hη_low : m ≤ η.1 (projUnit t) := η.2.2 _
    have hη_up : η.1 (projUnit t) ≤ M := paramSpace_le_M hM.le η _
    have h0_low : m ≤ φ₀ (projUnit t) := hφ₀_low _
    have h0_up : φ₀ (projUnit t) ≤ M := hφ₀_up _
    exact ⟨div_le_div₀ (hm.trans_le h0_low).le h0_low (hm.trans_le hη_low) hη_up,
      div_le_div₀ hM.le h0_up hm hη_low⟩
  have hcont_int : ∀ η : ParamSpace m M,
      Continuous fun t : ℝ ↦
        φ₀ (projUnit t) / η.1 (projUnit t) - Real.log (φ₀ (projUnit t) / η.1 (projUnit t)) := by
    intro η
    have hq : Continuous fun t : ℝ ↦ φ₀ (projUnit t) / η.1 (projUnit t) :=
      (φ₀.continuous.comp continuous_projUnit).div
        (η.1.continuous.comp continuous_projUnit) fun t ↦ (paramSpace_pos hm η _).ne'
    exact hq.sub (hq.log fun t ↦ (div_pos (hm.trans_le (hφ₀_low _)) (paramSpace_pos hm η _)).ne')
  have hdiff_eq : limitRateH φ₀ ξ.1 - limitRateH φ₀ ψ.1 =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
        ((φ₀ (projUnit t) / ξ.1 (projUnit t) - Real.log (φ₀ (projUnit t) / ξ.1 (projUnit t))) -
          (φ₀ (projUnit t) / ψ.1 (projUnit t) -
            Real.log (φ₀ (projUnit t) / ψ.1 (projUnit t)))) := by
    rw [limitRateH_def, limitRateH_def,
      intervalIntegral.integral_sub ((hcont_int ξ).intervalIntegrable 0 1)
        ((hcont_int ψ).intervalIntegrable 0 1)]
    ring
  rw [hdiff_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
  let C₀ : ℝ := ((M / m + 1) * M) / ((m / M) * m ^ 2)
  have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      |(φ₀ (projUnit t) / ξ.1 (projUnit t) - Real.log (φ₀ (projUnit t) / ξ.1 (projUnit t))) -
        (φ₀ (projUnit t) / ψ.1 (projUnit t) - Real.log (φ₀ (projUnit t) / ψ.1 (projUnit t)))| ≤
        C₀ * dist ξ ψ := by
    intro t _
    obtain ⟨hξ1, hξ2⟩ := hratio_bounds ξ t
    obtain ⟨hψ1, hψ2⟩ := hratio_bounds ψ t
    have hmvt := abs_sub_log_sub_le ha_pos hξ1 hξ2 hψ1 hψ2
    have hξ_ne : ξ.1 (projUnit t) ≠ 0 := (paramSpace_pos hm ξ _).ne'
    have hψ_ne : ψ.1 (projUnit t) ≠ 0 := (paramSpace_pos hm ψ _).ne'
    have hdiff_val : |φ₀ (projUnit t) / ξ.1 (projUnit t) - φ₀ (projUnit t) / ψ.1 (projUnit t)| ≤
        (M / m ^ 2) * dist ξ ψ := by
      have heq : φ₀ (projUnit t) / ξ.1 (projUnit t) - φ₀ (projUnit t) / ψ.1 (projUnit t) =
          φ₀ (projUnit t) * (ψ.1 (projUnit t) - ξ.1 (projUnit t)) /
            (ξ.1 (projUnit t) * ψ.1 (projUnit t)) := by
        field_simp [hξ_ne, hψ_ne]
      rw [heq, abs_div, abs_mul, abs_of_pos (hm.trans_le (hφ₀_low _)),
        abs_of_pos (mul_pos (paramSpace_pos hm ξ _) (paramSpace_pos hm ψ _))]
      have hnum : φ₀ (projUnit t) * |ψ.1 (projUnit t) - ξ.1 (projUnit t)| ≤ M * dist ξ ψ := by
        refine mul_le_mul (hφ₀_up _) ?_ (abs_nonneg _) hM.le
        rw [abs_sub_comm]
        exact (ContinuousMap.dist_apply_le_dist (projUnit t) :
          dist (ξ.1 (projUnit t)) (ψ.1 (projUnit t)) ≤ dist ξ.1 ψ.1)
      have hden : m ^ 2 ≤ ξ.1 (projUnit t) * ψ.1 (projUnit t) := by
        rw [sq]; exact mul_le_mul (ξ.2.2 _) (ψ.2.2 _) hm.le (paramSpace_pos hm ξ _).le
      calc φ₀ (projUnit t) * |ψ.1 (projUnit t) - ξ.1 (projUnit t)| /
              (ξ.1 (projUnit t) * ψ.1 (projUnit t))
          ≤ (M * dist ξ ψ) / m ^ 2 :=
            div_le_div₀ (by positivity) hnum (sq_pos_of_pos hm) hden
        _ = (M / m ^ 2) * dist ξ ψ := by ring
    calc |(φ₀ (projUnit t) / ξ.1 (projUnit t) - Real.log (φ₀ (projUnit t) / ξ.1 (projUnit t))) -
            (φ₀ (projUnit t) / ψ.1 (projUnit t) - Real.log (φ₀ (projUnit t) / ψ.1 (projUnit t)))|
        ≤ ((M / m + 1) / (m / M)) *
            |φ₀ (projUnit t) / ξ.1 (projUnit t) - φ₀ (projUnit t) / ψ.1 (projUnit t)| := hmvt
      _ ≤ ((M / m + 1) / (m / M)) * ((M / m ^ 2) * dist ξ ψ) :=
          mul_le_mul_of_nonneg_left hdiff_val (by positivity)
      _ = C₀ * dist ξ ψ := by
          dsimp only [C₀]
          field_simp [hm.ne', hM.ne']
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (C := C₀ * dist ξ ψ) fun t ht ↦ by rw [Real.norm_eq_abs]; exact hpt t ht
  rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hint
  have hC₀_nn : 0 ≤ C₀ * dist ξ ψ := by
    have : 0 ≤ C₀ := by dsimp only [C₀]; positivity
    positivity
  linarith

/-- Uniform upper bound on `|limitRateH φ₀ φ|` over `ParamSpace m M` (`Section 5`). -/
theorem abs_limitRateH_le {m M : ℝ} (hm : 0 < m)
    {φ₀ : C(I, ℝ)} (hφ₀_low : ∀ x : I, m ≤ φ₀ x) (hφ₀_up : ∀ x : I, φ₀ x ≤ M)
    (φ : ParamSpace m M) :
    |limitRateH φ₀ φ.1| ≤
      Real.log (2 * Real.pi) + (1 / 2 : ℝ) * |∫ t in (0 : ℝ)..1, Real.log (φ₀ (projUnit t))| +
        (1 / 2 : ℝ) * (M / m + Real.log (M / m)) := by
  have hM : 0 < M := hm.trans_le ((hφ₀_low 0).trans (hφ₀_up 0))
  have hmM : m ≤ M := (hφ₀_low 0).trans (hφ₀_up 0)
  have hpt_bounds : ∀ t : ℝ,
      1 ≤ φ₀ (projUnit t) / φ.1 (projUnit t) - Real.log (φ₀ (projUnit t) / φ.1 (projUnit t)) ∧
        φ₀ (projUnit t) / φ.1 (projUnit t) - Real.log (φ₀ (projUnit t) / φ.1 (projUnit t)) ≤
          M / m + Real.log (M / m) := by
    intro t
    set y : ℝ := φ₀ (projUnit t) / φ.1 (projUnit t)
    have hy_low : m / M ≤ y :=
      div_le_div₀ (hm.trans_le (hφ₀_low _)).le (hφ₀_low _) (hm.trans_le (φ.2.2 _))
        (paramSpace_le_M hM.le φ _)
    have hy_up : y ≤ M / m := div_le_div₀ hM.le (hφ₀_up _) hm (φ.2.2 _)
    have hy_pos : 0 < y := div_pos (hm.trans_le (hφ₀_low _)) (paramSpace_pos hm φ _)
    have h1 : 1 ≤ y - Real.log y := by linarith [Real.log_le_sub_one_of_pos hy_pos]
    have hlog_ge : -Real.log (M / m) ≤ Real.log y := by
      have heq : -Real.log (M / m) = Real.log (m / M) := by
        rw [Real.log_div hM.ne' hm.ne', Real.log_div hm.ne' hM.ne']; ring
      rw [heq]
      exact Real.log_le_log (div_pos hm hM) hy_low
    exact ⟨h1, by linarith⟩
  have hcont : Continuous fun t : ℝ ↦
      φ₀ (projUnit t) / φ.1 (projUnit t) - Real.log (φ₀ (projUnit t) / φ.1 (projUnit t)) := by
    have hq : Continuous fun t : ℝ ↦ φ₀ (projUnit t) / φ.1 (projUnit t) :=
      (φ₀.continuous.comp continuous_projUnit).div
        (φ.1.continuous.comp continuous_projUnit) fun t ↦ (paramSpace_pos hm φ _).ne'
    exact hq.sub (hq.log fun t ↦ (div_pos (hm.trans_le (hφ₀_low _)) (paramSpace_pos hm φ _)).ne')
  have hint_pos : 1 ≤ ∫ t in (0 : ℝ)..1,
      (φ₀ (projUnit t) / φ.1 (projUnit t) - Real.log (φ₀ (projUnit t) / φ.1 (projUnit t))) := by
    have h := intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1)
      (hcont.intervalIntegrable 0 1) fun t _ ↦ (hpt_bounds t).1
    simpa using h
  have hint_up : ∫ t in (0 : ℝ)..1,
      (φ₀ (projUnit t) / φ.1 (projUnit t) - Real.log (φ₀ (projUnit t) / φ.1 (projUnit t))) ≤
      M / m + Real.log (M / m) := by
    have h := intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable 0 1)
      (intervalIntegrable_const :
        IntervalIntegrable (fun _ : ℝ ↦ M / m + Real.log (M / m)) volume 0 1)
      fun t _ ↦ (hpt_bounds t).2
    simpa using h
  rw [limitRateH_def]
  have hlog2pi : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by linarith [Real.two_le_pi])
  calc |Real.log (2 * Real.pi) +
          (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, Real.log (φ₀ (projUnit t))) +
          (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1,
            (φ₀ (projUnit t) / φ.1 (projUnit t) -
              Real.log (φ₀ (projUnit t) / φ.1 (projUnit t))))|
      ≤ |Real.log (2 * Real.pi) +
            (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, Real.log (φ₀ (projUnit t)))| +
          |(1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1,
            (φ₀ (projUnit t) / φ.1 (projUnit t) -
              Real.log (φ₀ (projUnit t) / φ.1 (projUnit t))))| := abs_add_le _ _
    _ ≤ (Real.log (2 * Real.pi) +
            (1 / 2 : ℝ) * |∫ t in (0 : ℝ)..1, Real.log (φ₀ (projUnit t))|) +
          (1 / 2 : ℝ) * (M / m + Real.log (M / m)) := by
        refine add_le_add ?_ ?_
        · calc |Real.log (2 * Real.pi) +
                  (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, Real.log (φ₀ (projUnit t)))|
              ≤ |Real.log (2 * Real.pi)| +
                  |(1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, Real.log (φ₀ (projUnit t)))| := abs_add_le _ _
            _ = Real.log (2 * Real.pi) +
                  (1 / 2 : ℝ) * |∫ t in (0 : ℝ)..1, Real.log (φ₀ (projUnit t))| := by
                rw [abs_of_nonneg hlog2pi, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
        · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2),
            abs_of_nonneg (zero_le_one.trans hint_pos)]
          exact mul_le_mul_of_nonneg_left hint_up (by positivity)

end RateFunctional

end Papers.arxiv_2103_01357
