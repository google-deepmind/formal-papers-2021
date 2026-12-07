module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Miretti, Emil Björnson, David
   Gesbert, "Team MMSE Precoding with Applications to Cell-free Massive MIMO", arXiv:2104.15027
   (v2), https://arxiv.org/abs/2104.15027. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Papers.arxiv_2104_15027.Defs
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# Dual Uplink UatF Bounds and Gaussian Mutual Information Lower Bound

Formalization of dual uplink definitions, extended-nonnegative-to-real SINR bridge and scaling
lemmas, and the Gaussian entropy/relative-entropy UatF mutual-information lower bound
(`ms.tex:468-492`) for `arXiv:2104.15027v2`.

## Main declarations

* `Papers.arxiv_2104_15027.uatfSINR`, `Papers.arxiv_2104_15027.uatfRate`,
  `Papers.arxiv_2104_15027.uatfRateRegion`, `Papers.arxiv_2104_15027.HasAllGainsL2`,
  `Papers.arxiv_2104_15027.regUatFRateRegion`,
  `Papers.arxiv_2104_15027.regHardeningRateRegion`,
  `Papers.arxiv_2104_15027.activeHardeningRateRegion`
* `Papers.arxiv_2104_15027.hardeningSINR_eq_real`, `Papers.arxiv_2104_15027.uatfSINR_eq_real`,
  `Papers.arxiv_2104_15027.hardeningSINR_mono_scale`,
  `Papers.arxiv_2104_15027.uatfSINR_mono_scale`,
  `Papers.arxiv_2104_15027.memLp_effectiveGain_of_uatfSINR_pos`
* `Papers.arxiv_2104_15027.ennreal_logb2_inv_le_mutualInfo`,
  `Papers.arxiv_2104_15027.dualUL_mse_eq_mseObjective`,
  `Papers.arxiv_2104_15027.dualUL_mutualInfo_lower_bound`
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Matrix ComplexOrder

namespace Papers.arxiv_2104_15027

/-! ### 1. Dual Uplink UatF SINR, Rates, and Regularized Rate Regions -/

section DualUplinkDefs

variable {Ω : Type*} {L N K : ℕ}

/-- Dual uplink use-and-then-forget (UatF) SINR for user `k` with UL weights `w`, normalized
per-user power `P`, and distributed combiner `t` (`ms.tex:486-488`), evaluated via
extended-nonnegative Lebesgue integrals so that any active non-`L²` effective channel gain yields
denominator `⊤` and SINR `0` rather than Bochner-integral truncation. -/
noncomputable def uatfSINR [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (w : Fin K → ℝ) (P : ℝ)
    (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) (k : Fin K) : ℝ :=
  let num : ℝ≥0∞ := ENNReal.ofReal (w k * ‖∫ ω, effectiveGain H k t ω ∂μ‖ ^ 2)
  let den : ℝ≥0∞ :=
    ENNReal.ofReal (w k) * complexVarENNReal μ (effectiveGain H k t) +
      (∑ j ∈ Finset.univ.erase k,
        ENNReal.ofReal (w j) * ∫⁻ ω, ENNReal.ofReal (‖effectiveGain H j t ω‖ ^ 2) ∂μ) +
      (ENNReal.ofReal P)⁻¹ * ∫⁻ ω, ENNReal.ofReal (precoderNormSq t ω) ∂μ
  (num / den).toReal

theorem uatfSINR_def [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (w : Fin K → ℝ) (P : ℝ)
    (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) (k : Fin K) :
    uatfSINR μ H w P t k =
      (ENNReal.ofReal (w k * ‖∫ ω, effectiveGain H k t ω ∂μ‖ ^ 2) /
        (ENNReal.ofReal (w k) * complexVarENNReal μ (effectiveGain H k t) +
          (∑ j ∈ Finset.univ.erase k,
            ENNReal.ofReal (w j) * ∫⁻ ω, ENNReal.ofReal (‖effectiveGain H j t ω‖ ^ 2) ∂μ) +
          (ENNReal.ofReal P)⁻¹ * ∫⁻ ω, ENNReal.ofReal (precoderNormSq t ω) ∂μ)).toReal := by
  rfl

/-- Dual uplink UatF achievable rate `log₂(1 + SINR_k)` (`ms.tex:485`). -/
noncomputable def uatfRate [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (w : Fin K → ℝ) (P : ℝ)
    (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + uatfSINR μ H w P t k)

theorem uatfRate_def [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (w : Fin K → ℝ) (P : ℝ)
    (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) (k : Fin K) :
    uatfRate μ H w P t k = Real.logb 2 (1 + uatfSINR μ H w P t k) := by
  rfl

/-- Dual uplink UatF achievable rate region `ℛ^{UatF}` under sum-power constraint `Psum`
(`ms.tex:500`). -/
def uatfRateRegion [MeasurableSpace Ω] {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]
    (μ : Measure Ω) (S : ∀ l, Ω → α l) (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Psum : ℝ) : Set (Fin K → ℝ) :=
  { R | (∀ k, 0 ≤ R k) ∧
    ∃ (w : Fin K → ℝ) (t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N)),
      (∀ k, IsTeamPrecoder μ S (t k)) ∧ (∀ k, 0 ≤ w k) ∧
      (∑ k, perUserPower Psum K * w k ≤ Psum) ∧
      ∀ k, R k ≤ uatfRate μ H w (perUserPower Psum K) (t k) k }

theorem uatfRateRegion_def [MeasurableSpace Ω] {α : Fin L → Type*}
    [∀ l, MeasurableSpace (α l)] (μ : Measure Ω) (S : ∀ l, Ω → α l)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (Psum : ℝ) :
    uatfRateRegion μ S H Psum =
      { R | (∀ k, 0 ≤ R k) ∧
        ∃ (w : Fin K → ℝ) (t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N)),
          (∀ k, IsTeamPrecoder μ S (t k)) ∧ (∀ k, 0 ≤ w k) ∧
          (∑ k, perUserPower Psum K * w k ≤ Psum) ∧
          ∀ k, R k ≤ uatfRate μ H w (perUserPower Psum K) (t k) k } := by
  rfl

/-- Square-integrability of all effective scalar channel gains `g_j^H t ∈ L²(μ)` for a
precoder `t` (`ms.tex:511-515`). -/
def HasAllGainsL2 [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) : Prop :=
  ∀ j, MemLp (fun ω ↦ effectiveGain H j t ω) 2 μ

theorem hasAllGainsL2_def [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) :
    HasAllGainsL2 μ H t = ∀ j, MemLp (fun ω ↦ effectiveGain H j t ω) 2 μ := by
  rfl

/-- Regularized dual uplink UatF achievable rate region requiring `HasAllGainsL2` on each
precoder. -/
def regUatFRateRegion [MeasurableSpace Ω] {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]
    (μ : Measure Ω) (S : ∀ l, Ω → α l) (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (Psum : ℝ) : Set (Fin K → ℝ) :=
  { R | (∀ k, 0 ≤ R k) ∧
    ∃ (w : Fin K → ℝ) (t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N)),
      (∀ k, IsTeamPrecoder μ S (t k)) ∧ (∀ k, HasAllGainsL2 μ H (t k)) ∧ (∀ k, 0 ≤ w k) ∧
      (∑ k, perUserPower Psum K * w k ≤ Psum) ∧
      ∀ k, R k ≤ uatfRate μ H w (perUserPower Psum K) (t k) k }

theorem regUatFRateRegion_def [MeasurableSpace Ω] {α : Fin L → Type*}
    [∀ l, MeasurableSpace (α l)] (μ : Measure Ω) (S : ∀ l, Ω → α l)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (Psum : ℝ) :
    regUatFRateRegion μ S H Psum =
      { R | (∀ k, 0 ≤ R k) ∧
        ∃ (w : Fin K → ℝ) (t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N)),
          (∀ k, IsTeamPrecoder μ S (t k)) ∧ (∀ k, HasAllGainsL2 μ H (t k)) ∧
          (∀ k, 0 ≤ w k) ∧ (∑ k, perUserPower Psum K * w k ≤ Psum) ∧
          ∀ k, R k ≤ uatfRate μ H w (perUserPower Psum K) (t k) k } := by
  rfl

/-- Regularized downlink hardening achievable rate region requiring `HasAllGainsL2` on each
precoder. -/
def regHardeningRateRegion [MeasurableSpace Ω] {α : Fin L → Type*}
    [∀ l, MeasurableSpace (α l)] (μ : Measure Ω) (S : ∀ l, Ω → α l)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (Psum : ℝ) : Set (Fin K → ℝ) :=
  { R | (∀ k, 0 ≤ R k) ∧
    ∃ (t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N)) (p : Fin K → ℝ),
      (∀ k, IsTeamPrecoder μ S (t k)) ∧ (∀ k, HasAllGainsL2 μ H (t k)) ∧ (∀ k, 0 ≤ p k) ∧
      avgTransmitPower μ t p ≤ Psum ∧ ∀ k, R k ≤ hardeningRate μ H p t k }

theorem regHardeningRateRegion_def [MeasurableSpace Ω] {α : Fin L → Type*}
    [∀ l, MeasurableSpace (α l)] (μ : Measure Ω) (S : ∀ l, Ω → α l)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (Psum : ℝ) :
    regHardeningRateRegion μ S H Psum =
      { R | (∀ k, 0 ≤ R k) ∧
        ∃ (t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N)) (p : Fin K → ℝ),
          (∀ k, IsTeamPrecoder μ S (t k)) ∧ (∀ k, HasAllGainsL2 μ H (t k)) ∧
          (∀ k, 0 ≤ p k) ∧ avgTransmitPower μ t p ≤ Psum ∧
          ∀ k, R k ≤ hardeningRate μ H p t k } := by
  rfl

/-- Active-user regularized downlink hardening achievable rate region requiring `HasAllGainsL2`
whenever `0 < p k`. -/
def activeHardeningRateRegion [MeasurableSpace Ω] {α : Fin L → Type*}
    [∀ l, MeasurableSpace (α l)] (μ : Measure Ω) (S : ∀ l, Ω → α l)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (Psum : ℝ) : Set (Fin K → ℝ) :=
  { R | (∀ k, 0 ≤ R k) ∧
    ∃ (t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N)) (p : Fin K → ℝ),
      (∀ k, IsTeamPrecoder μ S (t k)) ∧ (∀ k, 0 < p k → HasAllGainsL2 μ H (t k)) ∧
      (∀ k, 0 ≤ p k) ∧ avgTransmitPower μ t p ≤ Psum ∧
      ∀ k, R k ≤ hardeningRate μ H p t k }

theorem activeHardeningRateRegion_def [MeasurableSpace Ω] {α : Fin L → Type*}
    [∀ l, MeasurableSpace (α l)] (μ : Measure Ω) (S : ∀ l, Ω → α l)
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (Psum : ℝ) :
    activeHardeningRateRegion μ S H Psum =
      { R | (∀ k, 0 ≤ R k) ∧
        ∃ (t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N)) (p : Fin K → ℝ),
          (∀ k, IsTeamPrecoder μ S (t k)) ∧ (∀ k, 0 < p k → HasAllGainsL2 μ H (t k)) ∧
          (∀ k, 0 ≤ p k) ∧ avgTransmitPower μ t p ≤ Psum ∧
          ∀ k, R k ≤ hardeningRate μ H p t k } := by
  rfl

end DualUplinkDefs

/-! ### 2. Basic Algebraic, Integrability, and Variance Identities -/

section PointwiseAndBasic

variable {Ω : Type*} {L N K : ℕ}

theorem effectiveGain_smul (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (k : Fin K)
    (c : ℂ) (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) (ω : Ω) :
    effectiveGain H k (c • t) ω = c * effectiveGain H k t ω := by
  simp only [effectiveGain_def, Pi.smul_apply, inner_smul_right, Finset.mul_sum]

theorem precoderNormSq_smul (c : ℂ) (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) (ω : Ω) :
    precoderNormSq (c • t) ω = ‖c‖ ^ 2 * precoderNormSq t ω := by
  simp only [precoderNormSq_def, Pi.smul_apply, norm_smul, mul_pow, Finset.mul_sum]

variable [MeasurableSpace Ω]

theorem uatfSINR_nonneg (μ : Measure Ω) (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    {w : Fin K → ℝ} (_hw : ∀ j, 0 ≤ w j) {P : ℝ} (_hP : 0 ≤ P)
    (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) (k : Fin K) :
    0 ≤ uatfSINR μ H w P t k := by
  rw [uatfSINR_def]
  exact ENNReal.toReal_nonneg

theorem uatfSINR_zero_weight (μ : Measure Ω) (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    {w : Fin K → ℝ} {k : Fin K} (hk : w k = 0) (P : ℝ)
    (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) :
    uatfSINR μ H w P t k = 0 := by
  simp [uatfSINR_def, hk]

theorem uatfRate_nonneg (μ : Measure Ω) (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    {w : Fin K → ℝ} (hw : ∀ j, 0 ≤ w j) {P : ℝ} (hP : 0 ≤ P)
    (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) (k : Fin K) :
    0 ≤ uatfRate μ H w P t k := by
  rw [uatfRate_def]
  exact Real.logb_nonneg (by norm_num) (by linarith [uatfSINR_nonneg μ H hw hP t k])

theorem uatfRate_zero_weight (μ : Measure Ω) (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    {w : Fin K → ℝ} {k : Fin K} (hk : w k = 0) (P : ℝ)
    (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) :
    uatfRate μ H w P t k = 0 := by
  simp [uatfRate_def, uatfSINR_zero_weight μ H hk P t]

theorem hardeningSINR_nonneg (μ : Measure Ω) (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    {p : Fin K → ℝ} (_hp : ∀ j, 0 ≤ p j)
    (t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N)) (k : Fin K) :
    0 ≤ hardeningSINR μ H p t k := by
  rw [hardeningSINR_def]
  exact ENNReal.toReal_nonneg

theorem hardeningRate_nonneg (μ : Measure Ω) (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    {p : Fin K → ℝ} (hp : ∀ j, 0 ≤ p j)
    (t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N)) (k : Fin K) :
    0 ≤ hardeningRate μ H p t k := by
  rw [hardeningRate_def]
  exact Real.logb_nonneg (by norm_num) (by linarith [hardeningSINR_nonneg μ H hp t k])

theorem isTeamPrecoder_zero {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]
    (μ : Measure Ω) (S : ∀ l, Ω → α l) :
    IsTeamPrecoder μ S (0 : Fin L → Ω → EuclideanSpace ℂ (Fin N)) := by
  rw [isTeamPrecoder_iff]
  intro l
  rw [isLocalPrecoder_iff]
  exact ⟨stronglyMeasurable_const, MemLp.zero⟩

theorem isTeamPrecoder_smul {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]
    {μ : Measure Ω} {S : ∀ l, Ω → α l}
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)} (ht : IsTeamPrecoder μ S t) (c : ℂ) :
    IsTeamPrecoder μ S (c • t) := by
  rw [isTeamPrecoder_iff] at ht ⊢
  intro l
  have htl := isLocalPrecoder_iff.mp (ht l)
  exact isLocalPrecoder_iff.mpr ⟨htl.1.const_smul c, htl.2.const_smul c⟩

theorem hasAllGainsL2_zero (μ : Measure Ω) (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) :
    HasAllGainsL2 μ H (0 : Fin L → Ω → EuclideanSpace ℂ (Fin N)) := by
  rw [hasAllGainsL2_def]
  intro j
  have h0 : (fun ω : Ω ↦ effectiveGain H j 0 ω) = 0 := by ext ω; simp
  rw [h0]
  exact MemLp.zero

theorem hasAllGainsL2_smul {μ : Measure Ω} {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)} (ht : HasAllGainsL2 μ H t) (c : ℂ) :
    HasAllGainsL2 μ H (c • t) := by
  rw [hasAllGainsL2_def] at ht ⊢
  intro j
  simpa only [effectiveGain_smul] using (ht j).const_mul c

theorem integrable_precoderNormSq {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]
    {μ : Measure Ω} {S : ∀ l, Ω → α l} {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)}
    (ht : IsTeamPrecoder μ S t) :
    Integrable (precoderNormSq t) μ := by
  have heq : precoderNormSq t = fun ω ↦ ∑ l : Fin L, ‖t l ω‖ ^ 2 := by
    ext ω; rw [precoderNormSq_def]
  rw [heq]
  exact MeasureTheory.integrable_finsetSum Finset.univ fun l _ ↦
    (isLocalPrecoder_iff.mp (isTeamPrecoder_iff.mp ht l)).2.norm.integrable_sq

theorem integral_precoderNormSq_nonneg (μ : Measure Ω)
    (t : Fin L → Ω → EuclideanSpace ℂ (Fin N)) :
    0 ≤ ∫ ω, precoderNormSq t ω ∂μ :=
  integral_nonneg fun ω ↦ precoderNormSq_nonneg t ω

theorem integral_precoderNormSq_eq_zero_iff {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]
    {μ : Measure Ω} {S : ∀ l, Ω → α l} {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)}
    (ht : IsTeamPrecoder μ S t) :
    (∫ ω, precoderNormSq t ω ∂μ = 0) ↔ ∀ l, t l =ᵐ[μ] 0 := by
  have hint := integrable_precoderNormSq ht
  rw [integral_eq_zero_iff_of_nonneg (fun ω ↦ precoderNormSq_nonneg t ω) hint]
  constructor
  · intro h l
    filter_upwards [h] with ω hω
    have hle : ‖t l ω‖ ^ 2 ≤ precoderNormSq t ω := by
      rw [precoderNormSq_def]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖t j ω‖) (Finset.mem_univ l)
    have h0 : ‖t l ω‖ ^ 2 = 0 := le_antisymm (hle.trans hω.le) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · intro h
    have h' : ∀ᵐ ω ∂μ, ∀ l : Fin L, t l ω = 0 := ae_all_iff.mpr h
    filter_upwards [h'] with ω hω
    simp [precoderNormSq_def, hω]

theorem complexVar_add_norm_sq_integral_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℂ} (hZ : MemLp Z 2 μ) :
    complexVar μ Z + ‖∫ ω, Z ω ∂μ‖ ^ 2 = ∫ ω, ‖Z ω‖ ^ 2 ∂μ := by
  set m : ℂ := ∫ ω, Z ω ∂μ
  have hZ1 : Integrable Z μ := memLp_one_iff_integrable.mp (hZ.mono_exponent one_le_two)
  have hZ2 : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ := hZ.norm.integrable_sq
  have hcross : Integrable (fun ω ↦ 2 * (Z ω * star m).re) μ :=
    ((hZ1.mul_const (star m)).re).const_mul 2
  let f1 : Ω → ℝ := fun ω ↦ ‖Z ω‖ ^ 2
  let f2 : Ω → ℝ := fun ω ↦ 2 * (Z ω * star m).re
  let f3 : Ω → ℝ := fun _ ↦ ‖m‖ ^ 2
  have hvar : complexVar μ Z = ∫ ω, (f1 - f2 + f3) ω ∂μ := by
    rw [complexVar_def]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    have hnorm : ‖Z ω - m‖ ^ 2 = ‖Z ω‖ ^ 2 - 2 * (inner ℂ (Z ω) m).re + ‖m‖ ^ 2 := by
      simpa using norm_sub_sq (𝕜 := ℂ) (Z ω) m
    have hin : (inner ℂ (Z ω) m).re = (Z ω * star m).re := by
      rw [RCLike.inner_apply, ← Complex.conj_re (m * (starRingEnd ℂ) (Z ω))]
      simp only [map_mul, starRingEnd_apply, star_star]
      rw [mul_comm]
    change ‖Z ω - m‖ ^ 2 = f1 ω - f2 ω + f3 ω
    rw [hnorm, hin]
  have hint123 := integral_add (hZ2.sub hcross) (integrable_const (‖m‖ ^ 2))
  have hint12 := integral_sub hZ2 hcross
  have hvar' : complexVar μ Z = ∫ ω, ((f1 - f2) ω + f3 ω) ∂μ := hvar
  rw [hvar', hint123, show ∫ ω, (f1 - f2) ω ∂μ = ∫ ω, (f1 ω - f2 ω) ∂μ from rfl, hint12,
    show ∫ ω, f3 ω ∂μ = ‖m‖ ^ 2 by simp [f3, integral_const, probReal_univ],
    show ∫ ω, f2 ω ∂μ = 2 * ∫ ω, (Z ω * star m).re ∂μ from integral_const_mul 2 _,
    show (fun ω ↦ (Z ω * star m).re) = fun ω ↦ RCLike.re (Z ω * star m) from rfl,
    integral_re (hZ1.mul_const (star m)), integral_mul_const (star m) Z,
    RCLike.re_eq_complex_re]
  have hmm : (m * star m).re = ‖m‖ ^ 2 := by
    rw [show star m = starRingEnd ℂ m from rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  rw [hmm]
  change (∫ ω, ‖Z ω‖ ^ 2 ∂μ - 2 * ‖m‖ ^ 2 + ‖m‖ ^ 2) + ‖m‖ ^ 2 = ∫ ω, ‖Z ω‖ ^ 2 ∂μ
  ring

theorem avgTransmitPower_nonneg (μ : Measure Ω)
    (t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N)) {p : Fin K → ℝ}
    (hp : ∀ k, 0 ≤ p k) :
    0 ≤ avgTransmitPower μ t p := by
  rw [avgTransmitPower_def]
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (hp k) (integral_precoderNormSq_nonneg μ (t k))

theorem uatfSINR_zero_of_ae_zero {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]
    {μ : Measure Ω} {S : ∀ l, Ω → α l} {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    (w : Fin K → ℝ) (P : ℝ) {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)}
    (_ht : IsTeamPrecoder μ S t) (hzero : ∀ l, t l =ᵐ[μ] 0) (k : Fin K) :
    uatfSINR μ H w P t k = 0 := by
  have hgain : effectiveGain H k t =ᵐ[μ] 0 := by
    filter_upwards [ae_all_iff.mpr hzero] with ω hω
    simp [effectiveGain_def, hω]
  rw [uatfSINR_def, integral_congr_ae hgain]
  simp

theorem aestronglyMeasurable_effectiveGain
    {μ : Measure Ω} {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)} (ht : ∀ l, AEStronglyMeasurable (t l) μ)
    (k : Fin K) : AEStronglyMeasurable (fun ω ↦ effectiveGain H k t ω) μ := by
  have heq : (fun ω ↦ effectiveGain H k t ω) =
      fun ω ↦ ∑ l : Fin L, inner ℂ (localChannelVec H l k ω) (t l ω) := by
    ext ω; rw [effectiveGain_def]
  rw [heq]
  refine (Finset.aestronglyMeasurable_sum Finset.univ fun l _ ↦ ?_).congr
    (Eventually.of_forall fun _ ↦ Finset.sum_apply _ _ _)
  have hloc : Measurable (localChannelVec H l k) := by
    have hloceq : localChannelVec H l k = fun ω ↦ WithLp.toLp 2 (fun n ↦ star (H l ω k n)) := by
      ext ω n; simp
    rw [hloceq]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℂ)).measurable.comp
      (measurable_pi_iff.mpr fun n ↦
        Complex.continuous_conj.measurable.comp ((hH l).eval_matrix (i := k) (j := n)))
  exact hloc.aestronglyMeasurable.inner (ht l)

theorem lintegral_ofReal_sq_norm_eq_ofReal_of_memLp {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Ω} {Z : Ω → E} (hZ : MemLp Z 2 μ) :
    ∫⁻ ω, ENNReal.ofReal (‖Z ω‖ ^ 2) ∂μ = ENNReal.ofReal (∫ ω, ‖Z ω‖ ^ 2 ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal hZ.norm.integrable_sq
    (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm

theorem memLp_two_of_lintegral_ofReal_sq_norm_ne_top {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Ω} {Z : Ω → E} (hZ : AEStronglyMeasurable Z μ)
    (hfin : ∫⁻ ω, ENNReal.ofReal (‖Z ω‖ ^ 2) ∂μ ≠ ⊤) :
    MemLp Z 2 μ := by
  refine (memLp_two_iff_integrable_sq_norm hZ).mpr ⟨hZ.norm.pow 2, ?_⟩
  simpa only [HasFiniteIntegral, Real.eNorm_of_nonneg (sq_nonneg _)] using hfin.lt_top

theorem complexVarENNReal_eq_ofReal_of_memLp {μ : Measure Ω} [IsFiniteMeasure μ] {Z : Ω → ℂ}
    (hZ : MemLp Z 2 μ) :
    complexVarENNReal μ Z = ENNReal.ofReal (complexVar μ Z) := by
  rw [complexVarENNReal_def, complexVar_def]
  exact lintegral_ofReal_sq_norm_eq_ofReal_of_memLp (hZ.sub (memLp_const _))

theorem memLp_two_of_complexVarENNReal_ne_top {μ : Measure Ω} [IsFiniteMeasure μ] {Z : Ω → ℂ}
    (hZ : AEStronglyMeasurable Z μ) (hfin : complexVarENNReal μ Z ≠ ⊤) :
    MemLp Z 2 μ := by
  have hsub : MemLp (fun ω ↦ Z ω - ∫ ω', Z ω' ∂μ) 2 μ :=
    memLp_two_of_lintegral_ofReal_sq_norm_ne_top (hZ.sub aestronglyMeasurable_const)
      (by rwa [← complexVarENNReal_def])
  have hadd := hsub.add (memLp_const (∫ ω', Z ω' ∂μ))
  have heq : (fun ω ↦ Z ω - ∫ ω', Z ω' ∂μ) + (fun _ ↦ ∫ ω', Z ω' ∂μ) = Z := by
    ext ω
    simp
  rwa [heq] at hadd

theorem complexVarENNReal_eq_top_of_not_memLp {μ : Measure Ω} [IsFiniteMeasure μ] {Z : Ω → ℂ}
    (hZ : AEStronglyMeasurable Z μ) (hnot : ¬ MemLp Z 2 μ) :
    complexVarENNReal μ Z = ⊤ :=
  by_contra fun hne ↦ hnot (memLp_two_of_complexVarENNReal_ne_top hZ hne)

theorem hardeningSINR_zero_of_ae_zero {μ : Measure Ω}
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (p : Fin K → ℝ)
    {t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N)} {k : Fin K}
    (hzero : ∀ l, t k l =ᵐ[μ] 0) :
    hardeningSINR μ H p t k = 0 := by
  have hgain : effectiveGain H k (t k) =ᵐ[μ] 0 := by
    filter_upwards [ae_all_iff.mpr hzero] with ω hω
    simp [effectiveGain_def, hω]
  rw [hardeningSINR_def, integral_congr_ae hgain]
  simp

theorem hardeningSINR_zero_power (μ : Measure Ω) (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    {p : Fin K → ℝ} {k : Fin K} (hk : p k = 0)
    (t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N)) :
    hardeningSINR μ H p t k = 0 := by
  simp [hardeningSINR_def, hk]

private lemma ofReal_mul_ne_top_and_toReal {r : ℝ} (hr : 0 ≤ r) {a : ℝ≥0∞}
    (ha : 0 < r → a ≠ ⊤) :
    ENNReal.ofReal r * a ≠ ⊤ ∧ (ENNReal.ofReal r * a).toReal = r * a.toReal := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp
  · exact ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ha hpos), by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr]⟩

theorem hardeningSINR_eq_real_of_ne_top {μ : Measure Ω}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} {p : Fin K → ℝ}
    {t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N)} {k : Fin K}
    (hp : ∀ j, 0 ≤ p j)
    (hk : 0 < p k → complexVarENNReal μ (effectiveGain H k (t k)) ≠ ⊤)
    (hj : ∀ j ∈ Finset.univ.erase k, 0 < p j →
      ∫⁻ ω, ENNReal.ofReal (‖effectiveGain H k (t j) ω‖ ^ 2) ∂μ ≠ ⊤) :
    hardeningSINR μ H p t k =
      (p k * ‖∫ ω, effectiveGain H k (t k) ω ∂μ‖ ^ 2) /
        (p k * (complexVarENNReal μ (effectiveGain H k (t k))).toReal +
          (∑ j ∈ Finset.univ.erase k,
            p j * (∫⁻ ω, ENNReal.ofReal (‖effectiveGain H k (t j) ω‖ ^ 2) ∂μ).toReal) + 1) := by
  have ht1 := ofReal_mul_ne_top_and_toReal (hp k) hk
  have ht2 : ∀ j ∈ Finset.univ.erase k,
      ENNReal.ofReal (p j) * ∫⁻ ω, ENNReal.ofReal (‖effectiveGain H k (t j) ω‖ ^ 2) ∂μ ≠ ⊤ ∧
        (ENNReal.ofReal (p j) *
          ∫⁻ ω, ENNReal.ofReal (‖effectiveGain H k (t j) ω‖ ^ 2) ∂μ).toReal =
        p j * (∫⁻ ω, ENNReal.ofReal (‖effectiveGain H k (t j) ω‖ ^ 2) ∂μ).toReal :=
    fun j hjmem ↦ ofReal_mul_ne_top_and_toReal (hp j) (hj j hjmem)
  have hsum_ne : (∑ j ∈ Finset.univ.erase k,
      ENNReal.ofReal (p j) * ∫⁻ ω, ENNReal.ofReal (‖effectiveGain H k (t j) ω‖ ^ 2) ∂μ) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun j hjmem ↦ (ht2 j hjmem).1
  rw [hardeningSINR_def, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (mul_nonneg (hp k) (sq_nonneg _)),
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ht1.1, hsum_ne⟩) ENNReal.one_ne_top,
    ENNReal.toReal_add ht1.1 hsum_ne, ht1.2,
    ENNReal.toReal_sum (fun j hjmem ↦ (ht2 j hjmem).1), ENNReal.toReal_one]
  congr 3
  exact Finset.sum_congr rfl fun j hjmem ↦ (ht2 j hjmem).2

theorem hardeningSINR_eq_real_of_pos {μ : Measure Ω}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} {p : Fin K → ℝ}
    {t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N)} {k : Fin K}
    (hp : ∀ j, 0 ≤ p j) (hpos : 0 < hardeningSINR μ H p t k) :
    0 < p k ∧ complexVarENNReal μ (effectiveGain H k (t k)) ≠ ⊤ ∧
      (∀ j ∈ Finset.univ.erase k, 0 < p j →
        ∫⁻ ω, ENNReal.ofReal (‖effectiveGain H k (t j) ω‖ ^ 2) ∂μ ≠ ⊤) ∧
      hardeningSINR μ H p t k =
        (p k * ‖∫ ω, effectiveGain H k (t k) ω ∂μ‖ ^ 2) /
          (p k * (complexVarENNReal μ (effectiveGain H k (t k))).toReal +
            (∑ j ∈ Finset.univ.erase k,
              p j * (∫⁻ ω, ENNReal.ofReal (‖effectiveGain H k (t j) ω‖ ^ 2) ∂μ).toReal) +
            1) := by
  have hpk : 0 < p k := lt_of_le_of_ne (hp k) fun h0 ↦
    hpos.ne' (hardeningSINR_zero_power μ H h0.symm t)
  have hden_ne :
      ENNReal.ofReal (p k) * complexVarENNReal μ (effectiveGain H k (t k)) +
        (∑ j ∈ Finset.univ.erase k,
          ENNReal.ofReal (p j) * ∫⁻ ω, ENNReal.ofReal (‖effectiveGain H k (t j) ω‖ ^ 2) ∂μ) +
        1 ≠ ⊤ := by
    intro htop
    rw [hardeningSINR_def, htop, ENNReal.div_top, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  have h12 := (ENNReal.add_ne_top.mp (ENNReal.add_ne_top.mp hden_ne).1)
  have hvar : complexVarENNReal μ (effectiveGain H k (t k)) ≠ ⊤ := by
    intro htop
    exact h12.1 (by rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpk).ne'])
  have hj : ∀ j ∈ Finset.univ.erase k, 0 < p j →
      ∫⁻ ω, ENNReal.ofReal (‖effectiveGain H k (t j) ω‖ ^ 2) ∂μ ≠ ⊤ := by
    intro j hjmem hpj htop
    have hterm := ENNReal.sum_ne_top.mp h12.2 j hjmem
    exact hterm (by rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpj).ne'])
  exact ⟨hpk, hvar, hj, hardeningSINR_eq_real_of_ne_top hp (fun _ ↦ hvar) hj⟩

theorem hardeningSINR_eq_real {μ : Measure Ω} [IsFiniteMeasure μ]
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} {p : Fin K → ℝ}
    {t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N)} {k : Fin K}
    (hp : ∀ j, 0 ≤ p j)
    (hk : 0 < p k → MemLp (fun ω ↦ effectiveGain H k (t k) ω) 2 μ)
    (hj : ∀ j ∈ Finset.univ.erase k, 0 < p j → MemLp (fun ω ↦ effectiveGain H k (t j) ω) 2 μ) :
    hardeningSINR μ H p t k =
      (p k * ‖∫ ω, effectiveGain H k (t k) ω ∂μ‖ ^ 2) /
        (p k * complexVar μ (effectiveGain H k (t k)) +
          (∑ j ∈ Finset.univ.erase k, p j * ∫ ω, ‖effectiveGain H k (t j) ω‖ ^ 2 ∂μ) + 1) := by
  have hk_ne : 0 < p k → complexVarENNReal μ (effectiveGain H k (t k)) ≠ ⊤ := fun hpk ↦ by
    rw [complexVarENNReal_eq_ofReal_of_memLp (hk hpk)]
    exact ENNReal.ofReal_ne_top
  have hj_ne : ∀ j ∈ Finset.univ.erase k, 0 < p j →
      ∫⁻ ω, ENNReal.ofReal (‖effectiveGain H k (t j) ω‖ ^ 2) ∂μ ≠ ⊤ := fun j hjmem hpj ↦ by
    rw [lintegral_ofReal_sq_norm_eq_ofReal_of_memLp (hj j hjmem hpj)]
    exact ENNReal.ofReal_ne_top
  rw [hardeningSINR_eq_real_of_ne_top hp hk_ne hj_ne]
  have h1 : p k * (complexVarENNReal μ (effectiveGain H k (t k))).toReal =
      p k * complexVar μ (effectiveGain H k (t k)) := by
    rcases eq_or_lt_of_le (hp k) with h0 | hpk
    · simp [← h0]
    · rw [complexVarENNReal_eq_ofReal_of_memLp (hk hpk),
        ENNReal.toReal_ofReal (complexVar_nonneg _ _)]
  have h2 :
      (∑ j ∈ Finset.univ.erase k,
        p j * (∫⁻ ω, ENNReal.ofReal (‖effectiveGain H k (t j) ω‖ ^ 2) ∂μ).toReal) =
      ∑ j ∈ Finset.univ.erase k, p j * ∫ ω, ‖effectiveGain H k (t j) ω‖ ^ 2 ∂μ := by
    refine Finset.sum_congr rfl fun j hjmem ↦ ?_
    rcases eq_or_lt_of_le (hp j) with h0 | hpj
    · simp [← h0]
    · rw [lintegral_ofReal_sq_norm_eq_ofReal_of_memLp (hj j hjmem hpj),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
  rw [h1, h2]

theorem hardeningSINR_mono_scale (μ : Measure Ω) (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    {p : Fin K → ℝ} (_hp : ∀ j, 0 ≤ p j) {lam : ℝ} (hlam : 1 ≤ lam)
    (t : Fin K → Fin L → Ω → EuclideanSpace ℂ (Fin N)) (k : Fin K) :
    hardeningSINR μ H p t k ≤ hardeningSINR μ H (fun j ↦ lam * p j) t k := by
  have hlam_pos : 0 < lam := by linarith
  have hc_ne0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.mpr hlam_pos).ne'
  have hc_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal lam := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hlam
  rw [hardeningSINR_def, hardeningSINR_def]
  set num : ℝ≥0∞ := ENNReal.ofReal (p k * ‖∫ ω, effectiveGain H k (t k) ω ∂μ‖ ^ 2)
  set A : ℝ≥0∞ :=
    ENNReal.ofReal (p k) * complexVarENNReal μ (effectiveGain H k (t k)) +
      ∑ j ∈ Finset.univ.erase k,
        ENNReal.ofReal (p j) * ∫⁻ ω, ENNReal.ofReal (‖effectiveGain H k (t j) ω‖ ^ 2) ∂μ
  have hnum : ENNReal.ofReal (lam * p k * ‖∫ ω, effectiveGain H k (t k) ω ∂μ‖ ^ 2) =
      ENNReal.ofReal lam * num := by
    rw [mul_assoc, ENNReal.ofReal_mul hlam_pos.le]
  have hA :
      ENNReal.ofReal (lam * p k) * complexVarENNReal μ (effectiveGain H k (t k)) +
        (∑ j ∈ Finset.univ.erase k,
          ENNReal.ofReal (lam * p j) * ∫⁻ ω, ENNReal.ofReal (‖effectiveGain H k (t j) ω‖ ^ 2) ∂μ) =
      ENNReal.ofReal lam * A := by
    simp_rw [ENNReal.ofReal_mul hlam_pos.le, mul_assoc]
    rw [← Finset.mul_sum, ← mul_add]
  have hden_ne0 : ENNReal.ofReal lam * A + 1 ≠ 0 := by simp
  have hfin : ENNReal.ofReal lam * num / (ENNReal.ofReal lam * A + 1) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hden_ne0
  rw [hnum, hA]
  refine ENNReal.toReal_mono hfin ?_
  calc num / (A + 1)
      = (ENNReal.ofReal lam * num) / (ENNReal.ofReal lam * (A + 1)) :=
        (ENNReal.mul_div_mul_left num (A + 1) hc_ne0 ENNReal.ofReal_ne_top).symm
    _ ≤ (ENNReal.ofReal lam * num) / (ENNReal.ofReal lam * A + 1) := by
        refine ENNReal.div_le_div_left ?_ _
        calc ENNReal.ofReal lam * A + 1
            ≤ ENNReal.ofReal lam * A + ENNReal.ofReal lam * 1 := by
              rw [mul_one]
              exact add_le_add_right hc_ge1 _
          _ = ENNReal.ofReal lam * (A + 1) := (mul_add _ _ _).symm

private lemma lintegral_precoderNormSq_eq_ofReal {α : Fin L → Type*}
    [∀ l, MeasurableSpace (α l)] {μ : Measure Ω} {S : ∀ l, Ω → α l}
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)} (ht : IsTeamPrecoder μ S t) :
    ∫⁻ ω, ENNReal.ofReal (precoderNormSq t ω) ∂μ =
      ENNReal.ofReal (∫ ω, precoderNormSq t ω ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_precoderNormSq ht)
    (Eventually.of_forall fun ω ↦ precoderNormSq_nonneg t ω)).symm

theorem uatfSINR_eq_real_of_ne_top {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]
    {μ : Measure Ω} {S : ∀ l, Ω → α l} {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    {w : Fin K → ℝ} {P : ℝ} {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)} {k : Fin K}
    (hw : ∀ j, 0 ≤ w j) (hP : 0 < P) (ht : IsTeamPrecoder μ S t)
    (hk : 0 < w k → complexVarENNReal μ (effectiveGain H k t) ≠ ⊤)
    (hj : ∀ j ∈ Finset.univ.erase k, 0 < w j →
      ∫⁻ ω, ENNReal.ofReal (‖effectiveGain H j t ω‖ ^ 2) ∂μ ≠ ⊤) :
    uatfSINR μ H w P t k =
      (w k * ‖∫ ω, effectiveGain H k t ω ∂μ‖ ^ 2) /
        (w k * (complexVarENNReal μ (effectiveGain H k t)).toReal +
          (∑ j ∈ Finset.univ.erase k,
            w j * (∫⁻ ω, ENNReal.ofReal (‖effectiveGain H j t ω‖ ^ 2) ∂μ).toReal) +
          P⁻¹ * ∫ ω, precoderNormSq t ω ∂μ) := by
  have ht1 := ofReal_mul_ne_top_and_toReal (hw k) hk
  have ht2 : ∀ j ∈ Finset.univ.erase k,
      ENNReal.ofReal (w j) * ∫⁻ ω, ENNReal.ofReal (‖effectiveGain H j t ω‖ ^ 2) ∂μ ≠ ⊤ ∧
        (ENNReal.ofReal (w j) *
          ∫⁻ ω, ENNReal.ofReal (‖effectiveGain H j t ω‖ ^ 2) ∂μ).toReal =
        w j * (∫⁻ ω, ENNReal.ofReal (‖effectiveGain H j t ω‖ ^ 2) ∂μ).toReal :=
    fun j hjmem ↦ ofReal_mul_ne_top_and_toReal (hw j) (hj j hjmem)
  have hsum_ne : (∑ j ∈ Finset.univ.erase k,
      ENNReal.ofReal (w j) * ∫⁻ ω, ENNReal.ofReal (‖effectiveGain H j t ω‖ ^ 2) ∂μ) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun j hjmem ↦ (ht2 j hjmem).1
  have ht3_eq : (ENNReal.ofReal P)⁻¹ * ∫⁻ ω, ENNReal.ofReal (precoderNormSq t ω) ∂μ =
      ENNReal.ofReal (P⁻¹ * ∫ ω, precoderNormSq t ω ∂μ) := by
    rw [lintegral_precoderNormSq_eq_ofReal ht, ← ENNReal.ofReal_inv_of_pos hP,
      ENNReal.ofReal_mul (inv_nonneg.mpr hP.le)]
  rw [uatfSINR_def, ht3_eq, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (mul_nonneg (hw k) (sq_nonneg _)),
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ht1.1, hsum_ne⟩) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add ht1.1 hsum_ne, ht1.2,
    ENNReal.toReal_sum (fun j hjmem ↦ (ht2 j hjmem).1),
    ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hP.le)
      (integral_precoderNormSq_nonneg μ t))]
  congr 3
  exact Finset.sum_congr rfl fun j hjmem ↦ (ht2 j hjmem).2

theorem uatfSINR_eq_real_of_pos {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]
    {μ : Measure Ω} {S : ∀ l, Ω → α l} {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    {w : Fin K → ℝ} {P : ℝ} {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)} {k : Fin K}
    (hw : ∀ j, 0 ≤ w j) (hP : 0 < P) (ht : IsTeamPrecoder μ S t)
    (hpos : 0 < uatfSINR μ H w P t k) :
    0 < w k ∧ 0 < ∫ ω, precoderNormSq t ω ∂μ ∧
      complexVarENNReal μ (effectiveGain H k t) ≠ ⊤ ∧
      (∀ j ∈ Finset.univ.erase k, 0 < w j →
        ∫⁻ ω, ENNReal.ofReal (‖effectiveGain H j t ω‖ ^ 2) ∂μ ≠ ⊤) ∧
      uatfSINR μ H w P t k =
        (w k * ‖∫ ω, effectiveGain H k t ω ∂μ‖ ^ 2) /
          (w k * (complexVarENNReal μ (effectiveGain H k t)).toReal +
            (∑ j ∈ Finset.univ.erase k,
              w j * (∫⁻ ω, ENNReal.ofReal (‖effectiveGain H j t ω‖ ^ 2) ∂μ).toReal) +
            P⁻¹ * ∫ ω, precoderNormSq t ω ∂μ) := by
  have hwk : 0 < w k := lt_of_le_of_ne (hw k) fun h0 ↦
    hpos.ne' (uatfSINR_zero_weight μ H h0.symm P t)
  have ht_pos : 0 < ∫ ω, precoderNormSq t ω ∂μ :=
    lt_of_le_of_ne (integral_precoderNormSq_nonneg μ t) fun h0 ↦
      hpos.ne' (uatfSINR_zero_of_ae_zero w P ht
        ((integral_precoderNormSq_eq_zero_iff ht).mp h0.symm) k)
  have hden_ne :
      ENNReal.ofReal (w k) * complexVarENNReal μ (effectiveGain H k t) +
        (∑ j ∈ Finset.univ.erase k,
          ENNReal.ofReal (w j) * ∫⁻ ω, ENNReal.ofReal (‖effectiveGain H j t ω‖ ^ 2) ∂μ) +
        (ENNReal.ofReal P)⁻¹ * ∫⁻ ω, ENNReal.ofReal (precoderNormSq t ω) ∂μ ≠ ⊤ := by
    intro htop
    rw [uatfSINR_def, htop, ENNReal.div_top, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  have h12 := ENNReal.add_ne_top.mp (ENNReal.add_ne_top.mp hden_ne).1
  have hvar : complexVarENNReal μ (effectiveGain H k t) ≠ ⊤ := by
    intro htop
    exact h12.1 (by rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hwk).ne'])
  have hj : ∀ j ∈ Finset.univ.erase k, 0 < w j →
      ∫⁻ ω, ENNReal.ofReal (‖effectiveGain H j t ω‖ ^ 2) ∂μ ≠ ⊤ := by
    intro j hjmem hwj htop
    have hterm := ENNReal.sum_ne_top.mp h12.2 j hjmem
    exact hterm (by rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hwj).ne'])
  exact ⟨hwk, ht_pos, hvar, hj, uatfSINR_eq_real_of_ne_top hw hP ht (fun _ ↦ hvar) hj⟩

theorem uatfSINR_eq_real {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]
    {μ : Measure Ω} [IsFiniteMeasure μ] {S : ∀ l, Ω → α l}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} {w : Fin K → ℝ} {P : ℝ}
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)}
    (hw : ∀ j, 0 ≤ w j) (hP : 0 < P) (ht : IsTeamPrecoder μ S t)
    (hg : ∀ j, 0 < w j → MemLp (fun ω ↦ effectiveGain H j t ω) 2 μ) (k : Fin K) :
    uatfSINR μ H w P t k =
      (w k * ‖∫ ω, effectiveGain H k t ω ∂μ‖ ^ 2) /
        (w k * complexVar μ (effectiveGain H k t) +
          (∑ j ∈ Finset.univ.erase k, w j * ∫ ω, ‖effectiveGain H j t ω‖ ^ 2 ∂μ) +
          P⁻¹ * ∫ ω, precoderNormSq t ω ∂μ) := by
  have hk_ne : 0 < w k → complexVarENNReal μ (effectiveGain H k t) ≠ ⊤ := fun hwk ↦ by
    rw [complexVarENNReal_eq_ofReal_of_memLp (hg k hwk)]
    exact ENNReal.ofReal_ne_top
  have hj_ne : ∀ j ∈ Finset.univ.erase k, 0 < w j →
      ∫⁻ ω, ENNReal.ofReal (‖effectiveGain H j t ω‖ ^ 2) ∂μ ≠ ⊤ := fun j _ hwj ↦ by
    rw [lintegral_ofReal_sq_norm_eq_ofReal_of_memLp (hg j hwj)]
    exact ENNReal.ofReal_ne_top
  rw [uatfSINR_eq_real_of_ne_top hw hP ht hk_ne hj_ne]
  have h1 : w k * (complexVarENNReal μ (effectiveGain H k t)).toReal =
      w k * complexVar μ (effectiveGain H k t) := by
    rcases eq_or_lt_of_le (hw k) with h0 | hwk
    · simp [← h0]
    · rw [complexVarENNReal_eq_ofReal_of_memLp (hg k hwk),
        ENNReal.toReal_ofReal (complexVar_nonneg _ _)]
  have h2 :
      (∑ j ∈ Finset.univ.erase k,
        w j * (∫⁻ ω, ENNReal.ofReal (‖effectiveGain H j t ω‖ ^ 2) ∂μ).toReal) =
      ∑ j ∈ Finset.univ.erase k, w j * ∫ ω, ‖effectiveGain H j t ω‖ ^ 2 ∂μ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases eq_or_lt_of_le (hw j) with h0 | hwj
    · simp [← h0]
    · rw [lintegral_ofReal_sq_norm_eq_ofReal_of_memLp (hg j hwj),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
  rw [h1, h2]

theorem uatfSINR_eq_real_max {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]
    {μ : Measure Ω} [IsFiniteMeasure μ] {S : ∀ l, Ω → α l}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (w : Fin K → ℝ) {P : ℝ}
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)}
    (hP : 0 < P) (ht : IsTeamPrecoder μ S t) (hg : HasAllGainsL2 μ H t) (k : Fin K) :
    uatfSINR μ H w P t k =
      (max (w k) 0 * ‖∫ ω, effectiveGain H k t ω ∂μ‖ ^ 2) /
        (max (w k) 0 * complexVar μ (effectiveGain H k t) +
          (∑ j ∈ Finset.univ.erase k, max (w j) 0 * ∫ ω, ‖effectiveGain H j t ω‖ ^ 2 ∂μ) +
          P⁻¹ * ∫ ω, precoderNormSq t ω ∂μ) := by
  have heq : uatfSINR μ H w P t k = uatfSINR μ H (fun j ↦ max (w j) 0) P t k := by
    have hofReal : ∀ r : ℝ, ENNReal.ofReal r = ENNReal.ofReal (max r 0) := fun r ↦ by
      rcases le_total r 0 with hr | hr
      · rw [max_eq_right hr, ENNReal.ofReal_of_nonpos hr, ENNReal.ofReal_zero]
      · rw [max_eq_left hr]
    have hnum : ENNReal.ofReal (w k * ‖∫ ω, effectiveGain H k t ω ∂μ‖ ^ 2) =
        ENNReal.ofReal (max (w k) 0 * ‖∫ ω, effectiveGain H k t ω ∂μ‖ ^ 2) := by
      rcases le_total (w k) 0 with hr | hr
      · rw [max_eq_right hr, zero_mul, ENNReal.ofReal_zero,
          ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hr (sq_nonneg _))]
      · rw [max_eq_left hr]
    rw [uatfSINR_def, uatfSINR_def, hnum]
    simp_rw [← hofReal]
  rw [heq]
  exact uatfSINR_eq_real (fun j ↦ le_max_right (w j) 0) hP ht (fun j _ ↦ hg j) k

theorem memLp_effectiveGain_of_uatfSINR_pos {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]
    {μ : Measure Ω} [IsFiniteMeasure μ] {S : ∀ l, Ω → α l}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} {w : Fin K → ℝ} {P : ℝ}
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)} {k : Fin K}
    (hH : ∀ l, Measurable (H l)) (hw : ∀ j, 0 ≤ w j) (hP : 0 < P)
    (ht : IsTeamPrecoder μ S t) (hpos : 0 < uatfSINR μ H w P t k) :
    ∀ j, 0 < w j → MemLp (fun ω ↦ effectiveGain H j t ω) 2 μ := by
  obtain ⟨_, _, hvar, hj, _⟩ := uatfSINR_eq_real_of_pos hw hP ht hpos
  have ht_meas : ∀ l, AEStronglyMeasurable (t l) μ := fun l ↦
    (isLocalPrecoder_iff.mp (isTeamPrecoder_iff.mp ht l)).2.aestronglyMeasurable
  intro j hwj
  have hmeas := aestronglyMeasurable_effectiveGain hH ht_meas j
  by_cases hjk : j = k
  · subst hjk
    exact memLp_two_of_complexVarENNReal_ne_top hmeas hvar
  · exact memLp_two_of_lintegral_ofReal_sq_norm_ne_top hmeas
      (hj j (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩) hwj)

theorem uatfSINR_eq_zero_of_nonpos {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]
    {μ : Measure Ω} {S : ∀ l, Ω → α l} (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    (w : Fin K → ℝ) {P : ℝ} {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)}
    (hP : P ≤ 0) (ht : IsTeamPrecoder μ S t) (k : Fin K) :
    uatfSINR μ H w P t k = 0 := by
  rcases eq_or_lt_of_le (integral_precoderNormSq_nonneg μ t) with h0 | hpos
  · exact uatfSINR_zero_of_ae_zero w P ht ((integral_precoderNormSq_eq_zero_iff ht).mp h0.symm) k
  · rw [uatfSINR_def, lintegral_precoderNormSq_eq_ofReal ht, ENNReal.ofReal_of_nonpos hP,
      ENNReal.inv_zero, ENNReal.top_mul (ENNReal.ofReal_pos.mpr hpos).ne', add_top,
      ENNReal.div_top, ENNReal.toReal_zero]

theorem uatfSINR_mono_scale {α : Fin L → Type*} [∀ l, MeasurableSpace (α l)]
    {μ : Measure Ω} {S : ∀ l, Ω → α l} (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ)
    {w : Fin K → ℝ} (_hw : ∀ j, 0 ≤ w j) {P : ℝ} (hP : 0 < P)
    {c : ℝ} (hc : 1 ≤ c) {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)}
    (ht : IsTeamPrecoder μ S t) (k : Fin K) :
    uatfSINR μ H w P t k ≤ uatfSINR μ H (fun j ↦ c * w j) P t k := by
  rcases eq_or_lt_of_le (integral_precoderNormSq_nonneg μ t) with h0 | ht_pos
  · have hz := (integral_precoderNormSq_eq_zero_iff ht).mp h0.symm
    rw [uatfSINR_zero_of_ae_zero w P ht hz k,
      uatfSINR_zero_of_ae_zero (fun j ↦ c * w j) P ht hz k]
  · have hc_pos : 0 < c := by linarith
    have hc_ne0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
    have hc_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal c := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hc
    rw [uatfSINR_def, uatfSINR_def]
    set num : ℝ≥0∞ := ENNReal.ofReal (w k * ‖∫ ω, effectiveGain H k t ω ∂μ‖ ^ 2)
    set A : ℝ≥0∞ :=
      ENNReal.ofReal (w k) * complexVarENNReal μ (effectiveGain H k t) +
        ∑ j ∈ Finset.univ.erase k,
          ENNReal.ofReal (w j) * ∫⁻ ω, ENNReal.ofReal (‖effectiveGain H j t ω‖ ^ 2) ∂μ
    set B : ℝ≥0∞ := (ENNReal.ofReal P)⁻¹ * ∫⁻ ω, ENNReal.ofReal (precoderNormSq t ω) ∂μ
    have hB_ne0 : B ≠ 0 := by
      have hB_eq : B = ENNReal.ofReal (P⁻¹ * ∫ ω, precoderNormSq t ω ∂μ) := by
        dsimp only [B]
        rw [lintegral_precoderNormSq_eq_ofReal ht, ← ENNReal.ofReal_inv_of_pos hP,
          ENNReal.ofReal_mul (inv_nonneg.mpr hP.le)]
      rw [hB_eq]
      exact (ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr hP) ht_pos)).ne'
    have hnum : ENNReal.ofReal (c * w k * ‖∫ ω, effectiveGain H k t ω ∂μ‖ ^ 2) =
        ENNReal.ofReal c * num := by
      rw [mul_assoc, ENNReal.ofReal_mul hc_pos.le]
    have hA :
        ENNReal.ofReal (c * w k) * complexVarENNReal μ (effectiveGain H k t) +
          (∑ j ∈ Finset.univ.erase k,
            ENNReal.ofReal (c * w j) * ∫⁻ ω, ENNReal.ofReal (‖effectiveGain H j t ω‖ ^ 2) ∂μ) =
        ENNReal.ofReal c * A := by
      simp_rw [ENNReal.ofReal_mul hc_pos.le, mul_assoc]
      rw [← Finset.mul_sum, ← mul_add]
    have hden_ne0 : ENNReal.ofReal c * A + B ≠ 0 :=
      fun h ↦ hB_ne0 (add_eq_zero.mp h).2
    have hfin : ENNReal.ofReal c * num / (ENNReal.ofReal c * A + B) ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hden_ne0
    rw [hnum, hA]
    refine ENNReal.toReal_mono hfin ?_
    calc num / (A + B)
        = (ENNReal.ofReal c * num) / (ENNReal.ofReal c * (A + B)) :=
          (ENNReal.mul_div_mul_left num (A + B) hc_ne0 ENNReal.ofReal_ne_top).symm
      _ ≤ (ENNReal.ofReal c * num) / (ENNReal.ofReal c * A + B) := by
          refine ENNReal.div_le_div_left ?_ _
          calc ENNReal.ofReal c * A + B
              ≤ ENNReal.ofReal c * A + ENNReal.ofReal c * B :=
                add_le_add_right (le_mul_of_one_le_left' hc_ge1) _
            _ = ENNReal.ofReal c * (A + B) := (mul_add _ _ _).symm

end PointwiseAndBasic

/-! ### 3. Gaussian Dual Uplink Entropy Inequality and MSE-to-SINR Equivalence -/

section GaussianMutualInfo

/-- Scalar standard proper complex Gaussian probability measure `CN(0, 1)` on `ℂ`. -/
noncomputable def scalarProperComplexGaussian : Measure ℂ :=
  (TauCeti.Probability.properComplexGaussianMeasure
    (0 : Fin 1 → ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ)).map (fun z : Fin 1 → ℂ ↦ z 0)

theorem scalarProperComplexGaussian_def :
    scalarProperComplexGaussian =
      (TauCeti.Probability.properComplexGaussianMeasure
        (0 : Fin 1 → ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ)).map (fun z : Fin 1 → ℂ ↦ z 0) := by
  rfl

scoped instance instIsProbabilityMeasureScalarProperComplexGaussian :
    IsProbabilityMeasure scalarProperComplexGaussian := by
  refine ⟨?_⟩
  rw [scalarProperComplexGaussian_def,
    Measure.map_apply (continuous_apply 0).measurable MeasurableSet.univ]
  simp

private lemma lintegral_exp_sub_mul_scalarProperComplexGaussian (α y : ℂ) {σ2 : ℝ}
    (hσ2 : 0 < σ2) :
    ∫⁻ x : ℂ, ENNReal.ofReal (Real.exp (‖x‖ ^ 2 - ‖x - α * y‖ ^ 2 / σ2))
      ∂scalarProperComplexGaussian = ENNReal.ofReal σ2 := by
  let e : (Fin 1 → ℂ) ≃ᵐ ℂ := MeasurableEquiv.funUnique (Fin 1) ℂ
  have he : (fun z : Fin 1 → ℂ ↦ z 0) = (e : (Fin 1 → ℂ) → ℂ) := rfl
  have hvol : MeasurePreserving e (volume : Measure (Fin 1 → ℂ)) (volume : Measure ℂ) :=
    volume_preserving_funUnique (Fin 1) ℂ
  have hdens : scalarProperComplexGaussian =
      volume.withDensity (fun x : ℂ ↦
        TauCeti.Probability.properComplexGaussianPDF (0 : Fin 1 → ℂ) 1 (fun _ ↦ x)) := by
    rw [scalarProperComplexGaussian_def, he,
      TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity
        (0 : Fin 1 → ℂ) (Matrix.PosDef.one),
      MeasurableEquiv.map_withDensity, hvol.map_eq]
    rfl
  have hmeas_pdf : Measurable (fun x : ℂ ↦
      TauCeti.Probability.properComplexGaussianPDF (0 : Fin 1 → ℂ) 1 (fun _ ↦ x)) :=
    (TauCeti.Probability.measurable_properComplexGaussianPDF _ _).comp (measurable_pi_iff.mpr
      fun _ ↦ measurable_id)
  have hmeas_exp : Measurable (fun x : ℂ ↦
      ENNReal.ofReal (Real.exp (‖x‖ ^ 2 - ‖x - α * y‖ ^ 2 / σ2))) := by
    refine Measurable.ennreal_ofReal (Real.continuous_exp.measurable.comp ?_)
    exact ((continuous_norm.pow 2).sub
      (((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).div_const σ2)).measurable
  rw [hdens, lintegral_withDensity_eq_lintegral_mul _ hmeas_pdf hmeas_exp]
  have hC : ((σ2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosDef :=
    (Matrix.PosDef.one).smul (Complex.pos_iff.mpr ⟨hσ2, rfl⟩)
  have hprod : ∀ x : ℂ,
      TauCeti.Probability.properComplexGaussianPDF (0 : Fin 1 → ℂ) 1 (fun _ ↦ x) *
        ENNReal.ofReal (Real.exp (‖x‖ ^ 2 - ‖x - α * y‖ ^ 2 / σ2)) =
      ENNReal.ofReal σ2 *
        TauCeti.Probability.properComplexGaussianPDF (fun _ : Fin 1 ↦ α * y)
          ((σ2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) (fun _ ↦ x) := fun x ↦ by
    rw [TauCeti.Probability.properComplexGaussianPDF_eq_ofReal,
      TauCeti.Probability.properComplexGaussianPDF_eq_ofReal,
      ← ENNReal.ofReal_mul (TauCeti.Probability.properComplexGaussianPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_mul hσ2.le]
    congr 1
    rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef _ _ Matrix.PosDef.one,
      TauCeti.Probability.properComplexGaussianPDFReal_of_posDef _ _ hC]
    have hdet1 : (1 : Matrix (Fin 1) (Fin 1) ℂ).det.re = 1 := by simp
    have hdetC : ((σ2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).det.re = σ2 := by simp
    have hinvC : ((σ2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ =
        ((σ2⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j]
      simp [Matrix.mul_apply, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hσ2.ne')]
    have hq_diag : ∀ z : ℂ, (star (fun _ : Fin 1 ↦ z) ⬝ᵥ (fun _ : Fin 1 ↦ z)).re = ‖z‖ ^ 2 :=
      fun z ↦ by simp [dotProduct, Complex.conj_mul', ← Complex.ofReal_pow]
    have hq1 : (star (fun _ : Fin 1 ↦ x - 0) ⬝ᵥ
        ((1 : Matrix (Fin 1) (Fin 1) ℂ)⁻¹ *ᵥ (fun _ : Fin 1 ↦ x - 0))).re = ‖x‖ ^ 2 := by
      simpa using hq_diag x
    have hq2 : (star ((fun _ : Fin 1 ↦ x) - (fun _ : Fin 1 ↦ α * y)) ⬝ᵥ
        (((σ2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ *ᵥ
          ((fun _ : Fin 1 ↦ x) - (fun _ : Fin 1 ↦ α * y)))).re = ‖x - α * y‖ ^ 2 / σ2 := by
      rw [hinvC, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
        Complex.re_ofReal_mul, show ((fun _ : Fin 1 ↦ x) - (fun _ : Fin 1 ↦ α * y)) =
          fun _ ↦ x - α * y from rfl, hq_diag (x - α * y), inv_mul_eq_div]
    rw [Fintype.card_fin, pow_one, hdet1, mul_one, hdetC,
      show (fun _ : Fin 1 ↦ x) - (0 : Fin 1 → ℂ) = fun _ ↦ x - 0 by ext; simp, hq1, hq2]
    have hexp : Real.exp (-‖x‖ ^ 2) * Real.exp (‖x‖ ^ 2 - ‖x - α * y‖ ^ 2 / σ2) =
        Real.exp (-(‖x - α * y‖ ^ 2 / σ2)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (Real.exp (-‖x‖ ^ 2) / Real.pi) * Real.exp (‖x‖ ^ 2 - ‖x - α * y‖ ^ 2 / σ2)
        = (Real.exp (-‖x‖ ^ 2) * Real.exp (‖x‖ ^ 2 - ‖x - α * y‖ ^ 2 / σ2)) / Real.pi := by
          ring
      _ = Real.exp (-(‖x - α * y‖ ^ 2 / σ2)) / Real.pi := by rw [hexp]
      _ = σ2 * (Real.exp (-(‖x - α * y‖ ^ 2 / σ2)) / (Real.pi * σ2)) := by
          field_simp [hσ2.ne']
  simp_rw [Pi.mul_apply, hprod]
  have hmeas2 : Measurable (fun x : ℂ ↦ TauCeti.Probability.properComplexGaussianPDF
      (fun _ : Fin 1 ↦ α * y) ((σ2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) (fun _ ↦ x)) :=
    (TauCeti.Probability.measurable_properComplexGaussianPDF _ _).comp
      (measurable_pi_iff.mpr fun _ ↦ measurable_id)
  rw [lintegral_const_mul _ hmeas2]
  have h1 : ∫⁻ x : ℂ, TauCeti.Probability.properComplexGaussianPDF (fun _ : Fin 1 ↦ α * y)
      ((σ2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) (fun _ ↦ x) ∂volume = 1 := by
    have hmap := (hvol.symm).lintegral_comp
      (TauCeti.Probability.measurable_properComplexGaussianPDF (fun _ : Fin 1 ↦ α * y)
        ((σ2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)))
    rw [TauCeti.Probability.lintegral_properComplexGaussianPDF_eq_one _ hC] at hmap
    exact hmap
  rw [h1, mul_one]

/-- Gaussian mutual-information MMSE inequality: if `(V, V_hat)` has law `ρ` whose first marginal
is `CN(0, 1)` (`scalarProperComplexGaussian`), then for every `α : ℂ` with finite positive error
`σ2 = E[|V - α V_hat|^2]`, `ENNReal.ofReal (-log₂ σ2) ≤ I(V; V_hat) / log 2` (`ms.tex:477-482`). -/
theorem ennreal_logb2_inv_le_mutualInfo (ρ : Measure (ℂ × ℂ)) [IsProbabilityMeasure ρ]
    (hfst : ρ.fst = scalarProperComplexGaussian) (α : ℂ)
    (hint : Integrable (fun p : ℂ × ℂ ↦ ‖p.1 - α * p.2‖ ^ 2) ρ)
    (hpos : 0 < ∫ p : ℂ × ℂ, ‖p.1 - α * p.2‖ ^ 2 ∂ρ) :
    ENNReal.ofReal (-Real.logb 2 (∫ p : ℂ × ℂ, ‖p.1 - α * p.2‖ ^ 2 ∂ρ)) ≤
      InformationTheory.mutualInfo ρ / ENNReal.ofReal (Real.log 2) := by
  set σ2 : ℝ := ∫ p : ℂ × ℂ, ‖p.1 - α * p.2‖ ^ 2 ∂ρ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let f : ℂ × ℂ → ℝ := fun p ↦ ‖p.1‖ ^ 2 - ‖p.1 - α * p.2‖ ^ 2 / σ2
  have hf_meas : Measurable f := by
    refine ((continuous_norm.comp continuous_fst).pow 2).measurable.sub ?_
    exact (((continuous_norm.comp (continuous_fst.sub
      (continuous_const.mul continuous_snd))).pow 2).div_const σ2).measurable
  have hcont_nsq : Continuous (fun x : ℂ ↦ ‖x‖ ^ 2) := continuous_norm.pow 2
  have hmeas0 : Measurable (fun z : Fin 1 → ℂ ↦ z 0) :=
    (continuous_apply (0 : Fin 1)).measurable
  have hnorm_sc : Integrable (fun x : ℂ ↦ ‖x‖ ^ 2) scalarProperComplexGaussian := by
    rw [scalarProperComplexGaussian_def]
    refine (integrable_map_measure hcont_nsq.aestronglyMeasurable hmeas0.aemeasurable).mpr ?_
    exact (TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Fin 1 → ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) 0).congr
      (Eventually.of_forall fun z ↦ by simp)
  have hint_sq1 : Integrable (fun p : ℂ × ℂ ↦ ‖p.1‖ ^ 2) ρ := by
    rw [← hfst, Measure.fst] at hnorm_sc
    exact (integrable_map_measure hcont_nsq.aestronglyMeasurable measurable_fst.aemeasurable).mp
      hnorm_sc
  have hint_f : Integrable f ρ := hint_sq1.sub (hint.div_const σ2)
  have hint_sq1_val : ∫ p : ℂ × ℂ, ‖p.1‖ ^ 2 ∂ρ = 1 := by
    have hcomp : ∫ x : ℂ, ‖x‖ ^ 2 ∂scalarProperComplexGaussian =
        ∫ z : Fin 1 → ℂ, ‖z 0‖ ^ 2 ∂TauCeti.Probability.properComplexGaussianMeasure
          (0 : Fin 1 → ℂ) 1 := by
      rw [scalarProperComplexGaussian_def]
      exact integral_map hmeas0.aemeasurable hcont_nsq.aestronglyMeasurable
    have hnorm1 : ∫ z : Fin 1 → ℂ, ‖z 0‖ ^ 2 ∂TauCeti.Probability.properComplexGaussianMeasure
        (0 : Fin 1 → ℂ) 1 = 1 := by
      simpa using TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
        (0 : Fin 1 → ℂ) (Matrix.PosSemidef.one : (1 : Matrix (Fin 1) (Fin 1) ℂ).PosSemidef) 0
    have hfst_int : ∫ p : ℂ × ℂ, ‖p.1‖ ^ 2 ∂ρ = ∫ x : ℂ, ‖x‖ ^ 2 ∂ρ.fst := by
      simpa [Measure.fst] using (integral_map measurable_fst.aemeasurable
        hcont_nsq.aestronglyMeasurable (μ := ρ)).symm
    rw [hfst_int, hfst, hcomp, hnorm1]
  have hf_int_val : ∫ p : ℂ × ℂ, f p ∂ρ = 0 := by
    change ∫ p : ℂ × ℂ, (‖p.1‖ ^ 2 - ‖p.1 - α * p.2‖ ^ 2 / σ2) ∂ρ = 0
    rw [integral_sub hint_sq1 (hint.div_const σ2), hint_sq1_val, integral_div]
    change 1 - σ2 / σ2 = 0
    rw [div_self hpos.ne', sub_self]
  let ν : Measure (ℂ × ℂ) := ρ.fst.prod ρ.snd
  have hρ_snd : IsProbabilityMeasure ρ.snd :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  have hmeas_e : AEMeasurable (fun p : ℂ × ℂ ↦ ENNReal.ofReal (Real.exp (f p))) ν :=
    (Real.continuous_exp.measurable.comp hf_meas).ennreal_ofReal.aemeasurable
  have hexp_lint : ∫⁻ p : ℂ × ℂ, ENNReal.ofReal (Real.exp (f p)) ∂ν = ENNReal.ofReal σ2 := by
    rw [lintegral_prod_symm (fun p : ℂ × ℂ ↦ ENNReal.ofReal (Real.exp (f p))) hmeas_e]
    have hin : ∀ y : ℂ, ∫⁻ x : ℂ, ENNReal.ofReal (Real.exp (f (x, y))) ∂ρ.fst =
        ENNReal.ofReal σ2 := fun y ↦ by
      rw [hfst]
      exact lintegral_exp_sub_mul_scalarProperComplexGaussian α y hpos
    simp_rw [hin, lintegral_const, measure_univ, mul_one]
  have hexp_int : Integrable (fun p : ℂ × ℂ ↦ Real.exp (f p)) ν := by
    refine ⟨(Real.continuous_exp.measurable.comp hf_meas).aestronglyMeasurable, ?_⟩
    simp only [HasFiniteIntegral]
    have heq : (fun p : ℂ × ℂ ↦ ‖Real.exp (f p)‖ₑ) =
        fun p ↦ ENNReal.ofReal (Real.exp (f p)) := by
      ext p; exact Real.eNorm_of_nonneg (Real.exp_pos _).le
    rw [heq, hexp_lint]
    exact ENNReal.ofReal_lt_top
  have hexp_val : ∫ p : ℂ × ℂ, Real.exp (f p) ∂ν = σ2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p ↦ (Real.exp_pos _).le)
      (Real.continuous_exp.measurable.comp hf_meas).aestronglyMeasurable, hexp_lint,
      ENNReal.toReal_ofReal hpos.le]
  have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hint_f hexp_int
  rw [hf_int_val, hexp_val, zero_sub, ← InformationTheory.mutualInfo_def] at hdv
  rw [Real.logb, ← neg_div, ENNReal.ofReal_div_of_pos hlog2]
  exact ENNReal.div_le_div_right hdv _

/-- Joint probability measure `μ ⊗ CN(0, I_K) ⊗ CN(0, I_{LN})` supporting the dual uplink
channel (`ms.tex:469-473`). -/
noncomputable def dualULMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (L N K : ℕ) : Measure (Ω × ((Fin K → ℂ) × (Fin L × Fin N → ℂ))) :=
  μ.prod
    ((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin K → ℂ) 1).prod
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin L × Fin N → ℂ) 1))

scoped instance instIsProbabilityMeasureDualULMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (L N K : ℕ) :
    IsProbabilityMeasure (dualULMeasure μ L N K) := by
  change IsProbabilityMeasure (μ.prod _)
  infer_instance

/-- Processed scalar dual uplink combiner output `V_hat_k = P^{-1/2} t_k^H y^{UL}`
(`ms.tex:469-473`). -/
noncomputable def dualULCombinedOutput {Ω : Type*} {L N K : ℕ}
    (H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ) (w : Fin K → ℝ) (P : ℝ)
    (t : Fin L → Ω → EuclideanSpace ℂ (Fin N))
    (q : Ω × ((Fin K → ℂ) × (Fin L × Fin N → ℂ))) : ℂ :=
  (∑ j : Fin K, ((Real.sqrt (w j) : ℂ) * star (effectiveGain H j t q.1)) * q.2.1 j) +
    ((Real.sqrt P : ℂ)⁻¹ * ∑ p : Fin L × Fin N, star (t p.1 q.1 p.2) * q.2.2 p)

private lemma complex_sum_norm_sq_properComplexGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℂ) :
    Integrable (fun z : ι → ℂ ↦ ‖∑ i : ι, a i * z i‖ ^ 2)
        (TauCeti.Probability.properComplexGaussianMeasure 0 1) ∧
      ∫ z : ι → ℂ, ‖∑ i : ι, a i * z i‖ ^ 2
          ∂TauCeti.Probability.properComplexGaussianMeasure 0 1 =
        ∑ i : ι, ‖a i‖ ^ 2 := by
  let P := TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) 1
  have hint_sum : MemLp (fun z : ι → ℂ ↦ ∑ i : ι, a i * z i) 2 P :=
    memLp_finsetSum Finset.univ fun i _ ↦
      (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 1 i 2 (by simp)).const_mul _
  refine ⟨hint_sum.norm.integrable_sq, ?_⟩
  have hprod_int : ∀ i j : ι, Integrable (fun z : ι → ℂ ↦ a i * star (a j) * (z i * star (z j)))
      P := fun i j ↦ by
    simpa using (TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure
      (0 : ι → ℂ) 1 i j).const_mul (a i * star (a j))
  have hexp : (fun z : ι → ℂ ↦ ‖∑ i : ι, a i * z i‖ ^ 2) =
      fun z ↦ RCLike.re (∑ i : ι, ∑ j : ι, a i * star (a j) * (z i * star (z j))) := by
    ext z
    have hre : ((‖∑ i : ι, a i * z i‖ ^ 2 : ℝ) : ℂ) =
        (∑ i : ι, a i * z i) * star (∑ j : ι, a j * z j) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; rfl
    rw [← Complex.ofReal_re (‖∑ i : ι, a i * z i‖ ^ 2), hre]
    simp only [RCLike.re_eq_complex_re, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum,
      Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; ring
  have hint_tot := MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hprod_int i j
  rw [hexp, integral_re hint_tot, RCLike.re_eq_complex_re, integral_finsetSum Finset.univ
    fun i _ ↦ MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hprod_int i j]
  have hinter : ∀ i : ι,
      (∫ z : ι → ℂ, ∑ j : ι, a i * star (a j) * (z i * star (z j)) ∂P) = (‖a i‖ ^ 2 : ℂ) :=
    fun i ↦ by
      rw [integral_finsetSum Finset.univ fun j _ ↦ hprod_int i j]
      have hterm : ∀ j : ι,
          (∫ z : ι → ℂ, a i * star (a j) * (z i * star (z j)) ∂P) =
            if j = i then (‖a i‖ ^ 2 : ℂ) else 0 := fun j ↦ by
        have hcov := TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure
          (0 : ι → ℂ) (Matrix.PosSemidef.one : (1 : Matrix ι ι ℂ).PosSemidef) i j
        simp only [Pi.zero_apply, sub_zero] at hcov
        rw [integral_const_mul, hcov]
        by_cases hji : j = i
        · subst hji
          simp only [ite_true, Matrix.one_apply_eq, mul_one]
          rw [show a j * star (a j) = a j * starRingEnd ℂ (a j) from rfl, Complex.mul_conj,
            Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        · simp [Matrix.one_apply_ne (Ne.symm hji), hji]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hinter, Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma complex_sum_integral_properComplexGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℂ) :
    Integrable (fun z : ι → ℂ ↦ ∑ i : ι, a i * z i)
        (TauCeti.Probability.properComplexGaussianMeasure 0 1) ∧
      ∫ z : ι → ℂ, (∑ i : ι, a i * z i)
          ∂TauCeti.Probability.properComplexGaussianMeasure 0 1 = 0 := by
  let P := TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) 1
  have hint0 : ∀ i : ι, Integrable (fun z : ι → ℂ ↦ z i) P := fun i ↦
    memLp_one_iff_integrable.mp
      ((TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 1 i 2
        (by simp)).mono_exponent one_le_two)
  refine ⟨MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ (hint0 i).const_mul _, ?_⟩
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hint0 i).const_mul _]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h0 : (∫ z : ι → ℂ, z ∂P) i = 0 := by
    rw [TauCeti.Probability.integral_id_properComplexGaussianMeasure]; rfl
  rw [eval_integral hint0 i] at h0
  rw [integral_const_mul, h0, mul_zero]

theorem aestronglyMeasurable_mseIntegrand {Ω : Type*} [MeasurableSpace Ω] {L N K : ℕ}
    {μ : Measure Ω} {w : Fin K → ℝ} {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    (hH : ∀ l, Measurable (H l)) (P : ℝ) {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)}
    (ht : ∀ l, AEStronglyMeasurable (t l) μ) (k : Fin K) :
    AEStronglyMeasurable (mseIntegrand w H P k t) μ := by
  have heq : mseIntegrand w H P k t = fun ω ↦
      (∑ j : Fin K, ‖(Real.sqrt (w j) : ℂ) * effectiveGain H j t ω -
        (if j = k then 1 else 0)‖ ^ 2) + (∑ l : Fin L, ‖t l ω‖ ^ 2) * P⁻¹ := by
    ext ω
    rw [mseIntegrand_def, EuclideanSpace.norm_sq_eq, precoderNormSq_def, div_eq_mul_inv]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [matVec_apply, weightSqrtMatrix_def, Matrix.diagonal_apply,
      channelAction_apply_eq_effectiveGain, stdBasisVec_apply]
  rw [heq]
  have h1 : AEStronglyMeasurable (fun ω ↦ ∑ j : Fin K,
      ‖(Real.sqrt (w j) : ℂ) * effectiveGain H j t ω - (if j = k then 1 else 0)‖ ^ 2) μ :=
    (Finset.aestronglyMeasurable_sum Finset.univ fun j _ ↦
      (((aestronglyMeasurable_effectiveGain hH ht j).const_mul (Real.sqrt (w j) : ℂ)).sub
        (aestronglyMeasurable_const :
          AEStronglyMeasurable (fun _ : Ω ↦ if j = k then (1 : ℂ) else 0) μ)).norm.pow 2).congr
      (Eventually.of_forall fun _ ↦ by simp)
  have h2 : AEStronglyMeasurable (fun ω ↦ (∑ l : Fin L, ‖t l ω‖ ^ 2) * P⁻¹) μ :=
    ((Finset.aestronglyMeasurable_sum Finset.univ fun l _ ↦
      (ht l).norm.pow 2).mul_const P⁻¹).congr (Eventually.of_forall fun _ ↦ by simp)
  exact (h1.add h2).congr (Eventually.of_forall fun _ ↦ rfl)

private lemma aestronglyMeasurable_dualULCombinedOutput {Ω : Type*} [MeasurableSpace Ω]
    {L N K : ℕ} {μ : Measure Ω} {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ}
    (hH : ∀ l, Measurable (H l)) (w : Fin K → ℝ) (P : ℝ)
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)} (ht : ∀ l, AEStronglyMeasurable (t l) μ) :
    AEStronglyMeasurable (dualULCombinedOutput H w P t) (dualULMeasure μ L N K) := by
  have h1 : AEStronglyMeasurable (fun q : Ω × ((Fin K → ℂ) × (Fin L × Fin N → ℂ)) ↦
      ∑ j : Fin K, ((Real.sqrt (w j) : ℂ) * star (effectiveGain H j t q.1)) * q.2.1 j)
      (dualULMeasure μ L N K) :=
    (Finset.aestronglyMeasurable_sum Finset.univ fun j _ ↦
      (((aestronglyMeasurable_effectiveGain hH ht j).comp_fst.star.const_mul
        (Real.sqrt (w j) : ℂ)).mul ((continuous_apply j).measurable.comp
          (measurable_fst.comp measurable_snd)).aestronglyMeasurable)).congr
      (Eventually.of_forall fun _ ↦ by simp)
  have h2 : AEStronglyMeasurable (fun q : Ω × ((Fin K → ℂ) × (Fin L × Fin N → ℂ)) ↦
      (Real.sqrt P : ℂ)⁻¹ * ∑ p : Fin L × Fin N, star (t p.1 q.1 p.2) * q.2.2 p)
      (dualULMeasure μ L N K) :=
    ((Finset.aestronglyMeasurable_sum Finset.univ fun (p : Fin L × Fin N) _ ↦
      (((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℂ) p.2).comp_aestronglyMeasurable
        (ht p.1)).comp_fst.star.mul ((continuous_apply p).measurable.comp
          (measurable_snd.comp measurable_snd)).aestronglyMeasurable)).const_mul
        (Real.sqrt P : ℂ)⁻¹).congr (Eventually.of_forall fun _ ↦ by simp)
  exact (h1.add h2).congr (Eventually.of_forall fun _ ↦ rfl)

/-- Positivity of `mseObjective` for any `P > 0`, measurable channel, and finite-MSE precoder. -/
theorem mseObjective_pos_of_hasFiniteMSE {Ω : Type*} [MeasurableSpace Ω] {L N K : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {w : Fin K → ℝ}
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    {P : ℝ} (hP : 0 < P) (k : Fin K) {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)}
    (ht : ∀ l, AEStronglyMeasurable (t l) μ) (hmse : HasFiniteMSE μ w H P k t) :
    0 < mseObjective μ w H P k t := by
  rw [hasFiniteMSE_def] at hmse
  rw [mseObjective_def, ENNReal.toReal_pos_iff]
  refine ⟨pos_iff_ne_zero.mpr fun h0 ↦ ?_, hmse⟩
  rw [mseENNReal_def, lintegral_eq_zero_iff'
    (aestronglyMeasurable_mseIntegrand hH P ht k).aemeasurable.ennreal_ofReal] at h0
  obtain ⟨ω, hω⟩ := (h0.mono fun ω h ↦ by simpa [ENNReal.ofReal_eq_zero] using h).exists
  rw [mseIntegrand_def] at hω
  have hnn1 : 0 ≤ ‖matVec (weightSqrtMatrix w) (channelAction H t ω) -
      stdBasisVec K k‖ ^ 2 := sq_nonneg _
  have hnn2 : 0 ≤ precoderNormSq t ω / P := div_nonneg (precoderNormSq_nonneg t ω) hP.le
  have hp0 : precoderNormSq t ω = 0 := (div_eq_zero_iff.mp (by linarith)).resolve_right hP.ne'
  have ht0 : ∀ l, t l ω = 0 := fun l ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    ((Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖t j ω‖) (Finset.mem_univ l)).trans
      (by simpa [precoderNormSq_def] using hp0.le)) (sq_nonneg _)))
  have hact0 : channelAction H t ω = 0 := by
    rw [channelAction_def]; exact Finset.sum_eq_zero fun l _ ↦ by simp [ht0 l]
  rw [hact0, matVec_zero_right, zero_sub, norm_neg, norm_stdBasisVec, one_pow] at hω
  linarith

/-- Mean squared estimation error `E[|V_k - α V_hat_k|^2]` on the dual uplink channel equals
`mseObjective μ w H P k ((star α) • t)` (`ms.tex:492`). -/
theorem dualUL_mse_eq_mseObjective {Ω : Type*} [MeasurableSpace Ω] {L N K : ℕ}
    {μ : Measure Ω} {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    (w : Fin K → ℝ) {P : ℝ} (hP : 0 < P) (k : Fin K)
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)}
    (ht_meas : ∀ l, AEStronglyMeasurable (t l) μ) (α : ℂ)
    (hmse : HasFiniteMSE μ w H P k ((star α) • t)) :
    Integrable (fun q : Ω × ((Fin K → ℂ) × (Fin L × Fin N → ℂ)) ↦
        ‖q.2.1 k - α * dualULCombinedOutput H w P t q‖ ^ 2) (dualULMeasure μ L N K) ∧
      ∫ q : Ω × ((Fin K → ℂ) × (Fin L × Fin N → ℂ)),
          ‖q.2.1 k - α * dualULCombinedOutput H w P t q‖ ^ 2 ∂dualULMeasure μ L N K =
        mseObjective μ w H P k ((star α) • t) := by
  let P_V := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin K → ℂ) 1
  let P_N := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin L × Fin N → ℂ) 1
  let a : Ω → Fin K → ℂ := fun ω j ↦
    (if j = k then 1 else 0) - α * ((Real.sqrt (w j) : ℂ) * star (effectiveGain H j t ω))
  let b : Ω → Fin L × Fin N → ℂ := fun ω p ↦
    -(α * ((Real.sqrt P : ℂ)⁻¹ * star (t p.1 ω p.2)))
  have hslice_eq : ∀ (ω : Ω) (v : Fin K → ℂ) (n : Fin L × Fin N → ℂ),
      v k - α * dualULCombinedOutput H w P t (ω, (v, n)) =
        (∑ j : Fin K, a ω j * v j) + (∑ p : Fin L × Fin N, b ω p * n p) := fun ω v n ↦ by
    simp only [dualULCombinedOutput, mul_add, a, b, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, neg_mul,
      Finset.sum_neg_distrib, Finset.mul_sum, mul_assoc]; ring
  have hsum_ab : ∀ ω : Ω,
      (∑ j : Fin K, ‖a ω j‖ ^ 2) + (∑ p : Fin L × Fin N, ‖b ω p‖ ^ 2) =
        mseIntegrand w H P k ((star α) • t) ω := fun ω ↦ by
    rw [mseIntegrand_def, EuclideanSpace.norm_sq_eq]
    have hfirst : (∑ j : Fin K, ‖a ω j‖ ^ 2) =
        ∑ j : Fin K, ‖(matVec (weightSqrtMatrix w) (channelAction H ((star α) • t) ω) -
          stdBasisVec K k) j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlhs : matVec (weightSqrtMatrix w) (channelAction H ((star α) • t) ω) j =
          (Real.sqrt (w j) : ℂ) * (star α * effectiveGain H j t ω) := by
        simp [matVec_apply, weightSqrtMatrix_def, Matrix.diagonal_apply,
          channelAction_apply_eq_effectiveGain, effectiveGain_smul]
      simp only [WithLp.ofLp_sub, Pi.sub_apply, hlhs, stdBasisVec_apply]
      by_cases hjk : j = k
      · subst hjk
        have hst : star (1 - (Real.sqrt (w j) : ℂ) * (star α * effectiveGain H j t ω)) =
            1 - α * ((Real.sqrt (w j) : ℂ) * star (effectiveGain H j t ω)) := by
          simp [Complex.conj_ofReal]; ring
        rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
          ← norm_neg ((Real.sqrt (w j) : ℂ) * (star α * effectiveGain H j t ω) - 1), neg_sub,
          ← norm_star (1 - (Real.sqrt (w j) : ℂ) * (star α * effectiveGain H j t ω)), hst]
        simp [a]
      · have hst : star ((Real.sqrt (w j) : ℂ) * (star α * effectiveGain H j t ω)) =
            α * ((Real.sqrt (w j) : ℂ) * star (effectiveGain H j t ω)) := by
          simp [Complex.conj_ofReal]; ring
        rw [ite_eq_right_iff.mpr (fun h ↦ (hjk h).elim), sub_zero,
          ← norm_star ((Real.sqrt (w j) : ℂ) * (star α * effectiveGain H j t ω)), hst]
        simp [a, hjk]
    have hsec : (∑ p : Fin L × Fin N, ‖b ω p‖ ^ 2) = precoderNormSq ((star α) • t) ω / P := by
      rw [precoderNormSq_smul, precoderNormSq_def, Fintype.sum_prod_type]
      simp only [b, norm_neg, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg P), norm_star, mul_pow, inv_pow, Real.sq_sqrt hP.le]
      rw [div_eq_inv_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_; ring
    rw [hfirst, hsec]
  have hinner_lint : ∀ ω : Ω,
      ∫⁻ vn : (Fin K → ℂ) × (Fin L × Fin N → ℂ),
        ENNReal.ofReal (‖vn.1 k - α * dualULCombinedOutput H w P t (ω, vn)‖ ^ 2) ∂(P_V.prod P_N) =
        ENNReal.ofReal (mseIntegrand w H P k ((star α) • t) ω) := fun ω ↦ by
    obtain ⟨hZV_int, hZV_val⟩ := complex_sum_norm_sq_properComplexGaussian (a ω)
    obtain ⟨hZN_int, hZN_val⟩ := complex_sum_norm_sq_properComplexGaussian (b ω)
    obtain ⟨hZN1_int, hZN1_val⟩ := complex_sum_integral_properComplexGaussian (b ω)
    let f_ω : (Fin K → ℂ) × (Fin L × Fin N → ℂ) → ℝ := fun vn ↦
      ‖(∑ j, a ω j * vn.1 j) + (∑ p, b ω p * vn.2 p)‖ ^ 2
    have hconj_int : Integrable (fun n ↦ star (∑ p, b ω p * n p)) P_N :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hZN1_int
    have hf_slice : ∀ v : Fin K → ℂ,
        Integrable (fun n ↦ f_ω (v, n)) P_N ∧
          ∫ n, f_ω (v, n) ∂P_N = ‖∑ j, a ω j * v j‖ ^ 2 + ∑ p, ‖b ω p‖ ^ 2 := fun v ↦ by
      let p1 : (Fin L × Fin N → ℂ) → ℝ := fun _ ↦ ‖∑ j, a ω j * v j‖ ^ 2
      let p2 : (Fin L × Fin N → ℂ) → ℝ :=
        fun n ↦ 2 * ((∑ j, a ω j * v j) * star (∑ p, b ω p * n p)).re
      have hp1 : Integrable p1 P_N := integrable_const _
      have hp2 : Integrable p2 P_N := ((hconj_int.const_mul (∑ j, a ω j * v j)).re).const_mul 2
      have heq_p : ∀ n, f_ω (v, n) = (p1 n + p2 n) + ‖∑ p, b ω p * n p‖ ^ 2 := fun n ↦ by
        change ‖(∑ j, a ω j * v j) + (∑ p, b ω p * n p)‖ ^ 2 = _
        rw [norm_add_sq (𝕜 := ℂ), RCLike.inner_apply, RCLike.re_eq_complex_re,
          ← Complex.conj_re ((∑ p, b ω p * n p) * (starRingEnd ℂ) (∑ j, a ω j * v j))]
        simp only [map_mul, starRingEnd_apply, star_star, p1, p2]
        rw [mul_comm (star (∑ p, b ω p * n p))]
      refine ⟨((hp1.add hp2).add hZN_int).congr
        (Eventually.of_forall fun n ↦ (heq_p n).symm), ?_⟩
      rw [integral_congr_ae (Eventually.of_forall heq_p),
        integral_add (f := fun n ↦ p1 n + p2 n) (g := fun n ↦ ‖∑ p, b ω p * n p‖ ^ 2)
          (hp1.add hp2) hZN_int, integral_add hp1 hp2]
      have hp2_v : ∫ n, p2 n ∂P_N = 0 := by
        change ∫ n : Fin L × Fin N → ℂ,
            2 * RCLike.re ((∑ j, a ω j * v j) * star (∑ p, b ω p * n p)) ∂P_N = 0
        rw [integral_const_mul, integral_re (hconj_int.const_mul _), integral_const_mul,
          show (fun n : Fin L × Fin N → ℂ ↦ star (∑ p, b ω p * n p)) =
            fun n ↦ starRingEnd ℂ (∑ p, b ω p * n p) from rfl, integral_conj, hZN1_val]
        simp
      rw [show ∫ n, p1 n ∂P_N = ‖∑ j, a ω j * v j‖ ^ 2 from by
        simp [p1, integral_const, probReal_univ], hp2_v, add_zero]
      exact congrArg (‖∑ j, a ω j * v j‖ ^ 2 + ·) hZN_val
    have hf_prod_int : Integrable f_ω (P_V.prod P_N) := by
      rw [integrable_prod_iff (by fun_prop : Continuous f_ω).aestronglyMeasurable]
      refine ⟨Eventually.of_forall fun v ↦ (hf_slice v).1, ?_⟩
      have hnorm : (fun v ↦ ∫ n, ‖f_ω (v, n)‖ ∂P_N) =
          fun v ↦ ‖∑ j, a ω j * v j‖ ^ 2 + ∑ p, ‖b ω p‖ ^ 2 := by
        ext v
        have hnn : ∀ n, ‖f_ω (v, n)‖ = f_ω (v, n) := fun n ↦ Real.norm_of_nonneg (sq_nonneg _)
        simp_rw [hnn, (hf_slice v).2]
      exact hnorm ▸ hZV_int.add (integrable_const _)
    have hf_prod_val : ∫ vn, f_ω vn ∂(P_V.prod P_N) = mseIntegrand w H P k ((star α) • t) ω := by
      rw [integral_prod f_ω hf_prod_int]
      simp_rw [(hf_slice _).2]
      rw [integral_add hZV_int (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
        one_mul, hZV_val, hsum_ab ω]
    have heq_lint :
        (fun vn : (Fin K → ℂ) × (Fin L × Fin N → ℂ) ↦
          ENNReal.ofReal (‖vn.1 k - α * dualULCombinedOutput H w P t (ω, vn)‖ ^ 2)) =
        fun vn ↦ ENNReal.ofReal (f_ω vn) := by ext vn; rw [hslice_eq ω vn.1 vn.2]
    rw [heq_lint, ← ofReal_integral_eq_lintegral_ofReal hf_prod_int
      (Eventually.of_forall fun _ ↦ sq_nonneg _), hf_prod_val]
  have hmeas_q : AEStronglyMeasurable (fun q : Ω × ((Fin K → ℂ) × (Fin L × Fin N → ℂ)) ↦
      ‖q.2.1 k - α * dualULCombinedOutput H w P t q‖ ^ 2) (dualULMeasure μ L N K) :=
    (((continuous_apply k).measurable.comp
      (measurable_fst.comp measurable_snd)).aestronglyMeasurable.sub
      ((aestronglyMeasurable_dualULCombinedOutput hH w P ht_meas).const_mul α)).norm.pow 2
  have hlint_tot : ∫⁻ q : Ω × ((Fin K → ℂ) × (Fin L × Fin N → ℂ)),
      ENNReal.ofReal (‖q.2.1 k - α * dualULCombinedOutput H w P t q‖ ^ 2) ∂dualULMeasure μ L N K =
      mseENNReal μ w H P k ((star α) • t) := by
    have : SigmaFinite (P_V.prod P_N) := inferInstance
    have : SFinite (P_V.prod P_N) := instSFiniteOfSigmaFinite
    rw [show dualULMeasure μ L N K = μ.prod (P_V.prod P_N) from rfl,
      lintegral_prod _ hmeas_q.aemeasurable.ennreal_ofReal,
      lintegral_congr (fun ω ↦ hinner_lint ω), mseENNReal_def]
  have hint_tot : Integrable (fun q : Ω × ((Fin K → ℂ) × (Fin L × Fin N → ℂ)) ↦
      ‖q.2.1 k - α * dualULCombinedOutput H w P t q‖ ^ 2) (dualULMeasure μ L N K) := by
    refine ⟨hmeas_q, ?_⟩
    simp only [HasFiniteIntegral, Real.eNorm_of_nonneg (sq_nonneg _), hlint_tot]
    rwa [hasFiniteMSE_def] at hmse
  exact ⟨hint_tot, by rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦
    sq_nonneg _) hmeas_q, hlint_tot, mseObjective_def]⟩

/-- Dual uplink mutual-information lower bound: for any `α : ℂ` with finite MSE on `(star α) • t`,
`-log₂(MSE_k((star α) • t)) ≤ I(V_k; V_hat_k) / log 2` (`ms.tex:477-492`). -/
theorem dualUL_mutualInfo_lower_bound {Ω : Type*} [MeasurableSpace Ω] {L N K : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : Fin L → Ω → Matrix (Fin K) (Fin N) ℂ} (hH : ∀ l, Measurable (H l))
    (w : Fin K → ℝ) {P : ℝ} (hP : 0 < P) (k : Fin K)
    {t : Fin L → Ω → EuclideanSpace ℂ (Fin N)} (ht_meas : ∀ l, AEStronglyMeasurable (t l) μ)
    (α : ℂ) (hmse : HasFiniteMSE μ w H P k ((star α) • t)) :
    ENNReal.ofReal (-Real.logb 2 (mseObjective μ w H P k ((star α) • t))) ≤
      InformationTheory.mutualInfoRV
        (fun q : Ω × ((Fin K → ℂ) × (Fin L × Fin N → ℂ)) ↦ q.2.1 k)
        (dualULCombinedOutput H w P t) (dualULMeasure μ L N K) /
        ENNReal.ofReal (Real.log 2) := by
  let φ : (Ω × ((Fin K → ℂ) × (Fin L × Fin N → ℂ))) → ℂ × ℂ :=
    fun q ↦ (q.2.1 k, dualULCombinedOutput H w P t q)
  have hφ_ae : AEMeasurable φ (dualULMeasure μ L N K) :=
    ((continuous_apply k).measurable.comp
      (measurable_fst.comp measurable_snd)).aemeasurable.prodMk
      (aestronglyMeasurable_dualULCombinedOutput hH w P ht_meas).aemeasurable
  let ρ : Measure (ℂ × ℂ) := (dualULMeasure μ L N K).map φ
  have hρ_prob : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hφ_ae).mpr inferInstance
  have hfst : ρ.fst = scalarProperComplexGaussian := by
    have hcomp : Prod.fst ∘ φ =
        (fun z : Fin 1 → ℂ ↦ z 0) ∘ (fun v : Fin K → ℂ ↦ v ∘ fun _ : Fin 1 ↦ k) ∘
          (fun q : Ω × ((Fin K → ℂ) × (Fin L × Fin N → ℂ)) ↦ q.2.1) := rfl
    have hproj : Measurable (fun v : Fin K → ℂ ↦ v ∘ fun _ : Fin 1 ↦ k) :=
      measurable_pi_iff.mpr fun _ ↦ (continuous_apply k).measurable
    have hq21_meas : Measurable (fun q : Ω × ((Fin K → ℂ) × (Fin L × Fin N → ℂ)) ↦ q.2.1) :=
      measurable_fst.comp measurable_snd
    rw [Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hφ_ae, hcomp,
      ← Measure.map_map (continuous_apply (0 : Fin 1)).measurable (hproj.comp hq21_meas),
      ← Measure.map_map hproj hq21_meas]
    have hq21 : (dualULMeasure μ L N K).map
        (fun q : Ω × ((Fin K → ℂ) × (Fin L × Fin N → ℂ)) ↦ q.2.1) =
        TauCeti.Probability.properComplexGaussianMeasure (0 : Fin K → ℂ) 1 := by
      let P_V := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin K → ℂ) 1
      let P_N := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin L × Fin N → ℂ) 1
      have : SigmaFinite (P_V.prod P_N) := inferInstance
      have : SFinite (P_V.prod P_N) := instSFiniteOfSigmaFinite
      have : SigmaFinite P_N := inferInstance
      have : SFinite P_N := instSFiniteOfSigmaFinite
      rw [show dualULMeasure μ L N K = μ.prod (P_V.prod P_N) from rfl,
        show (fun q : Ω × ((Fin K → ℂ) × (Fin L × Fin N → ℂ)) ↦ q.2.1) =
          Prod.fst ∘ Prod.snd from rfl,
        ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
    have hsub : (1 : Matrix (Fin K) (Fin K) ℂ).submatrix (fun _ : Fin 1 ↦ k)
        (fun _ : Fin 1 ↦ k) = 1 := by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp
    rw [hq21, TauCeti.Probability.map_comp_properComplexGaussianMeasure (0 : Fin K → ℂ)
      Matrix.PosDef.one.posSemidef (fun _ : Fin 1 ↦ k), hsub]; rfl
  obtain ⟨hint_q, hval_q⟩ := dualUL_mse_eq_mseObjective hH w hP k ht_meas α hmse
  let err : ℂ × ℂ → ℝ := fun p ↦ ‖p.1 - α * p.2‖ ^ 2
  have herr_aesm : AEStronglyMeasurable err (Measure.map φ (dualULMeasure μ L N K)) :=
    ((continuous_fst.sub (continuous_const.mul continuous_snd)).norm.pow 2).aestronglyMeasurable
  have hval_ρ : ∫ p : ℂ × ℂ, err p ∂ρ = mseObjective μ w H P k ((star α) • t) :=
    (integral_map hφ_ae herr_aesm).trans hval_q
  have hpos_mse := mseObjective_pos_of_hasFiniteMSE hH hP k
    (fun l ↦ (ht_meas l).const_smul (star α)) hmse
  have hbound := ennreal_logb2_inv_le_mutualInfo ρ hfst α
    ((integrable_map_measure herr_aesm hφ_ae).mpr hint_q) (hval_ρ ▸ hpos_mse)
  rwa [hval_ρ, ← InformationTheory.mutualInfoRV_def] at hbound

end GaussianMutualInfo

end Papers.arxiv_2104_15027
