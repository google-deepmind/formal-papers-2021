module

public import PaperLib.Probability.Distributions.Rayleigh
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Nakagami.Basic
public import TauCeti.Probability.Distributions.VonMises.Basic
import PaperLib.Analysis.PDE.WaveKirchhoff.Kernel
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# RIS Wireless System and Channel Models

Formalizes Section II (`Lopez_Martinez_WCL2021-0814.tex`, `arXiv:2103.13525v2`) of Vega Sánchez,
Urquiza-Aguiar, Paredes Paredes, and López-Martínez, modeling a reconfigurable intelligent surface
(RIS)-assisted wireless link from an `M`-antenna transmitter to a single-antenna receiver through
an `N`-element RIS, using only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_13525.risBasebandSignal`, `Papers.arxiv_2103_13525.awgnNoiseLaw`: complex
  baseband received signal and circularly symmetric complex Gaussian receiver noise law (Eq. (1)),
  with `isProbabilityMeasure_awgnNoiseLaw`, `integral_id_awgnNoiseLaw`, and
  `integral_norm_sq_awgnNoiseLaw`.
* `Papers.arxiv_2103_13525.risEffectiveRow`, `Papers.arxiv_2103_13525.mrtBeamformer`,
  `Papers.arxiv_2103_13525.equivChannelMagnitude`: equivalent scalar channel and maximal-ratio
  transmission (MRT) beamformer (Eq. (2) and Footnote 1), together with Cauchy–Schwarz MRT
  optimality, `equivChannelMagnitude_fin_one`, `norm_sq_risBasebandSignal_mrt_noiseless`,
  `norm_sq_risBasebandSignal_mrt_noiseless_eq_mul_instSNR`, and
  `single_antenna_phase_cancellation` for `M = 1`.
* `Papers.arxiv_2103_13525.instSNR`: instantaneous received SNR (Eq. (3)).
* `Papers.arxiv_2103_13525.risNormalizedSinc`, `Papers.arxiv_2103_13525.risElementPos`,
  `Papers.arxiv_2103_13525.risSpatialCorrelation`: normalized sinc `sin(π w) / (π w)`,
  rectangular RIS element geometry, and 3D isotropic spatial correlation matrix (Eq. (5)), with
  `posSemidef_risSpatialCorrelation` establishing positive semidefiniteness.
* `Papers.arxiv_2103_13525.directChannelLaw`, `Papers.arxiv_2103_13525.risToDestChannelLaw`,
  `Papers.arxiv_2103_13525.srcToRisColumnLaw`: correlated Rayleigh laws on
  `TauCeti.Probability.properComplexGaussianMeasure` (Eq. (4), where `A β_i R I_N = A β_i R`).
* `Papers.arxiv_2103_13525.rayBasedChannelCoeff`, `Papers.arxiv_2103_13525.diffuseRayleighLaw`,
  `Papers.arxiv_2103_13525.specularPower`, `Papers.arxiv_2103_13525.rayPowerRatio`,
  `Papers.arxiv_2103_13525.phaseErrorLaw`: generalized specular-plus-diffuse fading model
  (compiled Eqs. (6)–(8)) with real-angle evaluation `rayBasedChannelCoeff_coe` and Rayleigh
  (`L = 0`), Rician (`L = 1`), and TWDP (`L = 2`) specializations; diffuse Rayleigh moments and
  Rayleigh/Nakagami-1 modulus law (`diffuseRayleighLaw_map_norm`,
  `rayleighMeasure_diffuse_eq_nakagami`); total specular power `Ω_L` and power ratio
  `K_L = Ω_L / Ω₀` (including `specularPower_geom_amplitudes`); and zero-mean von Mises phase noise.

## Source correspondence

* Section II (`Lopez_Martinez_WCL2021-0814.tex:142,147-189`, normalized sinc notation,
  Eqs. `(1)`–`(5)`, Footnote 1, and compiled Eqs. `(6)`–`(8)` in Section II-B).
* Section IV (`Lopez_Martinez_WCL2021-0814.tex:273`) for zero-mean von Mises phase errors.

## Formalization notes

* Eq. `(1)` (`Lopez_Martinez_WCL2021-0814.tex:152`) writes `G = [g_1, ..., g_M]^T ∈ ℂ^{N × M}`,
  whereas Eq. `(4)` (`Lopez_Martinez_WCL2021-0814.tex:171`) takes each `g_q` in `ℂ^N`; `G` has
  columns `g_q` without outer transpose.
* Line 154 writes `φ_n = ∠h_sd^q - ∠g_{qn} - ∠h_{2n} + Θ_n` with a single `φ_n` independent of
  antenna index `q`; simultaneous phase cancellation across antennas holds for `M = 1`, and passing
  from `e^{j φ_n}` in Eq. `(1)` to `v_n = e^{j Θ_n}` in Eq. `(2)` presupposes nonnegative real
  channel magnitudes for `M = 1`. Here `v : Fin N → ℂ` is kept general in `risEffectiveRow`.
-/

public section

noncomputable section

open Complex Real Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped InnerProductSpace ComplexOrder

namespace Papers.arxiv_2103_13525

/-! ### Baseband Signal, MRT Beamforming, and Instantaneous SNR (Eqs. (1)–(3)) -/

section BasebandModel

variable {M N : ℕ}

/-- Complex baseband received signal `y = √P_T ((h₂ᵀ Φ G + h_sdᵀ) w) x + ñ` at a single-antenna
receiver, where `Φ = diag(e^{i φ_n})` is the diagonal RIS phase-shift matrix. -/
@[nolint defsWithUnderscore]
def risBasebandSignal (P_T : ℝ) (h₂ : Fin N → ℂ) (φ : Fin N → ℝ)
    (G : Matrix (Fin N) (Fin M) ℂ) (h_sd w : Fin M → ℂ) (x ntilde : ℂ) : ℂ :=
  (√P_T : ℂ) *
    (((h₂ ᵥ* Matrix.diagonal (fun n ↦ Complex.exp (Complex.I * (φ n : ℂ)))) ᵥ* G + h_sd) ⬝ᵥ w) *
      x + ntilde

/-- Definitional unfolding of `risBasebandSignal`. -/
theorem risBasebandSignal_def (P_T : ℝ) (h₂ : Fin N → ℂ) (φ : Fin N → ℝ)
    (G : Matrix (Fin N) (Fin M) ℂ) (h_sd w : Fin M → ℂ) (x ntilde : ℂ) :
    risBasebandSignal P_T h₂ φ G h_sd w x ntilde =
      (√P_T : ℂ) *
        (((h₂ ᵥ* Matrix.diagonal (fun n ↦ Complex.exp (Complex.I * (φ n : ℂ)))) ᵥ* G + h_sd) ⬝ᵥ
          w) * x + ntilde :=
  risBasebandSignal.eq_def P_T h₂ φ G h_sd w x ntilde

/-- Symmetry of row-vector multiplication against a diagonal matrix:
`uᵀ diag(v) = vᵀ diag(u)`. -/
theorem vecMul_diagonal_comm (u v : Fin N → ℂ) :
    u ᵥ* Matrix.diagonal v = v ᵥ* Matrix.diagonal u := by
  ext n
  simp [Matrix.vecMul_diagonal, mul_comm]

/-- Effective `1 × M` composite channel row vector `vᵀ diag(h₂) G + h_sdᵀ`. -/
@[nolint defsWithUnderscore]
def risEffectiveRow (v h₂ : Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (h_sd : Fin M → ℂ) :
    Fin M → ℂ :=
  (v ᵥ* Matrix.diagonal h₂) ᵥ* G + h_sd

/-- Definitional unfolding of `risEffectiveRow`. -/
theorem risEffectiveRow_def (v h₂ : Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    (h_sd : Fin M → ℂ) :
    risEffectiveRow v h₂ G h_sd = (v ᵥ* Matrix.diagonal h₂) ᵥ* G + h_sd :=
  risEffectiveRow.eq_def v h₂ G h_sd

/-- Pointwise evaluation of `risEffectiveRow`. -/
@[simp]
theorem risEffectiveRow_apply (v h₂ : Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    (h_sd : Fin M → ℂ) (q : Fin M) :
    risEffectiveRow v h₂ G h_sd q = (∑ n : Fin N, v n * h₂ n * G n q) + h_sd q := by
  simp [risEffectiveRow_def, Matrix.vecMul, dotProduct, mul_assoc]

/-- Rewrites `risBasebandSignal` in terms of `risEffectiveRow` with phase vector
`v_n = e^{i φ_n}`. -/
theorem risBasebandSignal_eq_effective (P_T : ℝ) (h₂ : Fin N → ℂ) (φ : Fin N → ℝ)
    (G : Matrix (Fin N) (Fin M) ℂ) (h_sd w : Fin M → ℂ) (x ntilde : ℂ) :
    risBasebandSignal P_T h₂ φ G h_sd w x ntilde =
      (√P_T : ℂ) *
        (risEffectiveRow (fun n ↦ Complex.exp (Complex.I * (φ n : ℂ))) h₂ G h_sd ⬝ᵥ w) * x +
        ntilde := by
  rw [risBasebandSignal_def, risEffectiveRow_def, vecMul_diagonal_comm]

/-- Maximal-ratio transmission (MRT) beamforming vector `w_opt = aᴴ / ‖a‖₂`, returning `0` when
the effective channel row `a` vanishes. -/
@[nolint defsWithUnderscore]
def mrtBeamformer (a : Fin M → ℂ) : Fin M → ℂ :=
  (‖(WithLp.toLp 2 a : EuclideanSpace ℂ (Fin M))‖⁻¹ : ℂ) • star a

/-- Definitional unfolding of `mrtBeamformer`. -/
theorem mrtBeamformer_def (a : Fin M → ℂ) :
    mrtBeamformer a = (‖(WithLp.toLp 2 a : EuclideanSpace ℂ (Fin M))‖⁻¹ : ℂ) • star a :=
  mrtBeamformer.eq_def a

private lemma norm_toLp_star (a : Fin M → ℂ) :
    ‖(WithLp.toLp 2 (star a) : EuclideanSpace ℂ (Fin M))‖ =
      ‖(WithLp.toLp 2 a : EuclideanSpace ℂ (Fin M))‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp

private lemma inner_star_eq_dotProduct (a w : Fin M → ℂ) :
    ⟪(WithLp.toLp 2 (star a) : EuclideanSpace ℂ (Fin M)),
        (WithLp.toLp 2 w : EuclideanSpace ℂ (Fin M))⟫_ℂ = a ⬝ᵥ w := by
  rw [PiLp.inner_apply]
  simp only [dotProduct, Pi.star_apply, RCLike.inner_apply, starRingEnd_apply,
    star_star]
  refine Finset.sum_congr rfl fun q _ ↦ mul_comm _ _

/-- For any nonzero effective channel `a`, the MRT beamformer `mrtBeamformer a` has unit Euclidean
norm. -/
theorem mrtBeamformer_norm_eq_one {a : Fin M → ℂ} (ha : a ≠ 0) :
    ‖(WithLp.toLp 2 (mrtBeamformer a) : EuclideanSpace ℂ (Fin M))‖ = 1 := by
  have ha_lp : (WithLp.toLp 2 a : EuclideanSpace ℂ (Fin M)) ≠ 0 := by
    intro h
    exact ha (by simpa using h)
  have hnorm_pos : 0 < ‖(WithLp.toLp 2 a : EuclideanSpace ℂ (Fin M))‖ := norm_pos_iff.mpr ha_lp
  rw [mrtBeamformer_def, WithLp.toLp_smul, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hnorm_pos.le, norm_toLp_star, inv_mul_cancel₀ hnorm_pos.ne']

private lemma norm_dotProduct_le_norm (a w : Fin M → ℂ) :
    ‖a ⬝ᵥ w‖ ≤
      ‖(WithLp.toLp 2 a : EuclideanSpace ℂ (Fin M))‖ *
        ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin M))‖ := by
  rw [← inner_star_eq_dotProduct, ← norm_toLp_star a]
  exact norm_inner_le_norm _ _

/-- MRT optimality: `mrtBeamformer a` attains `a ⬝ᵥ mrtBeamformer a = ‖a‖₂`. -/
theorem dotProduct_mrtBeamformer (a : Fin M → ℂ) :
    a ⬝ᵥ mrtBeamformer a = (‖(WithLp.toLp 2 a : EuclideanSpace ℂ (Fin M))‖ : ℂ) := by
  rw [mrtBeamformer_def, dotProduct_smul, smul_eq_mul]
  have hsum : a ⬝ᵥ star a =
      ((‖(WithLp.toLp 2 a : EuclideanSpace ℂ (Fin M))‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_star_eq_dotProduct a (star a), inner_self_eq_norm_sq_to_K]
    simp [norm_toLp_star]
  rw [hsum]
  by_cases ha : (WithLp.toLp 2 a : EuclideanSpace ℂ (Fin M)) = 0
  · simp [ha]
  · have hnorm_ne : (‖(WithLp.toLp 2 a : EuclideanSpace ℂ (Fin M))‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
    push_cast
    field_simp

/-- Equivalent scalar channel magnitude `h = ‖(vᵀ diag(h₂) G + h_sdᵀ) w_opt‖` under MRT
beamforming. -/
@[nolint defsWithUnderscore]
def equivChannelMagnitude (v h₂ : Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    (h_sd : Fin M → ℂ) : ℝ :=
  ‖risEffectiveRow v h₂ G h_sd ⬝ᵥ mrtBeamformer (risEffectiveRow v h₂ G h_sd)‖

/-- Definitional unfolding of `equivChannelMagnitude`. -/
theorem equivChannelMagnitude_def (v h₂ : Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    (h_sd : Fin M → ℂ) :
    equivChannelMagnitude v h₂ G h_sd =
      ‖risEffectiveRow v h₂ G h_sd ⬝ᵥ mrtBeamformer (risEffectiveRow v h₂ G h_sd)‖ :=
  equivChannelMagnitude.eq_def v h₂ G h_sd

/-- Under MRT beamforming, the equivalent channel magnitude equals the Euclidean norm of the
effective channel row vector `risEffectiveRow v h₂ G h_sd`. -/
theorem equivChannelMagnitude_eq_norm (v h₂ : Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    (h_sd : Fin M → ℂ) :
    equivChannelMagnitude v h₂ G h_sd =
      ‖(WithLp.toLp 2 (risEffectiveRow v h₂ G h_sd) : EuclideanSpace ℂ (Fin M))‖ := by
  rw [equivChannelMagnitude_def, dotProduct_mrtBeamformer, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _)]

/-- Equivalent channel magnitude is nonnegative. -/
theorem equivChannelMagnitude_nonneg (v h₂ : Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    (h_sd : Fin M → ℂ) :
    0 ≤ equivChannelMagnitude v h₂ G h_sd :=
  norm_nonneg _

/-- MRT achieves the maximum equivalent channel magnitude over all unit-energy beamformers `w`. -/
theorem norm_effective_dotProduct_le_equivChannelMagnitude (v h₂ : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (h_sd w : Fin M → ℂ)
    (hw : ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin M))‖ ≤ 1) :
    ‖risEffectiveRow v h₂ G h_sd ⬝ᵥ w‖ ≤ equivChannelMagnitude v h₂ G h_sd := by
  rw [equivChannelMagnitude_eq_norm]
  calc
    ‖risEffectiveRow v h₂ G h_sd ⬝ᵥ w‖
        ≤ ‖(WithLp.toLp 2 (risEffectiveRow v h₂ G h_sd) : EuclideanSpace ℂ (Fin M))‖ *
            ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin M))‖ :=
          norm_dotProduct_le_norm _ _
    _ ≤ ‖(WithLp.toLp 2 (risEffectiveRow v h₂ G h_sd) : EuclideanSpace ℂ (Fin M))‖ * 1 :=
          mul_le_mul_of_nonneg_left hw (norm_nonneg _)
    _ = ‖(WithLp.toLp 2 (risEffectiveRow v h₂ G h_sd) : EuclideanSpace ℂ (Fin M))‖ := mul_one _

/-- For a single-antenna transmitter (`M = 1`), the equivalent channel magnitude reduces to the
modulus of the single composite channel scalar. -/
theorem equivChannelMagnitude_fin_one (v h₂ : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin 1) ℂ) (h_sd : Fin 1 → ℂ) :
    equivChannelMagnitude v h₂ G h_sd = ‖risEffectiveRow v h₂ G h_sd 0‖ := by
  rw [equivChannelMagnitude_eq_norm, EuclideanSpace.norm_eq]
  simp

/-- Instantaneous received signal-to-noise ratio `γ = (P_T / σSq) * h²`. -/
@[nolint defsWithUnderscore]
def instSNR (P_T σSq h : ℝ) : ℝ :=
  (P_T / σSq) * h ^ 2

/-- Definitional unfolding of `instSNR`. -/
theorem instSNR_def (P_T σSq h : ℝ) :
    instSNR P_T σSq h = (P_T / σSq) * h ^ 2 :=
  instSNR.eq_def P_T σSq h

/-- Instantaneous SNR is nonnegative whenever transmit power `P_T ≥ 0` and noise variance
`σSq > 0`. -/
theorem instSNR_nonneg {P_T σSq : ℝ} (hP : 0 ≤ P_T) (hσ : 0 < σSq) (h : ℝ) :
    0 ≤ instSNR P_T σSq h := by
  rw [instSNR_def]
  positivity

/-- In the noiseless case (`ntilde = 0`) with unit-modulus transmitted symbol (`‖x‖ = 1`), MRT
beamforming yields received signal power `P_T * h²`. -/
theorem norm_sq_risBasebandSignal_mrt_noiseless {P_T : ℝ} (hP : 0 ≤ P_T)
    (h₂ : Fin N → ℂ) (φ : Fin N → ℝ) (G : Matrix (Fin N) (Fin M) ℂ)
    (h_sd : Fin M → ℂ) {x : ℂ} (hx : ‖x‖ = 1) :
    let v : Fin N → ℂ := fun n ↦ Complex.exp (Complex.I * (φ n : ℂ))
    ‖risBasebandSignal P_T h₂ φ G h_sd
        (mrtBeamformer (risEffectiveRow v h₂ G h_sd)) x 0‖ ^ 2 =
      P_T * equivChannelMagnitude v h₂ G h_sd ^ 2 := by
  intro v
  rw [risBasebandSignal_eq_effective, add_zero, norm_mul, norm_mul, hx, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg P_T),
    ← equivChannelMagnitude_def, mul_pow, Real.sq_sqrt hP]

/-- Under MRT beamforming with unit-modulus transmitted symbol and `σSq ≠ 0`, the noiseless
received signal power equals `σSq` times the instantaneous SNR. -/
theorem norm_sq_risBasebandSignal_mrt_noiseless_eq_mul_instSNR {P_T σSq : ℝ}
    (hP : 0 ≤ P_T) (hσ : σSq ≠ 0) (h₂ : Fin N → ℂ) (φ : Fin N → ℝ)
    (G : Matrix (Fin N) (Fin M) ℂ) (h_sd : Fin M → ℂ) {x : ℂ} (hx : ‖x‖ = 1) :
    let v : Fin N → ℂ := fun n ↦ Complex.exp (Complex.I * (φ n : ℂ))
    ‖risBasebandSignal P_T h₂ φ G h_sd
        (mrtBeamformer (risEffectiveRow v h₂ G h_sd)) x 0‖ ^ 2 =
      σSq * instSNR P_T σSq (equivChannelMagnitude v h₂ G h_sd) := by
  intro v
  rw [norm_sq_risBasebandSignal_mrt_noiseless hP h₂ φ G h_sd hx, instSNR_def]
  dsimp only [v]
  field_simp

/-- Scalar circularly symmetric complex Gaussian distribution `CN(0, σSq)` for the additive white
Gaussian receiver noise `ñ`. -/
@[nolint defsWithUnderscore]
def awgnNoiseLaw (σSq : ℝ) : Measure ℂ :=
  (properComplexGaussianMeasure (0 : Unit → ℂ) (Matrix.of fun _ _ ↦ (σSq : ℂ))).map (fun f ↦ f ())

/-- Definitional unfolding of `awgnNoiseLaw`. -/
theorem awgnNoiseLaw_def (σSq : ℝ) :
    awgnNoiseLaw σSq =
      (properComplexGaussianMeasure (0 : Unit → ℂ) (Matrix.of fun _ _ ↦ (σSq : ℂ))).map
        (fun f ↦ f ()) :=
  awgnNoiseLaw.eq_def σSq

/-- The scalar circularly symmetric complex Gaussian noise law `awgnNoiseLaw σSq` is a probability
measure on `ℂ`. -/
theorem isProbabilityMeasure_awgnNoiseLaw (σSq : ℝ) :
    IsProbabilityMeasure (awgnNoiseLaw σSq) := by
  rw [awgnNoiseLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply ()).aemeasurable).mpr
    inferInstance

private lemma complexGaussianRealCovariance_scalar (v : ℝ) :
    complexGaussianRealCovariance (Matrix.of fun (_ _ : Unit) ↦ (v : ℂ)) =
      (v / 2) • (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ) := by
  ext a b
  cases a with
  | inl a =>
    cases b with
    | inl b => simp [complexGaussianRealCovariance_inl_inl]
    | inr b => simp [complexGaussianRealCovariance_inl_inr]
  | inr a =>
    cases b with
    | inl b => simp [complexGaussianRealCovariance_inr_inl]
    | inr b => simp [complexGaussianRealCovariance_inr_inr]

private lemma norm_complexToRealEuclidean_symm_unit (x : EuclideanSpace ℝ (Unit ⊕ Unit)) :
    ‖(TauCeti.complexToRealEuclidean Unit).symm x ()‖ = ‖x‖ := by
  have hsq : ‖(TauCeti.complexToRealEuclidean Unit).symm x ()‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      TauCeti.complexToRealEuclidean_symm_apply_re,
      TauCeti.complexToRealEuclidean_symm_apply_im, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [sq, Fintype.sum_sum_type]
  nlinarith [norm_nonneg ((TauCeti.complexToRealEuclidean Unit).symm x ()), norm_nonneg x]

private lemma scalar_properComplexGaussianMeasure_map_eq (v : ℝ) :
    (properComplexGaussianMeasure (0 : Unit → ℂ) (Matrix.of fun _ _ ↦ (v : ℂ))).map
        (fun f ↦ f ()) =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Unit ⊕ Unit))
        ((v / 2) • (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ))).map
        (fun x ↦ (TauCeti.complexToRealEuclidean Unit).symm x ()) := by
  rw [properComplexGaussianMeasure_def, map_zero, complexGaussianRealCovariance_scalar,
    Measure.map_map (measurable_pi_apply ())
      (TauCeti.complexToRealEuclidean Unit).symm.continuous.measurable]
  rfl

private lemma integral_id_scalar_properComplexGaussianMeasure (v : ℝ) :
    ∫ z, z ∂((properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.of fun _ _ ↦ (v : ℂ))).map (fun f ↦ f ())) = 0 := by
  let μ := properComplexGaussianMeasure (0 : Unit → ℂ) (Matrix.of fun _ _ ↦ (v : ℂ))
  have hint : Integrable (id : (Unit → ℂ) → (Unit → ℂ)) μ :=
    (ProbabilityTheory.IsGaussian.memLp_id μ 1 ENNReal.one_ne_top).integrable le_rfl
  rw [integral_map (measurable_pi_apply ()).aemeasurable
    (aestronglyMeasurable_id : AEStronglyMeasurable (fun z : ℂ ↦ z) _)]
  have hproj :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ↦ ℂ) ()).integral_comp_comm hint
  simpa [μ, integral_id_properComplexGaussianMeasure] using hproj

private lemma integral_norm_sq_scalar_properComplexGaussianMeasure {v : ℝ} (hv : 0 ≤ v) :
    ∫ z, ‖z‖ ^ 2 ∂((properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.of fun _ _ ↦ (v : ℂ))).map (fun f ↦ f ())) = v := by
  rw [scalar_properComplexGaussianMeasure_map_eq]
  let S : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ := (v / 2) • 1
  let e : EuclideanSpace ℝ (Unit ⊕ Unit) → ℂ :=
    fun x ↦ (TauCeti.complexToRealEuclidean Unit).symm x ()
  have he_meas : Measurable e :=
    (measurable_pi_apply ()).comp
      (TauCeti.complexToRealEuclidean Unit).symm.continuous.measurable
  have hnorm_meas : AEStronglyMeasurable (fun z : ℂ ↦ ‖z‖ ^ 2)
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Unit ⊕ Unit)) S).map e) :=
    (continuous_norm.pow 2).aestronglyMeasurable
  rw [integral_map he_meas.aemeasurable hnorm_meas]
  have hcongr :
      ∫ x, ‖e x‖ ^ 2 ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Unit ⊕ Unit)) S) =
        ∫ x, ‖x - 0‖ ^ 2 ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Unit ⊕ Unit)) S) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [sub_zero, norm_complexToRealEuclidean_symm_unit]
  rw [hcongr]
  have hS : S.PosSemidef := Matrix.PosSemidef.one.smul (by linarith)
  have hmem : MemLp id 2 (multivariateGaussian (0 : EuclideanSpace ℝ (Unit ⊕ Unit)) S) :=
    ProbabilityTheory.IsGaussian.memLp_id _ 2 (by norm_num)
  rw [TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix _ hmem 0,
    ProbabilityTheory.integral_id_multivariateGaussian,
    TauCeti.Probability.covMatrix_multivariateGaussian 0 hS]
  simp only [sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add, S, Matrix.trace_smul, Matrix.trace_one, Fintype.card_sum, Fintype.card_unique,
    smul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

/-- The additive white Gaussian receiver noise `ñ ~ CN(0, σSq)` has zero mean. -/
theorem integral_id_awgnNoiseLaw (σSq : ℝ) :
    ∫ z, z ∂(awgnNoiseLaw σSq) = 0 := by
  rw [awgnNoiseLaw_def]
  exact integral_id_scalar_properComplexGaussianMeasure σSq

/-- For `0 ≤ σSq`, the additive white Gaussian receiver noise `ñ ~ CN(0, σSq)` has mean power
`E[‖ñ‖²] = σSq`. -/
theorem integral_norm_sq_awgnNoiseLaw {σSq : ℝ} (hσ : 0 ≤ σSq) :
    ∫ z, ‖z‖ ^ 2 ∂(awgnNoiseLaw σSq) = σSq := by
  rw [awgnNoiseLaw_def]
  exact integral_norm_sq_scalar_properComplexGaussianMeasure hσ

private lemma exp_neg_I_mul_arg_mul_self_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    Complex.exp (-Complex.I * (Complex.arg z : ℂ)) * z = (‖z‖ : ℂ) := by
  have hnorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hunit : z / (‖z‖ : ℂ) = Complex.exp (Complex.I * (Complex.arg z : ℂ)) := by
    rw [div_eq_iff hnorm, mul_comm (Complex.exp _), mul_comm Complex.I]
    exact (Complex.norm_mul_exp_arg_mul_I z).symm
  calc
    Complex.exp (-Complex.I * (Complex.arg z : ℂ)) * z
        = (‖z‖ : ℂ) * (Complex.exp (-Complex.I * (Complex.arg z : ℂ)) * (z / (‖z‖ : ℂ))) := by
          rw [mul_left_comm, mul_div_cancel₀ _ hnorm]
    _ = (‖z‖ : ℂ) * Complex.exp 0 := by
          rw [hunit, ← Complex.exp_add]
          congr 2
          ring
    _ = (‖z‖ : ℂ) := by simp

private lemma self_eq_exp_I_mul_arg_mul_norm_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    z = Complex.exp (Complex.I * (Complex.arg z : ℂ)) * (‖z‖ : ℂ) := by
  have h := congrArg (fun w ↦ Complex.exp (Complex.I * (Complex.arg z : ℂ)) * w)
    (exp_neg_I_mul_arg_mul_self_of_ne_zero hz)
  rw [← mul_assoc, ← Complex.exp_add] at h
  have hzero : Complex.I * (Complex.arg z : ℂ) + -Complex.I * (Complex.arg z : ℂ) = 0 := by ring
  rw [hzero, Complex.exp_zero, one_mul] at h
  exact h

/-- Single-antenna (`M = 1`) RIS phase-cancellation identity: setting
`φ_n = ∠h_sd(0) - ∠G_{n,0} - ∠h_{2,n} + Θ_n` aligns the phase of the direct channel with every
reflected path, leaving only the residual RIS phase shifts `Θ_n` on nonnegative path magnitudes. -/
theorem single_antenna_phase_cancellation (N : ℕ) (h₂ : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin 1) ℂ) (h_sd : Fin 1 → ℂ) (Θ : Fin N → ℝ)
    (hh₂ : ∀ n, h₂ n ≠ 0) (hG : ∀ n, G n 0 ≠ 0) (hsd : h_sd 0 ≠ 0) :
    let φ : Fin N → ℝ := fun n ↦
      Complex.arg (h_sd 0) - Complex.arg (G n 0) - Complex.arg (h₂ n) + Θ n
    ‖risEffectiveRow (fun n ↦ Complex.exp (Complex.I * (φ n : ℂ))) h₂ G h_sd 0‖ =
      ‖(∑ n : Fin N, Complex.exp (Complex.I * (Θ n : ℂ)) * ((‖h₂ n‖ * ‖G n 0‖ : ℝ) : ℂ)) +
        (‖h_sd 0‖ : ℂ)‖ := by
  intro φ
  have hterm : ∀ n : Fin N,
      Complex.exp (Complex.I * (φ n : ℂ)) * h₂ n * G n 0 =
        Complex.exp (Complex.I * (Complex.arg (h_sd 0) : ℂ)) *
          (Complex.exp (Complex.I * (Θ n : ℂ)) * ((‖h₂ n‖ * ‖G n 0‖ : ℝ) : ℂ)) := by
    intro n
    have harg :
        Complex.I * (φ n : ℂ) =
          Complex.I * (Complex.arg (h_sd 0) : ℂ) +
            (Complex.I * (Θ n : ℂ) +
              (-Complex.I * (Complex.arg (h₂ n) : ℂ) +
                -Complex.I * (Complex.arg (G n 0) : ℂ))) := by
      simp only [φ]
      push_cast
      ring
    calc
      Complex.exp (Complex.I * (φ n : ℂ)) * h₂ n * G n 0
          = (Complex.exp (Complex.I * (Complex.arg (h_sd 0) : ℂ)) *
              (Complex.exp (Complex.I * (Θ n : ℂ)) *
                (Complex.exp (-Complex.I * (Complex.arg (h₂ n) : ℂ)) *
                  Complex.exp (-Complex.I * (Complex.arg (G n 0) : ℂ))))) *
              h₂ n * G n 0 := by
            rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_add]
      _ = Complex.exp (Complex.I * (Complex.arg (h_sd 0) : ℂ)) *
            (Complex.exp (Complex.I * (Θ n : ℂ)) *
              ((Complex.exp (-Complex.I * (Complex.arg (h₂ n) : ℂ)) * h₂ n) *
                (Complex.exp (-Complex.I * (Complex.arg (G n 0) : ℂ)) * G n 0))) := by ring
      _ = Complex.exp (Complex.I * (Complex.arg (h_sd 0) : ℂ)) *
            (Complex.exp (Complex.I * (Θ n : ℂ)) * ((‖h₂ n‖ * ‖G n 0‖ : ℝ) : ℂ)) := by
          rw [exp_neg_I_mul_arg_mul_self_of_ne_zero (hh₂ n),
            exp_neg_I_mul_arg_mul_self_of_ne_zero (hG n), Complex.ofReal_mul]
  have hrow :
      risEffectiveRow (fun n ↦ Complex.exp (Complex.I * (φ n : ℂ))) h₂ G h_sd 0 =
        Complex.exp (Complex.I * (Complex.arg (h_sd 0) : ℂ)) *
          ((∑ n : Fin N, Complex.exp (Complex.I * (Θ n : ℂ)) * ((‖h₂ n‖ * ‖G n 0‖ : ℝ) : ℂ)) +
            (‖h_sd 0‖ : ℂ)) := by
    calc
      risEffectiveRow (fun n ↦ Complex.exp (Complex.I * (φ n : ℂ))) h₂ G h_sd 0
          = (∑ n : Fin N, Complex.exp (Complex.I * (φ n : ℂ)) * h₂ n * G n 0) + h_sd 0 :=
            risEffectiveRow_apply _ _ _ _ _
      _ = (∑ n : Fin N, Complex.exp (Complex.I * (Complex.arg (h_sd 0) : ℂ)) *
            (Complex.exp (Complex.I * (Θ n : ℂ)) * ((‖h₂ n‖ * ‖G n 0‖ : ℝ) : ℂ))) +
          Complex.exp (Complex.I * (Complex.arg (h_sd 0) : ℂ)) * (‖h_sd 0‖ : ℂ) := by
            have h1 :
                (∑ n : Fin N, Complex.exp (Complex.I * (φ n : ℂ)) * h₂ n * G n 0) =
                  ∑ n : Fin N, Complex.exp (Complex.I * (Complex.arg (h_sd 0) : ℂ)) *
                    (Complex.exp (Complex.I * (Θ n : ℂ)) * ((‖h₂ n‖ * ‖G n 0‖ : ℝ) : ℂ)) :=
              Finset.sum_congr rfl fun n _ ↦ hterm n
            have h2 : h_sd 0 =
                Complex.exp (Complex.I * (Complex.arg (h_sd 0) : ℂ)) * (‖h_sd 0‖ : ℂ) :=
              self_eq_exp_I_mul_arg_mul_norm_of_ne_zero hsd
            exact congrArg₂ (· + ·) h1 h2
      _ = Complex.exp (Complex.I * (Complex.arg (h_sd 0) : ℂ)) *
            ((∑ n : Fin N, Complex.exp (Complex.I * (Θ n : ℂ)) * ((‖h₂ n‖ * ‖G n 0‖ : ℝ) : ℂ)) +
              (‖h_sd 0‖ : ℂ)) := by
            rw [← Finset.mul_sum, ← mul_add]
  rw [hrow, norm_mul, mul_comm Complex.I, Complex.norm_exp_mul_I]
  simp

end BasebandModel

/-! ### Correlated Rayleigh Fading and Spatial Correlation Matrix (Section II-A, Eqs. (4)–(5)) -/

section CorrelatedRayleigh

open PaperLib.MeasureTheory

/-- Normalized sinc function `\sinc(w) = \sin(\pi w) / (\pi w)` with value `1` at `0`. -/
@[nolint defsWithUnderscore]
def risNormalizedSinc (w : ℝ) : ℝ :=
  Real.sinc (Real.pi * w)

/-- Definitional unfolding of `risNormalizedSinc`. -/
theorem risNormalizedSinc_def (w : ℝ) :
    risNormalizedSinc w = Real.sinc (Real.pi * w) :=
  risNormalizedSinc.eq_def w

@[simp]
theorem risNormalizedSinc_zero : risNormalizedSinc 0 = 1 := by
  simp [risNormalizedSinc_def]

/-- Value of `risNormalizedSinc` at nonzero arguments: `\sin(\pi w) / (\pi w)`. -/
theorem risNormalizedSinc_of_ne_zero {w : ℝ} (hw : w ≠ 0) :
    risNormalizedSinc w = Real.sin (Real.pi * w) / (Real.pi * w) := by
  rw [risNormalizedSinc_def, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hw)]

/-- Evenness of `risNormalizedSinc`: `\sinc(-w) = \sinc(w)`. -/
theorem risNormalizedSinc_neg (w : ℝ) : risNormalizedSinc (-w) = risNormalizedSinc w := by
  simp [risNormalizedSinc_def, mul_neg, Real.sinc_neg]

/-- Uniform bound `|\sinc(w)| ≤ 1` for `risNormalizedSinc`. -/
theorem abs_risNormalizedSinc_le_one (w : ℝ) : |risNormalizedSinc w| ≤ 1 := by
  rw [risNormalizedSinc_def]
  exact Real.abs_sinc_le_one _

/-- 3D Euclidean position `u_ζ = (0, (ζ mod N_H) d_H, ⌊ζ / N_H⌋ d_V)` of the `ζ`-th element of an
`N_V × N_H` rectangular RIS array indexed `0`-based by `Fin (N_V * N_H)`. -/
@[nolint defsWithUnderscore]
def risElementPos (N_V N_H : ℕ) (d_H d_V : ℝ) (ζ : Fin (N_V * N_H)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, ((ζ.val % N_H : ℕ) : ℝ) * d_H, ((ζ.val / N_H : ℕ) : ℝ) * d_V]

/-- Definitional unfolding of `risElementPos`. -/
theorem risElementPos_def (N_V N_H : ℕ) (d_H d_V : ℝ) (ζ : Fin (N_V * N_H)) :
    risElementPos N_V N_H d_H d_V ζ =
      WithLp.toLp 2 ![0, ((ζ.val % N_H : ℕ) : ℝ) * d_H, ((ζ.val / N_H : ℕ) : ℝ) * d_V] :=
  risElementPos.eq_def N_V N_H d_H d_V ζ

/-- General 3D isotropic sinc kernel matrix `K_{a,b} = Real.sinc (c * ‖u a - u b‖)`. -/
@[nolint defsWithUnderscore]
def sincKernelMatrix {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin 3)) (c : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun a b ↦ Real.sinc (c * ‖u a - u b‖)

/-- Definitional unfolding of `sincKernelMatrix`. -/
theorem sincKernelMatrix_def {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    sincKernelMatrix u c = Matrix.of fun a b ↦ Real.sinc (c * ‖u a - u b‖) :=
  sincKernelMatrix.eq_def u c

@[simp]
theorem sincKernelMatrix_apply {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin 3)) (c : ℝ) (a b : ι) :
    sincKernelMatrix u c a b = Real.sinc (c * ‖u a - u b‖) := by
  rw [sincKernelMatrix_def]
  rfl

private lemma cexp_sphere_sinc_kernel (u : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    ∫ z : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-Complex.I * ↑⟪c • u, z⟫_ℝ) ∂(waveFundSolMeasure 1) =
      (Real.sinc (c * ‖u‖) : ℂ) := by
  have h := integral_cexp_waveFundSolMeasure (zero_le_one' ℝ) (c • u)
  rw [waveFundSolFourier_eq_mul_sinc, one_mul, one_mul, norm_smul, Real.norm_eq_abs] at h
  by_cases hc : 0 ≤ c
  · rwa [abs_of_nonneg hc] at h
  · have hc' : c < 0 := lt_of_not_ge hc
    rw [abs_of_neg hc', neg_mul, Real.sinc_neg] at h
    exact h

private lemma star_cexp_I_mul_ofReal (r : ℝ) :
    star (Complex.exp (Complex.I * (r : ℂ))) = Complex.exp (-Complex.I * (r : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp

private lemma integrable_finset_sum_local {ι : Type*} (s : Finset ι)
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {F : ι → EuclideanSpace ℝ (Fin 3) → ℂ}
    (hF : ∀ a ∈ s, Integrable (F a) μ) :
    Integrable (fun z ↦ ∑ a ∈ s, F a z) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb))

private lemma integral_finset_sum_local {ι : Type*} (s : Finset ι)
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {F : ι → EuclideanSpace ℝ (Fin 3) → ℂ}
    (hF : ∀ a ∈ s, Integrable (F a) μ) :
    ∫ z, (∑ a ∈ s, F a z) ∂μ = ∑ a ∈ s, ∫ z, F a z ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hF a (Finset.mem_insert_self a s))
      (integrable_finset_sum_local s fun b hb ↦ hF b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb)]

private lemma continuous_finset_sum_local {ι : Type*} (s : Finset ι)
    {F : ι → EuclideanSpace ℝ (Fin 3) → ℂ} (hF : ∀ a ∈ s, Continuous (F a)) :
    Continuous fun z ↦ ∑ a ∈ s, F a z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb))

/-- Bochner / Clarke 3D isotropic representation: for any finite collection of 3D points `u`,
the kernel matrix `(Real.sinc (c * ‖u a - u b‖))` is positive semidefinite over `ℂ`. -/
theorem posSemidef_sincKernelMatrix_complex {ι : Type*} [Finite ι]
    (u : ι → EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    ((sincKernelMatrix u c).map Complex.ofReal).PosSemidef := by
  let _ := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext a b
    simp [sincKernelMatrix_apply, norm_sub_rev]
  · intro x
    let μ : Measure (EuclideanSpace ℝ (Fin 3)) := waveFundSolMeasure 1
    let g : ι → EuclideanSpace ℝ (Fin 3) → ℂ := fun a z ↦
      x a * Complex.exp (Complex.I * ↑⟪c • u a, z⟫_ℝ)
    have hcont_g : ∀ a, Continuous (g a) := fun a ↦ by fun_prop
    have hint_pair : ∀ a b, Integrable (fun z ↦ star (g a z) * g b z) μ := by
      intro a b
      refine Integrable.of_bound ((hcont_g a).star.mul (hcont_g b)).aestronglyMeasurable
        (‖x a‖ * ‖x b‖) (ae_of_all _ fun z ↦ ?_)
      have hnorm : ∀ w : ι, ‖g w z‖ = ‖x w‖ := fun w ↦ by
        simp [g, mul_comm Complex.I, Complex.norm_exp_mul_I]
      rw [norm_mul, norm_star, hnorm a, hnorm b]
    have hpair_eq : ∀ a b z,
        star (g a z) * g b z =
          star (x a) * x b * Complex.exp (-Complex.I * ↑⟪c • (u a - u b), z⟫_ℝ) := by
      intro a b z
      simp only [g, star_mul', star_cexp_I_mul_ofReal]
      calc
        star (x a) * Complex.exp (-Complex.I * ↑⟪c • u a, z⟫_ℝ) *
            (x b * Complex.exp (Complex.I * ↑⟪c • u b, z⟫_ℝ))
            = star (x a) * x b *
                (Complex.exp (-Complex.I * ↑⟪c • u a, z⟫_ℝ) *
                  Complex.exp (Complex.I * ↑⟪c • u b, z⟫_ℝ)) := by ring
        _ = star (x a) * x b * Complex.exp (-Complex.I * ↑⟪c • (u a - u b), z⟫_ℝ) := by
          rw [← Complex.exp_add, smul_sub, inner_sub_left]
          congr 2
          push_cast
          ring
    have hquad_eq :
        star x ⬝ᵥ (((sincKernelMatrix u c).map Complex.ofReal) *ᵥ x) =
          ∫ z, (∑ a : ι, ∑ b : ι, star (g a z) * g b z) ∂μ := by
      calc
        star x ⬝ᵥ (((sincKernelMatrix u c).map Complex.ofReal) *ᵥ x)
            = ∑ a : ι, ∑ b : ι, star (x a) * x b * (Real.sinc (c * ‖u a - u b‖) : ℂ) := by
          simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.map_apply,
            sincKernelMatrix_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          ring
        _ = ∑ a : ι, ∑ b : ι,
              ∫ z, star (x a) * x b *
                Complex.exp (-Complex.I * ↑⟪c • (u a - u b), z⟫_ℝ) ∂μ := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [integral_const_mul, cexp_sphere_sinc_kernel]
        _ = ∑ a : ι, ∑ b : ι, ∫ z, star (g a z) * g b z ∂μ := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          refine integral_congr_ae (ae_of_all _ fun z ↦ (hpair_eq a b z).symm)
        _ = ∑ a : ι, ∫ z, (∑ b : ι, star (g a z) * g b z) ∂μ := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          exact (integral_finset_sum_local Finset.univ fun b _ ↦ hint_pair a b).symm
        _ = ∫ z, (∑ a : ι, ∑ b : ι, star (g a z) * g b z) ∂μ := by
          refine (integral_finset_sum_local Finset.univ fun a _ ↦ ?_).symm
          exact integrable_finset_sum_local Finset.univ fun b _ ↦ hint_pair a b
    have hnormSq_eq : ∀ z,
        (∑ a : ι, ∑ b : ι, star (g a z) * g b z) =
          ((Complex.normSq (∑ a : ι, g a z) : ℝ) : ℂ) := by
      intro z
      rw [← Finset.sum_mul_sum, ← star_sum, mul_comm, Complex.star_def, Complex.mul_conj]
    have hint_normSq : Integrable (fun z ↦ Complex.normSq (∑ a : ι, g a z)) μ := by
      have hcont_sum : Continuous fun z ↦ ∑ a : ι, g a z :=
        continuous_finset_sum_local Finset.univ fun a _ ↦ hcont_g a
      refine Integrable.of_bound
        (Complex.continuous_normSq.comp hcont_sum).aestronglyMeasurable
        ((∑ a : ι, ‖x a‖) ^ 2) (ae_of_all _ fun z ↦ ?_)
      have hbd : ‖∑ a : ι, g a z‖ ≤ ∑ a : ι, ‖x a‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
        simp [g, mul_comm Complex.I, Complex.norm_exp_mul_I]
      rw [Real.norm_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
    have hnonneg : 0 ≤ ∫ z, Complex.normSq (∑ a : ι, g a z) ∂μ :=
      integral_nonneg fun z ↦ Complex.normSq_nonneg _
    have hint_coe : ∫ z, ((Complex.normSq (∑ a : ι, g a z) : ℝ) : ℂ) ∂μ =
        ((∫ z, Complex.normSq (∑ a : ι, g a z) ∂μ : ℝ) : ℂ) := by
      simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint_normSq
    rw [hquad_eq]
    simp_rw [hnormSq_eq]
    rw [hint_coe]
    exact Complex.nonneg_iff.mpr ⟨by simpa using hnonneg, rfl⟩

/-- Real 3D isotropic sinc kernel matrix `(Real.sinc (c * ‖u a - u b‖))` is positive semidefinite
over `ℝ`. -/
theorem posSemidef_sincKernelMatrix {ι : Type*} [Finite ι]
    (u : ι → EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    (sincKernelMatrix u c).PosSemidef := by
  let _ := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext a b
    simp [sincKernelMatrix_apply, norm_sub_rev]
  · intro x
    have hC := (posSemidef_sincKernelMatrix_complex u c).dotProduct_mulVec_nonneg
      (fun a ↦ (x a : ℂ))
    have hre : ((star (fun a ↦ (x a : ℂ)) ⬝ᵥ
        (((sincKernelMatrix u c).map Complex.ofReal) *ᵥ fun a ↦ (x a : ℂ))).re) =
        star x ⬝ᵥ (sincKernelMatrix u c *ᵥ x) := by
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    have h0 : 0 ≤ (star (fun a ↦ (x a : ℂ)) ⬝ᵥ
        (((sincKernelMatrix u c).map Complex.ofReal) *ᵥ fun a ↦ (x a : ℂ))).re := by
      simpa using (Complex.nonneg_iff.mp hC).1
    linarith [hre, h0]

/-- Spatial correlation matrix `R ∈ ℝ^{N × N}` of an `N_V × N_H` rectangular RIS array under
3D isotropic scattering: `r_{a,b} = \sinc(2 ‖u_a - u_b‖ / λ)` using `risNormalizedSinc`. -/
@[nolint defsWithUnderscore]
def risSpatialCorrelation (N_V N_H : ℕ) (d_H d_V lam : ℝ) :
    Matrix (Fin (N_V * N_H)) (Fin (N_V * N_H)) ℝ :=
  Matrix.of fun a b ↦
    risNormalizedSinc
      (2 * ‖risElementPos N_V N_H d_H d_V a - risElementPos N_V N_H d_H d_V b‖ / lam)

/-- Definitional unfolding of `risSpatialCorrelation`. -/
theorem risSpatialCorrelation_def (N_V N_H : ℕ) (d_H d_V lam : ℝ) :
    risSpatialCorrelation N_V N_H d_H d_V lam =
      Matrix.of fun a b ↦
        risNormalizedSinc
          (2 * ‖risElementPos N_V N_H d_H d_V a - risElementPos N_V N_H d_H d_V b‖ / lam) :=
  risSpatialCorrelation.eq_def N_V N_H d_H d_V lam

@[simp]
theorem risSpatialCorrelation_apply (N_V N_H : ℕ) (d_H d_V lam : ℝ)
    (a b : Fin (N_V * N_H)) :
    risSpatialCorrelation N_V N_H d_H d_V lam a b =
      risNormalizedSinc
        (2 * ‖risElementPos N_V N_H d_H d_V a - risElementPos N_V N_H d_H d_V b‖ / lam) := by
  rw [risSpatialCorrelation_def]
  rfl

/-- Identifies `risSpatialCorrelation` with `sincKernelMatrix` scaled by `2π / λ`. -/
theorem risSpatialCorrelation_eq_sincKernelMatrix (N_V N_H : ℕ) (d_H d_V lam : ℝ) :
    risSpatialCorrelation N_V N_H d_H d_V lam =
      sincKernelMatrix (risElementPos N_V N_H d_H d_V) (2 * Real.pi / lam) := by
  ext a b
  simp only [risSpatialCorrelation_apply, sincKernelMatrix_apply, risNormalizedSinc_def]
  congr 1
  ring

/-- The RIS spatial correlation matrix `R` is symmetric. -/
theorem risSpatialCorrelation_symm (N_V N_H : ℕ) (d_H d_V lam : ℝ) :
    (risSpatialCorrelation N_V N_H d_H d_V lam).IsSymm := by
  ext a b
  simp [norm_sub_rev]

/-- Diagonal entries of the RIS spatial correlation matrix equal `1`. -/
theorem risSpatialCorrelation_diag (N_V N_H : ℕ) (d_H d_V lam : ℝ) (a : Fin (N_V * N_H)) :
    risSpatialCorrelation N_V N_H d_H d_V lam a a = 1 := by
  simp

/-- Every entry of `risSpatialCorrelation` has absolute value at most `1`. -/
theorem abs_risSpatialCorrelation_le_one (N_V N_H : ℕ) (d_H d_V lam : ℝ)
    (a b : Fin (N_V * N_H)) :
    |risSpatialCorrelation N_V N_H d_H d_V lam a b| ≤ 1 := by
  rw [risSpatialCorrelation_apply]
  exact abs_risNormalizedSinc_le_one _

/-- The RIS spatial correlation matrix `risSpatialCorrelation` is positive semidefinite over `ℝ`. -/
theorem posSemidef_risSpatialCorrelation (N_V N_H : ℕ) (d_H d_V lam : ℝ) :
    (risSpatialCorrelation N_V N_H d_H d_V lam).PosSemidef := by
  rw [risSpatialCorrelation_eq_sincKernelMatrix]
  exact posSemidef_sincKernelMatrix _ _

/-- The complex-valued RIS spatial correlation matrix `risSpatialCorrelation` is Hermitian positive
semidefinite over `ℂ`. -/
theorem posSemidef_risSpatialCorrelation_complex (N_V N_H : ℕ) (d_H d_V lam : ℝ) :
    ((risSpatialCorrelation N_V N_H d_H d_V lam).map Complex.ofReal).PosSemidef := by
  rw [risSpatialCorrelation_eq_sincKernelMatrix]
  exact posSemidef_sincKernelMatrix_complex _ _

/-- Complex spatial covariance matrix `(d_H * d_V * β) • R` for an RIS link with element dimensions
`d_H, d_V` and path-loss attenuation `β`. -/
@[nolint defsWithUnderscore]
def risChannelCovMatrix (N_V N_H : ℕ) (β d_H d_V lam : ℝ) :
    Matrix (Fin (N_V * N_H)) (Fin (N_V * N_H)) ℂ :=
  ((d_H * d_V * β : ℝ) : ℂ) •
    (risSpatialCorrelation N_V N_H d_H d_V lam).map Complex.ofReal

/-- Definitional unfolding of `risChannelCovMatrix`. -/
theorem risChannelCovMatrix_def (N_V N_H : ℕ) (β d_H d_V lam : ℝ) :
    risChannelCovMatrix N_V N_H β d_H d_V lam =
      ((d_H * d_V * β : ℝ) : ℂ) •
        (risSpatialCorrelation N_V N_H d_H d_V lam).map Complex.ofReal :=
  risChannelCovMatrix.eq_def N_V N_H β d_H d_V lam

/-- For `d_H ≥ 0`, `d_V ≥ 0`, and `β ≥ 0`, `risChannelCovMatrix` is positive semidefinite over
`ℂ`. -/
theorem posSemidef_risChannelCovMatrix (N_V N_H : ℕ) {β d_H d_V : ℝ}
    (hβ : 0 ≤ β) (hdH : 0 ≤ d_H) (hdV : 0 ≤ d_V) (lam : ℝ) :
    (risChannelCovMatrix N_V N_H β d_H d_V lam).PosSemidef := by
  rw [risChannelCovMatrix_def]
  have hnonneg : 0 ≤ d_H * d_V * β := by positivity
  exact (posSemidef_risSpatialCorrelation_complex N_V N_H d_H d_V lam).smul
    (Complex.nonneg_iff.mpr ⟨by simpa using hnonneg, rfl⟩)

/-- Complex isotropic covariance matrix `β_sd • I_M` for the direct `M`-antenna channel. -/
@[nolint defsWithUnderscore]
def directChannelCovMatrix (M : ℕ) (β_sd : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  (β_sd : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)

/-- Definitional unfolding of `directChannelCovMatrix`. -/
theorem directChannelCovMatrix_def (M : ℕ) (β_sd : ℝ) :
    directChannelCovMatrix M β_sd = (β_sd : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) :=
  directChannelCovMatrix.eq_def M β_sd

/-- Direct transmitter-to-receiver circularly symmetric complex Gaussian distribution
`CN(0_M, β_sd I_M)`. -/
@[nolint defsWithUnderscore]
def directChannelLaw (M : ℕ) (β_sd : ℝ) : Measure (Fin M → ℂ) :=
  properComplexGaussianMeasure 0 (directChannelCovMatrix M β_sd)

/-- Definitional unfolding of `directChannelLaw`. -/
theorem directChannelLaw_def (M : ℕ) (β_sd : ℝ) :
    directChannelLaw M β_sd =
      properComplexGaussianMeasure 0 (directChannelCovMatrix M β_sd) :=
  directChannelLaw.eq_def M β_sd

/-- RIS-to-receiver spatially correlated Rayleigh distribution `CN(0_N, (d_H d_V β₂) R)`. -/
@[nolint defsWithUnderscore]
def risToDestChannelLaw (N_V N_H : ℕ) (β₂ d_H d_V lam : ℝ) :
    Measure (Fin (N_V * N_H) → ℂ) :=
  properComplexGaussianMeasure 0 (risChannelCovMatrix N_V N_H β₂ d_H d_V lam)

/-- Definitional unfolding of `risToDestChannelLaw`. -/
theorem risToDestChannelLaw_def (N_V N_H : ℕ) (β₂ d_H d_V lam : ℝ) :
    risToDestChannelLaw N_V N_H β₂ d_H d_V lam =
      properComplexGaussianMeasure 0 (risChannelCovMatrix N_V N_H β₂ d_H d_V lam) :=
  risToDestChannelLaw.eq_def N_V N_H β₂ d_H d_V lam

/-- Transmitter-to-RIS column spatially correlated Rayleigh distribution
`CN(0_N, (d_H d_V β₁) R)`. -/
@[nolint defsWithUnderscore]
def srcToRisColumnLaw (N_V N_H : ℕ) (β₁ d_H d_V lam : ℝ) :
    Measure (Fin (N_V * N_H) → ℂ) :=
  properComplexGaussianMeasure 0 (risChannelCovMatrix N_V N_H β₁ d_H d_V lam)

/-- Definitional unfolding of `srcToRisColumnLaw`. -/
theorem srcToRisColumnLaw_def (N_V N_H : ℕ) (β₁ d_H d_V lam : ℝ) :
    srcToRisColumnLaw N_V N_H β₁ d_H d_V lam =
      properComplexGaussianMeasure 0 (risChannelCovMatrix N_V N_H β₁ d_H d_V lam) :=
  srcToRisColumnLaw.eq_def N_V N_H β₁ d_H d_V lam

/-- `directChannelCovMatrix M β_sd` is positive semidefinite for `0 ≤ β_sd`, so `directChannelLaw`
represents the non-degenerate circularly symmetric Gaussian law (rather than the Dirac fallback). -/
theorem posSemidef_directChannelCovMatrix (M : ℕ) {β_sd : ℝ} (hβ : 0 ≤ β_sd) :
    (directChannelCovMatrix M β_sd).PosSemidef := by
  rw [directChannelCovMatrix_def]
  exact Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨by simpa using hβ, rfl⟩)

/-- The direct channel `h_sd` under `directChannelLaw` has zero mean. -/
theorem integral_id_directChannelLaw (M : ℕ) (β_sd : ℝ) :
    ∫ z, z ∂(directChannelLaw M β_sd) = 0 := by
  rw [directChannelLaw_def]
  exact integral_id_properComplexGaussianMeasure 0 _

/-- The RIS-to-receiver channel `h₂` under `risToDestChannelLaw` has zero mean. -/
theorem integral_id_risToDestChannelLaw (N_V N_H : ℕ) (β₂ d_H d_V lam : ℝ) :
    ∫ z, z ∂(risToDestChannelLaw N_V N_H β₂ d_H d_V lam) = 0 := by
  rw [risToDestChannelLaw_def]
  exact integral_id_properComplexGaussianMeasure 0 _

/-- Each transmitter-to-RIS column `g_q` under `srcToRisColumnLaw` has zero mean. -/
theorem integral_id_srcToRisColumnLaw (N_V N_H : ℕ) (β₁ d_H d_V lam : ℝ) :
    ∫ z, z ∂(srcToRisColumnLaw N_V N_H β₁ d_H d_V lam) = 0 := by
  rw [srcToRisColumnLaw_def]
  exact integral_id_properComplexGaussianMeasure 0 _

end CorrelatedRayleigh

/-! ### Generalized Ray-Based Fading and Von Mises Phase Errors (Section II-B & IV) -/

section GeneralizedFading

/-- Generalized specular-plus-diffuse fading coefficient
`√scale * (∑ l : Fin L, V_l e^{i θ_l} + Z)`, specializing to Rayleigh (`L = 0`), Rician (`L = 1`),
and two-wave with diffuse power (`L = 2`) fading. -/
@[nolint defsWithUnderscore]
def rayBasedChannelCoeff {L : ℕ} (scale : ℝ) (V : Fin L → ℝ)
    (θ : Fin L → AddCircle (2 * Real.pi)) (Z : ℂ) : ℂ :=
  (√scale : ℂ) * ((∑ l : Fin L, (V l : ℂ) * fourier (1 : ℤ) (θ l)) + Z)

/-- Definitional unfolding of `rayBasedChannelCoeff`. -/
theorem rayBasedChannelCoeff_def {L : ℕ} (scale : ℝ) (V : Fin L → ℝ)
    (θ : Fin L → AddCircle (2 * Real.pi)) (Z : ℂ) :
    rayBasedChannelCoeff scale V θ Z =
      (√scale : ℂ) * ((∑ l : Fin L, (V l : ℂ) * fourier (1 : ℤ) (θ l)) + Z) :=
  rayBasedChannelCoeff.eq_def scale V θ Z

/-- For `L = 0` (no specular components), `rayBasedChannelCoeff` reduces to the scaled diffuse
Rayleigh term `√scale * Z`. -/
theorem rayBasedChannelCoeff_zero_rays (scale : ℝ) (V : Fin 0 → ℝ)
    (θ : Fin 0 → AddCircle (2 * Real.pi)) (Z : ℂ) :
    rayBasedChannelCoeff scale V θ Z = (√scale : ℂ) * Z := by
  simp [rayBasedChannelCoeff_def]

/-- Evaluates `rayBasedChannelCoeff` at real angles `θ : Fin L → ℝ` coerced to
`AddCircle (2 * Real.pi)`, recovering `√scale * (∑ l : Fin L, V_l e^{i θ_l} + Z)`. -/
theorem rayBasedChannelCoeff_coe {L : ℕ} (scale : ℝ) (V : Fin L → ℝ) (θ : Fin L → ℝ)
    (Z : ℂ) :
    rayBasedChannelCoeff scale V (fun l ↦ (θ l : AddCircle (2 * Real.pi))) Z =
      (√scale : ℂ) * ((∑ l : Fin L, (V l : ℂ) * Complex.exp (Complex.I * (θ l : ℂ))) + Z) := by
  rw [rayBasedChannelCoeff_def]
  congr 2
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1
  rw [fourier_coe_apply]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

/-- For `L = 1` (Rician fading: a single specular wave plus diffuse component),
`rayBasedChannelCoeff` reduces to `√scale * (V 0 * fourier 1 (θ 0) + Z)`. -/
theorem rayBasedChannelCoeff_one_ray (scale : ℝ) (V : Fin 1 → ℝ)
    (θ : Fin 1 → AddCircle (2 * Real.pi)) (Z : ℂ) :
    rayBasedChannelCoeff scale V θ Z =
      (√scale : ℂ) * ((V 0 : ℂ) * fourier (1 : ℤ) (θ 0) + Z) := by
  simp [rayBasedChannelCoeff_def]

/-- For `L = 2` (two-wave with diffuse power, TWDP fading), `rayBasedChannelCoeff` reduces to
`√scale * (V 0 * fourier 1 (θ 0) + V 1 * fourier 1 (θ 1) + Z)`. -/
theorem rayBasedChannelCoeff_two_rays (scale : ℝ) (V : Fin 2 → ℝ)
    (θ : Fin 2 → AddCircle (2 * Real.pi)) (Z : ℂ) :
    rayBasedChannelCoeff scale V θ Z =
      (√scale : ℂ) *
        ((V 0 : ℂ) * fourier (1 : ℤ) (θ 0) + (V 1 : ℂ) * fourier (1 : ℤ) (θ 1) + Z) := by
  simp [rayBasedChannelCoeff_def, Fin.sum_univ_two]

/-- Normalized Haar uniform probability distribution on `AddCircle (2π)` modeling specular ray
phases. -/
@[nolint defsWithUnderscore]
def rayBasedPhaseLaw : Measure (AddCircle (2 * Real.pi)) :=
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  AddCircle.haarAddCircle

/-- Definitional unfolding of `rayBasedPhaseLaw`. -/
theorem rayBasedPhaseLaw_def :
    rayBasedPhaseLaw =
      let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      AddCircle.haarAddCircle :=
  rayBasedPhaseLaw.eq_def

/-- Scalar circularly symmetric complex Gaussian distribution `CN(0, Ω₀)` with mean power `Ω₀`
modeling diffuse multipath components. -/
@[nolint defsWithUnderscore]
def diffuseRayleighLaw (Ω₀ : ℝ) : Measure ℂ :=
  (properComplexGaussianMeasure (0 : Unit → ℂ) (Matrix.of fun _ _ ↦ (Ω₀ : ℂ))).map (fun f ↦ f ())

/-- Definitional unfolding of `diffuseRayleighLaw`. -/
theorem diffuseRayleighLaw_def (Ω₀ : ℝ) :
    diffuseRayleighLaw Ω₀ =
      (properComplexGaussianMeasure (0 : Unit → ℂ) (Matrix.of fun _ _ ↦ (Ω₀ : ℂ))).map
        (fun f ↦ f ()) :=
  diffuseRayleighLaw.eq_def Ω₀

/-- The diffuse Rayleigh law `diffuseRayleighLaw Ω₀` is a probability measure on `ℂ`. -/
theorem isProbabilityMeasure_diffuseRayleighLaw (Ω₀ : ℝ) :
    IsProbabilityMeasure (diffuseRayleighLaw Ω₀) := by
  rw [diffuseRayleighLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply ()).aemeasurable).mpr
    inferInstance

/-- The diffuse Rayleigh component `Z ~ CN(0, Ω₀)` has zero mean. -/
theorem integral_id_diffuseRayleighLaw (Ω₀ : ℝ) :
    ∫ z, z ∂(diffuseRayleighLaw Ω₀) = 0 := by
  rw [diffuseRayleighLaw_def]
  exact integral_id_scalar_properComplexGaussianMeasure Ω₀

/-- For `0 ≤ Ω₀`, the diffuse Rayleigh component `Z ~ CN(0, Ω₀)` has mean power
`E[‖Z‖²] = Ω₀`. -/
theorem integral_norm_sq_diffuseRayleighLaw {Ω₀ : ℝ} (hΩ₀ : 0 ≤ Ω₀) :
    ∫ z, ‖z‖ ^ 2 ∂(diffuseRayleighLaw Ω₀) = Ω₀ := by
  rw [diffuseRayleighLaw_def]
  exact integral_norm_sq_scalar_properComplexGaussianMeasure hΩ₀

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- For `0 < Ω₀`, the modulus `‖Z‖` of a diffuse Rayleigh component `Z ~ CN(0, Ω₀)` follows the
Rayleigh distribution with scale `√(Ω₀ / 2)` (matching `E[‖Z‖²] = 2 σ² = Ω₀`). -/
theorem diffuseRayleighLaw_map_norm {Ω₀ : ℝ} (hΩ₀ : 0 < Ω₀) :
    (diffuseRayleighLaw Ω₀).map norm = ProbabilityTheory.rayleighMeasure (√(Ω₀ / 2)) := by
  have hs_pos : 0 < √(Ω₀ / 2) := Real.sqrt_pos.mpr (half_pos hΩ₀)
  let S : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ := (Ω₀ / 2) • 1
  let s : ℝ := √(Ω₀ / 2)
  have hsqrt : CFC.sqrt S = s • (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ) := by
    refine CFC.sqrt_unique ?_ ?_
    · rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, smul_smul,
        Real.mul_self_sqrt (half_pos hΩ₀).le]
    · exact Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul hs_pos.le)
  have htoCLM :
      ∀ x : EuclideanSpace ℝ (Unit ⊕ Unit),
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x‖ = s * ‖x‖ := by
    intro x
    rw [hsqrt, map_smul, map_one, smul_apply, one_apply_eq_self,
      norm_smul, Real.norm_of_nonneg hs_pos.le]
  let e : EuclideanSpace ℝ (Unit ⊕ Unit) → ℂ :=
    fun x ↦ (TauCeti.complexToRealEuclidean Unit).symm x ()
  have he_meas : Measurable e :=
    (measurable_pi_apply ()).comp
      (TauCeti.complexToRealEuclidean Unit).symm.continuous.measurable
  rw [diffuseRayleighLaw_def, scalar_properComplexGaussianMeasure_map_eq,
    Measure.map_map continuous_norm.measurable he_meas]
  have hcomp : (norm ∘ e) = (fun x : EuclideanSpace ℝ (Unit ⊕ Unit) ↦ ‖x‖) := by
    ext x
    exact norm_complexToRealEuclidean_symm_unit x
  rw [hcomp, TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S,
    Measure.map_map continuous_norm.measurable
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)).continuous.measurable]
  have hcomp2 :
      ((fun x : EuclideanSpace ℝ (Unit ⊕ Unit) ↦ ‖x‖) ∘
          Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) =
        (fun x : EuclideanSpace ℝ (Unit ⊕ Unit) ↦ s * ‖x‖) := by
    ext x
    exact htoCLM x
  rw [hcomp2,
    TauCeti.Probability.stdGaussian_map_const_mul_norm (EuclideanSpace ℝ (Unit ⊕ Unit)) hs_pos,
    ProbabilityTheory.rayleighMeasure_eq_chiMeasure hs_pos]
  simp [finrank_euclideanSpace]

/-- For `0 < Ω₀`, the Rayleigh envelope distribution with scale `√(Ω₀ / 2)` coincides with the
Nakagami-`1` distribution of mean power `Ω₀`. -/
theorem rayleighMeasure_diffuse_eq_nakagami {Ω₀ : ℝ} (hΩ₀ : 0 < Ω₀) :
    ProbabilityTheory.rayleighMeasure (√(Ω₀ / 2)) = TauCeti.Probability.nakagamiMeasure 1 Ω₀ := by
  have hs_pos : 0 < √(Ω₀ / 2) := Real.sqrt_pos.mpr (half_pos hΩ₀)
  rw [ProbabilityTheory.rayleighMeasure_eq_chiMeasure hs_pos,
    TauCeti.Probability.nakagamiMeasure_eq_chiMeasure, mul_one]

/-- Zero-mean von Mises distribution `VonMises(0, κ)` on `AddCircle (2π)` with concentration `κ`
modeling residual RIS phase errors. -/
@[nolint defsWithUnderscore]
def phaseErrorLaw (κ : ℝ) : Measure (AddCircle (2 * Real.pi)) :=
  vonMisesMeasure 0 κ

/-- Definitional unfolding of `phaseErrorLaw`. -/
theorem phaseErrorLaw_def (κ : ℝ) :
    phaseErrorLaw κ = vonMisesMeasure 0 κ :=
  phaseErrorLaw.eq_def κ

/-- For nonnegative concentration `κ ≥ 0`, `phaseErrorLaw κ` is a probability measure. -/
theorem isProbabilityMeasure_phaseErrorLaw {κ : ℝ} (hκ : 0 ≤ κ) :
    IsProbabilityMeasure (phaseErrorLaw κ) := by
  rw [phaseErrorLaw_def]
  exact isProbabilityMeasure_vonMisesMeasure 0 hκ

/-- At `κ = 0`, the von Mises phase error law reduces to the uniform phase law on
`AddCircle (2π)`. -/
theorem phaseErrorLaw_zero_eq_uniform :
    phaseErrorLaw 0 = rayBasedPhaseLaw := by
  rw [phaseErrorLaw_def, rayBasedPhaseLaw_def]
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  exact vonMisesMeasure_zero_concentration 0

/-- Total power `Ω_L = ∑_{l=1}^L V_l^2` carried by the `L` specular ray amplitudes `V`. -/
@[nolint defsWithUnderscore]
def specularPower {L : ℕ} (V : Fin L → ℝ) : ℝ :=
  ∑ l : Fin L, V l ^ 2

/-- Definitional unfolding of `specularPower`. -/
theorem specularPower_def {L : ℕ} (V : Fin L → ℝ) :
    specularPower V = ∑ l : Fin L, V l ^ 2 :=
  specularPower.eq_def V

/-- Total specular power `specularPower V` is nonnegative. -/
theorem specularPower_nonneg {L : ℕ} (V : Fin L → ℝ) :
    0 ≤ specularPower V := by
  rw [specularPower_def]
  exact Finset.sum_nonneg fun l _ ↦ sq_nonneg (V l)

/-- Specular-to-diffuse power ratio `K_L = Ω_L / Ω₀` for specular amplitudes `V` and diffuse
multipath mean power `Ω₀`. -/
@[nolint defsWithUnderscore]
def rayPowerRatio {L : ℕ} (V : Fin L → ℝ) (Ω₀ : ℝ) : ℝ :=
  specularPower V / Ω₀

/-- Definitional unfolding of `rayPowerRatio`. -/
theorem rayPowerRatio_def {L : ℕ} (V : Fin L → ℝ) (Ω₀ : ℝ) :
    rayPowerRatio V Ω₀ = specularPower V / Ω₀ :=
  rayPowerRatio.eq_def V Ω₀

/-- Specular-to-diffuse power ratio `rayPowerRatio V Ω₀` is nonnegative whenever `0 ≤ Ω₀`. -/
theorem rayPowerRatio_nonneg {L : ℕ} (V : Fin L → ℝ) {Ω₀ : ℝ} (hΩ₀ : 0 ≤ Ω₀) :
    0 ≤ rayPowerRatio V Ω₀ := by
  rw [rayPowerRatio_def]
  exact div_nonneg (specularPower_nonneg V) hΩ₀

/-- When all secondary specular ray amplitudes equal `α V_0` (`V_l = α V_0` for `l ≠ 0`), total
specular power simplifies to `Ω_L = V_0^2 (1 + (L - 1) α^2)`. -/
theorem specularPower_geom_amplitudes {L : ℕ} (hL : 1 ≤ L) (V : Fin L → ℝ) (α : ℝ)
    (hV : ∀ l : Fin L, l.val ≠ 0 → V l = α * V ⟨0, hL⟩) :
    specularPower V = V ⟨0, hL⟩ ^ 2 * (1 + ((L - 1 : ℕ) : ℝ) * α ^ 2) := by
  let i0 : Fin L := ⟨0, hL⟩
  rw [specularPower_def,
    ← Finset.add_sum_erase Finset.univ (fun l : Fin L ↦ V l ^ 2) (Finset.mem_univ i0)]
  have hrest :
      ∑ l ∈ Finset.univ.erase i0, V l ^ 2 =
        ∑ _l ∈ Finset.univ.erase i0, V i0 ^ 2 * α ^ 2 := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl_ne : l ≠ i0 := (Finset.mem_erase.mp hl).1
    have hl_val : l.val ≠ 0 := fun h ↦ hl_ne (Fin.ext h)
    rw [hV l hl_val]
    dsimp only [i0]
    ring
  rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_fin,
    nsmul_eq_mul]
  dsimp only [i0]
  ring

end GeneralizedFading

end Papers.arxiv_2103_13525
