module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Long Kong, Steven Kisseleff, Symeon Chatzinotas, Björn Ottersten, and Melike Erol-Kantarci,
"Effective Rate of RIS-aided Networks with Location and Phase Estimation Uncertainty",
arXiv:2112.08985 (v2), https://arxiv.org/abs/2112.08985. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Probability.Distributions.Rayleigh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2112_08985.SystemModel
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Sum
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Mixture.Basic

/-!
# First-Principles Cascaded RIS Fading Distribution

First-principles probabilistic derivation of the cascaded RIS fading distribution in Section II of
Kong, Kisseleff, Chatzinotas, Ottersten, and Erol-Kantarci, *Effective Rate of RIS-aided Networks
with Location and Phase Estimation Uncertainty* (`arXiv:2112.08985v2`):

1. **Polar–Rayleigh to complex Gaussian equivalence**: `(rayleighMeasure 1).prod (uniformMeasure
   (-π) π)` pushes forward under `polarCoord.symm` to `(gaussianReal 0 1).prod (gaussianReal 0 1)`.
2. **Cascaded RIS fading distribution (Eq. (4)–(5))**: for `L ≥ 1` i.i.d. Rayleigh fading
   amplitudes `h_l, g_l ~ rayleighMeasure 1` and uniform phase errors `ε_l ~ uniformMeasure (-π) π`,
   conditioning on `h` yields a conditionally exponential `expMeasure ((2 ∑ h_l²)⁻¹)` mixture over
   `∑ h_l² ~ gammaMeasure L (2⁻¹)`, whose marginal PDF via Basset's Bessel-$K$ integral is
   `cascadedGainPDF L` (Eq. (5)) and whose CDF is `cascadedGainCDF L` (Eq. (4)).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped Topology Real ENNReal NNReal

namespace Papers.arxiv_2112_08985

/-! ### 1. Polar–Rayleigh Representation and Gaussian Linear Combinations -/

private lemma gaussianPDFReal_prod_polar (p : ℝ × ℝ) :
    p.1 * (gaussianPDFReal 0 1 (polarCoord.symm p).1 *
        gaussianPDFReal 0 1 (polarCoord.symm p).2) =
      (p.1 * Real.exp (-p.1 ^ 2 / 2)) * (2 * π)⁻¹ := by
  have hnorm : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
    simp only [polarCoord_symm_apply]
    calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
        = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
      _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  have hsq : (√(2 * π))⁻¹ * (√(2 * π))⁻¹ = (2 * π)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have hexp : Real.exp (-(polarCoord.symm p).1 ^ 2 / 2) *
      Real.exp (-(polarCoord.symm p).2 ^ 2 / 2) = Real.exp (-p.1 ^ 2 / 2) := by
    rw [← Real.exp_add]
    congr 1
    linarith [hnorm]
  calc p.1 * (((√(2 * π))⁻¹ * Real.exp (-(polarCoord.symm p).1 ^ 2 / 2)) *
        ((√(2 * π))⁻¹ * Real.exp (-(polarCoord.symm p).2 ^ 2 / 2)))
      = p.1 * ((√(2 * π))⁻¹ * (√(2 * π))⁻¹) *
          (Real.exp (-(polarCoord.symm p).1 ^ 2 / 2) *
            Real.exp (-(polarCoord.symm p).2 ^ 2 / 2)) := by ring
    _ = (p.1 * Real.exp (-p.1 ^ 2 / 2)) * (2 * π)⁻¹ := by rw [hsq, hexp]; ring

/-- Pushing forward `(rayleighMeasure 1).prod (uniformMeasure (-π) π)` under polar-to-Cartesian
conversion `polarCoord.symm` yields the 2D standard Gaussian `(gaussianReal 0 1).prod
(gaussianReal 0 1)`. -/
theorem rayleighProdUniform_map_polarCoord :
    ((rayleighMeasure 1).prod (uniformMeasure (-π) π)).map polarCoord.symm =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  ext s hs
  have hmp_s : MeasurableSet (polarCoord.symm ⁻¹' s) :=
    hs.preimage continuous_polarCoord_symm.measurable
  rw [Measure.map_apply continuous_polarCoord_symm.measurable hs, ← lintegral_indicator_one hmp_s,
    lintegral_prod ((polarCoord.symm ⁻¹' s).indicator (1 : ℝ × ℝ → ℝ≥0∞))
      (Measurable.indicator measurable_const hmp_s).aemeasurable]
  have heq_r : ∀ r : ℝ,
      (∫⁻ θ, (polarCoord.symm ⁻¹' s).indicator 1 (r, θ) ∂uniformMeasure (-π) π) =
        ∫⁻ θ, pdf.uniformPDF (Ioc (-π) π) θ volume *
          s.indicator 1 (polarCoord.symm (r, θ)) ∂volume := by
    intro r
    have hg : Measurable fun θ : ℝ ↦
        (polarCoord.symm ⁻¹' s).indicator (1 : ℝ × ℝ → ℝ≥0∞) (r, θ) :=
      (Measurable.indicator measurable_const hmp_s).comp measurable_prodMk_left
    rw [uniformMeasure_eq_withDensity,
      lintegral_withDensity_eq_lintegral_mul volume
        (measurable_uniformPDF measurableSet_Ioc volume) hg]
    rfl
  simp_rw [heq_r, rayleighMeasure_def]
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_rayleighPDF 1)]
  · have hmul : ∀ r : ℝ, rayleighPDF 1 r *
        (∫⁻ θ, pdf.uniformPDF (Ioc (-π) π) θ volume *
          s.indicator 1 (polarCoord.symm (r, θ)) ∂volume) =
        ∫⁻ θ, (rayleighPDF 1 r * pdf.uniformPDF (Ioc (-π) π) θ volume) *
          s.indicator 1 (polarCoord.symm (r, θ)) ∂volume := by
      intro r
      rw [← lintegral_const_mul' _ _ (by rw [rayleighPDF_eq_ofReal]; exact ENNReal.ofReal_ne_top)]
      refine lintegral_congr fun θ ↦ by ring
    simp_rw [Pi.mul_apply, hmul]
    have hmeas_lhs : Measurable fun p : ℝ × ℝ ↦
        (rayleighPDF 1 p.1 * pdf.uniformPDF (Ioc (-π) π) p.2 volume) *
          s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm p) :=
      (((measurable_rayleighPDF 1).comp measurable_fst).mul
        ((measurable_uniformPDF measurableSet_Ioc volume).comp measurable_snd)).mul
        ((Measurable.indicator measurable_const hs).comp continuous_polarCoord_symm.measurable)
    rw [← lintegral_prod (fun p : ℝ × ℝ ↦
        (rayleighPDF 1 p.1 * pdf.uniformPDF (Ioc (-π) π) p.2 volume) *
          s.indicator 1 (polarCoord.symm p)) hmeas_lhs.aemeasurable,
      ← (Measure.volume_eq_prod (α := ℝ) (β := ℝ))]
    have hae : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)),
        (rayleighPDF 1 p.1 * pdf.uniformPDF (Ioc (-π) π) p.2 volume) *
          s.indicator 1 (polarCoord.symm p) =
        polarCoord.target.indicator (fun q ↦ ENNReal.ofReal q.1 *
          (ENNReal.ofReal (gaussianPDFReal 0 1 (polarCoord.symm q).1 *
              gaussianPDFReal 0 1 (polarCoord.symm q).2) *
            s.indicator 1 (polarCoord.symm q))) p := by
      have hne : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p.2 ≠ π := by
        rw [ae_iff]
        have hset : {p : ℝ × ℝ | ¬ p.2 ≠ π} = (univ : Set ℝ) ×ˢ {π} := by ext p; simp
        rw [hset, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
      filter_upwards [hne] with p hp
      by_cases h1 : 0 < p.1
      · by_cases h2 : -π < p.2 ∧ p.2 < π
        · have hmem : p ∈ polarCoord.target := ⟨h1, h2.1, h2.2⟩
          have hIoc : p.2 ∈ Ioc (-π) π := ⟨h2.1, h2.2.le⟩
          rw [Set.indicator_of_mem hmem, rayleighPDF_of_pos one_pos h1,
            uniformPDF_eq_ofReal_uniformPDFReal, uniformPDFReal_of_mem hIoc]
          have hpi : π - -π = 2 * π := by ring
          rw [hpi, one_pow, div_one, mul_one, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
            ← ENNReal.ofReal_mul h1.le, gaussianPDFReal_prod_polar p]
        · have hmem : p ∉ polarCoord.target := fun hm ↦ h2 ⟨hm.2.1, hm.2.2⟩
          have hIoc : p.2 ∉ Ioc (-π) π := fun hi ↦ h2 ⟨hi.1, lt_of_le_of_ne hi.2 hp⟩
          rw [Set.indicator_of_notMem hmem, uniformPDF_eq_ofReal_uniformPDFReal,
            uniformPDFReal_of_notMem hIoc, ENNReal.ofReal_zero, mul_zero, zero_mul]
      · have hmem : p ∉ polarCoord.target := fun hm ↦ h1 hm.1
        rw [Set.indicator_of_notMem hmem, rayleighPDF_of_nonpos (not_lt.mp h1), zero_mul, zero_mul]
    rw [lintegral_congr_ae hae, lintegral_indicator polarCoord.open_target.measurableSet]
    have hpolar := lintegral_comp_polarCoord_symm (fun z : ℝ × ℝ ↦
      ENNReal.ofReal (gaussianPDFReal 0 1 z.1 * gaussianPDFReal 0 1 z.2) * s.indicator 1 z)
    simp only [smul_eq_mul] at hpolar
    have hmeas_g : Measurable fun z : ℝ × ℝ ↦
        ENNReal.ofReal (gaussianPDFReal 0 1 z.1 * gaussianPDFReal 0 1 z.2) *
          s.indicator (1 : ℝ × ℝ → ℝ≥0∞) z :=
      (Measurable.ennreal_ofReal
        ((measurable_gaussianPDFReal 0 1).comp measurable_fst |>.mul
          ((measurable_gaussianPDFReal 0 1).comp measurable_snd))).mul
        (Measurable.indicator measurable_const hs)
    rw [hpolar, Measure.prod_apply hs, Measure.volume_eq_prod,
      lintegral_prod _ hmeas_g.aemeasurable]
    have hrhs : ∀ x : ℝ, (∫⁻ y, ENNReal.ofReal (gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 y) *
          s.indicator 1 (x, y) ∂volume) =
        ENNReal.ofReal (gaussianPDFReal 0 1 x) *
          ∫⁻ y, ENNReal.ofReal (gaussianPDFReal 0 1 y) * s.indicator 1 (x, y) ∂volume := by
      intro x
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun y ↦ ?_
      rw [ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), mul_assoc]
    simp_rw [hrhs, gaussianReal_of_var_ne_zero 0 one_ne_zero]
    have h_rhs_eq : ∀ x : ℝ, (volume.withDensity (gaussianPDF 0 1)) (Prod.mk x ⁻¹' s) =
        ∫⁻ y, ENNReal.ofReal (gaussianPDFReal 0 1 y) * s.indicator 1 (x, y) ∂volume := by
      intro x
      rw [withDensity_apply _ (hs.preimage measurable_prodMk_left),
        ← lintegral_indicator (hs.preimage measurable_prodMk_left)]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : (x, y) ∈ s <;> simp [gaussianPDF_def, hy, mul_comm]
    simp_rw [h_rhs_eq]
    rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1)]
    · refine lintegral_congr fun x ↦ ?_
      rw [Pi.mul_apply, gaussianPDF_def]
    · refine Measurable.lintegral_prod_right' (f := fun z : ℝ × ℝ ↦
          ENNReal.ofReal (gaussianPDFReal 0 1 z.2) * s.indicator (1 : ℝ × ℝ → ℝ≥0∞) z) ?_
      exact ((measurable_gaussianPDFReal 0 1).ennreal_ofReal.comp measurable_snd).mul
        (Measurable.indicator measurable_const hs)
  · refine Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ ↦
        pdf.uniformPDF (Ioc (-π) π) p.2 volume * s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm p))
      ?_
    exact ((measurable_uniformPDF measurableSet_Ioc volume).comp measurable_snd).mul
      ((Measurable.indicator measurable_const hs).comp continuous_polarCoord_symm.measurable)

/-- Independent `rayleighMeasure 1` and `uniformMeasure (-π) π` push forward under
`polarCoord.symm` to `(gaussianReal 0 1).prod (gaussianReal 0 1)`. -/
theorem hasLaw_polarCoord_symm_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G E : Ω → ℝ} (hG : HasLaw G (rayleighMeasure 1) P)
    (hE : HasLaw E (uniformMeasure (-π) π) P) (hind : IndepFun G E P) :
    HasLaw (fun ω ↦ polarCoord.symm (G ω, E ω))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) P :=
  HasLaw.comp
    ⟨continuous_polarCoord_symm.measurable.aemeasurable, rayleighProdUniform_map_polarCoord⟩
    (hind.hasLaw_prod hG hE)

/-- A deterministic linear combination `u ↦ ∑ l, h l * u l` of i.i.d. standard Gaussians has law
`gaussianReal 0 ⟨∑ l, h l ^ 2, ...⟩`. -/
theorem linearComb_pi_gaussianReal_hasLaw {L : ℕ} (h : Fin L → ℝ) :
    HasLaw (fun u : Fin L → ℝ ↦ ∑ l : Fin L, h l * u l)
      (gaussianReal 0 ⟨∑ l : Fin L, h l ^ 2, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩)
      (Measure.pi fun _ : Fin L ↦ gaussianReal 0 1) := by
  let μ := Measure.pi (fun _ : Fin L ↦ gaussianReal 0 1)
  have hmeas_term : ∀ l : Fin L, Measurable (fun u : Fin L → ℝ ↦ h l * u l) :=
    fun l ↦ measurable_const.mul (measurable_pi_apply l)
  have hmeas_sum : ∀ s : Finset (Fin L), Measurable (fun u : Fin L → ℝ ↦ ∑ l ∈ s, h l * u l) :=
    fun s ↦ Finset.measurable_sum s fun l _ ↦ hmeas_term l
  have hind : iIndepFun (fun (l : Fin L) (u : Fin L → ℝ) ↦ h l * u l) μ :=
    iIndepFun_pi fun l ↦ (measurable_const.mul measurable_id).aemeasurable
  have hlaw : ∀ l : Fin L, HasLaw (fun u : Fin L → ℝ ↦ h l * u l)
      (gaussianReal 0 ⟨h l ^ 2, sq_nonneg _⟩) μ := fun l ↦ by
    have heval : HasLaw (fun u : Fin L → ℝ ↦ u l) (gaussianReal 0 1) μ :=
      (measurePreserving_eval (fun _ : Fin L ↦ gaussianReal 0 1) l).hasLaw
    have hmul := gaussianReal_const_mul heval (h l)
    refine ⟨(hmeas_term l).aemeasurable, ?_⟩
    rw [hmul.map_eq, mul_zero, mul_one]
    rfl
  have hsum : ∀ s : Finset (Fin L),
      HasLaw (fun u : Fin L → ℝ ↦ ∑ l ∈ s, h l * u l)
        (gaussianReal 0 ⟨∑ l ∈ s, h l ^ 2, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩) μ := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨(hmeas_sum ∅).aemeasurable, ?_⟩
      simp only [Finset.sum_empty]
      have h0 : (⟨0, le_rfl⟩ : ℝ≥0) = (0 : ℝ≥0) := rfl
      rw [h0, gaussianReal_zero_var, Measure.map_const, measure_univ, one_smul]
    | insert a s ha ih =>
      have ha_ind : IndepFun (fun u : Fin L → ℝ ↦ h a * u a)
          (fun u : Fin L → ℝ ↦ ∑ l ∈ s, h l * u l) μ := by
        have hsum_fn : (∑ l ∈ s, fun u : Fin L → ℝ ↦ h l * u l) =
            fun u : Fin L → ℝ ↦ ∑ l ∈ s, h l * u l := by
          ext u; simp
        simpa only [hsum_fn] using (hind.indepFun_finsetSum_of_notMem hmeas_term ha).symm
      refine ⟨(hmeas_sum (insert a s)).aemeasurable, ?_⟩
      have hadd : (fun u : Fin L → ℝ ↦ ∑ l ∈ insert a s, h l * u l) =
          (fun u ↦ h a * u a) + (fun u ↦ ∑ l ∈ s, h l * u l) := by
        ext u; simp [Finset.sum_insert ha]
      rw [hadd, gaussianReal_add_gaussianReal_of_indepFun ha_ind (hlaw a) ih, zero_add]
      congr 1
      refine Subtype.ext ?_
      change h a ^ 2 + ∑ l ∈ s, h l ^ 2 = ∑ l ∈ insert a s, h l ^ 2
      exact (Finset.sum_insert (f := fun l ↦ h l ^ 2) ha).symm
  exact hsum Finset.univ

/-! ### 2. First-Principles Derivation of Cascaded RIS Fading Law (Eq. (4)–(5)) -/

/-- Canonical probability measure on `ℝ` with density `cascadedGainPDF L` (Eq. (5)). -/
def cascadedGainMeasure (L : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (cascadedGainPDF L x)

theorem cascadedGainMeasure_def (L : ℝ) :
    cascadedGainMeasure L = volume.withDensity fun x ↦ ENNReal.ofReal (cascadedGainPDF L x) := by
  rfl

/-- `cascadedGainMeasure L` is a probability measure for all `0 < L`. -/
theorem isProbabilityMeasure_cascadedGainMeasure {L : ℝ} (hL : 0 < L) :
    IsProbabilityMeasure (cascadedGainMeasure L) := by
  refine ⟨?_⟩
  rw [cascadedGainMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hsupp : (fun x : ℝ ↦ ENNReal.ofReal (cascadedGainPDF L x)) =
      (Ioi (0 : ℝ)).indicator (fun t ↦ ENNReal.ofReal (cascadedGainPDF L t)) := by
    ext x
    by_cases hx : 0 < x
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, cascadedGainPDF_of_nonpos (not_lt.mp hx), ENNReal.ofReal_zero]
  rw [hsupp, lintegral_indicator measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_cascadedGainPDF hL)
      (ae_of_all _ fun _ ↦ cascadedGainPDF_nonneg hL),
    integral_cascadedGainPDF hL, ENNReal.ofReal_one]

/-- Basset's integral identity linking the Gamma–Exponential scale mixture to the cascaded RIS
fading density `cascadedGainPDF L x` (Eq. (5)). -/
theorem basset_gamma_exponential_integral {L : ℕ} (hL : 0 < L) {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), (2 * t)⁻¹ * Real.exp (-x / (2 * t)) *
        ((2⁻¹ : ℝ) ^ (L : ℝ) / Real.Gamma L * t ^ ((L : ℝ) - 1) * Real.exp (-(2⁻¹ * t))) =
      cascadedGainPDF L x := by
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hsub : (fun u : ℝ ↦ Real.sqrt x * u) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨u, hu, hut⟩ ↦ hut ▸ mul_pos hsq hu,
      fun ht ↦ ⟨t / Real.sqrt x, div_pos ht hsq, mul_div_cancel₀ t hsq.ne'⟩⟩
  have hderiv : ∀ u : ℝ, HasDerivWithinAt (fun v : ℝ ↦ Real.sqrt x * v) (Real.sqrt x) (Ioi 0) u :=
    fun u ↦ (((hasDerivAt_id u).const_mul (Real.sqrt x)).congr_deriv (by ring)).hasDerivWithinAt
  have hinj : InjOn (fun v : ℝ ↦ Real.sqrt x * v) (Ioi 0) :=
    fun _ _ _ _ heq ↦ mul_left_cancel₀ hsq.ne' heq
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u _ ↦ hderiv u) hinj fun t : ℝ ↦ (2 * t)⁻¹ * Real.exp (-x / (2 * t)) *
      ((2⁻¹ : ℝ) ^ (L : ℝ) / Real.Gamma L * t ^ ((L : ℝ) - 1) * Real.exp (-(2⁻¹ * t)))
  rw [hsub] at hcov
  rw [hcov, cascadedGainPDF_of_pos hx, Real.besselK_eq_basset_integral ((L : ℝ) - 1) hsq,
    ← mul_assoc, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  rw [smul_eq_mul, abs_of_pos hsq]
  have hpow : (Real.sqrt x * u) ^ ((L : ℝ) - 1) =
      (Real.sqrt x) ^ ((L : ℝ) - 1) * u ^ ((L : ℝ) - 1) :=
    Real.mul_rpow hsq.le hu.le
  have hpowu : u⁻¹ * u ^ ((L : ℝ) - 1) = u ^ (((L : ℝ) - 1) - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hu]; congr 1; ring
  have hexp : Real.exp (-x / (2 * (Real.sqrt x * u))) * Real.exp (-(2⁻¹ * (Real.sqrt x * u))) =
      Real.exp (-(Real.sqrt x / 2) * (u + u⁻¹)) := by
    rw [← Real.exp_add]
    congr 1
    have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
    calc -x / (2 * (Real.sqrt x * u)) + -(2⁻¹ * (Real.sqrt x * u))
        = -(Real.sqrt x * Real.sqrt x) / (2 * (Real.sqrt x * u)) -
            (Real.sqrt x / 2) * u := by rw [hsqx]; ring
      _ = -(Real.sqrt x / 2) * (u + u⁻¹) := by field_simp [hsq.ne', hu.ne']; ring
  rw [hpow, ← hexp, ← hpowu, Real.inv_rpow zero_le_two]
  field_simp [hsq.ne', hu.ne', (Real.Gamma_pos_of_pos hLpos).ne',
    (Real.rpow_pos_of_pos two_pos (L : ℝ)).ne']

private lemma cascadedGain_eq_sum_sq_polar {L : ℕ} (h g ε : Fin L → ℝ) :
    cascadedGain h g ε =
      (∑ l : Fin L, h l * (polarCoord.symm (g l, ε l)).1) ^ 2 +
        (∑ l : Fin L, h l * (polarCoord.symm (g l, ε l)).2) ^ 2 := by
  rw [cascadedGain_def, cascadedChannelSum_def]
  have hsum : (∑ l : Fin L, (h l : ℂ) * (g l : ℂ) * Complex.exp (Complex.I * (ε l : ℂ))) =
      ((∑ l : Fin L, h l * (polarCoord.symm (g l, ε l)).1 : ℝ) : ℂ) +
        ((∑ l : Fin L, h l * (polarCoord.symm (g l, ε l)).2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [polarCoord_symm_apply]
    rw [mul_comm Complex.I (ε l : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    push_cast; ring
  rw [hsum, Complex.normSq_add_mul_I]

/-- Canonical pushforward law of `cascadedGain`: under i.i.d. `rayleighMeasure 1` amplitudes and
`uniformMeasure (-π) π` phase errors, `X = |∑_{l=1}^L h_l g_l exp(j ε_l)|²` has law
`cascadedGainMeasure L` (Eq. (5)). -/
theorem hasLaw_cascadedGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℕ} (hL : 0 < L) {h g ε : Fin L → Ω → ℝ}
    (hh : ∀ l, HasLaw (h l) (rayleighMeasure 1) P)
    (hg : ∀ l, HasLaw (g l) (rayleighMeasure 1) P)
    (hε : ∀ l, HasLaw (ε l) (uniformMeasure (-π) π) P)
    (hindep : iIndepFun (Sum.elim h (Sum.elim g ε)) P) :
    HasLaw (fun ω ↦ cascadedGain (fun l ↦ h l ω) (fun l ↦ g l ω) (fun l ↦ ε l ω))
      (cascadedGainMeasure L) P := by
  have := isProbabilityMeasure_rayleighMeasure one_pos
  have := isProbabilityMeasure_uniformMeasure (neg_lt_self Real.pi_pos)
  let μR : Measure (Fin L → ℝ) := Measure.pi fun _ ↦ rayleighMeasure 1
  let μU : Measure (Fin L → ℝ) := Measure.pi fun _ ↦ uniformMeasure (-π) π
  let μG : Measure (Fin L → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let μZ2 : Measure (Fin L → ℝ × ℝ) := Measure.pi fun _ ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)
  let μ_all : Fin L ⊕ (Fin L ⊕ Fin L) → Measure ℝ :=
    Sum.elim (fun _ ↦ rayleighMeasure 1)
      (Sum.elim (fun _ ↦ rayleighMeasure 1) (fun _ ↦ uniformMeasure (-π) π))
  have : ∀ i, IsProbabilityMeasure (μ_all i) := by
    rintro (l | l | l) <;> dsimp [μ_all] <;> infer_instance
  let μ_tail : Fin L ⊕ Fin L → Measure ℝ :=
    Sum.elim (fun _ ↦ rayleighMeasure 1) (fun _ ↦ uniformMeasure (-π) π)
  have : ∀ i, IsProbabilityMeasure (μ_tail i) := by
    rintro (l | l) <;> dsimp [μ_tail] <;> infer_instance
  have hlaw_all : HasLaw (fun ω i ↦ Sum.elim h (Sum.elim g ε) i ω) (Measure.pi μ_all) P := by
    refine hindep.hasLaw_pi ?_
    rintro (l | l | l)
    · exact hh l
    · exact hg l
    · exact hε l
  have hmp1 := measurePreserving_sumPiEquivProdPi μ_all
  have hmp2 := measurePreserving_sumPiEquivProdPi μ_tail
  have hlaw_prod : HasLaw (fun ω ↦ (fun l ↦ h l ω, (fun l ↦ g l ω, fun l ↦ ε l ω)))
      (μR.prod (μR.prod μU)) P := by
    have h1 := hmp1.comp_hasLaw hlaw_all
    have hmp_id : MeasurePreserving
        (fun p : (Fin L → ℝ) × (Fin L ⊕ Fin L → ℝ) ↦
          (p.1, MeasurableEquiv.sumPiEquivProdPi _ p.2))
        ((Measure.pi fun i ↦ μ_all (.inl i)).prod (Measure.pi fun i ↦ μ_all (.inr i)))
        (μR.prod (μR.prod μU)) :=
      (MeasurePreserving.id μR).prod hmp2
    exact hmp_id.fun_comp_hasLaw h1
  let Φ : (Fin L → ℝ) × ((Fin L → ℝ) × (Fin L → ℝ)) → ℝ :=
    fun q ↦ (∑ l, q.1 l * q.2.1 l) ^ 2 + (∑ l, q.1 l * q.2.2 l) ^ 2
  have hmeas_Φ : Measurable Φ := by
    refine Measurable.add (Measurable.pow_const ?_ 2) (Measurable.pow_const ?_ 2)
    · exact Finset.measurable_sum Finset.univ fun l _ ↦
        ((measurable_pi_apply l).comp measurable_fst).mul
          ((measurable_pi_apply l).comp (measurable_fst.comp measurable_snd))
    · exact Finset.measurable_sum Finset.univ fun l _ ↦
        ((measurable_pi_apply l).comp measurable_fst).mul
          ((measurable_pi_apply l).comp (measurable_snd.comp measurable_snd))
  have hmp_polar : MeasurePreserving
      (fun p : (Fin L → ℝ) × (Fin L → ℝ) ↦ fun l : Fin L ↦ polarCoord.symm (p.1 l, p.2 l))
      (μR.prod μU) μZ2 := by
    have h1 := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin L)
      (fun _ ↦ rayleighMeasure 1) (fun _ ↦ uniformMeasure (-π) π)
    have h2 : MeasurePreserving
        (fun p : Fin L → ℝ × ℝ ↦ fun l ↦ polarCoord.symm (p l))
        (Measure.pi fun _ : Fin L ↦ (rayleighMeasure 1).prod (uniformMeasure (-π) π)) μZ2 :=
      measurePreserving_pi _ _ fun _ ↦
        ⟨continuous_polarCoord_symm.measurable, rayleighProdUniform_map_polarCoord⟩
    exact h2.comp h1.symm
  have hmp_split : MeasurePreserving
      (fun p : (Fin L → ℝ) × (Fin L → ℝ) ↦
        (fun l ↦ (polarCoord.symm (p.1 l, p.2 l)).1,
         fun l ↦ (polarCoord.symm (p.1 l, p.2 l)).2))
      (μR.prod μU) (μG.prod μG) :=
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin L)
      (fun _ ↦ gaussianReal 0 1) (fun _ ↦ gaussianReal 0 1)).comp hmp_polar
  have hmp_all : MeasurePreserving
      (fun q : (Fin L → ℝ) × ((Fin L → ℝ) × (Fin L → ℝ)) ↦
        (q.1, (fun l ↦ (polarCoord.symm (q.2.1 l, q.2.2 l)).1,
               fun l ↦ (polarCoord.symm (q.2.1 l, q.2.2 l)).2)))
      (μR.prod (μR.prod μU)) (μR.prod (μG.prod μG)) :=
    (MeasurePreserving.id μR).prod hmp_split
  suffices hpush : (μR.prod (μG.prod μG)).map Φ = cascadedGainMeasure L by
    have hlaw_G := hmp_all.fun_comp_hasLaw hlaw_prod
    have hlaw_Φ := HasLaw.comp ⟨hmeas_Φ.aemeasurable, hpush⟩ hlaw_G
    refine hlaw_Φ.congr (ae_of_all P fun ω ↦ ?_)
    exact cascadedGain_eq_sum_sq_polar _ _ _
  -- Step A: Condition on `h`, reducing `(μG.prod μG).map` to `expMeasure ((2 * ∑ h_l²)⁻¹)`.
  have hT_law : HasLaw (fun x : Fin L → ℝ ↦ ∑ l : Fin L, x l ^ 2)
      (gammaMeasure (L : ℝ) (2⁻¹)) μR := by
    have hindR : iIndepFun (fun (l : Fin L) (x : Fin L → ℝ) ↦ x l ^ 2) μR :=
      iIndepFun_pi fun _ ↦ (measurable_id.pow_const 2).aemeasurable
    have hlawR : ∀ l : Fin L, HasLaw (fun x : Fin L → ℝ ↦ x l ^ 2)
        (gammaMeasure 1 (2⁻¹)) μR := fun l ↦ by
      have hev : HasLaw (fun x : Fin L → ℝ ↦ x l) (rayleighMeasure 1) μR :=
        (measurePreserving_eval (fun _ : Fin L ↦ rayleighMeasure 1) l).hasLaw
      have hsq : HasLaw (fun x : ℝ ↦ x ^ 2) (expMeasure (2⁻¹)) (rayleighMeasure 1) :=
        ⟨(measurable_id.pow_const 2).aemeasurable, by simpa using rayleighMeasure_map_sq one_pos⟩
      exact hsq.comp hev
    have hnonempty : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, hL⟩, Finset.mem_univ _⟩
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using
      hindR.hasLaw_sum_gammaMeasure (by norm_num : (0 : ℝ) < 2⁻¹) hnonempty
        (fun _ _ ↦ zero_lt_one) (fun l _ ↦ hlawR l)
  have hae_pos : ∀ᵐ x ∂μR, 0 < ∑ l : Fin L, x l ^ 2 :=
    (hT_law.ae_iff measurableSet_Ioi.mem).2 (ae_pos_gammaMeasure _ _)
  -- Step B: Compute `(μR.prod (μG.prod μG)).map Φ` as `gammaMeasure.bind expMeasure`.
  let k : ℝ → ℝ → ℝ≥0∞ := fun t x ↦
    ENNReal.ofReal (if 0 < t ∧ 0 < x then (2 * t)⁻¹ * Real.exp (-x / (2 * t)) else 0)
  have hk_meas : Measurable k.uncurry := by
    change Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal (if 0 < p.1 ∧ 0 < p.2 then (2 * p.1)⁻¹ * Real.exp (-p.2 / (2 * p.1)) else 0)
    exact Measurable.ennreal_ofReal
      (Measurable.ite (measurableSet_Ioi.prod measurableSet_Ioi) (by fun_prop) measurable_const)
  have hk_eq : (fun t : ℝ ↦ expMeasure ((2 * t)⁻¹)) =ᵐ[gammaMeasure (L : ℝ) (2⁻¹)]
      fun t ↦ volume.withDensity (k t) := by
    filter_upwards [ae_pos_gammaMeasure (L : ℝ) (2⁻¹)] with t ht
    rw [expMeasure_eq_withDensity]
    apply withDensity_congr_ae
    have hne0 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hne0] with x hx0
    rw [exponentialPDF_eq]
    by_cases hx : 0 < x
    · simp only [k, ht, hx, hx.le, and_self, ↓reduceIte]
      congr 3; ring
    · have hle : ¬0 ≤ x := fun h0 ↦ hx (lt_of_le_of_ne h0 hx0.symm)
      have hnot : ¬(0 < t ∧ 0 < x) := fun h ↦ hx h.2
      simp only [k, ite_eq_right hle, ite_eq_right hnot]
  have hbind : (μR.prod (μG.prod μG)).map Φ =
      (gammaMeasure (L : ℝ) (2⁻¹)).bind (fun t ↦ expMeasure ((2 * t)⁻¹)) := by
    ext s hs
    have hmeas_exp : AEMeasurable (fun t : ℝ ↦ expMeasure ((2 * t)⁻¹))
        (gammaMeasure (L : ℝ) (2⁻¹)) :=
      (measurable_withDensity hk_meas).aemeasurable.congr hk_eq.symm
    have hmeas_ind : Measurable (fun q : (Fin L → ℝ) × ((Fin L → ℝ) × (Fin L → ℝ)) ↦
        (Φ ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) q) :=
      Measurable.indicator measurable_const (hmeas_Φ hs)
    have hmap_eq : (μR.prod (μG.prod μG)).map Φ s =
        ∫⁻ x, ∫⁻ uv, (Φ ⁻¹' s).indicator 1 (x, uv) ∂(μG.prod μG) ∂μR := by
      rw [Measure.map_apply hmeas_Φ hs, ← lintegral_indicator_one (hmeas_Φ hs),
        lintegral_prod
          ((Φ ⁻¹' s).indicator (1 : (Fin L → ℝ) × ((Fin L → ℝ) × (Fin L → ℝ)) → ℝ≥0∞))
          hmeas_ind.aemeasurable]
    rw [hmap_eq, Measure.bind_apply hs hmeas_exp]
    have hinner : ∀ x : Fin L → ℝ, 0 < ∑ l : Fin L, x l ^ 2 →
        (∫⁻ uv, (Φ ⁻¹' s).indicator 1 (x, uv) ∂(μG.prod μG)) =
          expMeasure ((2 * ∑ l : Fin L, x l ^ 2)⁻¹) s := by
      intro x hx
      let v : ℝ≥0 := ⟨∑ l : Fin L, x l ^ 2, hx.le⟩
      have hv_pos : (0 : ℝ) < v := hx
      have hlin := linearComb_pi_gaussianReal_hasLaw x
      have hsum_x : Measurable fun u : Fin L → ℝ ↦ ∑ l : Fin L, x l * u l :=
        Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul (measurable_pi_apply l)
      have hprod_lin : MeasurePreserving
          (fun uv : (Fin L → ℝ) × (Fin L → ℝ) ↦
            (∑ l, x l * uv.1 l, ∑ l, x l * uv.2 l))
          (μG.prod μG) ((gaussianReal 0 v).prod (gaussianReal 0 v)) :=
        ⟨hsum_x.comp measurable_fst |>.prodMk (hsum_x.comp measurable_snd), by
          rw [← hlin.map_eq]
          exact (Measure.map_prod_map μG μG hsum_x hsum_x).symm⟩
      have hfin2 : MeasurePreserving (MeasurableEquiv.finTwoArrow).symm
          ((gaussianReal 0 v).prod (gaussianReal 0 v))
          (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 v) :=
        (measurePreserving_finTwoArrow (gaussianReal 0 v)).symm
      have hchi : (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 v).map
          (fun y : Fin 2 → ℝ ↦ ∑ i : Fin 2, y i ^ 2) =
          (chiSquaredMeasure 2).map (fun t : ℝ ↦ (v : ℝ) * t) := by
        simpa [Fintype.card_fin] using map_sum_sq_pi_gaussianReal (ι := Fin 2) v
      have hexp2 : chiSquaredMeasure 2 = expMeasure (2⁻¹) := by
        rw [chiSquaredMeasure_eq_gammaMeasure two_pos]; norm_num; rfl
      have hmap_sq : ((gaussianReal 0 v).prod (gaussianReal 0 v)).map
          (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) = expMeasure ((2 * (v : ℝ))⁻¹) := by
        have hcomp : (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) =
            (fun y : Fin 2 → ℝ ↦ ∑ i : Fin 2, y i ^ 2) ∘
              (MeasurableEquiv.finTwoArrow).symm := by
          ext p; simp [Fin.sum_univ_two]
        have hsum2 : Measurable fun y : Fin 2 → ℝ ↦ ∑ i : Fin 2, y i ^ 2 :=
          Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).pow_const 2
        rw [hcomp, ← Measure.map_map hsum2 hfin2.measurable, hfin2.map_eq, hchi, hexp2,
          expMeasure_map_const_mul hv_pos]
        congr 1; field_simp
      have hmeas_sec : Measurable fun uv : (Fin L → ℝ) × (Fin L → ℝ) ↦ Φ (x, uv) :=
        hmeas_Φ.comp measurable_prodMk_left
      have hΦx : (∫⁻ uv, (Φ ⁻¹' s).indicator 1 (x, uv) ∂(μG.prod μG)) =
          ((μG.prod μG).map (fun uv ↦ Φ (x, uv))) s := by
        rw [Measure.map_apply hmeas_sec hs, ← lintegral_indicator_one (hs.preimage hmeas_sec)]
        refine lintegral_congr fun uv ↦ ?_
        by_cases huv : Φ (x, uv) ∈ s <;> simp [huv]
      rw [hΦx]
      have hcomp2 : (fun uv : (Fin L → ℝ) × (Fin L → ℝ) ↦ Φ (x, uv)) =
          (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) ∘
            (fun uv ↦ (∑ l, x l * uv.1 l, ∑ l, x l * uv.2 l)) := rfl
      rw [hcomp2, ← Measure.map_map (by fun_prop) hprod_lin.measurable, hprod_lin.map_eq, hmap_sq]
      rfl
    have hae_int : (fun x : Fin L → ℝ ↦ ∫⁻ uv, (Φ ⁻¹' s).indicator 1 (x, uv) ∂(μG.prod μG)) =ᵐ[μR]
        fun x ↦ expMeasure ((2 * ∑ l : Fin L, x l ^ 2)⁻¹) s := by
      filter_upwards [hae_pos] with x hx
      exact hinner x hx
    have hmeas_eval_s : AEMeasurable (fun t : ℝ ↦ expMeasure ((2 * t)⁻¹) s)
        (gammaMeasure (L : ℝ) (2⁻¹)) :=
      (Measure.measurable_coe hs).comp_aemeasurable hmeas_exp
    rw [lintegral_congr_ae hae_int, ← hT_law.lintegral_comp hmeas_eval_s]
  -- Step C: Identify `gammaMeasure.bind expMeasure` with `cascadedGainMeasure L` via Basset.
  rw [hbind, Measure.bind_eq_withDensity_of_ae_eq _ _ hk_meas hk_eq, cascadedGainMeasure_def]
  congr 1; ext x
  by_cases hx : 0 < x
  · have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    have hint_gamma : Integrable (fun t : ℝ ↦ (2 * t)⁻¹ * Real.exp (-x / (2 * t)))
        (gammaMeasure (L : ℝ) (2⁻¹)) := by
      rw [integrable_gammaMeasure_iff_integrableOn_Ioi hLpos (by norm_num : (0 : ℝ) < 2⁻¹)]
      have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      have hbas := Real.integrableOn_bassetMacdonald ((L : ℝ) - 1) hsq
      have hsub : (fun u : ℝ ↦ Real.sqrt x * u) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
        ext t; simp only [mem_image, mem_Ioi]
        exact ⟨fun ⟨u, hu, hut⟩ ↦ hut ▸ mul_pos hsq hu,
          fun ht ↦ ⟨t / Real.sqrt x, div_pos ht hsq, mul_div_cancel₀ t hsq.ne'⟩⟩
      have hderiv : ∀ u : ℝ, HasDerivWithinAt (fun v : ℝ ↦ Real.sqrt x * v) (Real.sqrt x)
          (Ioi 0) u := fun u ↦
        (((hasDerivAt_id u).const_mul (Real.sqrt x)).congr_deriv (by ring)).hasDerivWithinAt
      have hinj : InjOn (fun v : ℝ ↦ Real.sqrt x * v) (Ioi 0) :=
        fun _ _ _ _ heq ↦ mul_left_cancel₀ hsq.ne' heq
      rw [← hsub, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
        (fun u _ ↦ hderiv u) hinj]
      refine IntegrableOn.congr_fun (Integrable.const_mul hbas
        (Real.sqrt x * ((2⁻¹ : ℝ) ^ (L : ℝ) / Real.Gamma L *
          (Real.sqrt x) ^ ((L : ℝ) - 1) / (2 * Real.sqrt x)))) ?_ measurableSet_Ioi
      intro u hu
      have hu_pos : 0 < u := hu
      simp only [smul_eq_mul, abs_of_pos hsq]
      have hpow : (Real.sqrt x * u) ^ ((L : ℝ) - 1) =
          (Real.sqrt x) ^ ((L : ℝ) - 1) * u ^ ((L : ℝ) - 1) :=
        Real.mul_rpow hsq.le hu_pos.le
      have hpowu : u⁻¹ * u ^ ((L : ℝ) - 1) = u ^ (((L : ℝ) - 1) - 1) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hu_pos]; congr 1; ring
      have hexp : Real.exp (-x / (2 * (Real.sqrt x * u))) *
          Real.exp (-(2⁻¹ * (Real.sqrt x * u))) =
          Real.exp (-(Real.sqrt x / 2) * (u + u⁻¹)) := by
        rw [← Real.exp_add]; congr 1
        have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
        calc -x / (2 * (Real.sqrt x * u)) + -(2⁻¹ * (Real.sqrt x * u))
            = -(Real.sqrt x * Real.sqrt x) / (2 * (Real.sqrt x * u)) -
                (Real.sqrt x / 2) * u := by rw [hsqx]; ring
          _ = -(Real.sqrt x / 2) * (u + u⁻¹) := by field_simp [hsq.ne', hu_pos.ne']; ring
      rw [hpow, ← hexp, ← hpowu, Real.inv_rpow zero_le_two]
      field_simp [hsq.ne', hu_pos.ne', (Real.Gamma_pos_of_pos hLpos).ne',
        (Real.rpow_pos_of_pos two_pos (L : ℝ)).ne']
    have h2pos : (0 : ℝ) < 2⁻¹ := by norm_num
    have hnn_gamma : 0 ≤ᵐ[gammaMeasure (L : ℝ) (2⁻¹)]
        fun t : ℝ ↦ (2 * t)⁻¹ * Real.exp (-x / (2 * t)) := by
      filter_upwards [ae_pos_gammaMeasure (L : ℝ) (2⁻¹)] with t ht
      exact mul_nonneg (inv_nonneg.mpr (mul_pos two_pos ht).le) (Real.exp_nonneg _)
    have hgamma : ∫ t, (2 * t)⁻¹ * Real.exp (-x / (2 * t)) ∂gammaMeasure (L : ℝ) (2⁻¹) =
        cascadedGainPDF L x := by
      rw [integral_gammaMeasure_eq_integral_Ioi hLpos h2pos
        (fun t : ℝ ↦ (2 * t)⁻¹ * Real.exp (-x / (2 * t))),
        ← basset_gamma_exponential_integral hL hx]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [smul_eq_mul, mul_comm]
    rw [← hgamma, ofReal_integral_eq_lintegral_ofReal hint_gamma hnn_gamma]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_pos_gammaMeasure (L : ℝ) (2⁻¹)] with t ht
    simp [k, ht, hx]
  · have hk0 : (fun t : ℝ ↦ k t x) = fun _ ↦ 0 := by ext t; simp [k, hx]
    rw [hk0, lintegral_zero, cascadedGainPDF_of_nonpos (not_lt.mp hx), ENNReal.ofReal_zero]

/-- `HasPDF` consequence of `hasLaw_cascadedGain`. -/
theorem hasPDF_cascadedGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℕ} (hL : 0 < L) {h g ε : Fin L → Ω → ℝ}
    (hh : ∀ l, HasLaw (h l) (rayleighMeasure 1) P)
    (hg : ∀ l, HasLaw (g l) (rayleighMeasure 1) P)
    (hε : ∀ l, HasLaw (ε l) (uniformMeasure (-π) π) P)
    (hindep : iIndepFun (Sum.elim h (Sum.elim g ε)) P) :
    HasPDF (fun ω ↦ cascadedGain (fun l ↦ h l ω) (fun l ↦ g l ω) (fun l ↦ ε l ω)) P :=
  hasPDF_of_hasLaw_withDensity (measurable_cascadedGainPDF L).ennreal_ofReal.aemeasurable
    (hasLaw_cascadedGain hL hh hg hε hindep)

/-- The Lebesgue PDF of the cascaded RIS fading gain `X` agrees a.e. with `cascadedGainPDF L`
(Eq. (5)). -/
theorem pdf_cascadedGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℕ} (hL : 0 < L) {h g ε : Fin L → Ω → ℝ}
    (hh : ∀ l, HasLaw (h l) (rayleighMeasure 1) P)
    (hg : ∀ l, HasLaw (g l) (rayleighMeasure 1) P)
    (hε : ∀ l, HasLaw (ε l) (uniformMeasure (-π) π) P)
    (hindep : iIndepFun (Sum.elim h (Sum.elim g ε)) P) :
    pdf (fun ω ↦ cascadedGain (fun l ↦ h l ω) (fun l ↦ g l ω) (fun l ↦ ε l ω)) P =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (cascadedGainPDF L x) :=
  pdf_eq_of_hasLaw_withDensity (measurable_cascadedGainPDF L).ennreal_ofReal.aemeasurable
    (hasLaw_cascadedGain hL hh hg hε hindep)

/-- Exact CDF recovery `cdf (P.map X) x = cascadedGainCDF L x` (Eq. (4)). -/
theorem cdf_cascadedGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℕ} (hL : 0 < L) {h g ε : Fin L → Ω → ℝ}
    (hh : ∀ l, HasLaw (h l) (rayleighMeasure 1) P)
    (hg : ∀ l, HasLaw (g l) (rayleighMeasure 1) P)
    (hε : ∀ l, HasLaw (ε l) (uniformMeasure (-π) π) P)
    (hindep : iIndepFun (Sum.elim h (Sum.elim g ε)) P) (x : ℝ) :
    cdf (P.map fun ω ↦ cascadedGain (fun l ↦ h l ω) (fun l ↦ g l ω) (fun l ↦ ε l ω)) x =
      cascadedGainCDF L x := by
  have hlaw := hasLaw_cascadedGain hL hh hg hε hindep
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have _ := isProbabilityMeasure_cascadedGainMeasure hLpos
  have hint_Iic : IntegrableOn (cascadedGainPDF L) (Iic x) := by
    rcases le_or_gt x 0 with hx | hx
    · exact integrableOn_zero.congr_fun
        (fun t (ht : t ≤ x) ↦ (cascadedGainPDF_of_nonpos (ht.trans hx)).symm) measurableSet_Iic
    · have hi1 : IntegrableOn (cascadedGainPDF L) (Iic 0) :=
        integrableOn_zero.congr_fun
          (fun t (ht : t ≤ 0) ↦ (cascadedGainPDF_of_nonpos ht).symm) measurableSet_Iic
      rw [← Iic_union_Ioc_eq_Iic hx.le]
      exact hi1.union ((integrableOn_cascadedGainPDF hLpos).mono_set Ioc_subset_Ioi_self)
  rw [hlaw.map_eq, cdf_eq_real, cascadedGainMeasure_def, measureReal_def,
    withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hint_Iic
      (ae_of_all _ fun _ ↦ cascadedGainPDF_nonneg hLpos),
    ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Iic fun _ _ ↦ cascadedGainPDF_nonneg hLpos),
    integral_Iic_cascadedGainPDF hLpos x]

end Papers.arxiv_2112_08985

end
