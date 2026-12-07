module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, "Stable Gabor
   phase retrieval in Gaussian shift-invariant spaces via biorthogonality", arXiv:2109.02494v4,
   https://arxiv.org/abs/2109.02494, DOI: https://doi.org/10.1007/s00365-023-09629-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02494.ShiftInvariant

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Converse Riesz-Sequence Spectral Bounds and Inverse Fourier Bridge

Converse spectral characterization for **Theorem 2.1** (`thm:riesz_basis_characterization`) of
Grohs–Liehr (*Constr. Approx.* 59 (2024), 61–111, `arXiv:2109.02494v4`):

- $L^1 \cap L^2$ inverse Fourier bridge (`coeFn_fourierInv_toLp`,
  `coeFn_fourier_eq_of_ae_eq_fourierInv`).
- Periodized folding identity `integral_shiftPeriodic_mul_norm_sq` and integrability of $\Psi_\beta$
  on $(0, 1/\beta]$.
- Converse Riesz-sequence spectral bounds `psiPeriodizationLp_bounds_of_isRieszSequence` and
  `phiPeriodizationLp_bounds_of_isRieszSequence`, completing the two-way equivalence
  `thm_riesz_basis_characterization_iff` of **Theorem 2.1**.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Set InnerProductSpace
open scoped ENNReal FourierTransform ComplexConjugate Real Topology SchwartzMap

namespace Papers.arxiv_2109_02494

/-! ### 1. $L^1 \cap L^2$ Inverse Fourier Bridge -/

/-- For $g \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$, the $L^2$ inverse Fourier transform agrees
a.e. with the pointwise inverse Fourier transform $\mathcal{F}^{-1} g$. -/
theorem coeFn_fourierInv_toLp {g : ℝ → ℂ} (hg₁ : Integrable g volume) (hg₂ : MemLp g 2 volume) :
    (⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm (hg₂.toLp g)) : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ g := by
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hg₁.continuous_fourierInv.locallyIntegrable
    fun φ ↦ ?_
  change ((𝓕⁻ (hg₂.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) φ = _
  rw [← Lp.fourierInv_toTemperedDistribution_eq]
  exact Lp.fourierInv_toTemperedDistribution_apply _ hg₁ hg₂.coeFn_toLp φ

/-- If $u \in L^2(\mathbb{R})$ agrees a.e. with $\mathcal{F}^{-1} h$ for $h \in L^1(\mathbb{R})$,
then its $L^2$ Fourier transform agrees a.e. with $h$. -/
theorem coeFn_fourier_eq_of_ae_eq_fourierInv {u : Lp ℂ 2 (volume : Measure ℝ)} {h : ℝ → ℂ}
    (hh : Integrable h volume) (hu : (u : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ h) :
    (⇑(Lp.fourierTransformₗᵢ ℝ ℂ u) : ℝ → ℂ) =ᵐ[volume] h := by
  have hdist : (u : 𝓢'(ℝ, ℂ)) =
      𝓕⁻ ((hh.toL1 h : Lp ℂ 1 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) := by
    ext φ
    rw [Lp.fourierInv_toTemperedDistribution_apply _ hh hh.coeFn_toL1,
      Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (hu.mono fun x hx ↦ by simp only [hx])
  have hFdist : ((Lp.fourierTransformₗᵢ ℝ ℂ u : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) =
      ((hh.toL1 h : Lp ℂ 1 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) := by
    change ((𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) = _
    rw [← Lp.fourier_toTemperedDistribution_eq, hdist, FourierTransform.fourier_fourierInv_eq]
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hh.locallyIntegrable fun φ ↦ ?_
  rw [hFdist, Lp.toTemperedDistribution_apply]
  exact integral_congr_ae (hh.coeFn_toL1.mono fun x hx ↦ by simp only [hx])

/-! ### 2. Periodic Folding and Trigonometric Polynomial Parseval Identities -/

private theorem lp_norm_sq_eq_integral_sq' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℂ 2 μ) : ‖u‖ ^ 2 = ∫ a : α, ‖(u : α → ℂ) a‖ ^ 2 ∂μ := by
  have hre : ‖u‖ ^ 2 = RCLike.re ⟪u, u⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) u).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner u u)]
  exact integral_congr_ae (.of_forall fun a ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (u a))

private theorem continuous_trigPoly {β : ℝ} (s : Finset ℤ) (c : ℤ → ℂ) :
    Continuous (fun ω : ℝ ↦ ∑ k ∈ s, c k *
      Complex.exp (-2 * Real.pi * Complex.I * ((β * (k : ℝ) : ℝ) : ℂ) * (ω : ℂ))) := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    refine Continuous.add (continuous_const.mul ?_) ih
    exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

/-- Measurability of the $1/\beta$-periodic spectral sum `psiPeriodizationLp β φhat`. -/
theorem measurable_psiPeriodizationLp (β : ℝ) (φhat : Lp ℂ 2 (volume : Measure ℝ)) :
    Measurable (psiPeriodizationLp β φhat) := by
  rw [funext (psiPeriodizationLp_def β φhat)]
  refine Measurable.tsum fun n : ℤ ↦ ?_
  have hm : Measurable fun ω : ℝ ↦ (φhat : ℝ → ℂ) (ω + (n : ℝ) / β) :=
    (Lp.stronglyMeasurable φhat).measurable.comp (measurable_id.add_const _)
  exact hm.norm.pow_const 2

/-- Integrability of `psiPeriodizationLp β φhat` on $(0, 1/\beta]$ for $\beta > 0$. -/
theorem integrable_psiPeriodizationLp_Ioc {β : ℝ} (hβ : 0 < β)
    (φhat : Lp ℂ 2 (volume : Measure ℝ)) :
    Integrable (psiPeriodizationLp β φhat) (volume.restrict (Set.Ioc 0 (1 / β))) := by
  have hnn : ∀ ω : ℝ, 0 ≤ psiPeriodizationLp β φhat ω := fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _
  refine ⟨(measurable_psiPeriodizationLp β φhat).aestronglyMeasurable, ?_⟩
  have hae_enorm : (fun ω ↦ ‖psiPeriodizationLp β φhat ω‖ₑ) =ᵐ[
      volume.restrict (Set.Ioc 0 (1 / β))]
      fun ω ↦ ∑' n : ℤ, ENNReal.ofReal (‖φhat (ω + (n : ℝ) / β)‖ ^ 2) := by
    filter_upwards [ae_restrict_of_ae (ae_summable_psiPeriodizationLp hβ φhat)] with ω hω
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn ω), psiPeriodizationLp_def,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hω]
  have hmeas_n : ∀ n : ℤ, AEMeasurable (fun ω : ℝ ↦ ENNReal.ofReal (‖φhat (ω + (n : ℝ) / β)‖ ^ 2))
      (volume.restrict (Set.Ioc 0 (1 / β))) := fun n ↦
    ((Lp.stronglyMeasurable φhat).measurable.comp
      (measurable_id.add_const _)).norm.pow_const 2 |>.ennreal_ofReal.aemeasurable
  rw [hasFiniteIntegral_def, lintegral_congr_ae hae_enorm, lintegral_tsum hmeas_n]
  have hsum_eq : (∑' n : ℤ, ∫⁻ ω in Set.Ioc 0 (1 / β),
        ENNReal.ofReal (‖φhat (ω + (n : ℝ) / β)‖ ^ 2)) =
      ENNReal.ofReal (∫ ξ : ℝ, ‖φhat ξ‖ ^ 2) := by
    have hshift (n : ℤ) : ∫⁻ ω in Set.Ioc 0 (1 / β),
          ENNReal.ofReal (‖φhat (ω + (n : ℝ) / β)‖ ^ 2) =
        ∫⁻ ξ in Set.Ioc ((n : ℝ) / β) (((n : ℝ) + 1) / β),
          ENNReal.ofReal (‖φhat ξ‖ ^ 2) := by
      have hpres := measurePreserving_add_right (volume : Measure ℝ) ((n : ℝ) / β)
      have hpre : (· + (n : ℝ) / β) ⁻¹' Set.Ioc ((n : ℝ) / β) (((n : ℝ) + 1) / β) =
          Set.Ioc 0 (1 / β) := by
        ext ω; simp only [mem_preimage, mem_Ioc]
        constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨by linarith, ?_⟩
        · have : ((n : ℝ) + 1) / β - (n : ℝ) / β = 1 / β := by rw [add_div, add_sub_cancel_left]
          linarith
        · have : ((n : ℝ) + 1) / β = 1 / β + (n : ℝ) / β := by rw [add_div]; ring
          linarith
      have hst := hpres.setLIntegral_comp_preimage_emb
        (MeasurableEquiv.addRight ((n : ℝ) / β)).measurableEmbedding
        (fun ξ : ℝ ↦ ENNReal.ofReal (‖φhat ξ‖ ^ 2))
        (Set.Ioc ((n : ℝ) / β) (((n : ℝ) + 1) / β))
      rwa [hpre] at hst
    have hdisj : Pairwise fun m n : ℤ ↦
        Disjoint (Set.Ioc ((m : ℝ) / β) (((m : ℝ) + 1) / β))
          (Set.Ioc ((n : ℝ) / β) (((n : ℝ) + 1) / β)) := by
      intro m n hmn
      rw [Set.disjoint_left]
      intro x hm hn
      rcases lt_or_gt_of_ne hmn with hlt | hlt
      · have hle : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hlt
        have hdiv : ((m : ℝ) + 1) / β ≤ (n : ℝ) / β := div_le_div_of_nonneg_right hle hβ.le
        linarith [hm.2, hn.1]
      · have hle : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hlt
        have hdiv : ((n : ℝ) + 1) / β ≤ (m : ℝ) / β := div_le_div_of_nonneg_right hle hβ.le
        linarith [hn.2, hm.1]
    have hiU : (⋃ n : ℤ, Set.Ioc ((n : ℝ) / β) (((n : ℝ) + 1) / β)) = Set.univ := by
      ext x; simp only [mem_iUnion, mem_univ, iff_true, mem_Ioc]
      refine ⟨⌈β * x⌉ - 1, ?_, ?_⟩
      · rw [div_lt_iff₀ hβ]
        have h1 : ((⌈β * x⌉ - 1 : ℤ) : ℝ) < β * x := by
          rw [Int.cast_sub, Int.cast_one, sub_lt_iff_lt_add]; exact Int.ceil_lt_add_one (β * x)
        linarith
      · rw [le_div_iff₀ hβ]; push_cast; linarith [Int.le_ceil (β * x)]
    simp_rw [hshift]
    rw [← lintegral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj, hiU, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (Lp.memLp φhat).norm.integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _)]
  rw [hsum_eq]
  exact ENNReal.ofReal_lt_top

/-- Folding identity for a $(1/\beta)$-periodic nonnegative bounded measurable function against
$\|\hat{\phi}\|^2$: $\int_\mathbb{R} g(\xi) \|\hat{\phi}(\xi)\|^2 \, d\xi =
\int_0^{1/\beta} g(\omega) \Psi_\beta(\omega) \, d\omega$. -/
theorem integral_shiftPeriodic_mul_norm_sq {β : ℝ} (hβ : 0 < β)
    (φhat : Lp ℂ 2 (volume : Measure ℝ)) {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_per : ∀ (n : ℤ) (ω : ℝ), g (ω + (n : ℝ) / β) = g ω)
    (hg_bdd : ∃ C : ℝ, ∀ ω : ℝ, 0 ≤ g ω ∧ g ω ≤ C) :
    (∫ ξ : ℝ, g ξ * ‖φhat ξ‖ ^ 2) =
      ∫ ω in Set.Ioc 0 (1 / β), g ω * psiPeriodizationLp β φhat ω := by
  obtain ⟨C, hg_bd⟩ := hg_bdd
  have hΨ_int := integrable_psiPeriodizationLp_Ioc hβ φhat
  have hgΨ_int : Integrable (fun ω ↦ g ω * psiPeriodizationLp β φhat ω)
      (volume.restrict (Set.Ioc 0 (1 / β))) := by
    refine (hΨ_int.const_mul C).mono'
      (hg_meas.aestronglyMeasurable.mul (measurable_psiPeriodizationLp β φhat).aestronglyMeasurable)
      (.of_forall fun ω ↦ ?_)
    have hΨ_nn : 0 ≤ psiPeriodizationLp β φhat ω := tsum_nonneg fun _ ↦ sq_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg (hg_bd ω).1 hΨ_nn)]
    exact mul_le_mul_of_nonneg_right (hg_bd ω).2 hΨ_nn
  have hF_int_real : Integrable (fun ξ : ℝ ↦ g ξ * ‖φhat ξ‖ ^ 2) volume := by
    refine ((Lp.memLp φhat).norm.integrable_sq.const_mul C).mono'
      (hg_meas.aestronglyMeasurable.mul
        ((Lp.stronglyMeasurable φhat).measurable.norm.pow_const 2).aestronglyMeasurable)
      (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hg_bd ξ).1 (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hg_bd ξ).2 (sq_nonneg _)
  have hF_int : Integrable (fun ξ : ℝ ↦ ((g ξ * ‖φhat ξ‖ ^ 2 : ℝ) : ℂ)) volume := hF_int_real.ofReal
  have hfold := integral_tsum_shift_Ioc_eq hβ hF_int
  have hae : (fun ω ↦ ∑' n : ℤ, ((g (ω + (n : ℝ) / β) * ‖φhat (ω + (n : ℝ) / β)‖ ^ 2 : ℝ) : ℂ)) =ᵐ[
      volume.restrict (Set.Ioc 0 (1 / β))]
      fun ω ↦ ((g ω * psiPeriodizationLp β φhat ω : ℝ) : ℂ) := by
    filter_upwards [ae_restrict_of_ae (ae_summable_psiPeriodizationLp hβ φhat)] with ω hω
    have hterm : (fun n : ℤ ↦ ((g (ω + (n : ℝ) / β) * ‖φhat (ω + (n : ℝ) / β)‖ ^ 2 : ℝ) : ℂ)) =
        fun n : ℤ ↦ ((g ω * ‖φhat (ω + (n : ℝ) / β)‖ ^ 2 : ℝ) : ℂ) := by
      ext n; rw [hg_per n ω]
    rw [hterm]
    have hhas : HasSum (fun n : ℤ ↦ g ω * ‖φhat (ω + (n : ℝ) / β)‖ ^ 2)
        (g ω * psiPeriodizationLp β φhat ω) := by
      simpa only [psiPeriodizationLp_def] using hω.hasSum.mul_left (g ω)
    exact (hhas.map Complex.ofRealCLM Complex.ofRealCLM.continuous).tsum_eq
  have hC : ∫ ω in Set.Ioc 0 (1 / β), ((g ω * psiPeriodizationLp β φhat ω : ℝ) : ℂ) =
      ∫ ξ : ℝ, ((g ξ * ‖φhat ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_congr_ae hae, hfold.2]
  have hC_real : ((∫ ω in Set.Ioc 0 (1 / β), g ω * psiPeriodizationLp β φhat ω : ℝ) : ℂ) =
      ((∫ ξ : ℝ, g ξ * ‖φhat ξ‖ ^ 2 : ℝ) : ℂ) := by
    change Complex.ofRealCLM (∫ ω in Set.Ioc 0 (1 / β), g ω * psiPeriodizationLp β φhat ω) =
      Complex.ofRealCLM (∫ ξ : ℝ, g ξ * ‖φhat ξ‖ ^ 2)
    rw [← Complex.ofRealCLM.integral_comp_comm hgΨ_int,
      ← Complex.ofRealCLM.integral_comp_comm hF_int_real]
    exact hC
  exact (Complex.ofReal_injective hC_real).symm

private theorem fourier_neg_eq_exp {β : ℝ} (hβ : 0 < β) (k : ℤ) (ω : ℝ) :
    @fourier (1 / β) (-k) (ω : AddCircle (1 / β)) =
      Complex.exp (-2 * Real.pi * Complex.I * ((β * (k : ℝ) : ℝ) : ℂ) * (ω : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp [hβ.ne']

private theorem fourier_sum_translateLp {β : ℝ} {φ : ℝ → ℂ} (hφ : MemLp φ 2 volume)
    (s : Finset ℤ) (c : ℤ → ℂ) :
    (⇑(Lp.fourierTransformₗᵢ ℝ ℂ
      (∑ k ∈ s, c k • Gabor.translateLp (β * (k : ℝ)) (hφ.toLp φ))) : ℝ → ℂ) =ᵐ[volume]
      fun ω ↦ (∑ k ∈ s, c k *
        Complex.exp (-2 * Real.pi * Complex.I * ((β * (k : ℝ) : ℝ) : ℂ) * (ω : ℂ))) *
        (Lp.fourierTransformₗᵢ ℝ ℂ (hφ.toLp φ)) ω := by
  let φhat := Lp.fourierTransformₗᵢ ℝ ℂ (hφ.toLp φ)
  have hsum_ae : ∀ t : Finset ℤ,
      (⇑(∑ k ∈ t, c k • Gabor.modulateLp (-(β * (k : ℝ))) φhat) : ℝ → ℂ) =ᵐ[volume]
      fun ω ↦ ∑ k ∈ t, c k * (Gabor.modulateLp (-(β * (k : ℝ))) φhat) ω := by
    intro t
    induction t using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℂ 2 volume
    | cons a t ha ih =>
      simp only [Finset.sum_cons]
      have h1 := Lp.coeFn_add (c a • Gabor.modulateLp (-(β * (a : ℝ))) φhat)
        (∑ k ∈ t, c k • Gabor.modulateLp (-(β * (k : ℝ))) φhat)
      have h2 := Lp.coeFn_smul (c a) (Gabor.modulateLp (-(β * (a : ℝ))) φhat)
      filter_upwards [h1, h2, ih] with ω hadd hsmul hih
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hih]
  have hmap : Lp.fourierTransformₗᵢ ℝ ℂ
      (∑ k ∈ s, c k • Gabor.translateLp (β * (k : ℝ)) (hφ.toLp φ)) =
      ∑ k ∈ s, c k • Gabor.modulateLp (-(β * (k : ℝ))) φhat := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, Gabor.fourierTransform_translateLp]
  have hmod : ∀ k : ℤ, ∀ᵐ ω ∂(volume : Measure ℝ),
      (Gabor.modulateLp (-(β * (k : ℝ))) φhat) ω =
        Complex.exp (-2 * Real.pi * Complex.I * ((β * (k : ℝ) : ℝ) : ℂ) * (ω : ℂ)) * φhat ω := by
    intro k
    filter_upwards [Gabor.coeFn_modulateLp (-(β * (k : ℝ))) φhat] with ω hω
    rw [hω, Gabor.modulateFun_apply]
    congr 2
    push_cast
    ring
  rw [hmap]
  filter_upwards [hsum_ae s, ae_all_iff.2 hmod] with ω h1 h2
  rw [h1]
  trans ∑ k ∈ s, c k * (Complex.exp (-2 * Real.pi * Complex.I * ((β * (k : ℝ) : ℝ) : ℂ) *
      (ω : ℂ)) * φhat ω)
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [h2 k]
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring

private theorem norm_sum_translateLp_sq_eq_Ioc {β : ℝ} (hβ : 0 < β) {φ : ℝ → ℂ}
    (hφ : MemLp φ 2 volume) (s : Finset ℤ) (c : ℤ → ℂ) :
    ‖∑ k ∈ s, c k • Gabor.translateLp (β * (k : ℝ)) (hφ.toLp φ)‖ ^ 2 =
      ∫ ω in Set.Ioc 0 (1 / β),
        ‖∑ k ∈ s, c k * Complex.exp (-2 * Real.pi * Complex.I * ((β * (k : ℝ) : ℝ) : ℂ) *
          (ω : ℂ))‖ ^ 2 * psiPeriodizationLp β (Lp.fourierTransformₗᵢ ℝ ℂ (hφ.toLp φ)) ω := by
  let φhat := Lp.fourierTransformₗᵢ ℝ ℂ (hφ.toLp φ)
  let P : ℝ → ℂ := fun ω ↦ ∑ k ∈ s, c k *
    Complex.exp (-2 * Real.pi * Complex.I * ((β * (k : ℝ) : ℝ) : ℂ) * (ω : ℂ))
  have hP_cont : Continuous P := continuous_trigPoly s c
  have hP_per : ∀ (n : ℤ) (ω : ℝ), P (ω + (n : ℝ) / β) = P ω := fun n ω ↦ by
    dsimp only [P]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    rw [show -2 * Real.pi * Complex.I * ((β * (k : ℝ) : ℝ) : ℂ) * ((ω + (n : ℝ) / β : ℝ) : ℂ) =
        (-2 * Real.pi * Complex.I * ((β * (k : ℝ) : ℝ) : ℂ) * (ω : ℂ)) +
          ((-(k * n) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; field_simp [hβ.ne']; ring]
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hnorm_eq : ‖∑ k ∈ s, c k • Gabor.translateLp (β * (k : ℝ)) (hφ.toLp φ)‖ ^ 2 =
      ∫ ω : ℝ, ‖P ω‖ ^ 2 * ‖φhat ω‖ ^ 2 := by
    rw [← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map, lp_norm_sq_eq_integral_sq']
    refine integral_congr_ae ?_
    filter_upwards [fourier_sum_translateLp hφ s c] with ω hω
    rw [hω, norm_mul, mul_pow]
  rw [hnorm_eq]
  refine integral_shiftPeriodic_mul_norm_sq hβ φhat (hP_cont.measurable.norm.pow_const 2)
    (fun n ω ↦ by rw [hP_per n ω]) ⟨(∑ k ∈ s, ‖c k‖) ^ 2, fun ω ↦ ?_⟩
  refine ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) ?_ 2⟩
  refine (norm_sum_le s _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_mul]
  have hexp : ‖Complex.exp (-2 * Real.pi * Complex.I * ((β * (k : ℝ) : ℝ) : ℂ) * (ω : ℂ))‖ =
      1 := by
    rw [show -2 * Real.pi * Complex.I * ((β * (k : ℝ) : ℝ) : ℂ) * (ω : ℂ) =
        ((-2 * Real.pi * (β * (k : ℝ)) * ω : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hexp, mul_one]

private theorem norm_fourierSpan_sq_eq_Ioc {β : ℝ} (hβ : 0 < β)
    (s : Finset ℤ) (c : ℤ → ℂ) :
    have : Fact (0 < 1 / β) := ⟨by positivity⟩
    ‖∑ k ∈ s, c k • @fourierLp (1 / β) _ 2 _ (-k)‖ ^ 2 =
      β * ∫ ω in Set.Ioc 0 (1 / β),
        ‖∑ k ∈ s, c k * Complex.exp (-2 * Real.pi * Complex.I * ((β * (k : ℝ) : ℝ) : ℂ) *
          (ω : ℂ))‖ ^ 2 := by
  have : Fact (0 < 1 / β) := ⟨by positivity⟩
  let v : Lp ℂ 2 (@AddCircle.haarAddCircle (1 / β) _) :=
    ∑ k ∈ s, c k • @fourierLp (1 / β) _ 2 _ (-k)
  have h1 : ‖v‖ ^ 2 = ∫ x : AddCircle (1 / β), ‖(v : AddCircle (1 / β) → ℂ) x‖ ^ 2
      ∂AddCircle.haarAddCircle := lp_norm_sq_eq_integral_sq' v
  have hv_ae : ∀ t : Finset ℤ,
      ((∑ k ∈ t, c k • @fourierLp (1 / β) _ 2 _ (-k) :
          Lp ℂ 2 (@AddCircle.haarAddCircle (1 / β) _)) : AddCircle (1 / β) → ℂ) =ᵐ[
        AddCircle.haarAddCircle]
        fun x ↦ ∑ k ∈ t, c k * @fourier (1 / β) (-k) x := by
    intro t
    induction t using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℂ 2 _
    | cons a t ha ih =>
      have ha1 := Lp.coeFn_add (c a • @fourierLp (1 / β) _ 2 _ (-a))
        (∑ k ∈ t, c k • @fourierLp (1 / β) _ 2 _ (-k))
      have ha2 := Lp.coeFn_smul (c a) (@fourierLp (1 / β) _ 2 _ (-a))
      have ha3 := coeFn_fourierLp (T := 1 / β) 2 (-a)
      filter_upwards [ha1, ha2, ha3, ih] with x hx1 hx2 hx3 hx4
      simp only [Finset.sum_cons] at hx1 ⊢
      rw [hx1, Pi.add_apply, hx2, Pi.smul_apply, smul_eq_mul, hx3, hx4]
  have hinv_eq : (1 / β)⁻¹ = β := by simp [one_div]
  have h2 : ∫ x : AddCircle (1 / β), ‖(v : AddCircle (1 / β) → ℂ) x‖ ^ 2
      ∂AddCircle.haarAddCircle =
      β * ∫ ω in Set.Ioc 0 (1 / β),
        ‖∑ k ∈ s, c k * @fourier (1 / β) (-k) (ω : AddCircle (1 / β))‖ ^ 2 := by
    rw [integral_congr_ae ((hv_ae s).mono fun x hx ↦ congrArg (‖·‖ ^ 2) hx),
      AddCircle.integral_haarAddCircle, smul_eq_mul, hinv_eq,
      ← AddCircle.integral_preimage (1 / β) 0
        (fun x : AddCircle (1 / β) ↦ ‖∑ k ∈ s, c k * @fourier (1 / β) (-k) x‖ ^ 2),
      zero_add]
  change ‖v‖ ^ 2 = _
  rw [h1, h2]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun ω _ ↦ ?_
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fourier_neg_eq_exp hβ k ω]

private theorem norm_fourierSpan_sq_eq_sum {β : ℝ} (hβ : 0 < β) (s : Finset ℤ) (c : ℤ → ℂ) :
    have : Fact (0 < 1 / β) := ⟨by positivity⟩
    ‖∑ k ∈ s, c k • @fourierLp (1 / β) _ 2 _ (-k)‖ ^ 2 = ∑ k ∈ s, ‖c k‖ ^ 2 := by
  have : Fact (0 < 1 / β) := ⟨by positivity⟩
  have horth : Orthonormal ℂ (fun k : ℤ ↦ @fourierLp (1 / β) _ 2 _ (-k)) :=
    ⟨fun k ↦ (@orthonormal_fourier (1 / β) _).1 (-k),
      fun i j hij ↦ (@orthonormal_fourier (1 / β) _).2 (neg_injective.ne hij)⟩
  simpa using horth.orthogonalFamily.norm_sum c s

/-- Transfer of $(A, B)$-Riesz sequence bounds from `shiftBasisLp β hφ` to `Gabor.translateLp`. -/
theorem isRieszSequence_translateLp_of_isRieszBasis {β A B : ℝ} {φ : ℝ → ℂ} (hφ : MemLp φ 2 volume)
    (hBasis : IsRieszBasis ℂ (shiftBasisLp β hφ) A B) :
    IsRieszSequence ℂ (fun n : ℤ ↦ Gabor.translateLp (β * n) (hφ.toLp φ)) A B := by
  have hsub := isRieszSequence_iff_finset.1 (isRieszBasis_iff.1 hBasis).1
  refine isRieszSequence_iff_finset.2 ⟨hsub.1, hsub.2.1, fun s c ↦ ?_⟩
  have hval : ((∑ k ∈ s, c k • shiftBasisLp β hφ k : shiftInvariantSubspaceLp β hφ) :
      Lp ℂ 2 (volume : Measure ℝ)) =
      ∑ k ∈ s, c k • Gabor.translateLp (β * k) (hφ.toLp φ) := by
    rw [Submodule.coe_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have h_eq : ‖∑ k ∈ s, c k • shiftBasisLp β hφ k‖ =
      ‖∑ k ∈ s, c k • Gabor.translateLp (β * k) (hφ.toLp φ)‖ := by
    rw [← hval]; rfl
  rw [← h_eq]
  exact hsub.2.2 s c

private theorem l2_addCircle_approx_of_set {β : ℝ} (hβ : 0 < β) {E : Set ℝ}
    (hE_meas : MeasurableSet E) (hE_sub : E ⊆ Set.Ioc 0 (1 / β)) :
    ∃ (s : ℕ → Finset ℤ) (c : ℕ → ℤ → ℂ),
      let P : ℕ → ℝ → ℂ := fun n ω ↦
        ∑ k ∈ s n, c n k * Complex.exp (-2 * Real.pi * Complex.I * ((β * (k : ℝ) : ℝ) : ℂ) *
          (ω : ℂ))
      (∀ᵐ ω ∂(volume.restrict (Set.Ioc 0 (1 / β))),
        Tendsto (fun n ↦ P n ω) atTop (𝓝 (E.indicator (fun _ ↦ (1 : ℂ)) ω))) ∧
      Tendsto (fun n ↦ ∫ ω in Set.Ioc 0 (1 / β), ‖P n ω‖ ^ 2) atTop
        (𝓝 ((volume E).toReal)) ∧
      Tendsto (fun n ↦ ∫ ω in Set.Ioc 0 (1 / β),
        ‖P n ω - E.indicator (fun _ ↦ (1 : ℂ)) ω‖ ^ 2) atTop (𝓝 0) := by
  have : Fact (0 < 1 / β) := ⟨by positivity⟩
  let u : ℝ → ℂ := E.indicator (fun _ ↦ (1 : ℂ))
  let U : AddCircle (1 / β) → ℂ := AddCircle.liftIoc (1 / β) 0 u
  have hu_mem : MemLp u 2 (volume.restrict (Set.Ioc 0 (0 + 1 / β))) := by
    rw [zero_add]
    exact MemLp.indicator hE_meas.nullMeasurableSet (memLp_const (1 : ℂ))
  have hU_mem : MemLp U 2 (@AddCircle.haarAddCircle (1 / β) _) :=
    hu_mem.memLp_liftIoc.haarAddCircle
  let ULp : Lp ℂ 2 (@AddCircle.haarAddCircle (1 / β) _) := hU_mem.toLp U
  have hdense : ULp ∈ (Submodule.span ℂ
      (Set.range (@fourierLp (1 / β) _ 2 _))).topologicalClosure := by
    rw [span_fourierLp_closure_eq_top (T := 1 / β) (p := 2) ENNReal.ofNat_ne_top]
    trivial
  have hmem_cl : ULp ∈ closure (Submodule.span ℂ
      (Set.range (@fourierLp (1 / β) _ 2 _)) :
      Set (Lp ℂ 2 (@AddCircle.haarAddCircle (1 / β) _))) := by
    rwa [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hdense
  have hex : ∀ m : ℕ, ∃ v ∈ Submodule.span ℂ
      (Set.range (@fourierLp (1 / β) _ 2 _)), dist ULp v < 1 / ((m : ℝ) + 1) :=
    fun m ↦ Metric.mem_closure_iff.1 hmem_cl (1 / ((m : ℝ) + 1)) (by positivity)
  choose v hv_mem hv_dist using hex
  have hv_lim : Tendsto v atTop (𝓝 ULp) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun m ↦ by rw [dist_comm]; exact (hv_dist m).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hv_lim).exists_seq_tendsto_ae
  have hcoeff : ∀ n : ℕ, ∃ f₀ : ℤ →₀ ℂ,
      v (ns n) = ∑ j ∈ f₀.support, f₀ j • @fourierLp (1 / β) _ 2 _ j := by
    intro n
    obtain ⟨f₀, hf₀⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (hv_mem (ns n))
    exact ⟨f₀, hf₀.symm⟩
  choose f₀ hf₀ using hcoeff
  let s : ℕ → Finset ℤ := fun n ↦ (f₀ n).support.map ⟨Neg.neg, neg_injective⟩
  let c : ℕ → ℤ → ℂ := fun n k ↦ f₀ n (-k)
  have hsum_ae : ∀ (f₀' : ℤ →₀ ℂ),
      ((∑ j ∈ f₀'.support, f₀' j • @fourierLp (1 / β) _ 2 _ j :
          Lp ℂ 2 (@AddCircle.haarAddCircle (1 / β) _)) : AddCircle (1 / β) → ℂ) =ᵐ[
        AddCircle.haarAddCircle]
        fun x ↦ ∑ j ∈ f₀'.support, f₀' j * @fourier (1 / β) j x := fun f₀' ↦ by
    generalize f₀'.support = t
    induction t using Finset.cons_induction with
    | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℂ 2 _
    | cons a t ha ih =>
      have h1 := Lp.coeFn_add (f₀' a • @fourierLp (1 / β) _ 2 _ a)
        (∑ j ∈ t, f₀' j • @fourierLp (1 / β) _ 2 _ j)
      have h2 := Lp.coeFn_smul (f₀' a) (@fourierLp (1 / β) _ 2 _ a)
      have h3 := coeFn_fourierLp (T := 1 / β) 2 a
      filter_upwards [h1, h2, h3, ih] with x hx1 hx2 hx3 hx4
      simp only [Finset.sum_cons] at hx1 ⊢
      rw [hx1, Pi.add_apply, hx2, Pi.smul_apply, smul_eq_mul, hx3, hx4]
  refine ⟨s, c, ?_, ?_, ?_⟩
  · have hae_vol : ∀ᵐ x ∂(volume : Measure (AddCircle (1 / β))),
        Tendsto (fun n ↦ (v (ns n) : AddCircle (1 / β) → ℂ) x) atTop (𝓝 (ULp x)) := by
      rw [ae_iff, AddCircle.volume_eq_smul_haarAddCircle, smul_apply,
        ae_iff.1 hns_ae, smul_zero]
    have hae_v : ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure (AddCircle (1 / β))),
        (v (ns n) : AddCircle (1 / β) → ℂ) x =
          ∑ k ∈ s n, c n k * @fourier (1 / β) (-k) x := fun n ↦ by
      have hfx : (fun x ↦ ∑ j ∈ (f₀ n).support, f₀ n j * @fourier (1 / β) j x) =
          fun x ↦ ∑ k ∈ s n, c n k * @fourier (1 / β) (-k) x := by
        ext x
        simp only [s, Finset.sum_map, Function.Embedding.coeFn_mk, c, neg_neg]
      have hsub : (v (ns n) : AddCircle (1 / β) → ℂ) =ᵐ[AddCircle.haarAddCircle]
          fun x ↦ ∑ k ∈ s n, c n k * @fourier (1 / β) (-k) x := by
        rw [← hfx, hf₀ n]
        exact hsum_ae (f₀ n)
      rw [ae_iff, AddCircle.volume_eq_smul_haarAddCircle, smul_apply,
        ae_iff.1 hsub, smul_zero]
    have hae_U : ∀ᵐ x ∂(volume : Measure (AddCircle (1 / β))), (ULp : AddCircle (1 / β) → ℂ) x =
        U x := by
      rw [ae_iff, AddCircle.volume_eq_smul_haarAddCircle, smul_apply,
        ae_iff.1 hU_mem.coeFn_toLp, smul_zero]
    have hqmp := (AddCircle.measurePreserving_mk (1 / β) 0).quasiMeasurePreserving
    have hmk_v := hqmp.ae (ae_all_iff.2 hae_v)
    have hmk_lim := hqmp.ae hae_vol
    have hmk_U := hqmp.ae hae_U
    rw [zero_add] at hmk_v hmk_lim hmk_U
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hmk_lim, hmk_v, hmk_U]
      with ω hω hlim hvn hU
    have hP_eq : ∀ n : ℕ,
        (∑ k ∈ s n, c n k * Complex.exp (-2 * Real.pi * Complex.I * ((β * (k : ℝ) : ℝ) : ℂ) *
          (ω : ℂ))) = (v (ns n) : AddCircle (1 / β) → ℂ) (ω : AddCircle (1 / β)) := by
      intro n
      rw [hvn n]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← fourier_neg_eq_exp hβ k ω]
    have hu_eq : U (ω : AddCircle (1 / β)) = u ω := by
      dsimp only [U]
      rw [AddCircle.liftIoc_coe_apply (by simpa only [zero_add] using hω)]
    rw [hU, hu_eq] at hlim
    exact hlim.congr fun n ↦ (hP_eq n).symm
  · have hnorm_sq : ∀ n : ℕ, (∫ ω in Set.Ioc 0 (1 / β),
        ‖∑ k ∈ s n, c n k * Complex.exp (-2 * Real.pi * Complex.I * ((β * (k : ℝ) : ℝ) : ℂ) *
          (ω : ℂ))‖ ^ 2) = (1 / β) * ‖v (ns n)‖ ^ 2 := fun n ↦ by
      have hv_eq : v (ns n) = ∑ k ∈ s n, c n k • @fourierLp (1 / β) _ 2 _ (-k) := by
        rw [hf₀ n, Finset.sum_map]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [c]
      rw [hv_eq, norm_fourierSpan_sq_eq_Ioc hβ, one_div, inv_mul_cancel_left₀ hβ.ne']
    have hinv_cancel : (1 / β) * (1 / β)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    have hULp_sq : (1 / β) * ‖ULp‖ ^ 2 = (volume E).toReal := by
      rw [lp_norm_sq_eq_integral_sq' ULp,
        integral_congr_ae (hU_mem.coeFn_toLp.mono fun x hx ↦ congrArg (‖·‖ ^ 2) hx),
        AddCircle.integral_haarAddCircle, smul_eq_mul, ← mul_assoc, hinv_cancel, one_mul,
        ← AddCircle.integral_preimage (1 / β) 0 (fun x ↦ ‖U x‖ ^ 2), zero_add]
      have hcongr : ∫ ω in Set.Ioc 0 (1 / β), ‖U (ω : AddCircle (1 / β))‖ ^ 2 =
          ∫ ω in Set.Ioc 0 (1 / β), ‖u ω‖ ^ 2 := by
        refine setIntegral_congr_fun measurableSet_Ioc fun ω hω ↦ ?_
        dsimp only [U]; rw [AddCircle.liftIoc_coe_apply (by simpa only [zero_add] using hω)]
      rw [hcongr]
      have hint_ind : ∫ ω in Set.Ioc 0 (1 / β), ‖u ω‖ ^ 2 =
          ∫ ω in Set.Ioc 0 (1 / β), E.indicator (fun _ ↦ (1 : ℝ)) ω := by
        refine setIntegral_congr_fun measurableSet_Ioc fun ω _ ↦ ?_
        by_cases h : ω ∈ E <;> simp [u, h]
      rw [hint_ind, integral_indicator hE_meas, Measure.restrict_restrict hE_meas,
        Set.inter_eq_left.mpr hE_sub, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def]
    have htend := ((hv_lim.comp hns_mono.tendsto_atTop).norm.pow 2).const_mul (1 / β)
    rw [hULp_sq] at htend
    exact htend.congr fun n ↦ (hnorm_sq n).symm
  · have hinv_cancel : (1 / β) * (1 / β)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    have hdiff_sq : ∀ n : ℕ, (∫ ω in Set.Ioc 0 (1 / β),
        ‖(∑ k ∈ s n, c n k * Complex.exp (-2 * Real.pi * Complex.I * ((β * (k : ℝ) : ℝ) : ℂ) *
          (ω : ℂ))) - u ω‖ ^ 2) = (1 / β) * ‖v (ns n) - ULp‖ ^ 2 := fun n ↦ by
      have hv_ae : (v (ns n) : AddCircle (1 / β) → ℂ) =ᵐ[AddCircle.haarAddCircle]
          fun x ↦ ∑ k ∈ s n, c n k * @fourier (1 / β) (-k) x := by
        rw [hf₀ n]
        filter_upwards [hsum_ae (f₀ n)] with x hx
        rw [hx, Finset.sum_map]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [c]
      have hdiff_ae : ((v (ns n) - ULp : Lp ℂ 2 (@AddCircle.haarAddCircle (1 / β) _)) :
            AddCircle (1 / β) → ℂ) =ᵐ[AddCircle.haarAddCircle]
          fun x ↦ (∑ k ∈ s n, c n k * @fourier (1 / β) (-k) x) - U x := by
        filter_upwards [Lp.coeFn_sub (v (ns n)) ULp, hv_ae, hU_mem.coeFn_toLp] with x h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
      rw [lp_norm_sq_eq_integral_sq' (v (ns n) - ULp),
        integral_congr_ae (hdiff_ae.mono fun x hx ↦ congrArg (‖·‖ ^ 2) hx),
        AddCircle.integral_haarAddCircle, smul_eq_mul, ← mul_assoc, hinv_cancel, one_mul,
        ← AddCircle.integral_preimage (1 / β) 0
          (fun x ↦ ‖(∑ k ∈ s n, c n k * @fourier (1 / β) (-k) x) - U x‖ ^ 2), zero_add]
      refine setIntegral_congr_fun measurableSet_Ioc fun ω hω ↦ ?_
      have hU_eq : U (ω : AddCircle (1 / β)) = u ω := by
        dsimp only [U]; rw [AddCircle.liftIoc_coe_apply (by simpa only [zero_add] using hω)]
      rw [hU_eq]
      congr 3
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [fourier_neg_eq_exp hβ k ω]
    have htend0 : Tendsto (fun n ↦ (1 / β) * ‖v (ns n) - ULp‖ ^ 2) atTop (𝓝 0) := by
      have hlim := ((hv_lim.comp hns_mono.tendsto_atTop).sub
        (tendsto_const_nhds (x := ULp))).norm.pow 2
      simpa only [Function.comp_def, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero] using hlim.const_mul (1 / β)
    exact htend0.congr fun n ↦ (hdiff_sq n).symm

/-- Periodized Fourier lower and upper bounds on $\Psi_\beta$: if
$(T_{\beta n} \phi)_{n \in \mathbb{Z}}$ is an $(A, B)$-Riesz sequence in $L^2(\mathbb{R})$ with
$\beta > 0$, then $\beta A \le \Psi_\beta(\omega) \le \beta B$ for almost every
$\omega \in \mathbb{R}$. -/
theorem psiPeriodizationLp_bounds_of_isRieszSequence {β A B : ℝ} (hβ : 0 < β) {φ : ℝ → ℂ}
    (hφ : MemLp φ 2 volume)
    (hseq : IsRieszSequence ℂ (fun n : ℤ ↦ Gabor.translateLp (β * n) (hφ.toLp φ)) A B) :
    ∀ᵐ ω ∂(volume : Measure ℝ),
      β * A ≤ psiPeriodizationLp β (Lp.fourierTransformₗᵢ ℝ ℂ (hφ.toLp φ)) ω ∧
      psiPeriodizationLp β (Lp.fourierTransformₗᵢ ℝ ℂ (hφ.toLp φ)) ω ≤ β * B := by
  let φhat := Lp.fourierTransformₗᵢ ℝ ℂ (hφ.toLp φ)
  let Ψ := psiPeriodizationLp β φhat
  have hA : 0 < A := (isRieszSequence_iff.1 hseq).1
  have hAB : A ≤ B := (isRieszSequence_iff.1 hseq).2.1
  have hΨ_meas : Measurable Ψ := measurable_psiPeriodizationLp β φhat
  have hΨ_int : Integrable Ψ (volume.restrict (Set.Ioc 0 (1 / β))) :=
    integrable_psiPeriodizationLp_Ioc hβ φhat
  have hΨ_nn : ∀ ω : ℝ, 0 ≤ Ψ ω := fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _
  have hpoly_bounds (s : Finset ℤ) (c : ℤ → ℂ) :
      let P : ℝ → ℂ := fun ω ↦ ∑ k ∈ s, c k *
        Complex.exp (-2 * Real.pi * Complex.I * ((β * (k : ℝ) : ℝ) : ℂ) * (ω : ℂ))
      A * β * ∫ ω in Set.Ioc 0 (1 / β), ‖P ω‖ ^ 2 ≤
        ∫ ω in Set.Ioc 0 (1 / β), ‖P ω‖ ^ 2 * Ψ ω ∧
      ∫ ω in Set.Ioc 0 (1 / β), ‖P ω‖ ^ 2 * Ψ ω ≤
        B * β * ∫ ω in Set.Ioc 0 (1 / β), ‖P ω‖ ^ 2 := by
    intro P
    have hlow := hseq.le_norm_sum_sq s c
    have hup := hseq.norm_sum_sq_le s c
    rw [norm_sum_translateLp_sq_eq_Ioc hβ hφ s c] at hlow hup
    have hsum_c : ∑ k ∈ s, ‖c k‖ ^ 2 = β * ∫ ω in Set.Ioc 0 (1 / β), ‖P ω‖ ^ 2 := by
      have h1 := norm_fourierSpan_sq_eq_Ioc hβ s c
      have h2 := norm_fourierSpan_sq_eq_sum hβ s c
      exact h2.symm.trans h1
    rw [hsum_c] at hlow hup
    exact ⟨by linarith, by linarith⟩
  have hup_set {E : Set ℝ} (hE_meas : MeasurableSet E) (hE_sub : E ⊆ Set.Ioc 0 (1 / β)) :
      ∫ ω in E, Ψ ω ≤ β * B * (volume E).toReal := by
    obtain ⟨s, c, hae, hnorm_lim, _⟩ := l2_addCircle_approx_of_set hβ hE_meas hE_sub
    let P : ℕ → ℝ → ℂ := fun n ω ↦
      ∑ k ∈ s n, c n k * Complex.exp (-2 * Real.pi * Complex.I * ((β * (k : ℝ) : ℝ) : ℂ) *
        (ω : ℂ))
    have hfatou : ∫⁻ ω in Set.Ioc 0 (1 / β),
          ‖E.indicator (fun _ ↦ (1 : ℂ)) ω‖ₑ ^ (2 : ℕ) * ENNReal.ofReal (Ψ ω) ≤
        liminf (fun n ↦ ∫⁻ ω in Set.Ioc 0 (1 / β),
          ‖P n ω‖ₑ ^ (2 : ℕ) * ENNReal.ofReal (Ψ ω)) atTop := by
      have hlim_ae : ∀ᵐ ω ∂(volume.restrict (Set.Ioc 0 (1 / β))),
          Tendsto (fun n ↦ ‖P n ω‖ₑ ^ (2 : ℕ) * ENNReal.ofReal (Ψ ω)) atTop
            (𝓝 (‖E.indicator (fun _ ↦ (1 : ℂ)) ω‖ₑ ^ (2 : ℕ) * ENNReal.ofReal (Ψ ω))) := by
        filter_upwards [hae] with ω hω
        have hne_top1 : ‖E.indicator (fun _ ↦ (1 : ℂ)) ω‖ₑ ≠ ⊤ := by
          by_cases h : ω ∈ E <;> simp [h]
        have hsq : Tendsto (fun n ↦ ‖P n ω‖ₑ ^ (2 : ℕ)) atTop
            (𝓝 (‖E.indicator (fun _ ↦ (1 : ℂ)) ω‖ₑ ^ (2 : ℕ))) := by
          simp_rw [pow_two]
          exact ENNReal.Tendsto.mul hω.eNorm (Or.inr hne_top1) hω.eNorm (Or.inr hne_top1)
        have hne_top : ‖E.indicator (fun _ ↦ (1 : ℂ)) ω‖ₑ ^ (2 : ℕ) ≠ ⊤ := by
          by_cases h : ω ∈ E <;> simp [h]
        exact ENNReal.Tendsto.mul hsq (Or.inr ENNReal.ofReal_ne_top)
          tendsto_const_nhds (Or.inr hne_top)
      have hle_liminf : ∀ᵐ ω ∂(volume.restrict (Set.Ioc 0 (1 / β))),
          ‖E.indicator (fun _ ↦ (1 : ℂ)) ω‖ₑ ^ (2 : ℕ) * ENNReal.ofReal (Ψ ω) ≤
            liminf (fun n ↦ ‖P n ω‖ₑ ^ (2 : ℕ) * ENNReal.ofReal (Ψ ω)) atTop :=
        hlim_ae.mono fun ω hω ↦ hω.liminf_eq.ge
      have hm : ∀ n : ℕ, Measurable fun ω : ℝ ↦ ‖P n ω‖ₑ ^ (2 : ℕ) * ENNReal.ofReal (Ψ ω) :=
        fun n ↦ ((continuous_trigPoly (s n) (c n)).measurable.eNorm.pow_const 2).mul
          hΨ_meas.ennreal_ofReal
      exact (lintegral_mono_ae hle_liminf).trans (lintegral_liminf_le hm)
    have hstep : ∀ n : ℕ, ∫⁻ ω in Set.Ioc 0 (1 / β), ‖P n ω‖ₑ ^ (2 : ℕ) * ENNReal.ofReal (Ψ ω) ≤
        ENNReal.ofReal (B * β * ∫ ω in Set.Ioc 0 (1 / β), ‖P n ω‖ ^ 2) := fun n ↦ by
      have hP_cont : Continuous (P n) := continuous_trigPoly (s n) (c n)
      have hint_PΨ : Integrable (fun ω ↦ ‖P n ω‖ ^ 2 * Ψ ω)
          (volume.restrict (Set.Ioc 0 (1 / β))) := by
        let M : ℝ := ∑ k ∈ s n, ‖c n k‖
        refine (hΨ_int.mul_const (M ^ 2)).mono'
          ((hP_cont.measurable.norm.pow_const 2).mul hΨ_meas).aestronglyMeasurable
          (.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hΨ_nn ω))]
        have hP_le : ‖P n ω‖ ≤ M := (norm_sum_le (s n) _).trans (Finset.sum_le_sum fun k _ ↦ by
          rw [norm_mul]
          have hexp : ‖Complex.exp (-2 * Real.pi * Complex.I * ((β * (k : ℝ) : ℝ) : ℂ) *
              (ω : ℂ))‖ = 1 := by
            rw [show -2 * Real.pi * Complex.I * ((β * (k : ℝ) : ℝ) : ℂ) * (ω : ℂ) =
                ((-2 * Real.pi * (β * (k : ℝ)) * ω : ℝ) : ℂ) * Complex.I by push_cast; ring]
            exact Complex.norm_exp_ofReal_mul_I _
          rw [hexp, mul_one])
        calc ‖P n ω‖ ^ 2 * Ψ ω ≤ M ^ 2 * Ψ ω :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hP_le 2) (hΨ_nn ω)
          _ = Ψ ω * M ^ 2 := mul_comm _ _
      have hpt : (fun ω ↦ ‖P n ω‖ₑ ^ (2 : ℕ) * ENNReal.ofReal (Ψ ω)) =
          fun ω ↦ ENNReal.ofReal (‖P n ω‖ ^ 2 * Ψ ω) := by
        ext ω
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
      rw [hpt, ← ofReal_integral_eq_lintegral_ofReal hint_PΨ
        (.of_forall fun ω ↦ mul_nonneg (sq_nonneg _) (hΨ_nn ω))]
      exact ENNReal.ofReal_le_ofReal (hpoly_bounds (s n) (c n)).2
    have hliminf_le : liminf (fun n ↦ ∫⁻ ω in Set.Ioc 0 (1 / β),
          ‖P n ω‖ₑ ^ (2 : ℕ) * ENNReal.ofReal (Ψ ω)) atTop ≤
        ENNReal.ofReal (B * β * (volume E).toReal) := by
      have ht_rhs : Tendsto (fun n ↦ ENNReal.ofReal (B * β * ∫ ω in Set.Ioc 0 (1 / β),
            ‖P n ω‖ ^ 2)) atTop (𝓝 (ENNReal.ofReal (B * β * (volume E).toReal))) :=
        ENNReal.continuous_ofReal.tendsto _ |>.comp (hnorm_lim.const_mul (B * β))
      exact (liminf_le_liminf (Eventually.of_forall hstep)).trans_eq ht_rhs.liminf_eq
    have hLHS_eq : ∫⁻ ω in Set.Ioc 0 (1 / β),
          ‖E.indicator (fun _ ↦ (1 : ℂ)) ω‖ₑ ^ (2 : ℕ) * ENNReal.ofReal (Ψ ω) =
        ENNReal.ofReal (∫ ω in E, Ψ ω) := by
      have hpt : (fun ω ↦ ‖E.indicator (fun _ ↦ (1 : ℂ)) ω‖ₑ ^ (2 : ℕ) * ENNReal.ofReal (Ψ ω)) =
          E.indicator (fun ω ↦ ENNReal.ofReal (Ψ ω)) := by
        ext ω; by_cases h : ω ∈ E <;> simp [h]
      rw [hpt, lintegral_indicator hE_meas, Measure.restrict_restrict hE_meas,
        Set.inter_eq_left.mpr hE_sub, ← ofReal_integral_eq_lintegral_ofReal
          (hΨ_int.mono_measure (Measure.restrict_mono hE_sub le_rfl))
          (.of_forall fun ω ↦ hΨ_nn ω)]
    have hofReal : ENNReal.ofReal (∫ ω in E, Ψ ω) ≤ ENNReal.ofReal (B * β * (volume E).toReal) :=
      hLHS_eq ▸ (hfatou.trans hliminf_le)
    have hB_nn : 0 ≤ B * β * (volume E).toReal :=
      mul_nonneg (mul_nonneg (hA.trans_le hAB).le hβ.le) ENNReal.toReal_nonneg
    calc ∫ ω in E, Ψ ω ≤ B * β * (volume E).toReal :=
          (ENNReal.ofReal_le_ofReal_iff hB_nn).1 hofReal
      _ = β * B * (volume E).toReal := by ring
  have hΨ_upper_Ioc : ∀ᵐ ω ∂(volume.restrict (Set.Ioc 0 (1 / β))), Ψ ω ≤ β * B := by
    have h_n (n : ℕ) : ∀ᵐ ω ∂(volume.restrict (Set.Ioc 0 (1 / β))),
        Ψ ω < β * B + 1 / ((n : ℝ) + 1) := by
      let E : Set ℝ := Set.Ioc 0 (1 / β) ∩ {ω | β * B + 1 / ((n : ℝ) + 1) ≤ Ψ ω}
      have hE_meas : MeasurableSet E := measurableSet_Ioc.inter (hΨ_meas measurableSet_Ici)
      have hE_sub : E ⊆ Set.Ioc 0 (1 / β) := Set.inter_subset_left
      have hE_fin : volume E < ⊤ :=
        (measure_mono hE_sub).trans_lt
          (by rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_lt_top)
      have hlow_int : (β * B + 1 / ((n : ℝ) + 1)) * (volume E).toReal ≤ ∫ ω in E, Ψ ω := by
        calc (β * B + 1 / ((n : ℝ) + 1)) * (volume E).toReal
            = ∫ _ in E, (β * B + 1 / ((n : ℝ) + 1)) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
          _ ≤ ∫ ω in E, Ψ ω := by
              refine setIntegral_mono_on (integrableOn_const (hs := hE_fin.ne))
                (hΨ_int.mono_measure (Measure.restrict_mono hE_sub le_rfl)) hE_meas ?_
              intro ω hω; exact hω.2
      have hup_int := hup_set hE_meas hE_sub
      have hnn : 0 ≤ (volume E).toReal := ENNReal.toReal_nonneg
      have hvol0 : (volume E).toReal = 0 := by
        nlinarith [hnn, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      have hnull : volume E = 0 :=
        (ENNReal.toReal_eq_zero_iff _).1 hvol0 |>.resolve_right hE_fin.ne
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hae0 : ∀ᵐ ω ∂volume, ω ∉ E := by
        rw [ae_iff]
        simpa only [not_not, Set.ofPred_mem_eq] using hnull
      filter_upwards [hae0] with ω hω hIoc
      exact lt_of_not_ge fun hle ↦ hω ⟨hIoc, hle⟩
    filter_upwards [ae_all_iff.2 h_n] with ω hω
    exact le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      linarith [hω n]
  have hlow_set {E : Set ℝ} (hE_meas : MeasurableSet E) (hE_sub : E ⊆ Set.Ioc 0 (1 / β)) :
      β * A * (volume E).toReal ≤ ∫ ω in E, Ψ ω := by
    obtain ⟨s, c, _, hnorm_lim, hdiff_lim⟩ := l2_addCircle_approx_of_set hβ hE_meas hE_sub
    let P : ℕ → ℝ → ℂ := fun n ω ↦
      ∑ k ∈ s n, c n k * Complex.exp (-2 * Real.pi * Complex.I * ((β * (k : ℝ) : ℝ) : ℂ) *
        (ω : ℂ))
    let u : ℝ → ℂ := E.indicator (fun _ ↦ (1 : ℂ))
    let μ := volume.restrict (Set.Ioc 0 (1 / β))
    have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
    have hB_nn : 0 ≤ β * B := mul_nonneg hβ.le (hA.trans_le hAB).le
    have hu_Ψ : ∫ ω in Set.Ioc 0 (1 / β), ‖u ω‖ ^ 2 * Ψ ω = ∫ ω in E, Ψ ω := by
      have h1 : (fun ω ↦ ‖u ω‖ ^ 2 * Ψ ω) = E.indicator Ψ := by
        ext ω; by_cases h : ω ∈ E <;> simp [u, h]
      rw [h1, integral_indicator hE_meas, Measure.restrict_restrict hE_meas,
        Set.inter_eq_left.mpr hE_sub]
    have hP_bd (n : ℕ) : ∀ ω : ℝ, ‖P n ω‖ ≤ ∑ k ∈ s n, ‖c n k‖ := fun ω ↦
      (norm_sum_le (s n) _).trans (Finset.sum_le_sum fun k _ ↦ by
        rw [norm_mul]
        have hexp : ‖Complex.exp (-2 * Real.pi * Complex.I * ((β * (k : ℝ) : ℝ) : ℂ) *
            (ω : ℂ))‖ = 1 := by
          rw [show -2 * Real.pi * Complex.I * ((β * (k : ℝ) : ℝ) : ℂ) * (ω : ℂ) =
              ((-2 * Real.pi * (β * (k : ℝ)) * ω : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [hexp, mul_one])
    have hdiff_int (n : ℕ) : Integrable (fun ω ↦ ‖P n ω - u ω‖ ^ 2) μ := by
      have hd_m : MemLp (fun ω ↦ P n ω - u ω) 2 μ :=
        (MemLp.of_bound (continuous_trigPoly (s n) (c n)).aestronglyMeasurable
          (∑ k ∈ s n, ‖c n k‖) (.of_forall fun ω ↦ hP_bd n ω)).sub
          (MemLp.indicator hE_meas.nullMeasurableSet (memLp_const 1))
      exact hd_m.norm.integrable_sq
    have hdiff1_int (n : ℕ) : Integrable (fun ω ↦ ‖P n ω - u ω‖) μ := by
      have hpt : ∀ ω : ℝ, ‖P n ω - u ω‖ ≤ 1 + ‖P n ω - u ω‖ ^ 2 := fun ω ↦ by
        nlinarith [sq_nonneg (‖P n ω - u ω‖ - 1)]
      refine ((integrable_const (1 : ℝ)).add (hdiff_int n)).mono'
        (((continuous_trigPoly (s n) (c n)).aestronglyMeasurable.sub
          (measurable_const.indicator hE_meas).aestronglyMeasurable).norm)
        (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt ω)
    have hdiff1_lim : Tendsto (fun n ↦ ∫ ω in Set.Ioc 0 (1 / β), ‖P n ω - u ω‖) atTop (𝓝 0) := by
      refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
      let δ : ℝ := ε / (2 * (1 / β + 1))
      have hδ : 0 < δ := by positivity
      have hδ2 : 0 < (ε / 2) * δ := mul_pos (half_pos hε) hδ
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hdiff_lim ((ε / 2) * δ) hδ2
      refine ⟨N, fun n hn' ↦ ?_⟩
      have hn := hN n hn'
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hn
      have hpt : ∀ ω : ℝ, ‖P n ω - u ω‖ ≤ δ + (1 / δ) * ‖P n ω - u ω‖ ^ 2 := fun ω ↦ by
        by_cases hx : ‖P n ω - u ω‖ ≤ δ
        · exact hx.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _)))
        · have hx0 : δ < ‖P n ω - u ω‖ := lt_of_not_ge hx
          have hsq : ‖P n ω - u ω‖ ≤ ‖P n ω - u ω‖ ^ 2 / δ := (le_div_iff₀ hδ).mpr (by nlinarith)
          have hsq' : ‖P n ω - u ω‖ ≤ (1 / δ) * ‖P n ω - u ω‖ ^ 2 := by
            rw [one_div]
            simpa only [div_eq_inv_mul, mul_comm] using hsq
          exact hsq'.trans (le_add_of_nonneg_left hδ.le)
      have hle1 : ∫ ω in Set.Ioc 0 (1 / β), ‖P n ω - u ω‖ ≤
          ∫ ω in Set.Ioc 0 (1 / β), (δ + (1 / δ) * ‖P n ω - u ω‖ ^ 2) :=
        integral_mono (hdiff1_int n) ((integrable_const δ).add
          ((hdiff_int n).const_mul (1 / δ))) hpt
      rw [integral_add (integrable_const δ)
          ((hdiff_int n).const_mul (1 / δ)),
        setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by positivity), sub_zero,
        integral_const_mul] at hle1
      have h1 : (1 / β) * δ < ε / 2 := by
        dsimp only [δ]
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [show (0 : ℝ) < 1 / β by positivity]
      have h2 : (1 / δ) * ∫ ω in Set.Ioc 0 (1 / β), ‖P n ω - u ω‖ ^ 2 < ε / 2 := by
        calc (1 / δ) * ∫ ω in Set.Ioc 0 (1 / β), ‖P n ω - u ω‖ ^ 2
            < (1 / δ) * ((ε / 2) * δ) := mul_lt_mul_of_pos_left hn (by positivity)
          _ = ε / 2 := by field_simp [hδ.ne']
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      linarith
    have hPΨ_lim : Tendsto (fun n ↦ ∫ ω in Set.Ioc 0 (1 / β), ‖P n ω‖ ^ 2 * Ψ ω) atTop
        (𝓝 (∫ ω in E, Ψ ω)) := by
      have hint_PΨ (n : ℕ) : Integrable (fun ω ↦ ‖P n ω‖ ^ 2 * Ψ ω) μ := by
        let M : ℝ := ∑ k ∈ s n, ‖c n k‖
        refine (hΨ_int.mul_const (M ^ 2)).mono'
          (((continuous_trigPoly (s n) (c n)).measurable.norm.pow_const 2).mul
            hΨ_meas).aestronglyMeasurable
          (.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hΨ_nn ω))]
        calc ‖P n ω‖ ^ 2 * Ψ ω ≤ M ^ 2 * Ψ ω :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hP_bd n ω) 2)
                (hΨ_nn ω)
          _ = Ψ ω * M ^ 2 := mul_comm _ _
      have hint_uΨ : Integrable (fun ω ↦ ‖u ω‖ ^ 2 * Ψ ω) μ := by
        refine (hΨ_int.mul_const 1).mono'
          (((measurable_const.indicator hE_meas).norm.pow_const 2).mul
            hΨ_meas).aestronglyMeasurable
          (.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hΨ_nn ω))]
        have hu1 : ‖u ω‖ ≤ 1 := by by_cases h : ω ∈ E <;> simp [u, h]
        calc ‖u ω‖ ^ 2 * Ψ ω ≤ 1 ^ 2 * Ψ ω :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu1 2) (hΨ_nn ω)
          _ = Ψ ω * 1 := by ring
      have hdiff_lim' : Tendsto (fun n ↦ ∫ ω in Set.Ioc 0 (1 / β), ‖P n ω - u ω‖ ^ 2) atTop
          (𝓝 0) := hdiff_lim
      have herr_tend : Tendsto (fun n ↦ (β * B) * ((∫ ω in Set.Ioc 0 (1 / β), ‖P n ω - u ω‖ ^ 2) +
          2 * ∫ ω in Set.Ioc 0 (1 / β), ‖P n ω - u ω‖)) atTop (𝓝 0) := by
        simpa using (hdiff_lim'.add (hdiff1_lim.const_mul 2)).const_mul (β * B)
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) ?_ herr_tend)
      intro n
      rw [← hu_Ψ, ← integral_sub (hint_PΨ n) hint_uΨ, Real.norm_eq_abs]
      refine (abs_integral_le_integral_abs).trans ?_
      have hbound : (fun ω ↦ |‖P n ω‖ ^ 2 * Ψ ω - ‖u ω‖ ^ 2 * Ψ ω|) ≤ᵐ[μ]
          fun ω ↦ (β * B) * (‖P n ω - u ω‖ ^ 2 + 2 * ‖P n ω - u ω‖) := by
        filter_upwards [hΨ_upper_Ioc] with ω hω
        have hdiff_sq_pt : |‖P n ω‖ ^ 2 - ‖u ω‖ ^ 2| ≤
            ‖P n ω - u ω‖ ^ 2 + 2 * ‖P n ω - u ω‖ := by
          have hu1 : ‖u ω‖ ≤ 1 := by by_cases h : ω ∈ E <;> simp [u, h]
          have h1 : |‖P n ω‖ - ‖u ω‖| ≤ ‖P n ω - u ω‖ := abs_norm_sub_norm_le _ _
          have h2 : ‖P n ω‖ + ‖u ω‖ ≤ ‖P n ω - u ω‖ + 2 := by
            linarith [norm_le_norm_sub_add (P n ω) (u ω)]
          rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          nlinarith [abs_nonneg (‖P n ω‖ - ‖u ω‖), norm_nonneg (P n ω - u ω)]
        calc |‖P n ω‖ ^ 2 * Ψ ω - ‖u ω‖ ^ 2 * Ψ ω|
            = |‖P n ω‖ ^ 2 - ‖u ω‖ ^ 2| * Ψ ω := by
              rw [← sub_mul, abs_mul, abs_of_nonneg (hΨ_nn ω)]
          _ ≤ (‖P n ω - u ω‖ ^ 2 + 2 * ‖P n ω - u ω‖) * (β * B) :=
              mul_le_mul hdiff_sq_pt hω (hΨ_nn ω) (by positivity)
          _ = (β * B) * (‖P n ω - u ω‖ ^ 2 + 2 * ‖P n ω - u ω‖) := mul_comm _ _
      refine (integral_mono_ae ((hint_PΨ n).sub hint_uΨ).abs
        (((hdiff_int n).add ((hdiff1_int n).const_mul 2)).const_mul (β * B)) hbound).trans_eq ?_
      rw [integral_const_mul]
      simp only [Pi.add_apply]
      rw [integral_add (hdiff_int n) ((hdiff1_int n).const_mul 2), integral_const_mul]
    have hlow_all : ∀ n : ℕ, A * β * ∫ ω in Set.Ioc 0 (1 / β), ‖P n ω‖ ^ 2 ≤
        ∫ ω in Set.Ioc 0 (1 / β), ‖P n ω‖ ^ 2 * Ψ ω := fun n ↦ (hpoly_bounds (s n) (c n)).1
    have hlim_low : A * β * (volume E).toReal ≤ ∫ ω in E, Ψ ω :=
      le_of_tendsto_of_tendsto (hnorm_lim.const_mul (A * β)) hPΨ_lim (Eventually.of_forall hlow_all)
    linarith
  have hΨ_lower_Ioc : ∀ᵐ ω ∂(volume.restrict (Set.Ioc 0 (1 / β))), β * A ≤ Ψ ω := by
    have h_n (n : ℕ) : ∀ᵐ ω ∂(volume.restrict (Set.Ioc 0 (1 / β))),
        β * A - 1 / ((n : ℝ) + 1) < Ψ ω := by
      let E : Set ℝ := Set.Ioc 0 (1 / β) ∩ {ω | Ψ ω ≤ β * A - 1 / ((n : ℝ) + 1)}
      have hE_meas : MeasurableSet E := measurableSet_Ioc.inter (hΨ_meas measurableSet_Iic)
      have hE_sub : E ⊆ Set.Ioc 0 (1 / β) := Set.inter_subset_left
      have hE_fin : volume E < ⊤ :=
        (measure_mono hE_sub).trans_lt
          (by rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_lt_top)
      have hup_int : ∫ ω in E, Ψ ω ≤ (β * A - 1 / ((n : ℝ) + 1)) * (volume E).toReal := by
        calc ∫ ω in E, Ψ ω
            ≤ ∫ _ in E, (β * A - 1 / ((n : ℝ) + 1)) := by
              refine setIntegral_mono_on
                (hΨ_int.mono_measure (Measure.restrict_mono hE_sub le_rfl))
                (integrableOn_const (hs := hE_fin.ne)) hE_meas ?_
              intro ω hω; exact hω.2
          _ = (β * A - 1 / ((n : ℝ) + 1)) * (volume E).toReal := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
      have hlow_int := hlow_set hE_meas hE_sub
      have hnn : 0 ≤ (volume E).toReal := ENNReal.toReal_nonneg
      have hvol0 : (volume E).toReal = 0 := by
        nlinarith [hnn, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      have hnull : volume E = 0 :=
        (ENNReal.toReal_eq_zero_iff _).1 hvol0 |>.resolve_right hE_fin.ne
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hae0 : ∀ᵐ ω ∂volume, ω ∉ E := by
        rw [ae_iff]
        simpa only [not_not, Set.ofPred_mem_eq] using hnull
      filter_upwards [hae0] with ω hω hIoc
      exact lt_of_not_ge fun hle ↦ hω ⟨hIoc, hle⟩
    filter_upwards [ae_all_iff.2 h_n] with ω hω
    exact le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      linarith [hω n]
  refine ae_of_shiftPeriodic_Ioc_mem hβ (fun k ω ↦ ?_) (hΨ_lower_Ioc.and hΨ_upper_Ioc)
  rw [psiPeriodizationLp_periodic hβ.ne' φhat ω k]

/-- Periodized spectral lower and upper bounds on $\Phi_\beta$: if
$(T_{\beta n} \phi)_{n \in \mathbb{Z}}$ is an $(A, B)$-Riesz sequence in $L^2(\mathbb{R})$ with
$\beta > 0$, then $\beta A \le \Phi_\beta(t) \le \beta B$ for almost every $t \in [0, 1]$. -/
theorem phiPeriodizationLp_bounds_of_isRieszSequence {β A B : ℝ} (hβ : 0 < β) {φ : ℝ → ℂ}
    (hφ : MemLp φ 2 volume)
    (hseq : IsRieszSequence ℂ (fun n : ℤ ↦ Gabor.translateLp (β * n) (hφ.toLp φ)) A B) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc 0 1)),
      β * A ≤ phiPeriodizationLp β (Lp.fourierTransformₗᵢ ℝ ℂ (hφ.toLp φ)) t ∧
      phiPeriodizationLp β (Lp.fourierTransformₗᵢ ℝ ℂ (hφ.toLp φ)) t ≤ β * B := by
  have heq : (fun t : ℝ ↦ t / β) = fun t : ℝ ↦ β⁻¹ • t := by
    ext t; simp [div_eq_inv_mul]
  have hqmp : QuasiMeasurePreserving (fun t : ℝ ↦ t / β) volume volume :=
    heq ▸ Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hβ.ne')
  refine ae_restrict_of_ae ?_
  filter_upwards [hqmp.ae (psiPeriodizationLp_bounds_of_isRieszSequence hβ hφ hseq)] with t ht
  simpa only [phiPeriodizationLp_eq_psiPeriodizationLp] using ht

/-- Two-way Riesz basis characterization: for $\phi \in L^2(\mathbb{R})$, $\beta > 0$, and
$0 < A \le B$, $(T_{\beta n}\phi)_{n \in \mathbb{Z}}$ is an $(A, B)$-Riesz basis for
$V_\beta^2(\phi)$ if and only if $\beta A \le \Phi_\beta(t) \le \beta B$ for almost every
$t \in [0, 1]$. -/
theorem thm_riesz_basis_characterization_iff {β A B : ℝ} (hβ : 0 < β) (hA : 0 < A) (hAB : A ≤ B)
    {φ : ℝ → ℂ} (hφ : MemLp φ 2 volume) :
    IsRieszBasis ℂ (shiftBasisLp β hφ) A B ↔
      ∀ᵐ t ∂(volume.restrict (Set.Icc 0 1)),
        β * A ≤ phiPeriodizationLp β (Lp.fourierTransformₗᵢ ℝ ℂ (hφ.toLp φ)) t ∧
        phiPeriodizationLp β (Lp.fourierTransformₗᵢ ℝ ℂ (hφ.toLp φ)) t ≤ β * B :=
  ⟨fun hBasis ↦ phiPeriodizationLp_bounds_of_isRieszSequence hβ hφ
      (isRieszSequence_translateLp_of_isRieszBasis hφ hBasis),
    thm_riesz_basis_characterization hβ hA hAB hφ⟩

end Papers.arxiv_2109_02494
