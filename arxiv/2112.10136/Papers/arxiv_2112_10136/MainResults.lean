module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Wellershoff, "Injectivity of
   sampled Gabor phase retrieval in spaces with general integrability conditions",
   arXiv:2112.10136, https://arxiv.org/abs/2112.10136, DOI:
   https://doi.org/10.1016/j.jmaa.2023.127692. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BeurlingSampling.SamplingTheorem
public import PaperLib.Analysis.Fourier.ZalikMuntzSzasz
public import Papers.arxiv_2112_10136.Basic

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.PSeries

/-!
# Sampled Gabor Phase Retrieval: Main Results (`arXiv:2112.10136v4`)

Formalization of Section 3 (Theorem 3.1, `thm:mainthm`) of:
- Matthias Wellershoff, *Injectivity of sampled Gabor phase retrieval in spaces with general
  integrability conditions*, J. Math. Anal. Appl. 530 (2024), 127692, `arXiv:2112.10136v4`
  (source distributed under CC BY 4.0).

See `Papers.«arxiv-2112.10136».Basic` for Section 2 (`lem:frftandgabor`, `lem:acha_masterlockI`) and
`Papers.«arxiv-2112.10136».RotatedAndLattice` for Theorem 3.2 (`thm:generalised_main_thm`),
Theorem 1.1 (`thm:simplemaintheorem`), and the non-vacuity and sharpness witnesses.

## Main declarations

- `Papers.«arxiv-2112.10136».beurling_sampling_theorem`: Theorem 2.2 (`thm:beurling_sampling`),
  Beurling's characterization of sampling sets for $\mathrm{PW}_B^1$ ($B > 0$) among uniformly
  discrete sets $X \subseteq \mathbb{R}$ via $2B < D^-(X)$.
- `Papers.«arxiv-2112.10136».zalik_theorem_continuous`,
  `Papers.«arxiv-2112.10136».zalik_theorem_lp`: Theorem 2.6 (`thm:zalik_full`), Zalik's
  completeness criterion for Gaussian translates $\{t \mapsto \exp(-c (t - \omega)^2) :
  \omega \in \Omega\}$ in $C([a, b])$ and $L^p([a, b])$ ($1 \le p < \infty$, $a < b$, $c > 0$,
  $\Omega \subseteq \mathbb{R}$ countable).
- `Papers.«arxiv-2112.10136».main_theorem_of_uniquenessSet`: uniqueness up to global phase in
  $\mathrm{PW}_B^p$ ($1 \le p \le \infty$, $B > 0$) from Gabor magnitudes on $X \times \Omega$
  whenever $X$ is a uniqueness set for $\mathrm{PW}_{2B}^1$ and $\Omega \subseteq \mathbb{R}$ is
  countable with $\sum_{\omega \in \Omega \setminus \{0\}} |\omega|^{-1} = \infty$.
- `Papers.«arxiv-2112.10136».main_theorem`: Theorem 3.1 (`thm:mainthm`), uniqueness up to global
  phase in $\mathrm{PW}_B^p$ ($1 \le p \le \infty$, $B > 0$) on $X \times \Omega$ when $X$ is
  uniformly discrete with $D^-(X) > 4B$ and $\sum_{\omega \in \Omega \setminus \{0\}} |\omega|^{-1}
  = \infty$.
- `Papers.«arxiv-2112.10136».main_theorem_phaseRetrievalOp`: operator injectivity formulation of
  Theorem 3.1 (`thm:mainthm`) on $(\mathrm{PW}_B^p) / {\sim}$.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal FourierTransform SchwartzMap Convolution

namespace Papers.arxiv_2112_10136

section Helpers

private lemma integrable_of_memLp_of_gt_zero' {B : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {F : ℝ → ℂ} (hFp : MemLp F p volume) (hsupp : ∀ᵐ ξ ∂volume, B < |ξ| → F ξ = 0) :
    Integrable F volume := by
  have : Fact (volume (Icc (-B) B) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  have hintOn : IntegrableOn F (Icc (-B) B) volume :=
    (hFp.restrict (Icc (-B) B)).integrable hp
  refine (hintOn.integrable_indicator measurableSet_Icc).congr ?_
  filter_upwards [hsupp] with ξ hξ
  by_cases hmem : ξ ∈ Icc (-B) B
  · exact Set.indicator_of_mem hmem _
  · rw [Set.indicator_of_notMem hmem]
    have hlt : B < |ξ| := by
      by_cases hB : 0 ≤ B
      · rw [mem_Icc, ← abs_le] at hmem; exact lt_of_not_ge hmem
      · exact lt_of_lt_of_le (lt_of_not_ge hB) (abs_nonneg ξ)
    exact (hξ hlt).symm

private lemma isPaleyWienerLp_sub {B : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f g : TemperedDistribution ℝ ℂ} (hf : IsPaleyWienerLp B p f) (hg : IsPaleyWienerLp B p g) :
    IsPaleyWienerLp B p (f - g) := by
  obtain ⟨F, hFp, hFsupp, hFf⟩ := hf
  obtain ⟨G, hGp, hGsupp, hFg⟩ := hg
  have hF1 : Integrable F volume := integrable_of_memLp_of_gt_zero' hp hFp hFsupp
  have hG1 : Integrable G volume := integrable_of_memLp_of_gt_zero' hp hGp hGsupp
  refine ⟨F - G, hFp.sub hGp, ?_, fun φ ↦ ?_⟩
  · filter_upwards [hFsupp, hGsupp] with ξ hF0 hG0 hlt
    simp [hF0 hlt, hG0 hlt]
  · let C : ℝ := SchwartzMap.seminorm ℝ 0 0 (𝓕 φ)
    have hCF : Integrable (fun ξ : ℝ ↦ (𝓕 φ ξ) * F ξ) volume := by
      refine (hF1.norm.const_mul C).mono'
        ((𝓕 φ).continuous.aestronglyMeasurable.mul hFp.aestronglyMeasurable)
        (.of_forall fun ξ ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((𝓕 φ).norm_le_seminorm ℝ ξ) (norm_nonneg _)
    have hCG : Integrable (fun ξ : ℝ ↦ (𝓕 φ ξ) * G ξ) volume := by
      refine (hG1.norm.const_mul C).mono'
        ((𝓕 φ).continuous.aestronglyMeasurable.mul hGp.aestronglyMeasurable)
        (.of_forall fun ξ ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((𝓕 φ).norm_le_seminorm ℝ ξ) (norm_nonneg _)
    change f φ - g φ = ∫ (x : ℝ), (𝓕 φ) x * (F - G) x
    rw [hFf φ, hFg φ, ← integral_sub hCF hCG]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only [Pi.sub_apply]
    ring

private lemma paleyWienerRep_sub {B : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f g : TemperedDistribution ℝ ℂ} (hf : IsPaleyWienerLp B p f) (hg : IsPaleyWienerLp B p g)
    (z : ℂ) :
    paleyWienerRep B p (f - g) z = paleyWienerRep B p f z - paleyWienerRep B p g z := by
  obtain ⟨F, hFp, hFsupp, hFf⟩ := hf
  obtain ⟨G, hGp, hGsupp, hFg⟩ := hg
  have hFG_pw := isPaleyWienerLp_sub hp ⟨F, hFp, hFsupp, hFf⟩ ⟨G, hGp, hGsupp, hFg⟩
  obtain ⟨H, hHp, hHsupp, hHfg⟩ := hFG_pw
  have hF1 : Integrable F volume := integrable_of_memLp_of_gt_zero' hp hFp hFsupp
  have hG1 : Integrable G volume := integrable_of_memLp_of_gt_zero' hp hGp hGsupp
  have hH1 : Integrable H volume := integrable_of_memLp_of_gt_zero' hp hHp hHsupp
  have hH_ae : H =ᵐ[volume] F - G := by
    refine hH1.ae_eq_of_fourier_eq (hF1.sub hG1) ?_
    ext x
    have hpair : ∀ ψ : 𝓢(ℝ, ℂ), ∫ ξ : ℝ, (𝓕 ψ ξ) * H ξ = ∫ ξ : ℝ, (𝓕 ψ ξ) * (F - G) ξ := by
      intro ψ
      have hsub_app : (f - g) ψ = f ψ - g ψ := rfl
      rw [← hHfg ψ, hsub_app, hFf ψ, hFg ψ]
      let C : ℝ := SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ)
      have hCF : Integrable (fun ξ : ℝ ↦ (𝓕 ψ ξ) * F ξ) volume :=
        (hF1.norm.const_mul C).mono'
          ((𝓕 ψ).continuous.aestronglyMeasurable.mul hFp.aestronglyMeasurable)
          (.of_forall fun ξ ↦ by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right ((𝓕 ψ).norm_le_seminorm ℝ ξ) (norm_nonneg _))
      have hCG : Integrable (fun ξ : ℝ ↦ (𝓕 ψ ξ) * G ξ) volume :=
        (hG1.norm.const_mul C).mono'
          ((𝓕 ψ).continuous.aestronglyMeasurable.mul hGp.aestronglyMeasurable)
          (.of_forall fun ξ ↦ by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right ((𝓕 ψ).norm_le_seminorm ℝ ξ) (norm_nonneg _))
      rw [← integral_sub hCF hCG]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only [Pi.sub_apply]; ring
    have hL : Continuous fun p : ℝ × ℝ ↦ (innerₗ ℝ) p.1 p.2 := by
      simp only [innerₗ_apply_apply]; fun_prop
    have h_eq_s : ∀ ψ : 𝓢(ℝ, ℂ), ∫ t : ℝ, ψ t * 𝓕 H t = ∫ t : ℝ, ψ t * 𝓕 (F - G) t := by
      intro ψ
      have h1 := VectorFourier.integral_fourierIntegral_smul_eq_flip
        Real.continuous_fourierChar hL (ψ.integrable (μ := volume)) hH1
      have h2 := VectorFourier.integral_fourierIntegral_smul_eq_flip
        Real.continuous_fourierChar hL (ψ.integrable (μ := volume)) (hF1.sub hG1)
      rw [flip_innerₗ] at h1 h2
      simp only [smul_eq_mul] at h1 h2
      change ∫ t : ℝ, ψ t * VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) H t =
        ∫ t : ℝ, ψ t * VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) (F - G) t
      rw [← h1, ← h2]
      exact hpair ψ
    have hH_cont : Continuous (𝓕 H) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar hL hH1
    have hFG_cont : Continuous (𝓕 (F - G)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar hL (hF1.sub hG1)
    have h_ae_f : 𝓕 H =ᵐ[volume] 𝓕 (F - G) := by
      have hsub_f : 𝓕 H - 𝓕 (F - G) =ᵐ[volume] 0 := by
        refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
          (hH_cont.sub hFG_cont).locallyIntegrable fun ψ hψc hψ ↦ ?_
        have h1 : HasCompactSupport (Complex.ofRealCLM ∘ ψ) := hψ.comp_left rfl
        have h2 : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ ψ) := by fun_prop
        let ψC : 𝓢(ℝ, ℂ) := h1.toSchwartzMap h2
        have hint1 : Integrable (fun t : ℝ ↦ ψC t * 𝓕 H t) volume := by
          refine ((ψC.integrable (μ := volume)).norm.const_mul (∫ ξ : ℝ, ‖H ξ‖)).mono'
            (ψC.continuous.aestronglyMeasurable.mul hH_cont.aestronglyMeasurable)
            (.of_forall fun t ↦ ?_)
          rw [norm_mul, mul_comm (∫ ξ : ℝ, ‖H ξ‖)]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (ψC t))
          rw [Real.fourier_eq]
          refine (norm_integral_le_integral_norm _).trans_eq
            (integral_congr_ae (.of_forall fun ξ ↦ ?_))
          simp [Circle.smul_def]
        have hint2 : Integrable (fun t : ℝ ↦ ψC t * 𝓕 (F - G) t) volume := by
          refine ((ψC.integrable (μ := volume)).norm.const_mul (∫ ξ : ℝ, ‖(F - G) ξ‖)).mono'
            (ψC.continuous.aestronglyMeasurable.mul hFG_cont.aestronglyMeasurable)
            (.of_forall fun t ↦ ?_)
          rw [norm_mul, mul_comm (∫ ξ : ℝ, ‖(F - G) ξ‖)]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (ψC t))
          rw [Real.fourier_eq]
          refine (norm_integral_le_integral_norm _).trans_eq
            (integral_congr_ae (.of_forall fun ξ ↦ ?_))
          simp [Circle.smul_def]
        have hpt : (fun t : ℝ ↦ ψ t • (𝓕 H - 𝓕 (F - G)) t) =
            fun t : ℝ ↦ ψC t * 𝓕 H t - ψC t * 𝓕 (F - G) t := by
          funext t
          simp only [ψC, Pi.sub_apply, Complex.real_smul, HasCompactSupport.toSchwartzMap_toFun,
            Function.comp_apply, Complex.ofRealCLM_apply, mul_sub]
        rw [hpt, integral_sub hint1 hint2, h_eq_s ψC, sub_self]
      exact hsub_f.mono fun _ hx ↦ sub_eq_zero.mp hx
    exact congrFun ((hH_cont.ae_eq_iff_eq volume hFG_cont).mp h_ae_f) x
  rw [paleyWienerRep_eq_integral hp hHp hHsupp hHfg z,
    paleyWienerRep_eq_integral hp hFp hFsupp hFf z,
    paleyWienerRep_eq_integral hp hGp hGsupp hFg z]
  have hF_exp : IntegrableOn (fun ξ : ℝ ↦
      F ξ * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * z)) (Icc (-B) B) volume := by
    refine ((hF1.norm.const_mul (Real.exp (2 * Real.pi * B * |z.im|))).integrableOn
      (s := Icc (-B) B)).mono'
      (hFp.aestronglyMeasurable.restrict.mul (Continuous.aestronglyMeasurable (by fun_prop))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
    rw [norm_mul, Complex.norm_exp, mul_comm]
    have hre : (-2 * Real.pi * Complex.I * (ξ : ℂ) * z).re = 2 * Real.pi * ξ * z.im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]
    have habs : |ξ| ≤ B := abs_le.mpr hξ
    have h1 : 2 * Real.pi * ξ * z.im ≤ 2 * Real.pi * B * |z.im| := by
      calc 2 * Real.pi * ξ * z.im ≤ |2 * Real.pi * ξ * z.im| := le_abs_self _
        _ = 2 * Real.pi * |ξ| * |z.im| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
        _ ≤ 2 * Real.pi * B * |z.im| := by gcongr
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h1) (norm_nonneg _)
  have hG_exp : IntegrableOn (fun ξ : ℝ ↦
      G ξ * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * z)) (Icc (-B) B) volume := by
    refine ((hG1.norm.const_mul (Real.exp (2 * Real.pi * B * |z.im|))).integrableOn
      (s := Icc (-B) B)).mono'
      (hGp.aestronglyMeasurable.restrict.mul (Continuous.aestronglyMeasurable (by fun_prop))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
    rw [norm_mul, Complex.norm_exp, mul_comm]
    have hre : (-2 * Real.pi * Complex.I * (ξ : ℂ) * z).re = 2 * Real.pi * ξ * z.im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]
    have habs : |ξ| ≤ B := abs_le.mpr hξ
    have h1 : 2 * Real.pi * ξ * z.im ≤ 2 * Real.pi * B * |z.im| := by
      calc 2 * Real.pi * ξ * z.im ≤ |2 * Real.pi * ξ * z.im| := le_abs_self _
        _ = 2 * Real.pi * |ξ| * |z.im| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
        _ ≤ 2 * Real.pi * B * |z.im| := by gcongr
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h1) (norm_nonneg _)
  rw [← integral_sub hF_exp hG_exp]
  refine setIntegral_congr_ae measurableSet_Icc (hH_ae.mono fun ξ hξ _ ↦ ?_)
  rw [hξ]
  dsimp only [Pi.sub_apply]
  ring

private lemma gabor_norm_eq_of_uniquenessSet {p : ℝ≥0∞} (hp : 1 ≤ p) {B : ℝ} (hB : 0 < B)
    {X : Set ℝ} (hX : IsPaleyWienerUniquenessSet (2 * B) 1 X)
    {f g : TemperedDistribution ℝ ℂ} (hf : IsPaleyWienerLp B p f) (hg : IsPaleyWienerLp B p g)
    (ω : ℝ) (hmag : ∀ x ∈ X, ‖Gabor.gaborDist f x ω‖ = ‖Gabor.gaborDist g x ω‖) (x : ℝ) :
    ‖Gabor.gaborDist f x ω‖ = ‖Gabor.gaborDist g x ω‖ := by
  let p' : ℝ≥0∞ := min p 2
  have hp' : 1 ≤ p' := le_min hp one_le_two
  have hp'2 : p' ≤ 2 := min_le_right p 2
  have hp'p : p' ≤ p := min_le_left p 2
  have hf' : IsPaleyWienerLp B p' f := hf.mono_exponent hB hp' hp'p
  have hg' : IsPaleyWienerLp B p' g := hg.mono_exponent hB hp' hp'p
  let q : ℝ≥0∞ := (p'⁻¹ + p'⁻¹ - 1)⁻¹
  have hp'_inv_le : p'⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hp'
  have htwo_inv : (2 : ℝ≥0∞)⁻¹ ≤ p'⁻¹ := ENNReal.inv_le_inv.mpr hp'2
  have hsum_ge : 1 ≤ p'⁻¹ + p'⁻¹ := by
    calc (1 : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_two_add_inv_two.symm
      _ ≤ p'⁻¹ + p'⁻¹ := add_le_add htwo_inv htwo_inv
  have hsum_le : p'⁻¹ + p'⁻¹ ≤ 2 := by
    calc p'⁻¹ + p'⁻¹ ≤ 1 + 1 := add_le_add hp'_inv_le hp'_inv_le
      _ = 2 := one_add_one_eq_two
  have hsub_le : p'⁻¹ + p'⁻¹ - 1 ≤ 1 :=
    tsub_le_iff_left.mpr (by simpa [one_add_one_eq_two] using hsum_le)
  have hq1 : 1 ≤ q := ENNReal.one_le_inv.mpr hsub_le
  have hpq : p'⁻¹ + p'⁻¹ = 1 + q⁻¹ := by
    dsimp only [q]
    rw [inv_inv, add_tsub_cancel_of_le hsum_ge]
  obtain ⟨hf_top, huf_q, huf_rep⟩ := normSq_gabor_mem_paleyWienerLp hp' hq1 hpq hB ω hf'
  obtain ⟨hg_top, hug_q, hug_rep⟩ := normSq_gabor_mem_paleyWienerLp hp' hq1 hpq hB ω hg'
  let uf : TemperedDistribution ℝ ℂ := Lp.toTemperedDistribution (hf_top.toLp _)
  let ug : TemperedDistribution ℝ ℂ := Lp.toTemperedDistribution (hg_top.toLp _)
  have huf_1 : IsPaleyWienerLp (2 * B) 1 uf := huf_q.mono_exponent (by positivity) le_rfl hq1
  have hug_1 : IsPaleyWienerLp (2 * B) 1 ug := hug_q.mono_exponent (by positivity) le_rfl hq1
  have huf_rep1 : ∀ y : ℝ, paleyWienerRep (2 * B) 1 uf (y : ℂ) =
      ((‖Gabor.gaborDist f y ω‖ ^ 2 : ℝ) : ℂ) := fun y ↦ by
    rw [paleyWienerRep_eq_of_isPaleyWienerLp le_rfl hq1 huf_1 huf_q (y : ℂ)]
    exact huf_rep y
  have hug_rep1 : ∀ y : ℝ, paleyWienerRep (2 * B) 1 ug (y : ℂ) =
      ((‖Gabor.gaborDist g y ω‖ ^ 2 : ℝ) : ℂ) := fun y ↦ by
    rw [paleyWienerRep_eq_of_isPaleyWienerLp le_rfl hq1 hug_1 hug_q (y : ℂ)]
    exact hug_rep y
  have hdiff_zero : uf - ug = 0 := by
    refine hX (uf - ug) (isPaleyWienerLp_sub le_rfl huf_1 hug_1) fun y hy ↦ ?_
    rw [paleyWienerRep_sub le_rfl huf_1 hug_1 (y : ℂ), huf_rep1 y, hug_rep1 y, hmag y hy,
      sub_self]
  have hrep_eq : paleyWienerRep (2 * B) 1 uf (x : ℂ) = paleyWienerRep (2 * B) 1 ug (x : ℂ) := by
    have h0_pw : IsPaleyWienerLp (2 * B) 1 (0 : TemperedDistribution ℝ ℂ) :=
      ⟨0, MemLp.zero, .of_forall fun _ _ ↦ rfl, fun φ ↦ by simp⟩
    have h0 : paleyWienerRep (2 * B) 1 (uf - ug) (x : ℂ) = 0 := by
      rw [hdiff_zero, paleyWienerRep_eq_of_isPaleyWienerLp le_rfl le_rfl h0_pw h0_pw (x : ℂ),
        paleyWienerRep_eq_integral le_rfl MemLp.zero (.of_forall fun _ _ ↦ rfl)
          (fun φ ↦ by simp) (x : ℂ)]
      simp
    rw [paleyWienerRep_sub le_rfl huf_1 hug_1 (x : ℂ)] at h0
    exact sub_eq_zero.mp h0
  rw [huf_rep1 x, hug_rep1 x] at hrep_eq
  have hsq : ‖Gabor.gaborDist f x ω‖ ^ 2 = ‖Gabor.gaborDist g x ω‖ ^ 2 :=
    Complex.ofReal_injective hrep_eq
  nlinarith [norm_nonneg (Gabor.gaborDist f x ω), norm_nonneg (Gabor.gaborDist g x ω)]

private lemma norm_gaussianWindow_le' (t : ℝ) : ‖Gabor.gaussianWindow t‖ ≤ 2 := by
  rw [Gabor.gaussianWindow_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Complex.norm_exp]
  have h1 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hre : (-((Real.pi * t ^ 2 : ℝ) : ℂ)).re = -Real.pi * t ^ 2 := by
    rw [← Complex.ofReal_neg, Complex.ofReal_re]; ring
  rw [hre]
  have h2 : Real.exp (-Real.pi * t ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg t])
  nlinarith [Real.rpow_pos_of_pos zero_lt_two (1 / 4 : ℝ), Real.exp_pos (-Real.pi * t ^ 2)]

private lemma gaussianWindow_mul_shift (η ξ ω : ℝ) :
    Gabor.gaussianWindow (η + ω) * Gabor.gaussianWindow (η - ξ + ω) =
      ((Real.sqrt 2 * Real.exp (-Real.pi * ξ ^ 2 / 2) : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * ((η : ℂ) - ((ξ / 2 - ω : ℝ) : ℂ)) ^ 2) := by
  rw [Gabor.gaussianWindow_apply, Gabor.gaussianWindow_apply]
  have hsqrt : (2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 2 := by
    rw [← Real.rpow_add zero_lt_two,
      show (1 / 4 : ℝ) + (1 / 4 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have h1 : Complex.exp (-((Real.pi * (η + ω) ^ 2 : ℝ) : ℂ)) =
      ((Real.exp (-Real.pi * (η + ω) ^ 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, Complex.ofReal_exp]; congr 2; ring
  have h2 : Complex.exp (-((Real.pi * (η - ξ + ω) ^ 2 : ℝ) : ℂ)) =
      ((Real.exp (-Real.pi * (η - ξ + ω) ^ 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, Complex.ofReal_exp]; congr 2; ring
  have h3 : Complex.exp (-2 * Real.pi * ((η : ℂ) - ((ξ / 2 - ω : ℝ) : ℂ)) ^ 2) =
      ((Real.exp (-2 * Real.pi * (η - (ξ / 2 - ω)) ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 2; push_cast; ring
  rw [h1, h2, h3, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul]
  congr 1
  calc (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * (η + ω) ^ 2) *
        ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * (η - ξ + ω) ^ 2))
      = ((2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ)) *
          (Real.exp (-Real.pi * (η + ω) ^ 2) * Real.exp (-Real.pi * (η - ξ + ω) ^ 2)) := by ring
    _ = Real.sqrt 2 * Real.exp (-Real.pi * ξ ^ 2 / 2 + -2 * Real.pi * (η - (ξ / 2 - ω)) ^ 2) := by
        rw [hsqrt, ← Real.exp_add]; congr 2; ring
    _ = (Real.sqrt 2 * Real.exp (-Real.pi * ξ ^ 2 / 2)) *
          Real.exp (-2 * Real.pi * (η - (ξ / 2 - ω)) ^ 2) := by
        rw [Real.exp_add]; ring

private lemma quasiMeasurePreserving_sub_prod :
    QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.1 - p.2) (volume.prod volume) volume := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ p.1 - p.2) := measurable_fst.sub measurable_snd
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
  refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun η ↦ ?_)
  dsimp only
  have hpre : volume (Prod.mk η ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' s)) =
      volume ((fun ξ : ℝ ↦ η - ξ) ⁻¹' s) := rfl
  have hsub_meas : Measurable (fun ξ : ℝ ↦ η - ξ) := measurable_const.sub measurable_id
  rw [hpre, ← Measure.map_apply hsub_meas hs,
    (Measure.measurePreserving_sub_left volume η).map_eq, h0]
  rfl

private lemma integrable_prod_self_sub {F : ℝ → ℂ} (hF : Integrable F volume) :
    Integrable (fun p : ℝ × ℝ ↦ F p.2 * star (F (p.2 - p.1))) (volume.prod volume) := by
  let F₀ : ℝ → ℂ := hF.aestronglyMeasurable.mk F
  have hF₀_meas : Measurable F₀ := hF.aestronglyMeasurable.measurable_mk
  have hF_ae : F =ᵐ[volume] F₀ := hF.aestronglyMeasurable.ae_eq_mk
  have hF₀_int : Integrable F₀ volume := hF.congr hF_ae
  have hmeas_prod : Measurable fun p : ℝ × ℝ ↦ F₀ p.2 * star (F₀ (p.2 - p.1)) :=
    (hF₀_meas.comp measurable_snd).mul
      (continuous_star.measurable.comp (hF₀_meas.comp (measurable_snd.sub measurable_fst)))
  have hF₀_prod : Integrable (fun p : ℝ × ℝ ↦ F₀ p.2 * star (F₀ (p.2 - p.1)))
      (volume.prod volume) := by
    rw [integrable_prod_iff' hmeas_prod.aestronglyMeasurable]
    refine ⟨.of_forall fun η ↦ ?_, ?_⟩
    · have hsub_int : Integrable (fun ξ : ℝ ↦ F₀ (η - ξ)) volume :=
        ((Measure.measurePreserving_sub_left volume η).integrable_comp_emb
          (MeasurableEquiv.subLeft η).measurableEmbedding).mpr hF₀_int
      have hsub_star : Integrable (fun ξ : ℝ ↦ star (F₀ (η - ξ))) volume :=
        (integrable_norm_iff
          (continuous_star.comp_aestronglyMeasurable hsub_int.aestronglyMeasurable)).mp
          (by simpa only [norm_star] using hsub_int.norm)
      exact hsub_star.const_mul (F₀ η)
    · have hnorm_eq : (fun η : ℝ ↦ ∫ ξ : ℝ, ‖F₀ η * star (F₀ (η - ξ))‖) =
          fun η : ℝ ↦ ‖F₀ η‖ * ∫ u : ℝ, ‖F₀ u‖ := by
        funext η
        simp_rw [norm_mul, norm_star]
        rw [integral_const_mul]
        congr 1
        exact (Measure.measurePreserving_sub_left volume η).integral_comp
          (MeasurableEquiv.subLeft η).measurableEmbedding (fun u : ℝ ↦ ‖F₀ u‖)
      rw [hnorm_eq]
      exact hF₀_int.norm.mul_const _
  refine hF₀_prod.congr ?_
  have h1 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), F₀ p.2 = F p.2 :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hF_ae.symm
  have h2 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), F₀ (p.2 - p.1) = F (p.2 - p.1) :=
    QuasiMeasurePreserving.ae
      (quasiMeasurePreserving_sub_prod.comp Measure.measurePreserving_swap.quasiMeasurePreserving)
      hF_ae.symm
  filter_upwards [h1, h2] with p hp1 hp2
  rw [hp1, hp2]

private lemma ae_spectral_autocorr_eq_of_gabor_norm_eq {B : ℝ} (hB : 0 < B)
    {F G : ℝ → ℂ} (hF_int : Integrable F volume) (hG_int : Integrable G volume)
    (hF_supp : ∀ᵐ ξ ∂volume, B < |ξ| → F ξ = 0) (hG_supp : ∀ᵐ ξ ∂volume, B < |ξ| → G ξ = 0)
    {Ω : Set ℝ} (hΩ : Ω.Countable)
    (hΩ_div : ¬ Summable (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ 0} ↦ |ω.1|⁻¹))
    (hmag : ∀ ω ∈ Ω, ∀ x : ℝ,
      ‖𝓕 (fun ξ : ℝ ↦ F ξ * Gabor.gaussianWindow (ξ + ω)) x‖ =
        ‖𝓕 (fun ξ : ℝ ↦ G ξ * Gabor.gaussianWindow (ξ + ω)) x‖) :
    ∀ᵐ η ∂volume, ∀ᵐ ξ ∂volume,
      F η * star (F (η - ξ)) = G η * star (G (η - ξ)) := by
  let K : ℝ × ℝ → ℂ := fun p ↦ F p.2 * star (F (p.2 - p.1)) - G p.2 * star (G (p.2 - p.1))
  have hK_prod : Integrable K (volume.prod volume) :=
    (integrable_prod_self_sub hF_int).sub (integrable_prod_self_sub hG_int)
  have h_conv_ae : ∀ᵐ ξ ∂volume, ∀ ω ∈ Ω,
      ((fun η : ℝ ↦ F η * Gabor.gaussianWindow (η + ω)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
        involuteReflect (fun η : ℝ ↦ F η * Gabor.gaussianWindow (η + ω))) ξ =
      ((fun η : ℝ ↦ G η * Gabor.gaussianWindow (η + ω)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
        involuteReflect (fun η : ℝ ↦ G η * Gabor.gaussianWindow (η + ω))) ξ ∧
      Integrable (fun η : ℝ ↦ ContinuousLinearMap.mul ℂ ℂ
        (F η * Gabor.gaussianWindow (η + ω))
        (involuteReflect (fun η : ℝ ↦ F η * Gabor.gaussianWindow (η + ω)) (ξ - η))) volume ∧
      Integrable (fun η : ℝ ↦ ContinuousLinearMap.mul ℂ ℂ
        (G η * Gabor.gaussianWindow (η + ω))
        (involuteReflect (fun η : ℝ ↦ G η * Gabor.gaussianWindow (η + ω)) (ξ - η))) volume := by
    rw [ae_ball_iff hΩ]
    intro ω hω
    let Fω : ℝ → ℂ := fun η ↦ F η * Gabor.gaussianWindow (η + ω)
    let Gω : ℝ → ℂ := fun η ↦ G η * Gabor.gaussianWindow (η + ω)
    have hFω_int : Integrable Fω volume := by
      refine (hF_int.norm.const_mul 2).mono'
        (hF_int.aestronglyMeasurable.mul
          (Gabor.continuous_gaussianWindow.comp
            (continuous_id.add continuous_const)).aestronglyMeasurable)
        (.of_forall fun η ↦ ?_)
      dsimp only [Fω]
      rw [norm_mul, mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (norm_gaussianWindow_le' _) (norm_nonneg _)
    have hGω_int : Integrable Gω volume := by
      refine (hG_int.norm.const_mul 2).mono'
        (hG_int.aestronglyMeasurable.mul
          (Gabor.continuous_gaussianWindow.comp
            (continuous_id.add continuous_const)).aestronglyMeasurable)
        (.of_forall fun η ↦ ?_)
      dsimp only [Gω]
      rw [norm_mul, mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (norm_gaussianWindow_le' _) (norm_nonneg _)
    have hFω_neg : Integrable (fun η : ℝ ↦ Fω (-η)) volume :=
      ((Measure.measurePreserving_neg volume).integrable_comp_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hFω_int
    have hGω_neg : Integrable (fun η : ℝ ↦ Gω (-η)) volume :=
      ((Measure.measurePreserving_neg volume).integrable_comp_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hGω_int
    have hFωs_int : Integrable (involuteReflect Fω) volume :=
      (integrable_norm_iff
        (continuous_star.comp_aestronglyMeasurable hFω_neg.aestronglyMeasurable)).mp
        (by simpa only [norm_star] using hFω_neg.norm)
    have hGωs_int : Integrable (involuteReflect Gω) volume :=
      (integrable_norm_iff
        (continuous_star.comp_aestronglyMeasurable hGω_neg.aestronglyMeasurable)).mp
        (by simpa only [norm_star] using hGω_neg.norm)
    have hconv_eq :
        (Fω ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] involuteReflect Fω) =ᵐ[volume]
          (Gω ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] involuteReflect Gω) := by
      refine (hFω_int.integrable_convolution
          (ContinuousLinearMap.mul ℂ ℂ) hFωs_int).ae_eq_of_fourier_eq
        (hGω_int.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hGωs_int) ?_
      ext x
      rw [fourier_convolution_involuteReflect hFω_int x,
        fourier_convolution_involuteReflect hGω_int x, hmag ω hω x]
    filter_upwards [hconv_eq,
      (hFω_int.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hFωs_int).prod_right_ae,
      (hGω_int.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hGωs_int).prod_right_ae] with
      ξ h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have h_xi_ae : ∀ᵐ ξ ∂volume, ∀ᵐ η ∂volume, K (ξ, η) = 0 := by
    filter_upwards [h_conv_ae, hK_prod.prod_right_ae] with ξ hconv hK_xi
    have h_orth : ∀ ω ∈ Ω, ∫ η in Icc (-B) B,
        K (ξ, η) * Complex.exp (-2 * Real.pi * ((η : ℂ) - ((ξ / 2 - ω : ℝ) : ℂ)) ^ 2) = 0 := by
      intro ω hω
      obtain ⟨hc, hF_ex, hG_ex⟩ := hconv ω hω
      rw [convolution_def, convolution_def] at hc
      let c_fac : ℂ := ((Real.sqrt 2 * Real.exp (-Real.pi * ξ ^ 2 / 2) : ℝ) : ℂ)
      have hc_ne : c_fac ≠ 0 := by
        dsimp only [c_fac]
        exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (Real.sqrt_pos.mpr zero_lt_two).ne'
          (Real.exp_pos _).ne')
      have h_id : ∫ η : ℝ, c_fac *
          (K (ξ, η) * Complex.exp (-2 * Real.pi * ((η : ℂ) - ((ξ / 2 - ω : ℝ) : ℂ)) ^ 2)) = 0 := by
        rw [← sub_eq_zero.mpr hc, ← integral_sub hF_ex hG_ex]
        refine integral_congr_ae (.of_forall fun η ↦ ?_)
        have hgw := gaussianWindow_mul_shift η ξ ω
        have hlhs : c_fac *
            (K (ξ, η) * Complex.exp (-2 * Real.pi * ((η : ℂ) - ((ξ / 2 - ω : ℝ) : ℂ)) ^ 2)) =
            K (ξ, η) * (Gabor.gaussianWindow (η + ω) * Gabor.gaussianWindow (η - ξ + ω)) := by
          dsimp only [c_fac]
          rw [mul_left_comm, ← hgw]
        have hrhs : ((ContinuousLinearMap.mul ℂ ℂ) (F η * Gabor.gaussianWindow (η + ω)))
              (involuteReflect (fun u ↦ F u * Gabor.gaussianWindow (u + ω)) (ξ - η)) -
            ((ContinuousLinearMap.mul ℂ ℂ) (G η * Gabor.gaussianWindow (η + ω)))
              (involuteReflect (fun u ↦ G u * Gabor.gaussianWindow (u + ω)) (ξ - η)) =
            K (ξ, η) * (Gabor.gaussianWindow (η + ω) * Gabor.gaussianWindow (η - ξ + ω)) := by
          dsimp only [K]
          simp only [ContinuousLinearMap.mul_apply', involuteReflect_apply, neg_sub, star_mul',
            Gabor.star_gaussianWindow]
          ring
        exact hlhs.trans hrhs.symm
      rw [integral_const_mul, mul_eq_zero] at h_id
      have h_all : ∫ η : ℝ,
          K (ξ, η) * Complex.exp (-2 * Real.pi * ((η : ℂ) - ((ξ / 2 - ω : ℝ) : ℂ)) ^ 2) = 0 :=
        h_id.resolve_left hc_ne
      rw [← h_all, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae ?_
      filter_upwards [hF_supp, hG_supp] with η hF0 hG0
      by_cases hmem : η ∈ Icc (-B) B
      · exact Set.indicator_of_mem hmem _
      · rw [Set.indicator_of_notMem hmem]
        have hlt : B < |η| := by
          rw [mem_Icc, ← abs_le] at hmem; exact lt_of_not_ge hmem
        simp [K, hF0 hlt, hG0 hlt]
    let Ω_ξ : Set ℝ := (fun ω : ℝ ↦ ξ / 2 - ω) '' Ω
    have hΩ_ξ_cnt : Ω_ξ.Countable := hΩ.image _
    have hΩ_ξ_div : ¬ Summable (fun μ : {μ : ℝ // μ ∈ Ω_ξ ∧ μ ≠ 0} ↦ |μ.1|⁻¹) := by
      intro hsum
      let φ : {ω : ℝ // ω ∈ Ω ∧ ω ≠ ξ / 2} → {μ : ℝ // μ ∈ Ω_ξ ∧ μ ≠ 0} := fun ω ↦
        ⟨ξ / 2 - ω.1, ⟨ω.1, ω.2.1, rfl⟩, sub_ne_zero.mpr ω.2.2.symm⟩
      have hφ_inj : Function.Injective φ := by
        intro a b hab
        ext
        have h1 : ξ / 2 - a.1 = ξ / 2 - b.1 := congrArg Subtype.val hab
        linarith
      have hsum' : Summable (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ ξ / 2} ↦ |ω.1 - ξ / 2|⁻¹) := by
        refine (hsum.comp_injective hφ_inj).congr fun ω ↦ ?_
        dsimp only [Function.comp_apply, φ]
        rw [abs_sub_comm]
      exact ((Gabor.not_summable_inv_abs_sub Ω (ξ / 2)).mpr hΩ_div) hsum'
    let S_zalik : Submodule ℂ C(Set.Icc (-B) B, ℂ) :=
      Submodule.span ℂ (Set.range
        (Gabor.gaussianTranslateContinuousMap (-B) B (2 * Real.pi) ∘ Subtype.val :
          Ω_ξ → C(Set.Icc (-B) B, ℂ)))
    have hdense : S_zalik.topologicalClosure = ⊤ :=
      (Gabor.dense_span_gaussian_translate_Icc_iff_continuous (neg_lt_self hB)
        (by positivity : (0 : ℝ) < 2 * Real.pi) hΩ_ξ_cnt).mpr hΩ_ξ_div
    let clampB : ℝ → Set.Icc (-B) B := fun η ↦
      ⟨max (-B) (min B η), le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hclampB_cont : Continuous clampB :=
      Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
    have hclampB_mem : ∀ {η : ℝ} (hη : η ∈ Icc (-B) B), clampB η = ⟨η, hη⟩ := by
      intro η hη
      ext
      dsimp only [clampB]
      rw [min_eq_right hη.2, max_eq_right hη.1]
    have hint_clamp : ∀ g : C(Set.Icc (-B) B, ℂ),
        IntegrableOn (fun η : ℝ ↦ K (ξ, η) * g (clampB η)) (Icc (-B) B) volume := by
      intro g
      refine (hK_xi.norm.const_mul ‖g‖).integrableOn.mono'
        (AEStronglyMeasurable.mul hK_xi.aestronglyMeasurable
          (g.continuous.comp hclampB_cont).aestronglyMeasurable).restrict ?_
      filter_upwards with η
      rw [norm_mul, mul_comm ‖g‖]
      exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm (clampB η)) (norm_nonneg (K (ξ, η)))
    have hspan_orth : ∀ g ∈ S_zalik,
        ∫ η in Icc (-B) B, K (ξ, η) * g (clampB η) = 0 := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨⟨μ, hμ_mem⟩, rfl⟩ := hu
        obtain ⟨ω, hω, hμ_eq⟩ := hμ_mem
        subst hμ_eq
        rw [← h_orth ω hω]
        refine setIntegral_congr_fun measurableSet_Icc fun η hη ↦ ?_
        dsimp only [Function.comp_apply]
        rw [hclampB_mem hη, Gabor.gaussianTranslateContinuousMap_apply]
        congr 2
        push_cast
        ring
      | zero => simp
      | add u v _ _ ihu ihv =>
        have hpt : (fun η : ℝ ↦ K (ξ, η) * (u + v) (clampB η)) =
            fun η : ℝ ↦ K (ξ, η) * u (clampB η) + K (ξ, η) * v (clampB η) := by
          funext η; simp [mul_add]
        rw [hpt, integral_add (hint_clamp u) (hint_clamp v), ihu, ihv, add_zero]
      | smul c u _ ihu =>
        have hpt : (fun η : ℝ ↦ K (ξ, η) * (c • u) (clampB η)) =
            fun η : ℝ ↦ c * (K (ξ, η) * u (clampB η)) := by
          funext η
          change K (ξ, η) * (c * u (clampB η)) = c * (K (ξ, η) * u (clampB η))
          ring
        rw [hpt, integral_const_mul, ihu, mul_zero]
    have hK_fourier : ∀ t : ℝ, 𝓕 (fun η : ℝ ↦ K (ξ, η)) t = 0 := by
      intro t
      let e_t : C(Set.Icc (-B) B, ℂ) :=
        ⟨fun u ↦ Complex.exp (-2 * Real.pi * Complex.I * (u.1 : ℂ) * (t : ℂ)), by fun_prop⟩
      have he_mem : e_t ∈ S_zalik.topologicalClosure := hdense ▸ Submodule.mem_top
      have hIcc_zero : ∫ η in Icc (-B) B, K (ξ, η) * e_t (clampB η) = 0 := by
        have hnorm0 : ‖∫ η in Icc (-B) B, K (ξ, η) * e_t (clampB η)‖ ≤ 0 := by
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          let M : ℝ := ∫ η in Icc (-B) B, ‖K (ξ, η)‖
          have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
          have hε' : 0 < ε / (M + 1) := div_pos hε (by linarith)
          have hclos : e_t ∈ closure (S_zalik : Set C(Set.Icc (-B) B, ℂ)) := he_mem
          obtain ⟨g, hgS, hdist⟩ := Metric.mem_closure_iff.mp hclos (ε / (M + 1)) hε'
          rw [dist_eq_norm] at hdist
          have hdiff : ∫ η in Icc (-B) B, K (ξ, η) * e_t (clampB η) =
              ∫ η in Icc (-B) B, K (ξ, η) * (e_t - g) (clampB η) := by
            have hpt : (fun η : ℝ ↦ K (ξ, η) * (e_t - g) (clampB η)) =
                fun η : ℝ ↦ K (ξ, η) * e_t (clampB η) - K (ξ, η) * g (clampB η) := by
              funext η; simp [mul_sub]
            rw [hpt, integral_sub (hint_clamp e_t) (hint_clamp g), hspan_orth g hgS, sub_zero]
          rw [hdiff]
          calc ‖∫ η in Icc (-B) B, K (ξ, η) * (e_t - g) (clampB η)‖
              ≤ ∫ η in Icc (-B) B, ‖K (ξ, η) * (e_t - g) (clampB η)‖ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ η in Icc (-B) B, ‖e_t - g‖ * ‖K (ξ, η)‖ := by
                refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
                  (hK_xi.norm.const_mul _).integrableOn (.of_forall fun η ↦ ?_)
                dsimp only
                rw [norm_mul, mul_comm ‖e_t - g‖]
                exact mul_le_mul_of_nonneg_left ((e_t - g).norm_coe_le_norm _) (norm_nonneg _)
            _ = ‖e_t - g‖ * M := integral_const_mul _ _
            _ ≤ (ε / (M + 1)) * M := mul_le_mul_of_nonneg_right hdist.le hM_nn
            _ ≤ ε := by
                rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
                nlinarith
            _ = 0 + ε := (zero_add ε).symm
        exact norm_le_zero_iff.mp hnorm0
      rw [← hIcc_zero, Real.fourier_eq, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae ?_
      filter_upwards [hF_supp, hG_supp] with η hF0 hG0
      by_cases hmem : η ∈ Icc (-B) B
      · rw [Set.indicator_of_mem hmem, hclampB_mem hmem, Circle.smul_def, smul_eq_mul,
          Real.fourierChar_apply, RCLike.inner_apply, conj_trivial, mul_comm]
        dsimp only [e_t]
        congr 2
        push_cast
        ring
      · rw [Set.indicator_of_notMem hmem]
        have hlt : B < |η| := by
          rw [mem_Icc, ← abs_le] at hmem; exact lt_of_not_ge hmem
        simp [K, hF0 hlt, hG0 hlt]
    have hK_zero : (fun η : ℝ ↦ K (ξ, η)) =ᵐ[volume] 0 :=
      hK_xi.ae_eq_of_fourier_eq (integrable_zero ℝ ℂ volume)
        (funext fun t ↦ by rw [hK_fourier t, Real.fourier_eq]; simp)
    exact hK_zero
  let F₀ : ℝ → ℂ := hF_int.aestronglyMeasurable.mk F
  let G₀ : ℝ → ℂ := hG_int.aestronglyMeasurable.mk G
  let K₀ : ℝ × ℝ → ℂ := fun p ↦ F₀ p.2 * star (F₀ (p.2 - p.1)) - G₀ p.2 * star (G₀ (p.2 - p.1))
  have hK₀_meas : Measurable K₀ :=
    ((hF_int.aestronglyMeasurable.measurable_mk.comp measurable_snd).mul
      (continuous_star.measurable.comp
        (hF_int.aestronglyMeasurable.measurable_mk.comp (measurable_snd.sub measurable_fst)))).sub
    ((hG_int.aestronglyMeasurable.measurable_mk.comp measurable_snd).mul
      (continuous_star.measurable.comp
        (hG_int.aestronglyMeasurable.measurable_mk.comp (measurable_snd.sub measurable_fst))))
  have hK_ae0 : K =ᵐ[volume.prod volume] K₀ := by
    have hF_ae : F =ᵐ[volume] F₀ := hF_int.aestronglyMeasurable.ae_eq_mk
    have hG_ae : G =ᵐ[volume] G₀ := hG_int.aestronglyMeasurable.ae_eq_mk
    have hq_swap :=
      quasiMeasurePreserving_sub_prod.comp Measure.measurePreserving_swap.quasiMeasurePreserving
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hF_ae,
      QuasiMeasurePreserving.ae hq_swap hF_ae,
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hG_ae,
      QuasiMeasurePreserving.ae hq_swap hG_ae] with p h1 h2 h3 h4
    change F (p.2 - p.1) = F₀ (p.2 - p.1) at h2
    change G (p.2 - p.1) = G₀ (p.2 - p.1) at h4
    dsimp only [K, K₀]
    rw [h1, h2, h3, h4]
  have h_ae_xi_eta : ∀ᵐ ξ ∂volume, ∀ᵐ η ∂volume, K₀ (ξ, η) = 0 := by
    have hswap : ∀ᵐ ξ ∂volume, ∀ᵐ η ∂volume, K (ξ, η) = K₀ (ξ, η) :=
      Measure.ae_ae_of_ae_prod hK_ae0
    filter_upwards [h_xi_ae, hswap] with ξ h1 h2
    filter_upwards [h1, h2] with η hη1 hη2
    rw [← hη2, hη1]
  have h_ae_eta_xi : ∀ᵐ η ∂volume, ∀ᵐ ξ ∂volume, K₀ (ξ, η) = 0 :=
    (Measure.ae_ae_comm (p := fun ξ η ↦ K₀ (ξ, η) = 0)
      (hK₀_meas (measurableSet_singleton 0))).mp h_ae_xi_eta
  have h_ae_eta_xi' : ∀ᵐ η ∂volume, ∀ᵐ ξ ∂volume, K (ξ, η) = K₀ (ξ, η) :=
    Measure.ae_ae_of_ae_prod
      (QuasiMeasurePreserving.ae Measure.measurePreserving_swap.quasiMeasurePreserving hK_ae0)
  filter_upwards [h_ae_eta_xi, h_ae_eta_xi'] with η h1 h2
  filter_upwards [h1, h2] with ξ hξ1 hξ2
  have h0 : K (ξ, η) = 0 := hξ2.trans hξ1
  exact sub_eq_zero.mp h0

private lemma phaseEquiv_of_ae_spectral_autocorr_eq {B : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f g : TemperedDistribution ℝ ℂ}
    {F G : ℝ → ℂ} (hFp : MemLp F p volume) (hFsupp : ∀ᵐ ξ ∂volume, B < |ξ| → F ξ = 0)
    (hFf : ∀ φ : 𝓢(ℝ, ℂ), f φ = ∫ ξ : ℝ, (𝓕 φ ξ) * F ξ)
    (hGp : MemLp G p volume) (hGsupp : ∀ᵐ ξ ∂volume, B < |ξ| → G ξ = 0)
    (hFg : ∀ φ : 𝓢(ℝ, ℂ), g φ = ∫ ξ : ℝ, (𝓕 φ ξ) * G ξ)
    (hauto : ∀ᵐ η ∂volume, ∀ᵐ ξ ∂volume,
      F η * star (F (η - ξ)) = G η * star (G (η - ξ))) :
    PhaseEquiv f g := by
  have hf : IsPaleyWienerLp B p f := ⟨F, hFp, hFsupp, hFf⟩
  have hg : IsPaleyWienerLp B p g := ⟨G, hGp, hGsupp, hFg⟩
  have hF_int : Integrable F volume := integrable_of_memLp_of_gt_zero' hp hFp hFsupp
  have hG_int : Integrable G volume := integrable_of_memLp_of_gt_zero' hp hGp hGsupp
  have hfourier_slice : ∀ {H : ℝ → ℂ} {h : TemperedDistribution ℝ ℂ},
      MemLp H p volume → (∀ᵐ ξ ∂volume, B < |ξ| → H ξ = 0) →
      (∀ φ : 𝓢(ℝ, ℂ), h φ = ∫ ξ : ℝ, (𝓕 φ ξ) * H ξ) →
      ∀ (η t : ℝ), 𝓕 (fun ξ : ℝ ↦ H η * star (H (η - ξ))) t =
        H η * Complex.exp (-2 * Real.pi * Complex.I * (η : ℂ) * (t : ℂ)) *
          star (paleyWienerRep B p h (t : ℂ)) := by
    intro H h hHp hHsupp hHh η t
    rw [Real.fourier_eq]
    have hpull : ∫ v : ℝ, Real.fourierChar (-(inner ℝ v t)) • (H η * star (H (η - v))) =
        H η * ∫ v : ℝ, Real.fourierChar (-(inner ℝ v t)) • star (H (η - v)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun v ↦ ?_)
      dsimp only
      rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]
      ring
    rw [hpull, mul_assoc]
    congr 1
    have hsub : ∫ ξ : ℝ, Real.fourierChar (-(inner ℝ ξ t)) • star (H (η - ξ)) =
        ∫ u : ℝ, Real.fourierChar (-(inner ℝ (η - u) t)) • star (H u) := by
      have h1 := (Measure.measurePreserving_sub_left volume η).integral_comp
        (MeasurableEquiv.subLeft η).measurableEmbedding
        (fun u : ℝ ↦ Real.fourierChar (-(inner ℝ (η - u) t)) • star (H u))
      simpa only [sub_sub_cancel] using h1
    rw [hsub, paleyWienerRep_eq_integral hp hHp hHsupp hHh (t : ℂ),
      ← integral_indicator measurableSet_Icc]
    have hstar_int : starRingEnd ℂ (∫ u : ℝ,
        (Icc (-B) B).indicator
          (fun u : ℝ ↦ H u * Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) * (t : ℂ))) u) =
        ∫ u : ℝ, starRingEnd ℂ ((Icc (-B) B).indicator
          (fun u : ℝ ↦ H u * Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) * (t : ℂ))) u) :=
      (integral_conj).symm
    rw [Complex.star_def, hstar_int, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hHsupp] with u hu
    by_cases hmem : u ∈ Icc (-B) B
    · rw [Set.indicator_of_mem hmem, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
        RCLike.inner_apply, conj_trivial, map_mul, ← Complex.exp_conj]
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat]
      rw [mul_comm _ (starRingEnd ℂ (H u)), ← mul_assoc,
        mul_comm (Complex.exp (-2 * Real.pi * Complex.I * (η : ℂ) * (t : ℂ))) (starRingEnd ℂ (H u)),
        mul_assoc (starRingEnd ℂ (H u)), ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · rw [Set.indicator_of_notMem hmem]
      have hlt : B < |u| := by
        rw [mem_Icc, ← abs_le] at hmem; exact lt_of_not_ge hmem
      simp [hu hlt]
  have h_sep : ∀ᵐ η ∂volume, ∀ t : ℝ,
      F η * star (paleyWienerRep B p f (t : ℂ)) =
        G η * star (paleyWienerRep B p g (t : ℂ)) := by
    filter_upwards [hauto] with η hη t
    have hfeq : 𝓕 (fun ξ : ℝ ↦ F η * star (F (η - ξ))) t =
        𝓕 (fun ξ : ℝ ↦ G η * star (G (η - ξ))) t := by
      rw [Real.fourier_eq, Real.fourier_eq]
      refine integral_congr_ae (hη.mono fun ξ hξ ↦ ?_)
      dsimp only
      rw [hξ]
    rw [hfourier_slice hFp hFsupp hFf η t, hfourier_slice hGp hGsupp hFg η t] at hfeq
    have hexp_ne : Complex.exp (-2 * Real.pi * Complex.I * (η : ℂ) * (t : ℂ)) ≠ 0 :=
      Complex.exp_ne_zero _
    have hrearr :
        (F η * star (paleyWienerRep B p f (t : ℂ)) -
          G η * star (paleyWienerRep B p g (t : ℂ))) *
          Complex.exp (-2 * Real.pi * Complex.I * (η : ℂ) * (t : ℂ)) = 0 := by
      linear_combination hfeq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hrearr).resolve_right hexp_ne)
  by_cases hf0 : ∀ t : ℝ, paleyWienerRep B p f (t : ℂ) = 0
  · have hf_eq0 : f = 0 := (paleyWienerRep_eq_zero_iff hp hf).mpr hf0
    have hg0 : ∀ t : ℝ, paleyWienerRep B p g (t : ℂ) = 0 := by
      intro t
      by_contra hgt
      have hstar_ne : star (paleyWienerRep B p g (t : ℂ)) ≠ 0 := star_ne_zero.mpr hgt
      have hG_zero : G =ᵐ[volume] 0 := by
        filter_upwards [h_sep] with η hη
        have h1 := hη t
        rw [hf0 t, star_zero, mul_zero] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_right hstar_ne
      have hg_rep0 : paleyWienerRep B p g (t : ℂ) = 0 := by
        rw [paleyWienerRep_eq_integral hp hGp hGsupp hFg (t : ℂ)]
        refine setIntegral_eq_zero_of_ae_eq_zero (hG_zero.mono fun η hη _ ↦ ?_)
        simp [hη]
      exact hgt hg_rep0
    have hg_eq0 : g = 0 := (paleyWienerRep_eq_zero_iff hp hg).mpr hg0
    rw [hf_eq0, hg_eq0]
    exact phaseEquiv_refl 0
  · push Not at hf0
    obtain ⟨t₀, ht₀⟩ := hf0
    have hstar_f : star (paleyWienerRep B p f (t₀ : ℂ)) ≠ 0 := star_ne_zero.mpr ht₀
    have hg_t0 : paleyWienerRep B p g (t₀ : ℂ) ≠ 0 := by
      intro hgt0
      have hF_zero : F =ᵐ[volume] 0 := by
        filter_upwards [h_sep] with η hη
        have h1 := hη t₀
        rw [hgt0, star_zero, mul_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_right hstar_f
      have hf_rep0 : paleyWienerRep B p f (t₀ : ℂ) = 0 := by
        rw [paleyWienerRep_eq_integral hp hFp hFsupp hFf (t₀ : ℂ)]
        refine setIntegral_eq_zero_of_ae_eq_zero (hF_zero.mono fun η hη _ ↦ ?_)
        simp [hη]
      exact ht₀ hf_rep0
    have hstar_g : star (paleyWienerRep B p g (t₀ : ℂ)) ≠ 0 := star_ne_zero.mpr hg_t0
    let τ : ℂ := star (paleyWienerRep B p f (t₀ : ℂ)) / star (paleyWienerRep B p g (t₀ : ℂ))
    have hFG_tau : ∀ᵐ η ∂volume, G η = τ * F η := by
      filter_upwards [h_sep] with η hη
      have h1 := hη t₀
      have hmul : (G η - τ * F η) * star (paleyWienerRep B p g (t₀ : ℂ)) = 0 := by
        dsimp only [τ]
        calc (G η - star (paleyWienerRep B p f (t₀ : ℂ)) /
                star (paleyWienerRep B p g (t₀ : ℂ)) * F η) *
              star (paleyWienerRep B p g (t₀ : ℂ))
            = G η * star (paleyWienerRep B p g (t₀ : ℂ)) -
                F η * star (paleyWienerRep B p f (t₀ : ℂ)) := by
              field_simp [hstar_g]
          _ = 0 := sub_eq_zero.mpr h1.symm
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hstar_g)
    have hF_not_ae0 : ¬ (F =ᵐ[volume] 0) := by
      intro hF0
      have hf_rep0 : paleyWienerRep B p f (t₀ : ℂ) = 0 := by
        rw [paleyWienerRep_eq_integral hp hFp hFsupp hFf (t₀ : ℂ)]
        refine setIntegral_eq_zero_of_ae_eq_zero (hF0.mono fun η hη _ ↦ ?_)
        simp [hη]
      exact ht₀ hf_rep0
    have hη₀_ex : ∃ η₀ : ℝ, F η₀ ≠ 0 ∧ G η₀ = τ * F η₀ ∧
        ∀ᵐ ξ ∂volume, F η₀ * star (F (η₀ - ξ)) = G η₀ * star (G (η₀ - ξ)) := by
      by_contra hall
      push Not at hall
      apply hF_not_ae0
      filter_upwards [hFG_tau, hauto] with η h1 h2
      by_contra hFη
      exact hall η hFη h1 (by simpa using h2)
    obtain ⟨η₀, hFη₀, hGη₀, hauto_η₀⟩ := hη₀_ex
    have hFG_sub : ∀ᵐ ξ ∂volume, G (η₀ - ξ) = τ * F (η₀ - ξ) :=
      QuasiMeasurePreserving.ae
        (Measure.measurePreserving_sub_left volume η₀).quasiMeasurePreserving hFG_tau
    have hξ₀_ex : ∃ ξ₀ : ℝ, F (η₀ - ξ₀) ≠ 0 ∧ G (η₀ - ξ₀) = τ * F (η₀ - ξ₀) ∧
        F η₀ * star (F (η₀ - ξ₀)) = G η₀ * star (G (η₀ - ξ₀)) := by
      by_contra hall
      push Not at hall
      have hFsub0 : (fun ξ : ℝ ↦ F (η₀ - ξ)) =ᵐ[volume] 0 := by
        filter_upwards [hFG_sub, hauto_η₀] with ξ h1 h2
        by_contra hFξ
        exact hall ξ hFξ h1 h2
      have hF0 : F =ᵐ[volume] 0 := by
        have h1 := QuasiMeasurePreserving.ae
          (Measure.measurePreserving_sub_left volume η₀).quasiMeasurePreserving hFsub0
        filter_upwards [h1] with u hu
        simpa only [Pi.zero_apply, sub_sub_cancel] using hu
      exact hF_not_ae0 hF0
    obtain ⟨ξ₀, hFξ₀, hGξ₀, hauto_ξ₀⟩ := hξ₀_ex
    have hτ_mul_star : τ * star τ = 1 := by
      have hprod_ne : F η₀ * star (F (η₀ - ξ₀)) ≠ 0 :=
        mul_ne_zero hFη₀ (star_ne_zero.mpr hFξ₀)
      have heq1 : (1 : ℂ) * (F η₀ * star (F (η₀ - ξ₀))) =
          (τ * star τ) * (F η₀ * star (F (η₀ - ξ₀))) := by
        calc (1 : ℂ) * (F η₀ * star (F (η₀ - ξ₀)))
            = F η₀ * star (F (η₀ - ξ₀)) := one_mul _
          _ = G η₀ * star (G (η₀ - ξ₀)) := hauto_ξ₀
          _ = (τ * F η₀) * star (τ * F (η₀ - ξ₀)) := by rw [hGη₀, hGξ₀]
          _ = (τ * star τ) * (F η₀ * star (F (η₀ - ξ₀))) := by
              rw [star_mul']; ring
      exact (mul_right_cancel₀ hprod_ne heq1).symm
    have hτ_norm : ‖τ‖ = 1 := by
      have hnsq : Complex.normSq τ = 1 := Complex.ofReal_injective (by
        rw [← Complex.mul_conj, ← Complex.star_def]
        exact hτ_mul_star)
      rw [Complex.normSq_eq_norm_sq] at hnsq
      nlinarith [norm_nonneg τ]
    have hτ_ne : τ ≠ 0 := fun h0 ↦ by simp [h0] at hτ_norm
    have hτ_inv_norm : ‖τ⁻¹‖ = 1 := by simp [hτ_norm]
    refine phaseEquiv_iff_exists_unit_smul.mpr ⟨τ⁻¹, hτ_inv_norm, ?_⟩
    ext φ
    change f φ = τ⁻¹ * g φ
    rw [hFf φ, hFg φ, ← integral_const_mul]
    refine integral_congr_ae (hFG_tau.mono fun η hη ↦ ?_)
    dsimp only
    rw [hη, mul_left_comm, inv_mul_cancel_left₀ hτ_ne]

end Helpers

section MainTheorems

/-- **Theorem 2.2 (`thm:beurling_sampling`)**: a uniformly discrete set `X ⊆ ℝ` is a set of
sampling for `PW_B^1` (`B > 0`) if and only if its lower uniform density satisfies
`2 * B < lowerUniformDensity X`. -/
theorem beurling_sampling_theorem {B : ℝ} (hB : 0 < B) {X : Set ℝ}
    (hX : Metric.IsUniformlyDiscrete X) :
    IsPaleyWienerSamplingSet B X ↔ 2 * B < Real.lowerUniformDensity X :=
  Real.isPaleyWienerSamplingSet_iff_two_mul_lt_lowerUniformDensity hB hX

/-- **Theorem 2.6 (`thm:zalik_full`, `C([a, b])` case)**: for `a < b`, `c > 0`, and a countable
set `Ω ⊆ ℝ`, the translates `{t ↦ exp(-c * (t - ω)^2) | ω ∈ Ω}` span a dense subspace of
`C([a, b], ℂ)` if and only if `∑_{ω ∈ Ω \ {0}} |ω|⁻¹` diverges. -/
theorem zalik_theorem_continuous {a b c : ℝ} (hab : a < b) (hc : 0 < c)
    {Ω : Set ℝ} (hΩ : Ω.Countable) :
    (Submodule.span ℂ
        (Set.range (Gabor.gaussianTranslateContinuousMap a b c ∘ Subtype.val :
          Ω → C(Set.Icc a b, ℂ)))).topologicalClosure = ⊤ ↔
      ¬ Summable (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ 0} ↦ |ω.1|⁻¹) :=
  Gabor.dense_span_gaussian_translate_Icc_iff_continuous hab hc hΩ

/-- **Theorem 2.6 (`thm:zalik_full`, `L^p([a, b])` case)**: for `1 ≤ p < ∞`, `a < b`, `c > 0`,
and a countable set `Ω ⊆ ℝ`, the translates `{t ↦ exp(-c * (t - ω)^2) | ω ∈ Ω}` span a dense
subspace of `L^p([a, b], ℂ)` if and only if `∑_{ω ∈ Ω \ {0}} |ω|⁻¹` diverges. -/
theorem zalik_theorem_lp {a b c : ℝ} (hab : a < b) (hc : 0 < c)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) {Ω : Set ℝ} (hΩ : Ω.Countable) :
    have : Fact (1 ≤ p) := ⟨hp⟩
    (Submodule.span ℂ
        (Set.range (Gabor.gaussianTranslateLp a b p c ∘ Subtype.val :
          Ω → Lp ℂ p (volume.restrict (Set.Icc a b))))).topologicalClosure = ⊤ ↔
      ¬ Summable (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ 0} ↦ |ω.1|⁻¹) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  exact Gabor.dense_span_gaussian_translate_Icc_iff_lp hab hc hp_top hΩ

/-- Generalization of Theorem 3.1 (`thm:mainthm`): for `1 ≤ p`, `B > 0`, any uniqueness set
`X ⊆ ℝ` for `PW_{2B}^1`, and any countable set `Ω ⊆ ℝ` with
`∑_{ω ∈ Ω \ {0}} |ω|⁻¹ = ∞`, two distributions `f, g ∈ PW_B^p` agree up to a global phase
factor if and only if `‖𝒢f(x, ω)‖ = ‖𝒢g(x, ω)‖` for all `(x, ω) ∈ X × Ω`. -/
theorem main_theorem_of_uniquenessSet {p : ℝ≥0∞} (hp : 1 ≤ p) {B : ℝ} (hB : 0 < B)
    {X : Set ℝ} (hX : IsPaleyWienerUniquenessSet (2 * B) 1 X)
    {Ω : Set ℝ} (hΩ : Ω.Countable)
    (hΩ_div : ¬ Summable (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ 0} ↦ |ω.1|⁻¹))
    {f g : TemperedDistribution ℝ ℂ} (hf : IsPaleyWienerLp B p f) (hg : IsPaleyWienerLp B p g) :
    PhaseEquiv f g ↔ ∀ x ∈ X, ∀ ω ∈ Ω, ‖Gabor.gaborDist f x ω‖ = ‖Gabor.gaborDist g x ω‖ := by
  refine ⟨fun h x _ ω _ ↦ norm_gaborDist_eq_of_phaseEquiv h x ω, fun hmag ↦ ?_⟩
  have hfull : ∀ ω ∈ Ω, ∀ x : ℝ, ‖Gabor.gaborDist f x ω‖ = ‖Gabor.gaborDist g x ω‖ :=
    fun ω hω x ↦ gabor_norm_eq_of_uniquenessSet hp hB hX hf hg ω (fun y hy ↦ hmag y hy ω hω) x
  obtain ⟨F, hFp, hFsupp, hFf⟩ := hf
  obtain ⟨G, hGp, hGsupp, hFg⟩ := hg
  have hfourier_mag : ∀ ω ∈ Ω, ∀ x : ℝ,
      ‖𝓕 (fun ξ : ℝ ↦ F ξ * Gabor.gaussianWindow (ξ + ω)) x‖ =
        ‖𝓕 (fun ξ : ℝ ↦ G ξ * Gabor.gaussianWindow (ξ + ω)) x‖ := by
    intro ω hω x
    rw [← gaborDist_eq_fourier_mul_gaussian hFf x ω,
      ← gaborDist_eq_fourier_mul_gaussian hFg x ω, norm_mul, norm_mul]
    have hexp : 2 * Real.pi * Complex.I * (x : ℂ) * (ω : ℂ) =
        ((2 * Real.pi * x * ω : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I, one_mul, one_mul, hfull ω hω x]
  have hauto := ae_spectral_autocorr_eq_of_gabor_norm_eq hB
    (integrable_of_memLp_of_gt_zero' hp hFp hFsupp)
    (integrable_of_memLp_of_gt_zero' hp hGp hGsupp)
    hFsupp hGsupp hΩ hΩ_div hfourier_mag
  exact phaseEquiv_of_ae_spectral_autocorr_eq hp hFp hFsupp hFf hGp hGsupp hFg hauto

/-- **Theorem 3.1 (`thm:mainthm`)**: let `1 ≤ p`, `B > 0`, `X ⊆ ℝ` be uniformly discrete with
`lowerUniformDensity X > 4 * B`, and `Ω ⊆ ℝ` be countable with
`∑_{ω ∈ Ω \ {0}} |ω|⁻¹ = ∞`. Then for `f, g ∈ PW_B^p`, `PhaseEquiv f g` holds if and only if
`‖𝒢f(x, ω)‖ = ‖𝒢g(x, ω)‖` for all `(x, ω) ∈ X × Ω`. -/
theorem main_theorem {p : ℝ≥0∞} (hp : 1 ≤ p) {B : ℝ} (hB : 0 < B)
    {X : Set ℝ} (hX : Metric.IsUniformlyDiscrete X) (hD : 4 * B < Real.lowerUniformDensity X)
    {Ω : Set ℝ} (hΩ : Ω.Countable)
    (hΩ_div : ¬ Summable (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ 0} ↦ |ω.1|⁻¹))
    {f g : TemperedDistribution ℝ ℂ} (hf : IsPaleyWienerLp B p f) (hg : IsPaleyWienerLp B p g) :
    PhaseEquiv f g ↔ ∀ x ∈ X, ∀ ω ∈ Ω, ‖Gabor.gaborDist f x ω‖ = ‖Gabor.gaborDist g x ω‖ := by
  have hS : IsPaleyWienerSamplingSet (2 * B) X :=
    Real.isPaleyWienerSamplingSet_of_two_mul_lt_lowerUniformDensity (by positivity) hX (by linarith)
  exact main_theorem_of_uniquenessSet hp hB
    (hS.isPaleyWienerUniquenessSet (by positivity) le_rfl) hΩ hΩ_div hf hg

/-- Operator injectivity formulation of Theorem 3.1 (`thm:mainthm`): under the hypotheses of
`main_theorem`, the sampled Gabor phase retrieval operator `phaseRetrievalOp (X ×ˢ Ω)` is
injective on `(PW_B^p) / ~`. -/
theorem main_theorem_phaseRetrievalOp {p : ℝ≥0∞} (hp : 1 ≤ p) {B : ℝ} (hB : 0 < B)
    {X : Set ℝ} (hX : Metric.IsUniformlyDiscrete X) (hD : 4 * B < Real.lowerUniformDensity X)
    {Ω : Set ℝ} (hΩ : Ω.Countable)
    (hΩ_div : ¬ Summable (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ 0} ↦ |ω.1|⁻¹)) :
    Set.InjOn (phaseRetrievalOp (X ×ˢ Ω))
      (Quotient.mk phaseSetoid '' {f : TemperedDistribution ℝ ℂ | IsPaleyWienerLp B p f}) := by
  rw [injective_phaseRetrievalOp_on_iff]
  intro f hf g hg hmag
  exact (main_theorem hp hB hX hD hΩ hΩ_div hf hg).mpr fun x hx ω hω ↦
    hmag (x, ω) (Set.mk_mem_prod hx hω)

end MainTheorems
end Papers.arxiv_2112_10136


