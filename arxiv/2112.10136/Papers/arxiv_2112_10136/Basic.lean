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

public import PaperLib.Analysis.Fourier.BeurlingSampling.PaleyWienerLp
public import PaperLib.Analysis.Gabor.SchwartzFractionalFourier
public import PaperLib.Analysis.SeipSamplingInterpolation.BeurlingDensity.UniformlyDiscrete

import Mathlib.Analysis.Fourier.Convolution
import TauCeti.Analysis.Convolution.Young

/-!
# Sampled Gabor Phase Retrieval: Preliminaries (`arXiv:2112.10136v4`)

Formalization of Section 1 and Section 2 of:
- Matthias Wellershoff, *Injectivity of sampled Gabor phase retrieval in spaces with general
  integrability conditions*, J. Math. Anal. Appl. 530 (2024), 127692, `arXiv:2112.10136v4`
  (source distributed under CC BY 4.0).

## Main declarations

- Global phase equivalence (`\eqref{eq:equivalence}`) and phase retrieval operator
  (`Papers.«arxiv-2112.10136»`): `PhaseEquiv`, `phaseEquiv_def`, `phaseEquiv_refl`,
  `phaseEquiv_symm`, `phaseEquiv_trans`, `phaseEquiv_equivalence`,
  `phaseEquiv_iff_exists_unit_smul`, `phaseSetoid`, `phaseRetrievalOp`,
  `injective_phaseRetrievalOp_on_iff`.
- Fractional Fourier transform spaces $\mathcal{F}_\theta L^p([-B, B])$
  (`Papers.«arxiv-2112.10136»`): `InFrftLpSpace`, `inFrftLpSpace_def`,
  `inFrftLpSpace_pi_div_two_iff`, `inFrftLpSpace_iff_isPaleyWienerLp_fourier_fractionalFourier`,
  `InFrftLpSpace.mono`, `InFrftLpSpace.mono_exponent`, `InFrftLpSpace.eq_zero_of_lt_zero`.
- Gabor covariance under the fractional Fourier transform (`lem:frftandgabor`,
  `Papers.«arxiv-2112.10136»`): `gabor_fractionalFourier`, `norm_gabor_fractionalFourier`,
  `counterexample_wellershoff_lemma_2_1`, and `counterexample_wellershoff_lemma_2_1_printed`
  (documenting and refuting the printed sign of the rotation angle and cross-term phase in
  `lem:frftandgabor`).
- Bandlimitedness of the modulated Gabor transform and squared spectrogram
  (`lem:acha_masterlockI`, `Papers.«arxiv-2112.10136»`): `gaborDist_eq_fourier_mul_gaussian`,
  `gabor_modulate_mem_paleyWienerLp`, `fourier_convolution_involuteReflect`,
  `normSq_gabor_mem_paleyWienerLp`, `normSq_gabor_mem_paleyWienerLp_of_two_le`,
  `normSq_gabor_mem_paleyWienerLp_one`, and `counterexample_wellershoff_lemma_2_4` (witnessing
  the `p > 2` Young-exponent omission in the printed statement of `lem:acha_masterlockI`).
- Strict-separation uniform discreteness equivalence (`Papers.«arxiv-2112.10136»`):
  `isUniformlyDiscrete_iff_strict` and `isUniformlyDiscrete_real_iff_strict`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal FourierTransform SchwartzMap Convolution

namespace Papers.arxiv_2112_10136

/-! ### 1. Global Phase Equivalence and Phase Retrieval Operator (`\eqref{eq:equivalence}`) -/

/-- Two tempered distributions `f, g : TemperedDistribution ℝ ℂ` agree up to a global phase
factor if `f = exp(i α) • g` for some `α : ℝ`. -/
def PhaseEquiv (f g : TemperedDistribution ℝ ℂ) : Prop :=
  ∃ α : ℝ, f = Complex.exp (Complex.I * (α : ℂ)) • g

/-- Definitional unfolding of `PhaseEquiv`. -/
theorem phaseEquiv_def (f g : TemperedDistribution ℝ ℂ) :
    PhaseEquiv f g = ∃ α : ℝ, f = Complex.exp (Complex.I * (α : ℂ)) • g := rfl

/-- Reflexivity of `PhaseEquiv`. -/
theorem phaseEquiv_refl (f : TemperedDistribution ℝ ℂ) : PhaseEquiv f f :=
  ⟨0, by simp⟩

/-- Symmetry of `PhaseEquiv`. -/
theorem phaseEquiv_symm {f g : TemperedDistribution ℝ ℂ} (h : PhaseEquiv f g) : PhaseEquiv g f := by
  obtain ⟨α, rfl⟩ := h
  refine ⟨-α, ?_⟩
  rw [smul_smul, ← Complex.exp_add]
  have h0 : Complex.I * ((-α : ℝ) : ℂ) + Complex.I * (α : ℂ) = 0 := by
    push_cast
    ring
  rw [h0, Complex.exp_zero, one_smul]

/-- Transitivity of `PhaseEquiv`. -/
theorem phaseEquiv_trans {f g h : TemperedDistribution ℝ ℂ}
    (h₁ : PhaseEquiv f g) (h₂ : PhaseEquiv g h) : PhaseEquiv f h := by
  obtain ⟨α, rfl⟩ := h₁
  obtain ⟨β, rfl⟩ := h₂
  refine ⟨α + β, ?_⟩
  rw [smul_smul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- `PhaseEquiv` is an equivalence relation on `TemperedDistribution ℝ ℂ`. -/
theorem phaseEquiv_equivalence : Equivalence PhaseEquiv where
  refl := phaseEquiv_refl
  symm := phaseEquiv_symm
  trans := phaseEquiv_trans

/-- `PhaseEquiv f g` is equivalent to `f = τ • g` for some unimodular complex scalar
`τ : ℂ` with `‖τ‖ = 1`. -/
theorem phaseEquiv_iff_exists_unit_smul {f g : TemperedDistribution ℝ ℂ} :
    PhaseEquiv f g ↔ ∃ τ : ℂ, ‖τ‖ = 1 ∧ f = τ • g := by
  refine ⟨?_, ?_⟩
  · rintro ⟨α, rfl⟩
    refine ⟨Complex.exp (Complex.I * (α : ℂ)), ?_, rfl⟩
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨Complex.arg τ, ?_⟩
    congr 1
    have habs : ((‖τ‖ : ℝ) : ℂ) = 1 := by simp [hτ]
    have hmul := Complex.norm_mul_exp_arg_mul_I τ
    rw [habs, one_mul, mul_comm] at hmul
    exact hmul.symm

/-- Canonical `Setoid` on `TemperedDistribution ℝ ℂ` identifying distributions that differ by a
global unimodular phase factor. -/
def phaseSetoid : Setoid (TemperedDistribution ℝ ℂ) where
  r := PhaseEquiv
  iseqv := phaseEquiv_equivalence

/-- Well-definedness of Gabor magnitude samples under global phase equivalence. -/
theorem norm_gaborDist_eq_of_phaseEquiv {f g : TemperedDistribution ℝ ℂ}
    (h : PhaseEquiv f g) (x ω : ℝ) :
    ‖Gabor.gaborDist f x ω‖ = ‖Gabor.gaborDist g x ω‖ := by
  obtain ⟨α, rfl⟩ := h
  rw [Gabor.gaborDist_apply, Gabor.gaborDist_apply, smul_apply,
    smul_eq_mul, norm_mul]
  have hphase : ‖Complex.exp (Complex.I * (α : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [hphase, one_mul]

/-- The sampled Gabor phase retrieval operator $\mathcal{A} : \mathcal{S}'(\mathbb{R})/{\sim}
\to \mathbb{R}^S$ sending `⟦f⟧` to `(x, ω) ↦ ‖𝒢f(x, ω)‖` on `S ⊆ ℝ × ℝ`. -/
def phaseRetrievalOp (S : Set (ℝ × ℝ)) : Quotient phaseSetoid → (S → ℝ) :=
  Quotient.lift (fun f p ↦ ‖Gabor.gaborDist f p.1.1 p.1.2‖) fun _ _ h ↦
    funext fun p ↦ norm_gaborDist_eq_of_phaseEquiv h p.1.1 p.1.2

/-- Injectivity of `phaseRetrievalOp S` on the quotient image of `V ⊆ TemperedDistribution ℝ ℂ` is
equivalent to unique recovery up to global phase from Gabor magnitude samples on `S`. -/
theorem injective_phaseRetrievalOp_on_iff (S : Set (ℝ × ℝ))
    (V : Set (TemperedDistribution ℝ ℂ)) :
    Set.InjOn (phaseRetrievalOp S) (Quotient.mk phaseSetoid '' V) ↔
      ∀ f ∈ V, ∀ g ∈ V,
        (∀ p ∈ S, ‖Gabor.gaborDist f p.1 p.2‖ = ‖Gabor.gaborDist g p.1 p.2‖) → PhaseEquiv f g := by
  refine ⟨fun hinj f hf g hg hmag ↦ ?_, fun huniq ↦ ?_⟩
  · have hq : phaseRetrievalOp S ⟦f⟧ = phaseRetrievalOp S ⟦g⟧ := by
      ext ⟨p, hp⟩
      exact hmag p hp
    exact Quotient.exact (hinj ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩ hq)
  · rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ hq
    refine Quotient.sound (huniq f hf g hg fun p hp ↦ ?_)
    exact congrFun hq ⟨p, hp⟩

/-! ### 2. Fractional Fourier Transform Spaces $\mathcal{F}_\theta L^p([-B, B])$ -/

/-- A tempered distribution `f : TemperedDistribution ℝ ℂ` belongs to the fractional Fourier
transform space $\mathcal{F}_\theta L^p([-B, B])$ if `f = 𝓕_θ u` for a distribution `u`
represented by some `F ∈ L^p(ℝ, ℂ)` vanishing almost everywhere on `{ξ : ℝ | B < |ξ|}`. -/
def InFrftLpSpace (θ B : ℝ) (p : ℝ≥0∞) (f : TemperedDistribution ℝ ℂ) : Prop :=
  ∃ F : ℝ → ℂ, MemLp F p volume ∧ (∀ᵐ ξ ∂volume, B < |ξ| → F ξ = 0) ∧
    ∃ u : TemperedDistribution ℝ ℂ, (∀ φ : 𝓢(ℝ, ℂ), u φ = ∫ ξ : ℝ, φ ξ * F ξ) ∧
      f = Gabor.fractionalFourierDist θ u

/-- Definitional unfolding of `InFrftLpSpace`. -/
theorem inFrftLpSpace_def (θ B : ℝ) (p : ℝ≥0∞) (f : TemperedDistribution ℝ ℂ) :
    InFrftLpSpace θ B p f =
      (∃ F : ℝ → ℂ, MemLp F p volume ∧ (∀ᵐ ξ ∂volume, B < |ξ| → F ξ = 0) ∧
        ∃ u : TemperedDistribution ℝ ℂ, (∀ φ : 𝓢(ℝ, ℂ), u φ = ∫ ξ : ℝ, φ ξ * F ξ) ∧
          f = Gabor.fractionalFourierDist θ u) := rfl

/-- At angle `θ = π / 2`, $\mathcal{F}_{\pi/2} L^p([-B, B])$ coincides with the Paley–Wiener
space $\mathrm{PW}_B^p$. -/
theorem inFrftLpSpace_pi_div_two_iff (B : ℝ) (p : ℝ≥0∞) (f : TemperedDistribution ℝ ℂ) :
    InFrftLpSpace (Real.pi / 2) B p f ↔ IsPaleyWienerLp B p f := by
  refine ⟨?_, ?_⟩
  · rintro ⟨F, hFp, hFsupp, u, hu, rfl⟩
    refine ⟨F, hFp, hFsupp, fun φ ↦ ?_⟩
    rw [Gabor.fractionalFourierDist_pi_div_two_eq_fourier, TemperedDistribution.fourier_apply, hu]
  · rintro ⟨F, hFp, hFsupp, hf⟩
    refine ⟨F, hFp, hFsupp, 𝓕⁻ f, fun φ ↦ ?_, ?_⟩
    · rw [TemperedDistribution.fourierInv_apply, hf (𝓕⁻ φ), FourierTransform.fourier_fourierInv_eq]
    · rw [Gabor.fractionalFourierDist_pi_div_two_eq_fourier, FourierTransform.fourier_fourierInv_eq]

/-- For `1 ≤ p`, `f ∈ 𝓕_θ L^p([-B, B])` if and only if `𝓕 (𝓕_{-θ} f) ∈ PW_B^p`. -/
theorem inFrftLpSpace_iff_isPaleyWienerLp_fourier_fractionalFourier {θ B : ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (f : TemperedDistribution ℝ ℂ) :
    InFrftLpSpace θ B p f ↔ IsPaleyWienerLp B p (𝓕 (Gabor.fractionalFourierDist (-θ) f)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨F, hFp, hFsupp, u, hu, rfl⟩
    rw [Gabor.fractionalFourierDist_neg_comp]
    exact ⟨F, hFp, hFsupp, fun φ ↦ by rw [TemperedDistribution.fourier_apply, hu]⟩
  · rintro ⟨F, hFp, hFsupp, hf⟩
    have : Fact (volume (Icc (-B) B) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
    have hintOn : IntegrableOn F (Icc (-B) B) volume :=
      (hFp.restrict (Icc (-B) B)).integrable hp
    have hF1 : Integrable F volume := by
      refine (hintOn.integrable_indicator measurableSet_Icc).congr ?_
      filter_upwards [hFsupp] with ξ hξ
      by_cases hmem : ξ ∈ Icc (-B) B
      · exact Set.indicator_of_mem hmem _
      · rw [Set.indicator_of_notMem hmem]
        have hlt : B < |ξ| := by
          by_cases hB : 0 ≤ B
          · rw [mem_Icc, ← abs_le] at hmem; exact lt_of_not_ge hmem
          · exact lt_of_lt_of_le (lt_of_not_ge hB) (abs_nonneg ξ)
        exact (hξ hlt).symm
    let u : TemperedDistribution ℝ ℂ :=
      Lp.toTemperedDistribution (hF1.toL1 F : Lp ℂ 1 (volume : Measure ℝ))
    have hu : ∀ φ : 𝓢(ℝ, ℂ), u φ = ∫ ξ : ℝ, φ ξ * F ξ := fun φ ↦ by
      dsimp only [u]
      rw [Lp.toTemperedDistribution_apply]
      refine integral_congr_ae (hF1.coeFn_toL1.mono fun ξ hξ ↦ ?_)
      dsimp only
      rw [hξ, smul_eq_mul]
    have hFu : 𝓕 u = 𝓕 (Gabor.fractionalFourierDist (-θ) f) := by
      ext φ
      rw [TemperedDistribution.fourier_apply, hu, hf φ]
    have hu_eq : u = Gabor.fractionalFourierDist (-θ) f := by
      calc u = 𝓕⁻ (𝓕 u) := (FourierTransform.fourierInv_fourier_eq u).symm
        _ = 𝓕⁻ (𝓕 (Gabor.fractionalFourierDist (-θ) f)) := by rw [hFu]
        _ = Gabor.fractionalFourierDist (-θ) f := FourierTransform.fourierInv_fourier_eq _
    refine ⟨F, hFp, hFsupp, u, hu, ?_⟩
    rw [hu_eq, Gabor.fractionalFourierDist_comp_neg]

/-- Monotonicity of $\mathcal{F}_\theta L^p([-B, B])$ in the bandwidth parameter `B`. -/
theorem InFrftLpSpace.mono {θ B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) {p : ℝ≥0∞}
    {f : TemperedDistribution ℝ ℂ} (hf : InFrftLpSpace θ B₁ p f) :
    InFrftLpSpace θ B₂ p f := by
  obtain ⟨F, hFp, hFsupp, u, hu, rfl⟩ := hf
  exact ⟨F, hFp, hFsupp.mono fun _ hξ hlt ↦ hξ (lt_of_le_of_lt hB hlt), u, hu, rfl⟩

/-- Exponent inclusion $\mathcal{F}_\theta L^q([-B, B]) \subseteq \mathcal{F}_\theta L^p([-B, B])$
for `0 < B` and `1 ≤ p ≤ q`. -/
theorem InFrftLpSpace.mono_exponent {θ B : ℝ} (hB : 0 < B) {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpq : p ≤ q) {f : TemperedDistribution ℝ ℂ}
    (hf : InFrftLpSpace θ B q f) : InFrftLpSpace θ B p f := by
  rw [inFrftLpSpace_iff_isPaleyWienerLp_fourier_fractionalFourier hp]
  rw [inFrftLpSpace_iff_isPaleyWienerLp_fourier_fractionalFourier (hp.trans hpq)] at hf
  exact hf.mono_exponent hB hp hpq

/-- Any `f ∈ 𝓕_θ L^p([-B, B])` (`1 ≤ p`) with negative bandwidth `B < 0` is zero. -/
theorem InFrftLpSpace.eq_zero_of_lt_zero {θ B : ℝ} (hB : B < 0) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : TemperedDistribution ℝ ℂ} (hf : InFrftLpSpace θ B p f) : f = 0 := by
  rw [inFrftLpSpace_iff_isPaleyWienerLp_fourier_fractionalFourier hp] at hf
  have hF0 : 𝓕 (Gabor.fractionalFourierDist (-θ) f) = 0 := hf.eq_zero_of_lt_zero hB hp
  have hneg : Gabor.fractionalFourierDist (-θ) f = 0 := by
    calc Gabor.fractionalFourierDist (-θ) f
        = 𝓕⁻ (𝓕 (Gabor.fractionalFourierDist (-θ) f)) :=
          (FourierTransform.fourierInv_fourier_eq _).symm
      _ = 𝓕⁻ (0 : TemperedDistribution ℝ ℂ) := by rw [hF0]
      _ = 0 := map_zero _
  calc f = Gabor.fractionalFourierDist θ (Gabor.fractionalFourierDist (-θ) f) :=
        (Gabor.fractionalFourierDist_comp_neg θ f).symm
    _ = Gabor.fractionalFourierDist θ 0 := by rw [hneg]
    _ = 0 := map_zero _

/-! ### 3. Phase-Space Covariance of the Gabor Transform (`lem:frftandgabor`) -/

/-- Phase-space covariance of the Gabor transform under the fractional Fourier transform
(`lem:frftandgabor`):
`𝒢(𝓕_θ f)(x, ω) = exp(π i (x^2 - ω^2) sin θ cos θ - 2π i x ω sin^2 θ) * 𝒢f(R_θ(x, ω))`. -/
theorem gabor_fractionalFourier (θ : ℝ) (f : TemperedDistribution ℝ ℂ) (x ω : ℝ) :
    Gabor.gaborDist (Gabor.fractionalFourierDist θ f) x ω =
      Complex.exp (Real.pi * Complex.I * (x ^ 2 - ω ^ 2) * Real.sin θ * Real.cos θ -
        2 * Real.pi * Complex.I * x * ω * Real.sin θ ^ 2) *
        Gabor.gaborDist f (Gabor.planarRotation θ (x, ω)).1 (Gabor.planarRotation θ (x, ω)).2 :=
  Gabor.gaborDist_fractionalFourierDist θ f x ω

/-- Magnitude invariance of the Gabor spectrogram under planar phase-space rotation:
`‖𝒢(𝓕_θ f)(x, ω)‖ = ‖𝒢f(R_θ(x, ω))‖`. -/
theorem norm_gabor_fractionalFourier (θ : ℝ) (f : TemperedDistribution ℝ ℂ) (x ω : ℝ) :
    ‖Gabor.gaborDist (Gabor.fractionalFourierDist θ f) x ω‖ =
      ‖Gabor.gaborDist f (Gabor.planarRotation θ (x, ω)).1 (Gabor.planarRotation θ (x, ω)).2‖ :=
  Gabor.norm_gaborDist_fractionalFourierDist θ f x ω

/-- Quantitative witness for `arXiv:2112.10136v4` (`lem:frftandgabor`, line 394): for the shifted
Gaussian `f(t) = ϕ(t - 1)`, `θ = π / 2`, and `(x, ω) = (0, 1)`, the exact rotated point
`R_{π/2}(0, 1) = (-1, 0)` yields `‖𝒢(𝓕_{π/2} f)(0, 1)‖ = exp(-2π)`, whereas evaluating at
`R_{-π/2}(0, 1) = (1, 0)` yields `‖𝒢f(1, 0)‖ = 1 ≠ exp(-2π)`. -/
theorem counterexample_wellershoff_lemma_2_1 :
    let f : TemperedDistribution ℝ ℂ :=
      (Gabor.gaborAtomSchwartz 1 0).toTemperedDistributionCLM ℝ ℂ volume
    ‖Gabor.gaborDist (Gabor.fractionalFourierDist (Real.pi / 2) f) 0 1‖ =
        Real.exp (-2 * Real.pi) ∧
      ‖Gabor.gaborDist f (Gabor.planarRotation (-(Real.pi / 2)) (0, 1)).1
          (Gabor.planarRotation (-(Real.pi / 2)) (0, 1)).2‖ = 1 ∧
      Real.exp (-2 * Real.pi) ≠ 1 := by
  intro f
  have hf_val : ∀ a b : ℝ,
      Gabor.gaborDist f a b =
        ∫ t : ℝ, Gabor.gaussianWindow (t - 1) * Gabor.gaussianWindow (t - a) *
          Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (b : ℂ)) := by
    intro a b
    dsimp only [f]
    rw [Gabor.gaborDist_schwartzToTemperedDistribution_eq_stftFun, Gabor.stftFun_apply]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [Gabor.gaborAtomSchwartz_apply, Gabor.star_gaussianWindow]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  have hrot_neg : Gabor.planarRotation (-(Real.pi / 2)) (0, 1) = (1, 0) := by
    ext <;> simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hrot_pos : Gabor.planarRotation (Real.pi / 2) (0, 1) = (-1, 0) := by
    ext <;> simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hsqrt : (2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 2 := by
    rw [← Real.rpow_add zero_lt_two,
      show (1 / 4 : ℝ) + (1 / 4 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have h_right : ‖Gabor.gaborDist f (Gabor.planarRotation (-(Real.pi / 2)) (0, 1)).1
      (Gabor.planarRotation (-(Real.pi / 2)) (0, 1)).2‖ = 1 := by
    rw [hrot_neg, hf_val 1 0]
    have hpt : (fun t : ℝ ↦ Gabor.gaussianWindow (t - 1) * Gabor.gaussianWindow (t - 1) *
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((0 : ℝ) : ℂ))) =
        fun t : ℝ ↦ ((Real.sqrt 2 * Real.exp (-(2 * Real.pi) * (t - 1) ^ 2) : ℝ) : ℂ) := by
      funext t
      have hreal : Gabor.gaussianWindow (t - 1) * Gabor.gaussianWindow (t - 1) =
          ((Real.sqrt 2 * Real.exp (-(2 * Real.pi) * (t - 1) ^ 2) : ℝ) : ℂ) := by
        rw [Gabor.gaussianWindow_apply]
        have h1 : Complex.exp (-((Real.pi * (t - 1) ^ 2 : ℝ) : ℂ)) =
            ((Real.exp (-Real.pi * (t - 1) ^ 2) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_neg, Complex.ofReal_exp]; congr 2; ring
        rw [h1, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        congr 1
        calc (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * (t - 1) ^ 2) *
              ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * (t - 1) ^ 2))
            = ((2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ)) *
                (Real.exp (-Real.pi * (t - 1) ^ 2) * Real.exp (-Real.pi * (t - 1) ^ 2)) := by ring
          _ = Real.sqrt 2 * Real.exp (-(2 * Real.pi) * (t - 1) ^ 2) := by
              rw [hsqrt, ← Real.exp_add]; congr 2; ring
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hreal]
    rw [hpt, integral_complex_ofReal, integral_const_mul,
      integral_sub_right_eq_self (fun t : ℝ ↦ Real.exp (-(2 * Real.pi) * t ^ 2)) 1,
      integral_gaussian (2 * Real.pi),
      show Real.pi / (2 * Real.pi) = 2⁻¹ by field_simp [Real.pi_ne_zero],
      Real.sqrt_inv, mul_inv_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne',
      Complex.ofReal_one, norm_one]
  have h_left : ‖Gabor.gaborDist (Gabor.fractionalFourierDist (Real.pi / 2) f) 0 1‖ =
      Real.exp (-2 * Real.pi) := by
    rw [norm_gabor_fractionalFourier, hrot_pos, hf_val (-1) 0]
    have hpt : (fun t : ℝ ↦ Gabor.gaussianWindow (t - 1) * Gabor.gaussianWindow (t - -1) *
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((0 : ℝ) : ℂ))) =
        fun t : ℝ ↦ (((Real.sqrt 2 * Real.exp (-2 * Real.pi)) *
          Real.exp (-(2 * Real.pi) * t ^ 2) : ℝ) : ℂ) := by
      funext t
      have hreal : Gabor.gaussianWindow (t - 1) * Gabor.gaussianWindow (t - -1) =
          (((Real.sqrt 2 * Real.exp (-2 * Real.pi)) *
            Real.exp (-(2 * Real.pi) * t ^ 2) : ℝ) : ℂ) := by
        rw [Gabor.gaussianWindow_apply, Gabor.gaussianWindow_apply]
        have h1 : Complex.exp (-((Real.pi * (t - 1) ^ 2 : ℝ) : ℂ)) =
            ((Real.exp (-Real.pi * (t - 1) ^ 2) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_neg, Complex.ofReal_exp]; congr 2; ring
        have h2 : Complex.exp (-((Real.pi * (t - -1) ^ 2 : ℝ) : ℂ)) =
            ((Real.exp (-Real.pi * (t - -1) ^ 2) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_neg, Complex.ofReal_exp]; congr 2; ring
        rw [h1, h2, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        congr 1
        calc (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * (t - 1) ^ 2) *
              ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * (t - -1) ^ 2))
            = ((2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ)) *
                (Real.exp (-Real.pi * (t - 1) ^ 2) * Real.exp (-Real.pi * (t - -1) ^ 2)) := by ring
          _ = Real.sqrt 2 * Real.exp (-2 * Real.pi + -(2 * Real.pi) * t ^ 2) := by
              rw [hsqrt, ← Real.exp_add]; congr 2; ring
          _ = (Real.sqrt 2 * Real.exp (-2 * Real.pi)) * Real.exp (-(2 * Real.pi) * t ^ 2) := by
              rw [Real.exp_add]; ring
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hreal]
    rw [hpt, integral_complex_ofReal, integral_const_mul, integral_gaussian (2 * Real.pi),
      show Real.pi / (2 * Real.pi) = 2⁻¹ by field_simp [Real.pi_ne_zero],
      Real.sqrt_inv, mul_right_comm,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne', one_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine ⟨h_left, h_right, ?_⟩
  intro heq
  have hlog := congrArg Real.log heq
  rw [Real.log_exp, Real.log_one] at hlog
  linarith [Real.pi_pos]

/-- Refutation of the printed formula of `lem:frftandgabor`: the universal covariance identity
with cross-term sign `+ 2π i x ω sin² θ` and rotation `R_{-θ}(x, ω)` is false, failing at
`θ = π / 2`, `f(t) = ϕ(t - 1)`, and `(x, ω) = (0, 1)`. -/
theorem counterexample_wellershoff_lemma_2_1_printed :
    ¬ ∀ (θ : ℝ) (f : TemperedDistribution ℝ ℂ) (x ω : ℝ),
      Gabor.gaborDist (Gabor.fractionalFourierDist θ f) x ω =
        Complex.exp (Real.pi * Complex.I * (x ^ 2 - ω ^ 2) * Real.sin θ * Real.cos θ +
          2 * Real.pi * Complex.I * x * ω * Real.sin θ ^ 2) *
          Gabor.gaborDist f
            (Gabor.planarRotation (-θ) (x, ω)).1 (Gabor.planarRotation (-θ) (x, ω)).2 := by
  intro h
  let f : TemperedDistribution ℝ ℂ :=
    (Gabor.gaborAtomSchwartz 1 0).toTemperedDistributionCLM ℝ ℂ volume
  have hspec := h (Real.pi / 2) f 0 1
  simp only [Real.cos_pi_div_two, Complex.ofReal_zero, mul_zero, zero_mul, add_zero,
    Complex.exp_zero, one_mul] at hspec
  have hnorm := congrArg norm hspec
  obtain ⟨hleft, hright, hne⟩ := counterexample_wellershoff_lemma_2_1
  rw [hleft, hright] at hnorm
  exact hne hnorm

/-! ### 4. Bandlimitedness of Modulated Gabor Transforms (`lem:acha_masterlockI`) -/

private lemma fourier_gaborAtomSchwartz (x ω ξ : ℝ) :
    𝓕 (Gabor.gaborAtomSchwartz x ω) ξ =
      Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ω : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) *
        Gabor.gaussianWindow (ξ + ω) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  have hpt : (fun t : ℝ ↦ Real.fourierChar (-(inner ℝ t ξ)) • Gabor.gaborAtomSchwartz x ω t) =
      fun t : ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * ((ξ + ω : ℝ) : ℂ)) *
          (Real.fourierChar (-(inner ℝ (t - x) (ξ + ω))) • Gabor.gaussianWindow (t - x)) := by
    funext t
    rw [Gabor.gaborAtomSchwartz_apply, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul,
      Real.fourierChar_apply, Real.fourierChar_apply, RCLike.inner_apply, RCLike.inner_apply,
      conj_trivial, conj_trivial]
    calc Complex.exp (((2 * Real.pi * -(ξ * t) : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ω : ℂ)) *
            Gabor.gaussianWindow (t - x))
        = (Complex.exp (((2 * Real.pi * -(ξ * t) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ω : ℂ))) *
            Gabor.gaussianWindow (t - x) := by ring
      _ = (Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * ((ξ + ω : ℝ) : ℂ)) *
            Complex.exp (((2 * Real.pi * -((ξ + ω) * (t - x)) : ℝ) : ℂ) * Complex.I)) *
            Gabor.gaussianWindow (t - x) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 2
          push_cast
          ring
      _ = Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * ((ξ + ω : ℝ) : ℂ)) *
            (Complex.exp (((2 * Real.pi * -((ξ + ω) * (t - x)) : ℝ) : ℂ) * Complex.I) *
              Gabor.gaussianWindow (t - x)) := by ring
  rw [hpt, integral_const_mul,
    integral_sub_right_eq_self
      (fun u : ℝ ↦ Real.fourierChar (-(inner ℝ u (ξ + ω))) • Gabor.gaussianWindow u) x,
    ← Real.fourier_eq, Gabor.fourier_gaussianWindow]
  have hexp2 : Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * ((ξ + ω : ℝ) : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ω : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp2]

/-- Identity (`lem:acha_masterlockI`, first equation): if `f ∈ PW_B^p` with spectral witness
`F`, then `exp(2π i x ω) * 𝒢f(x, ω) = 𝓕(F · T_{-ω}ϕ)(x)` for all `x, ω ∈ ℝ`. -/
theorem gaborDist_eq_fourier_mul_gaussian {f : TemperedDistribution ℝ ℂ} {F : ℝ → ℂ}
    (hf : ∀ φ : 𝓢(ℝ, ℂ), f φ = ∫ ξ : ℝ, (𝓕 φ ξ) * F ξ) (x ω : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ω : ℂ)) * Gabor.gaborDist f x ω =
      𝓕 (fun ξ : ℝ ↦ F ξ * Gabor.gaussianWindow (ξ + ω)) x := by
  rw [Gabor.gaborDist_apply, hf (Gabor.gaborAtomSchwartz x ω), Real.fourier_eq,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [fourier_gaborAtomSchwartz, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
    RCLike.inner_apply, conj_trivial]
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ω : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ω : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hexp2 : Complex.exp (((2 * Real.pi * -(x * ξ) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) := by
    congr 1
    push_cast
    ring
  calc Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ω : ℂ)) *
        (Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ω : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) *
          Gabor.gaussianWindow (ξ + ω) * F ξ)
      = (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ω : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ω : ℂ))) *
          (Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) *
            (F ξ * Gabor.gaussianWindow (ξ + ω))) := by ring
    _ = Complex.exp (((2 * Real.pi * -(x * ξ) : ℝ) : ℂ) * Complex.I) *
          (F ξ * Gabor.gaussianWindow (ξ + ω)) := by rw [hexp, one_mul, hexp2]

private lemma integrable_of_memLp_of_gt_zero {B : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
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

private lemma norm_gaussianWindow_le (t : ℝ) : ‖Gabor.gaussianWindow t‖ ≤ 2 := by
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

private lemma memLp_top_fourier_of_integrable {F : ℝ → ℂ} (hF : Integrable F volume) :
    MemLp (𝓕 F) ⊤ volume := by
  have hcont : Continuous (𝓕 F) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hF
  refine memLp_top_of_bound hcont.aestronglyMeasurable (∫ ξ : ℝ, ‖F ξ‖) ?_
  refine .of_forall fun x ↦ ?_
  rw [Real.fourier_eq]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
    (hF.norm.congr (.of_forall fun ξ ↦ by simp)) hF.norm (.of_forall fun ξ ↦ by simp))

/-- First assertion of `lem:acha_masterlockI`: for `1 ≤ p`, `B > 0`, `ω ∈ ℝ`, and `f ∈ PW_B^p`,
the modulated Gabor slice `x ↦ exp(2π i x ω) * 𝒢f(x, ω)` belongs to `PW_B^p` (as an `L^∞`
tempered distribution) and agrees everywhere with `paleyWienerRep B p` of that distribution. -/
theorem gabor_modulate_mem_paleyWienerLp {p : ℝ≥0∞} (hp : 1 ≤ p) {B : ℝ} (_hB : 0 < B)
    (ω : ℝ) {f : TemperedDistribution ℝ ℂ} (hf : IsPaleyWienerLp B p f) :
    ∃ (hTop : MemLp (fun x : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ω : ℂ)) * Gabor.gaborDist f x ω)
        ⊤ volume),
      IsPaleyWienerLp B p (Lp.toTemperedDistribution (hTop.toLp _)) ∧
      ∀ x : ℝ,
        paleyWienerRep B p (Lp.toTemperedDistribution (hTop.toLp _)) (x : ℂ) =
          Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ω : ℂ)) * Gabor.gaborDist f x ω := by
  obtain ⟨F, hFp, hFsupp, hFf⟩ := hf
  let Fω : ℝ → ℂ := fun ξ ↦ F ξ * Gabor.gaussianWindow (ξ + ω)
  have hFω_meas : AEStronglyMeasurable Fω volume :=
    hFp.aestronglyMeasurable.mul
      (Gabor.continuous_gaussianWindow.comp
        (continuous_id.add continuous_const)).aestronglyMeasurable
  have hFω_p : MemLp Fω p volume :=
    (hFp.const_mul (2 : ℂ)).mono hFω_meas (.of_forall fun ξ ↦ by
      dsimp only [Fω]
      rw [norm_mul, norm_mul, Complex.norm_ofNat, mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (norm_gaussianWindow_le _) (norm_nonneg _))
  have hFω_supp : ∀ᵐ ξ ∂volume, B < |ξ| → Fω ξ = 0 :=
    hFsupp.mono fun ξ hξ hlt ↦ by simp [Fω, hξ hlt]
  have hFω_int : Integrable Fω volume := integrable_of_memLp_of_gt_zero hp hFω_p hFω_supp
  let g : ℝ → ℂ := fun x ↦
    Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ω : ℂ)) * Gabor.gaborDist f x ω
  have hg_eq : g = 𝓕 Fω := by
    ext x
    exact gaborDist_eq_fourier_mul_gaussian hFf x ω
  have hg_top : MemLp g ⊤ volume := by
    rw [hg_eq]
    exact memLp_top_fourier_of_integrable hFω_int
  let u : TemperedDistribution ℝ ℂ :=
    𝓕 ((hFω_int.toL1 Fω : Lp ℂ 1 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ))
  have hu_pair : ∀ φ : 𝓢(ℝ, ℂ), u φ = ∫ ξ : ℝ, (𝓕 φ ξ) * Fω ξ := fun φ ↦ by
    dsimp only [u]
    rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (hFω_int.coeFn_toL1.mono fun ξ hξ ↦ ?_)
    dsimp only
    rw [hξ, smul_eq_mul]
  have hu_pw : IsPaleyWienerLp B p u := ⟨Fω, hFω_p, hFω_supp, hu_pair⟩
  have hu_rep : ∀ x : ℝ, paleyWienerRep B p u (x : ℂ) = g x := fun x ↦ by
    rw [paleyWienerRep_eq_integral hp hFω_p hFω_supp hu_pair (x : ℂ), hg_eq, Real.fourier_eq,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae ?_
    filter_upwards [hFω_supp] with ξ hξ
    by_cases hmem : ξ ∈ Icc (-B) B
    · rw [Set.indicator_of_mem hmem, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
        RCLike.inner_apply, conj_trivial, mul_comm]
      congr 2
      push_cast
      ring
    · rw [Set.indicator_of_notMem hmem]
      have hlt : B < |ξ| := by
        by_cases hB : 0 ≤ B
        · rw [mem_Icc, ← abs_le] at hmem; exact lt_of_not_ge hmem
        · exact lt_of_lt_of_le (lt_of_not_ge hB) (abs_nonneg ξ)
      rw [hξ hlt, smul_zero]
  have hLp_eq : Lp.toTemperedDistribution (hg_top.toLp g) = u := by
    ext φ
    rw [Lp.toTemperedDistribution_apply, toTemperedDistribution_paleyWienerRep_eq hp hu_pw φ]
    refine integral_congr_ae (hg_top.coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx, hu_rep x, smul_eq_mul]
  refine ⟨hg_top, ?_, ?_⟩
  · rw [hLp_eq]; exact hu_pw
  · intro x; rw [hLp_eq]; exact hu_rep x

/-- Involution `F^#(ξ) = star (F (-ξ))` used in `lem:acha_masterlockI`. -/
def involuteReflect (F : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  star (F (-ξ))

/-- Pointwise evaluation of `involuteReflect`. -/
@[simp]
theorem involuteReflect_apply (F : ℝ → ℂ) (ξ : ℝ) :
    involuteReflect F ξ = star (F (-ξ)) := rfl

private lemma memLp_involuteReflect {p : ℝ≥0∞} {F : ℝ → ℂ} (hFp : MemLp F p volume) :
    MemLp (involuteReflect F) p volume := by
  have hneg : MemLp (fun ξ : ℝ ↦ F (-ξ)) p volume :=
    hFp.comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure ℝ))
  exact (hneg).mono (continuous_star.comp_aestronglyMeasurable hneg.aestronglyMeasurable)
    (.of_forall fun ξ ↦ by simp [involuteReflect])

private lemma fourier_involuteReflect (F : ℝ → ℂ) (x : ℝ) :
    𝓕 (involuteReflect F) x = star (𝓕 F x) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have hneg : ∫ ξ : ℝ, Real.fourierChar (-(inner ℝ ξ x)) • star (F (-ξ)) =
      ∫ ξ : ℝ, Real.fourierChar (-(inner ℝ (-ξ) x)) • star (F ξ) := by
    have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun ξ : ℝ ↦ Real.fourierChar (-(inner ℝ (-ξ) x)) • star (F ξ))
    simpa only [neg_neg] using h1
  dsimp only [involuteReflect]
  rw [hneg]
  have hstar : starRingEnd ℂ (∫ ξ : ℝ, Real.fourierChar (-(inner ℝ ξ x)) • F ξ) =
      ∫ ξ : ℝ, starRingEnd ℂ (Real.fourierChar (-(inner ℝ ξ x)) • F ξ) :=
    (integral_conj (f := fun ξ : ℝ ↦ Real.fourierChar (-(inner ℝ ξ x)) • F ξ)).symm
  rw [Complex.star_def, hstar]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  simp only [Circle.smul_def, smul_eq_mul, map_mul, Real.fourierChar_apply,
    RCLike.inner_apply, conj_trivial, ← Complex.exp_conj,
    Complex.conj_ofReal, Complex.conj_I, map_neg]
  congr 2
  push_cast
  ring

/-- Convolution representation (`lem:acha_masterlockI`, eq. after line 473): for `F ∈ L^1(ℝ, ℂ)`,
`‖𝓕 F x‖^2 = (𝓕 (F ⋆ F^#) x).re` and `𝓕 (F ⋆ F^#) x = ((‖𝓕 F x‖^2 : ℝ) : ℂ)`. -/
theorem fourier_convolution_involuteReflect {F : ℝ → ℂ} (hF : Integrable F volume) (x : ℝ) :
    𝓕 (F ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] involuteReflect F) x =
      ((‖𝓕 F x‖ ^ 2 : ℝ) : ℂ) := by
  have hFsharp : Integrable (involuteReflect F) volume :=
    memLp_one_iff_integrable.mp (memLp_involuteReflect (memLp_one_iff_integrable.mpr hF))
  rw [Real.fourier_mul_convolution_eq hF hFsharp x, fourier_involuteReflect F x,
    Complex.star_def, RCLike.mul_conj]
  push_cast
  rfl

/-- Second assertion of `lem:acha_masterlockI`: for `1 ≤ p`, `B > 0`, `ω ∈ ℝ`, `f ∈ PW_B^p`, and
`q ∈ [1, ∞]` satisfying `1 + q⁻¹ = 2 * p⁻¹`, the squared Gabor magnitude slice
`x ↦ ((‖𝒢f(x, ω)‖^2 : ℝ) : ℂ)` belongs to `PW_{2B}^q` (and hence `PW_{2B}^1`). -/
theorem normSq_gabor_mem_paleyWienerLp {p q : ℝ≥0∞} (hp : 1 ≤ p) (_hq : 1 ≤ q)
    (hpq : p⁻¹ + p⁻¹ = 1 + q⁻¹) {B : ℝ} (_hB : 0 < B) (ω : ℝ)
    {f : TemperedDistribution ℝ ℂ} (hf : IsPaleyWienerLp B p f) :
    ∃ (hTop : MemLp (fun x : ℝ ↦ ((‖Gabor.gaborDist f x ω‖ ^ 2 : ℝ) : ℂ)) ⊤ volume),
      IsPaleyWienerLp (2 * B) q (Lp.toTemperedDistribution (hTop.toLp _)) ∧
      ∀ x : ℝ,
        paleyWienerRep (2 * B) q (Lp.toTemperedDistribution (hTop.toLp _)) (x : ℂ) =
          ((‖Gabor.gaborDist f x ω‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨F, hFp, hFsupp, hFf⟩ := hf
  let Fω : ℝ → ℂ := fun ξ ↦ F ξ * Gabor.gaussianWindow (ξ + ω)
  have hFω_meas : AEStronglyMeasurable Fω volume :=
    hFp.aestronglyMeasurable.mul
      (Gabor.continuous_gaussianWindow.comp
        (continuous_id.add continuous_const)).aestronglyMeasurable
  have hFω_p : MemLp Fω p volume :=
    (hFp.const_mul (2 : ℂ)).mono hFω_meas (.of_forall fun ξ ↦ by
      dsimp only [Fω]
      rw [norm_mul, norm_mul, Complex.norm_ofNat, mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (norm_gaussianWindow_le _) (norm_nonneg _))
  have hFω_supp : ∀ᵐ ξ ∂volume, B < |ξ| → Fω ξ = 0 :=
    hFsupp.mono fun ξ hξ hlt ↦ by simp [Fω, hξ hlt]
  have hFω_int : Integrable Fω volume := integrable_of_memLp_of_gt_zero hp hFω_p hFω_supp
  let Fωs : ℝ → ℂ := involuteReflect Fω
  have hFωs_p : MemLp Fωs p volume := memLp_involuteReflect hFω_p
  have hFωs_supp : ∀ᵐ ξ ∂volume, B < |ξ| → Fωs ξ = 0 := by
    have hneg : ∀ᵐ ξ ∂volume, B < |(-ξ)| → Fω (-ξ) = 0 :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hFω_supp
    filter_upwards [hneg] with ξ hξ hlt
    have habs : B < |(-ξ)| := by rwa [abs_neg]
    simp [Fωs, hξ habs]
  let Gω : ℝ → ℂ := Fω ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] Fωs
  have hGω_q : MemLp Gω q volume := by
    have hY : eLpNorm Gω q volume ≤
        ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ * eLpNorm Fω p volume * eLpNorm Fωs p volume :=
      eLpNorm_convolution_le_of_inv_add_inv_eq
        (μ := (volume : Measure ℝ)) (ContinuousLinearMap.mul ℂ ℂ) hp hp hpq
        hFω_p.aestronglyMeasurable hFωs_p.aestronglyMeasurable
    have hmeas : AEStronglyMeasurable Gω volume :=
      hFω_p.aestronglyMeasurable.convolution
        (ContinuousLinearMap.mul ℂ ℂ) hFωs_p.aestronglyMeasurable
    rw [MemLp]
    exact lt_of_le_of_lt hY
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hFω_p.eLpNorm_lt_top)
        hFωs_p.eLpNorm_lt_top)
  have hGω_supp : ∀ᵐ ξ ∂volume, 2 * B < |ξ| → Gω ξ = 0 := by
    refine .of_forall fun ξ hξ ↦ ?_
    dsimp only [Gω]
    rw [convolution_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hFω_supp,
      (Measure.measurePreserving_sub_left volume ξ).quasiMeasurePreserving.ae hFωs_supp] with
      η hη₁ hη₂
    by_cases h1 : B < |η|
    · simp [hη₁ h1]
    · push Not at h1
      have h2 : B < |ξ - η| := by
        have htri : |ξ| ≤ |η| + |ξ - η| := by
          calc |ξ| = |η + (ξ - η)| := by ring_nf
            _ ≤ |η| + |ξ - η| := abs_add_le _ _
        linarith
      simp [hη₂ h2]
  have hGω_int : Integrable Gω volume := integrable_of_memLp_of_gt_zero _hq hGω_q hGω_supp
  let g : ℝ → ℂ := fun x ↦ ((‖Gabor.gaborDist f x ω‖ ^ 2 : ℝ) : ℂ)
  have hg_eq : g = 𝓕 Gω := by
    ext x
    have hmod : ‖𝓕 Fω x‖ = ‖Gabor.gaborDist f x ω‖ := by
      rw [← gaborDist_eq_fourier_mul_gaussian hFf x ω, norm_mul]
      have hexp : 2 * Real.pi * Complex.I * (x : ℂ) * (ω : ℂ) =
          ((2 * Real.pi * x * ω : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hexp, Complex.norm_exp_ofReal_mul_I, one_mul]
    dsimp only [g, Gω, Fωs]
    rw [fourier_convolution_involuteReflect hFω_int x, hmod]
  have hg_top : MemLp g ⊤ volume := by
    rw [hg_eq]
    exact memLp_top_fourier_of_integrable hGω_int
  let u : TemperedDistribution ℝ ℂ :=
    𝓕 ((hGω_int.toL1 Gω : Lp ℂ 1 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ))
  have hu_pair : ∀ φ : 𝓢(ℝ, ℂ), u φ = ∫ ξ : ℝ, (𝓕 φ ξ) * Gω ξ := fun φ ↦ by
    dsimp only [u]
    rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (hGω_int.coeFn_toL1.mono fun ξ hξ ↦ ?_)
    dsimp only
    rw [hξ, smul_eq_mul]
  have hu_pw : IsPaleyWienerLp (2 * B) q u := ⟨Gω, hGω_q, hGω_supp, hu_pair⟩
  have hu_rep : ∀ x : ℝ, paleyWienerRep (2 * B) q u (x : ℂ) = g x := fun x ↦ by
    rw [paleyWienerRep_eq_integral _hq hGω_q hGω_supp hu_pair (x : ℂ), hg_eq, Real.fourier_eq,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae ?_
    filter_upwards [hGω_supp] with ξ hξ
    by_cases hmem : ξ ∈ Icc (-(2 * B)) (2 * B)
    · rw [Set.indicator_of_mem hmem, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
        RCLike.inner_apply, conj_trivial, mul_comm]
      congr 2
      push_cast
      ring
    · rw [Set.indicator_of_notMem hmem]
      have hlt : 2 * B < |ξ| := by
        by_cases hB : 0 ≤ 2 * B
        · rw [mem_Icc, ← abs_le] at hmem; exact lt_of_not_ge hmem
        · exact lt_of_lt_of_le (lt_of_not_ge hB) (abs_nonneg ξ)
      rw [hξ hlt, smul_zero]
  have hLp_eq : Lp.toTemperedDistribution (hg_top.toLp g) = u := by
    ext φ
    rw [Lp.toTemperedDistribution_apply, toTemperedDistribution_paleyWienerRep_eq _hq hu_pw φ]
    refine integral_congr_ae (hg_top.coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx, hu_rep x, smul_eq_mul]
  refine ⟨hg_top, ?_, ?_⟩
  · rw [hLp_eq]; exact hu_pw
  · intro x; rw [hLp_eq]; exact hu_rep x

/-- Sharp `p ≥ 2` counterpart of `lem:acha_masterlockI`: for `2 ≤ p`, `1 ≤ q`, `0 < B`, `ω ∈ ℝ`,
and `f ∈ PW_B^p`, the squared Gabor magnitude slice `x ↦ ((‖𝒢f(x, ω)‖^2 : ℝ) : ℂ)` belongs to
`PW_{2B}^q` for every `q ∈ [1, ∞]` (including `q = ∞`). -/
theorem normSq_gabor_mem_paleyWienerLp_of_two_le {p q : ℝ≥0∞} (hp : 2 ≤ p) (hq : 1 ≤ q)
    {B : ℝ} (hB : 0 < B) (ω : ℝ)
    {f : TemperedDistribution ℝ ℂ} (hf : IsPaleyWienerLp B p f) :
    ∃ (hTop : MemLp (fun x : ℝ ↦ ((‖Gabor.gaborDist f x ω‖ ^ 2 : ℝ) : ℂ)) ⊤ volume),
      IsPaleyWienerLp (2 * B) q (Lp.toTemperedDistribution (hTop.toLp _)) ∧
      ∀ x : ℝ,
        paleyWienerRep (2 * B) q (Lp.toTemperedDistribution (hTop.toLp _)) (x : ℂ) =
          ((‖Gabor.gaborDist f x ω‖ ^ 2 : ℝ) : ℂ) := by
  have hf2 : IsPaleyWienerLp B 2 f := hf.mono_exponent hB one_le_two hp
  have hpq2 : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 + (⊤ : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.inv_two_add_inv_two, ENNReal.inv_top, add_zero]
  obtain ⟨hTop, hu_top, hrep_top⟩ :=
    normSq_gabor_mem_paleyWienerLp one_le_two le_top hpq2 hB ω hf2
  have hu_q : IsPaleyWienerLp (2 * B) q (Lp.toTemperedDistribution (hTop.toLp _)) :=
    hu_top.mono_exponent (by positivity) hq le_top
  refine ⟨hTop, hu_q, fun x ↦ ?_⟩
  rw [paleyWienerRep_eq_of_isPaleyWienerLp hq le_top hu_q hu_top (x : ℂ), hrep_top x]

/-- Universal `PW_{2B}^1` consequence of `lem:acha_masterlockI` for all `1 ≤ p`: for every
`1 ≤ p`, `0 < B`, `ω ∈ ℝ`, and `f ∈ PW_B^p`, the squared Gabor magnitude slice
`x ↦ ((‖𝒢f(x, ω)‖^2 : ℝ) : ℂ)` belongs to `PW_{2B}^1`. -/
theorem normSq_gabor_mem_paleyWienerLp_one {p : ℝ≥0∞} (hp : 1 ≤ p) {B : ℝ} (hB : 0 < B)
    (ω : ℝ) {f : TemperedDistribution ℝ ℂ} (hf : IsPaleyWienerLp B p f) :
    ∃ (hTop : MemLp (fun x : ℝ ↦ ((‖Gabor.gaborDist f x ω‖ ^ 2 : ℝ) : ℂ)) ⊤ volume),
      IsPaleyWienerLp (2 * B) 1 (Lp.toTemperedDistribution (hTop.toLp _)) ∧
      ∀ x : ℝ,
        paleyWienerRep (2 * B) 1 (Lp.toTemperedDistribution (hTop.toLp _)) (x : ℂ) =
          ((‖Gabor.gaborDist f x ω‖ ^ 2 : ℝ) : ℂ) := by
  rcases le_or_gt p 2 with hp2 | hp2
  · let q : ℝ≥0∞ := (p⁻¹ + p⁻¹ - 1)⁻¹
    have hp_inv_le : p⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hp
    have htwo_inv : (2 : ℝ≥0∞)⁻¹ ≤ p⁻¹ := ENNReal.inv_le_inv.mpr hp2
    have hsum_ge : 1 ≤ p⁻¹ + p⁻¹ :=
      ENNReal.inv_two_add_inv_two.symm.trans_le (add_le_add htwo_inv htwo_inv)
    have hsum_le : p⁻¹ + p⁻¹ ≤ 2 :=
      (add_le_add hp_inv_le hp_inv_le).trans_eq one_add_one_eq_two
    have hsub_le : p⁻¹ + p⁻¹ - 1 ≤ 1 :=
      tsub_le_iff_left.mpr (by simpa [one_add_one_eq_two] using hsum_le)
    have hq1 : 1 ≤ q := ENNReal.one_le_inv.mpr hsub_le
    have hpq : p⁻¹ + p⁻¹ = 1 + q⁻¹ := by
      dsimp only [q]
      rw [inv_inv, add_tsub_cancel_of_le hsum_ge]
    obtain ⟨hTop, hu_q, hrep_q⟩ := normSq_gabor_mem_paleyWienerLp hp hq1 hpq hB ω hf
    have hu_1 : IsPaleyWienerLp (2 * B) 1 (Lp.toTemperedDistribution (hTop.toLp _)) :=
      hu_q.mono_exponent (by positivity) le_rfl hq1
    refine ⟨hTop, hu_1, fun x ↦ ?_⟩
    rw [paleyWienerRep_eq_of_isPaleyWienerLp le_rfl hq1 hu_1 hu_q (x : ℂ), hrep_q x]
  · exact normSq_gabor_mem_paleyWienerLp_of_two_le hp2.le le_rfl hB ω hf

/-- Counterexample for the Young-exponent condition `1 + q⁻¹ = 2 * p⁻¹` in `lem:acha_masterlockI`
(`arXiv:2112.10136v4`, lines 459–462) when `p > 2`: for every `p > 2` there exists no `q ∈ [1, ∞]`
satisfying `1 + q⁻¹ = p⁻¹ + p⁻¹`, and for `B = 1`, `p = ⊤`, `ω = 0`, there is a nonzero
`f ∈ PW_1^⊤` whose squared Gabor magnitude slice lies in `PW_2^⊤` despite no such `q` existing. -/
theorem counterexample_wellershoff_lemma_2_4 :
    (∀ p : ℝ≥0∞, 2 < p → ¬ ∃ q : ℝ≥0∞, 1 ≤ q ∧ 1 + q⁻¹ = p⁻¹ + p⁻¹) ∧
      ∃ f : TemperedDistribution ℝ ℂ, f ≠ 0 ∧ IsPaleyWienerLp 1 ⊤ f ∧
        (¬ ∃ q : ℝ≥0∞, 1 ≤ q ∧ 1 + q⁻¹ = (⊤ : ℝ≥0∞)⁻¹ + (⊤ : ℝ≥0∞)⁻¹) ∧
        ∃ hTop : MemLp (fun x : ℝ ↦ ((‖Gabor.gaborDist f x 0‖ ^ 2 : ℝ) : ℂ)) ⊤ volume,
          IsPaleyWienerLp (2 * 1) ⊤ (Lp.toTemperedDistribution (hTop.toLp _)) := by
  have hno_q : ∀ p : ℝ≥0∞, 2 < p → ¬ ∃ q : ℝ≥0∞, 1 ≤ q ∧ 1 + q⁻¹ = p⁻¹ + p⁻¹ := by
    rintro p hp ⟨q, _, hq⟩
    have hinv_lt : p⁻¹ < (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_strictAnti hp
    have hsum_lt : p⁻¹ + p⁻¹ < (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ :=
      ENNReal.add_lt_add hinv_lt hinv_lt
    rw [ENNReal.inv_two_add_inv_two, ← hq] at hsum_lt
    exact not_le_of_gt hsum_lt le_self_add
  obtain ⟨f, hf_ne, hf_pw⟩ :=
    exists_nonzero_isPaleyWienerLp zero_lt_one (le_top : (1 : ℝ≥0∞) ≤ ⊤)
  obtain ⟨hTop, hpw_top, _⟩ :=
    normSq_gabor_mem_paleyWienerLp_of_two_le (le_top : (2 : ℝ≥0∞) ≤ ⊤) le_top zero_lt_one 0 hf_pw
  exact ⟨hno_q, f, hf_ne, hf_pw, hno_q ⊤ (by norm_num), hTop, hpw_top⟩

/-! ### 5. Uniform Discreteness Equivalence -/

/-- Equivalence between `Metric.IsUniformlyDiscrete` (non-strict separation `δ ≤ dist x y`)
and the strict separation formulation (`∃ ε > 0, ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → ε < dist x y`). -/
theorem isUniformlyDiscrete_iff_strict {X : Type*} [PseudoMetricSpace X] (Λ : Set X) :
    Metric.IsUniformlyDiscrete Λ ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → ε < dist x y := by
  rw [Metric.isUniformlyDiscrete_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨δ, hδ, h⟩
    exact ⟨δ / 2, half_pos hδ,
      fun x hx y hy hxy ↦ lt_of_lt_of_le (half_lt_self hδ) (h x hx y hy hxy)⟩
  · rintro ⟨ε, hε, h⟩
    exact ⟨ε, hε, fun x hx y hy hxy ↦ (h x hx y hy hxy).le⟩

/-- Real-line specialization of `isUniformlyDiscrete_iff_strict` matching the strict separation
condition `|x - y| > ε` for uniformly discrete subsets `X ⊆ ℝ`. -/
theorem isUniformlyDiscrete_real_iff_strict (X : Set ℝ) :
    Metric.IsUniformlyDiscrete X ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ε < |x - y| := by
  simpa only [Real.dist_eq] using isUniformlyDiscrete_iff_strict X

end Papers.arxiv_2112_10136
