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

public import Papers.arxiv_2112_10136.MainResults

import Mathlib.Analysis.PSeries

/-!
# Sampled Gabor Phase Retrieval: Rotated Frames and Rectangular Lattices (`arXiv:2112.10136v4`)

Formalization of Theorem 3.2 (`thm:generalised_main_thm`, Section 3) and Theorem 1.1
(`thm:simplemaintheorem`, Section 1), together with joint non-vacuity and critical-density
sharpness witnesses, for:
- Matthias Wellershoff, *Injectivity of sampled Gabor phase retrieval in spaces with general
  integrability conditions*, J. Math. Anal. Appl. 530 (2024), 127692, `arXiv:2112.10136v4`
  (source distributed under CC BY 4.0).

## Main declarations

- `Papers.«arxiv-2112.10136».generalised_main_theorem`,
  `Papers.«arxiv-2112.10136».generalised_main_theorem_rot`,
  `Papers.«arxiv-2112.10136».generalised_main_theorem_phaseRetrievalOp`: Theorem 3.2
  (`thm:generalised_main_thm`), extension of sampled Gabor phase retrieval to fractional Fourier
  transform spaces $\mathcal{F}_\theta L^p([-B, B])$ on rotated sampling sets
  $R_{-\theta}(\Omega \times X)$ (and $R_\theta(\Omega \times X)$ for
  $\mathcal{F}_{-\theta} L^p([-B, B])$).
- `Papers.«arxiv-2112.10136».simple_main_theorem`,
  `Papers.«arxiv-2112.10136».simple_main_theorem_lp`,
  `Papers.«arxiv-2112.10136».simple_main_theorem_lp_stft`,
  `Papers.«arxiv-2112.10136».simple_main_theorem_phaseRetrievalOp`: Theorem 1.1
  (`thm:simplemaintheorem`), uniqueness up to global phase in $L^p([-B, B])$ ($1 \le p \le \infty$)
  from Gabor magnitudes on the rectangular half-lattice $\mathbb{N} \times b\mathbb{Z}$ with
  $0 < b < (4B)^{-1}$.
- `Papers.«arxiv-2112.10136».nonvacuity_main_theorem`,
  `Papers.«arxiv-2112.10136».nonvacuity_generalised_main_theorem`,
  `Papers.«arxiv-2112.10136».nonvacuity_simple_main_theorem`,
  `Papers.«arxiv-2112.10136».counterexample_subcritical_lattice`,
  `Papers.«arxiv-2112.10136».counterexample_wellershoff_theorem_3_2`: non-vacuity,
  Nyquist-threshold sharpness, and printed Theorem 3.2 counterexample witnesses.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal FourierTransform SchwartzMap

namespace Papers.arxiv_2112_10136

section Helpers

private lemma integrable_of_memLp_of_gt_zero'' {B : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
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

private lemma isPaleyWienerUniquenessSet_neg {B : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {X : Set ℝ} (hX : IsPaleyWienerUniquenessSet B p X) :
    IsPaleyWienerUniquenessSet B p (Neg.neg '' X) := by
  intro h hh hzero
  obtain ⟨H, hHp, hHsupp, hHh⟩ := hh
  let H_neg : ℝ → ℂ := fun ξ ↦ H (-ξ)
  have hHp_neg : MemLp H_neg p volume :=
    hHp.comp_measurePreserving (Measure.measurePreserving_neg volume)
  have hHsupp_neg : ∀ᵐ ξ ∂volume, B < |ξ| → H_neg ξ = 0 := by
    have h1 := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hHsupp
    filter_upwards [h1] with ξ hξ hlt
    have habs : B < |(-ξ)| := by rwa [abs_neg]
    exact hξ habs
  have hH1_neg : Integrable H_neg volume :=
    integrable_of_memLp_of_gt_zero'' hp hHp_neg hHsupp_neg
  let h_neg : TemperedDistribution ℝ ℂ :=
    𝓕 ((hH1_neg.toL1 H_neg : Lp ℂ 1 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ))
  have hh_neg_pair : ∀ φ : 𝓢(ℝ, ℂ), h_neg φ = ∫ ξ : ℝ, (𝓕 φ ξ) * H_neg ξ := fun φ ↦ by
    dsimp only [h_neg]
    rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (hH1_neg.coeFn_toL1.mono fun ξ hξ ↦ ?_)
    dsimp only
    rw [hξ, smul_eq_mul]
  have hh_neg_pw : IsPaleyWienerLp B p h_neg := ⟨H_neg, hHp_neg, hHsupp_neg, hh_neg_pair⟩
  have hrep_neg : ∀ x : ℝ,
      paleyWienerRep B p h_neg (x : ℂ) = paleyWienerRep B p h ((-x : ℝ) : ℂ) := fun x ↦ by
    rw [paleyWienerRep_eq_integral hp hHp_neg hHsupp_neg hh_neg_pair (x : ℂ),
      paleyWienerRep_eq_integral hp hHp hHsupp hHh ((-x : ℝ) : ℂ),
      ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
    have hsub : ∫ ξ : ℝ, (Icc (-B) B).indicator
        (fun ξ : ℝ ↦ H (-ξ) * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))) ξ =
        ∫ u : ℝ, (Icc (-B) B).indicator
        (fun ξ : ℝ ↦ H (-ξ) * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))) (-u) :=
      ((Measure.measurePreserving_neg volume).integral_comp
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        ((Icc (-B) B).indicator
          (fun ξ : ℝ ↦ H (-ξ) * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))))).symm
    dsimp only [H_neg]
    rw [hsub]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    by_cases hmem : u ∈ Icc (-B) B
    · have hmem' : -u ∈ Icc (-B) B := ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
      rw [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem, neg_neg]
      congr 2
      push_cast
      ring
    · have hmem' : -u ∉ Icc (-B) B := fun hm ↦ hmem ⟨by linarith [hm.2], by linarith [hm.1]⟩
      rw [Set.indicator_of_notMem hmem', Set.indicator_of_notMem hmem]
  have hh_neg_zero : h_neg = 0 :=
    hX h_neg hh_neg_pw fun x hx ↦ (hrep_neg x).trans (hzero (-x) ⟨x, hx, rfl⟩)
  refine (paleyWienerRep_eq_zero_iff hp ⟨H, hHp, hHsupp, hHh⟩).mpr fun y ↦ ?_
  have hy : paleyWienerRep B p h_neg ((-y : ℝ) : ℂ) = 0 := by
    rw [hh_neg_zero,
      paleyWienerRep_eq_integral hp MemLp.zero (.of_forall fun _ _ ↦ rfl)
        (fun φ ↦ by simp) ((-y : ℝ) : ℂ)]
    simp
  have hrep_y := hrep_neg (-y)
  rw [neg_neg] at hrep_y
  exact hrep_y.symm.trans hy

private lemma fourierInv_mem_isPaleyWienerLp_of_fourier {B : ℝ} {p : ℝ≥0∞}
    {u : TemperedDistribution ℝ ℂ} (hu : IsPaleyWienerLp B p (𝓕 u)) :
    IsPaleyWienerLp B p (𝓕⁻ u) := by
  obtain ⟨F, hFp, hFsupp, hFu⟩ := hu
  refine ⟨fun ξ ↦ F (-ξ),
    hFp.comp_measurePreserving (Measure.measurePreserving_neg volume), ?_, fun φ ↦ ?_⟩
  · have h1 := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hFsupp
    filter_upwards [h1] with ξ hξ hlt
    have habs : B < |(-ξ)| := by rwa [abs_neg]
    exact hξ habs
  · have hinv_eq : ∀ ξ : ℝ, (𝓕⁻ φ : 𝓢(ℝ, ℂ)) ξ = (𝓕 φ) (-ξ) := fun ξ ↦ by
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
      rfl
    have h1 : (𝓕⁻ u) φ = (𝓕 u) (𝓕⁻ (𝓕⁻ φ)) := by
      rw [TemperedDistribution.fourierInv_apply, TemperedDistribution.fourier_apply,
        FourierTransform.fourier_fourierInv_eq]
    rw [h1, hFu (𝓕⁻ (𝓕⁻ φ)), FourierTransform.fourier_fourierInv_eq]
    simp_rw [hinv_eq]
    have hsub : ∫ ξ : ℝ, (𝓕 φ) (-ξ) * F ξ = ∫ η : ℝ, (𝓕 φ) (-(-η)) * F (-η) :=
      ((Measure.measurePreserving_neg volume).integral_comp
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun ξ : ℝ ↦ (𝓕 φ) (-ξ) * F ξ)).symm
    rw [hsub]
    refine integral_congr_ae (.of_forall fun η ↦ ?_)
    dsimp only
    rw [neg_neg]

private lemma not_summable_natCast_inv_sub :
    ¬ Summable (fun ω : {ω : ℝ // ω ∈ (Set.range fun n : ℕ ↦ (n : ℝ)) ∧ ω ≠ 0} ↦
      |ω.1|⁻¹) := by
  intro hsum
  let ψ : ℕ → {ω : ℝ // ω ∈ (Set.range fun n : ℕ ↦ (n : ℝ)) ∧ ω ≠ 0} := fun n ↦
    ⟨((n + 1 : ℕ) : ℝ), ⟨n + 1, rfl⟩, by positivity⟩
  have hψ_inj : Function.Injective ψ := fun m n hmn ↦
    Nat.succ.inj (Nat.cast_injective (congrArg Subtype.val hmn))
  have hsum1 : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ))⁻¹) := by
    refine (hsum.comp_injective hψ_inj).congr fun n ↦ ?_
    dsimp only [Function.comp_apply, ψ]
    rw [abs_of_pos (by positivity)]
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hsum1)

end Helpers

section MainTheorems

/-- **Theorem 3.2 (`thm:generalised_main_thm`)**: for `1 ≤ p`, `B > 0`, `θ ∈ ℝ`, any uniqueness set
`X ⊆ ℝ` for `PW_{2B}^1`, and any countable set `Ω ⊆ ℝ` with `∑_{ω ∈ Ω \ {0}} |ω|⁻¹ = ∞`,
two distributions `f, g ∈ 𝓕_θ L^p([-B, B])` agree up to global phase if and only if
`‖𝒢f(u)‖ = ‖𝒢g(u)‖` for all `u ∈ R_{-θ}(Ω × X)`. -/
theorem generalised_main_theorem {p : ℝ≥0∞} (hp : 1 ≤ p) {B : ℝ} (hB : 0 < B) (θ : ℝ)
    {X : Set ℝ} (hX : IsPaleyWienerUniquenessSet (2 * B) 1 X)
    {Ω : Set ℝ} (hΩ : Ω.Countable)
    (hΩ_div : ¬ Summable (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ 0} ↦ |ω.1|⁻¹))
    {f g : TemperedDistribution ℝ ℂ}
    (hf : InFrftLpSpace θ B p f) (hg : InFrftLpSpace θ B p g) :
    PhaseEquiv f g ↔
      ∀ u ∈ Gabor.planarRotation (-θ) '' (Ω ×ˢ X),
        ‖Gabor.gaborDist f u.1 u.2‖ = ‖Gabor.gaborDist g u.1 u.2‖ := by
  refine ⟨fun h u _ ↦ norm_gaborDist_eq_of_phaseEquiv h u.1 u.2, fun hmag ↦ ?_⟩
  rw [inFrftLpSpace_iff_isPaleyWienerLp_fourier_fractionalFourier hp] at hf hg
  let f' : TemperedDistribution ℝ ℂ := 𝓕⁻ (Gabor.fractionalFourierDist (-θ) f)
  let g' : TemperedDistribution ℝ ℂ := 𝓕⁻ (Gabor.fractionalFourierDist (-θ) g)
  have hf' : IsPaleyWienerLp B p f' := fourierInv_mem_isPaleyWienerLp_of_fourier hf
  have hg' : IsPaleyWienerLp B p g' := fourierInv_mem_isPaleyWienerLp_of_fourier hg
  have hX_neg : IsPaleyWienerUniquenessSet (2 * B) 1 (Neg.neg '' X) :=
    isPaleyWienerUniquenessSet_neg le_rfl hX
  have hmag' : ∀ y ∈ Neg.neg '' X, ∀ ω ∈ Ω,
      ‖Gabor.gaborDist f' y ω‖ = ‖Gabor.gaborDist g' y ω‖ := by
    rintro _ ⟨x, hx, rfl⟩ ω hω
    have hnorm_fn : ∀ h : TemperedDistribution ℝ ℂ,
        ‖Gabor.gaborDist (𝓕⁻ (Gabor.fractionalFourierDist (-θ) h)) (-x) ω‖ =
          ‖Gabor.gaborDist h (Gabor.planarRotation (-θ) (ω, x)).1
            (Gabor.planarRotation (-θ) (ω, x)).2‖ := by
      intro h
      rw [← Gabor.fractionalFourierDist_neg_pi_div_two_eq_fourierInv,
        norm_gabor_fractionalFourier]
      have hrot1 : Gabor.planarRotation (-(Real.pi / 2)) (-x, ω) = (ω, x) := by
        ext <;> simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
      rw [hrot1]
      have hh_eq : h = Gabor.fractionalFourierDist θ (Gabor.fractionalFourierDist (-θ) h) :=
        (Gabor.fractionalFourierDist_comp_neg θ h).symm
      conv_rhs => rw [hh_eq, norm_gabor_fractionalFourier, Gabor.planarRotation_comp_neg]
    dsimp only [f', g']
    rw [hnorm_fn f, hnorm_fn g]
    exact hmag (Gabor.planarRotation (-θ) (ω, x)) ⟨(ω, x), Set.mk_mem_prod hω hx, rfl⟩
  obtain ⟨α, hα⟩ := (main_theorem_of_uniquenessSet hp hB hX_neg hΩ hΩ_div hf' hg').mpr hmag'
  refine ⟨α, ?_⟩
  have hfour : 𝓕 f' = Complex.exp (Complex.I * (α : ℂ)) • 𝓕 g' := by
    rw [hα]
    ext φ
    simp [TemperedDistribution.fourier_apply, smul_eq_mul]
  dsimp only [f', g'] at hfour
  rw [FourierTransform.fourier_fourierInv_eq, FourierTransform.fourier_fourierInv_eq] at hfour
  calc f = Gabor.fractionalFourierDist θ (Gabor.fractionalFourierDist (-θ) f) :=
        (Gabor.fractionalFourierDist_comp_neg θ f).symm
    _ = Gabor.fractionalFourierDist θ
          (Complex.exp (Complex.I * (α : ℂ)) • Gabor.fractionalFourierDist (-θ) g) := by
        rw [hfour]
    _ = Complex.exp (Complex.I * (α : ℂ)) •
          Gabor.fractionalFourierDist θ (Gabor.fractionalFourierDist (-θ) g) := map_smul _ _ _
    _ = Complex.exp (Complex.I * (α : ℂ)) • g := by
        rw [Gabor.fractionalFourierDist_comp_neg]

/-- Rotated-lattice corollary of Theorem 3.2 (`thm:generalised_main_thm`): for
`f, g ∈ 𝓕_{-θ} L^p([-B, B])`, global phase equivalence holds if and only if
`‖𝒢f(u)‖ = ‖𝒢g(u)‖` on `R_θ(Ω × X)`. -/
theorem generalised_main_theorem_rot {p : ℝ≥0∞} (hp : 1 ≤ p) {B : ℝ} (hB : 0 < B) (θ : ℝ)
    {X : Set ℝ} (hX : IsPaleyWienerUniquenessSet (2 * B) 1 X)
    {Ω : Set ℝ} (hΩ : Ω.Countable)
    (hΩ_div : ¬ Summable (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ 0} ↦ |ω.1|⁻¹))
    {f g : TemperedDistribution ℝ ℂ}
    (hf : InFrftLpSpace (-θ) B p f) (hg : InFrftLpSpace (-θ) B p g) :
    PhaseEquiv f g ↔
      ∀ u ∈ Gabor.planarRotation θ '' (Ω ×ˢ X),
        ‖Gabor.gaborDist f u.1 u.2‖ = ‖Gabor.gaborDist g u.1 u.2‖ := by
  have h := generalised_main_theorem hp hB (-θ) hX hΩ hΩ_div hf hg
  rwa [neg_neg] at h

/-- Operator injectivity formulation of Theorem 3.2 (`thm:generalised_main_thm`). -/
theorem generalised_main_theorem_phaseRetrievalOp {p : ℝ≥0∞} (hp : 1 ≤ p) {B : ℝ} (hB : 0 < B)
    (θ : ℝ) {X : Set ℝ} (hX : IsPaleyWienerUniquenessSet (2 * B) 1 X)
    {Ω : Set ℝ} (hΩ : Ω.Countable)
    (hΩ_div : ¬ Summable (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ 0} ↦ |ω.1|⁻¹)) :
    Set.InjOn (phaseRetrievalOp (Gabor.planarRotation (-θ) '' (Ω ×ˢ X)))
      (Quotient.mk phaseSetoid '' {f : TemperedDistribution ℝ ℂ | InFrftLpSpace θ B p f}) := by
  rw [injective_phaseRetrievalOp_on_iff]
  intro f hf g hg hmag
  exact (generalised_main_theorem hp hB θ hX hΩ hΩ_div hf hg).mpr hmag

/-- **Theorem 1.1 (`thm:simplemaintheorem`, distributional form)**: let `1 ≤ p`, `B > 0`, and
`0 < b < (4 * B)⁻¹`. For any two distributions `f, g ∈ 𝓕_0 L^p([-B, B])` (that is,
`L^p([-B, B])`), `PhaseEquiv f g` holds if and only if
`‖𝒢f(n, k b)‖ = ‖𝒢g(n, k b)‖` for all `(n, k) ∈ ℕ × ℤ`. -/
theorem simple_main_theorem {p : ℝ≥0∞} (hp : 1 ≤ p) {B b : ℝ} (hB : 0 < B)
    (hb0 : 0 < b) (hb : b < (4 * B)⁻¹)
    {f g : TemperedDistribution ℝ ℂ}
    (hf : InFrftLpSpace 0 B p f) (hg : InFrftLpSpace 0 B p g) :
    PhaseEquiv f g ↔
      ∀ (n : ℕ) (k : ℤ),
        ‖Gabor.gaborDist f (n : ℝ) ((k : ℝ) * b)‖ =
          ‖Gabor.gaborDist g (n : ℝ) ((k : ℝ) * b)‖ := by
  let X_lat : Set ℝ := Set.range fun k : ℤ ↦ (k : ℝ) * b
  let Ω_nat : Set ℝ := Set.range fun n : ℕ ↦ (n : ℝ)
  have hb' : b < (2 * (2 * B))⁻¹ := by
    have h4 : 2 * (2 * B) = 4 * B := by ring
    rwa [h4]
  have hX_lat : IsPaleyWienerUniquenessSet (2 * B) 1 X_lat :=
    Real.isPaleyWienerUniquenessSet_int_mul (by positivity) le_rfl hb0 hb'
  have hΩ_nat : Ω_nat.Countable := Set.countable_range _
  have hΩ_nat_div : ¬ Summable (fun ω : {ω : ℝ // ω ∈ Ω_nat ∧ ω ≠ 0} ↦ |ω.1|⁻¹) :=
    not_summable_natCast_inv_sub
  have hrot0 : Gabor.planarRotation (-0) '' (Ω_nat ×ˢ X_lat) = Ω_nat ×ˢ X_lat := by
    ext u
    simp only [neg_zero, Gabor.planarRotation_zero, Set.image_id']
  have hgen := generalised_main_theorem hp hB 0 hX_lat hΩ_nat hΩ_nat_div hf hg
  rw [hrot0] at hgen
  refine hgen.trans ⟨fun h n k ↦ h ((n : ℝ), (k : ℝ) * b) ⟨⟨n, rfl⟩, ⟨k, rfl⟩⟩, ?_⟩
  rintro h ⟨x, y⟩ ⟨⟨n, rfl⟩, ⟨k, rfl⟩⟩
  exact h n k

/-- **Theorem 1.1 (`thm:simplemaintheorem`, `L^p([-B, B])` function form)**: for `1 ≤ p`,
`B > 0`, `0 < b < (4 * B)⁻¹`, and functions `F, G ∈ L^p(ℝ, ℂ)` vanishing a.e. outside
`[-B, B]`, their associated tempered distributions agree up to a global unimodular phase factor
if and only if `‖𝒢(Lp.toTemperedDistribution (hFp.toLp F))(n, k b)‖ =
‖𝒢(Lp.toTemperedDistribution (hGp.toLp G))(n, k b)‖` for all `(n, k) ∈ ℕ × ℤ`. -/
theorem simple_main_theorem_lp {p : ℝ≥0∞} (hp : 1 ≤ p) {B b : ℝ} (hB : 0 < B)
    (hb0 : 0 < b) (hb : b < (4 * B)⁻¹)
    {F G : ℝ → ℂ} (hFp : MemLp F p volume) (hFsupp : ∀ᵐ ξ ∂volume, B < |ξ| → F ξ = 0)
    (hGp : MemLp G p volume) (hGsupp : ∀ᵐ ξ ∂volume, B < |ξ| → G ξ = 0) :
    have : Fact (1 ≤ p) := ⟨hp⟩
    PhaseEquiv (Lp.toTemperedDistribution (hFp.toLp F))
      (Lp.toTemperedDistribution (hGp.toLp G)) ↔
      ∀ (n : ℕ) (k : ℤ),
        ‖Gabor.gaborDist (Lp.toTemperedDistribution (hFp.toLp F)) (n : ℝ) ((k : ℝ) * b)‖ =
          ‖Gabor.gaborDist (Lp.toTemperedDistribution (hGp.toLp G)) (n : ℝ) ((k : ℝ) * b)‖ := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hmk : ∀ {H : ℝ → ℂ} (hHp : MemLp H p volume) (hHsupp : ∀ᵐ ξ ∂volume, B < |ξ| → H ξ = 0),
      InFrftLpSpace 0 B p (Lp.toTemperedDistribution (hHp.toLp H)) := by
    intro H hHp hHsupp
    let u := Lp.toTemperedDistribution (hHp.toLp H)
    refine ⟨H, hHp, hHsupp, u, fun φ ↦ ?_, ?_⟩
    · dsimp only [u]
      rw [Lp.toTemperedDistribution_apply]
      refine integral_congr_ae (hHp.coeFn_toLp.mono fun ξ hξ ↦ ?_)
      dsimp only
      rw [hξ, smul_eq_mul]
    · ext φ
      rw [Gabor.fractionalFourierDist_apply]
      congr 1
      exact (by simpa using Gabor.fractionalFourierSchwartz_two_mul_pi 0 φ :
        Gabor.fractionalFourierSchwartz 0 φ = φ).symm
  exact simple_main_theorem hp hB hb0 hb (hmk hFp hFsupp) (hmk hGp hGsupp)

/-- **Theorem 1.1 (`thm:simplemaintheorem`, `L^p` / `stftFun` form)**: for `1 ≤ p`, `B > 0`,
`0 < b < (4 * B)⁻¹`, and functions `F, G ∈ L^p(ℝ, ℂ)` vanishing a.e. outside `[-B, B]`,
`hFp.toLp F` and `hGp.toLp G` agree up to a global unimodular phase factor in `L^p(ℝ, ℂ)`
(`Gabor.LpPhaseEquiv`) if and only if `‖Gabor.stftFun Gabor.gaussianWindow F n (k * b)‖ =
‖Gabor.stftFun Gabor.gaussianWindow G n (k * b)‖` for all `(n, k) ∈ ℕ × ℤ`. -/
theorem simple_main_theorem_lp_stft {p : ℝ≥0∞} (hp : 1 ≤ p) {B b : ℝ} (hB : 0 < B)
    (hb0 : 0 < b) (hb : b < (4 * B)⁻¹)
    {F G : ℝ → ℂ} (hFp : MemLp F p volume) (hFsupp : ∀ᵐ ξ ∂volume, B < |ξ| → F ξ = 0)
    (hGp : MemLp G p volume) (hGsupp : ∀ᵐ ξ ∂volume, B < |ξ| → G ξ = 0) :
    Gabor.LpPhaseEquiv (hFp.toLp F) (hGp.toLp G) ↔
      ∀ (n : ℕ) (k : ℤ),
        ‖Gabor.stftFun Gabor.gaussianWindow F (n : ℝ) ((k : ℝ) * b)‖ =
          ‖Gabor.stftFun Gabor.gaussianWindow G (n : ℝ) ((k : ℝ) * b)‖ := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hphase_iff :
      Gabor.LpPhaseEquiv (hFp.toLp F) (hGp.toLp G) ↔
        PhaseEquiv (Lp.toTemperedDistribution (hFp.toLp F))
          (Lp.toTemperedDistribution (hGp.toLp G)) := by
    rw [Gabor.lpPhaseEquiv_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨α, hα⟩
      refine ⟨α, ?_⟩
      rw [hα, Lp.toTemperedDistribution_smul]
    · rintro ⟨α, hα⟩
      refine ⟨α, ?_⟩
      let u : Lp ℂ p (volume : Measure ℝ) :=
        hFp.toLp F - Complex.exp (Complex.I * (α : ℂ)) • hGp.toLp G
      have hu0 : (u : 𝓢'(ℝ, ℂ)) = 0 := by
        dsimp only [u]
        rw [Lp.toTemperedDistribution_sub, Lp.toTemperedDistribution_smul]
        exact sub_eq_zero.mpr hα
      have huae : (u : ℝ → ℂ) =ᵐ[volume] 0 :=
        Lp.ae_eq_of_toTemperedDistribution_apply_eq u
          (integrable_zero ℝ ℂ volume).locallyIntegrable fun φ ↦ by
            rw [hu0]
            simp
      have hu_lp : u = 0 := Lp.ext (huae.trans (Lp.coeFn_zero ℂ p volume).symm)
      exact sub_eq_zero.mp hu_lp
  have hstft_eq :
      ∀ {H : ℝ → ℂ} (hHp : MemLp H p volume) (x ω : ℝ),
        Gabor.gaborDist (Lp.toTemperedDistribution (hHp.toLp H)) x ω =
          Gabor.stftFun Gabor.gaussianWindow H x ω := by
    intro H hHp x ω
    rw [Gabor.gaborDist_lpToTemperedDistribution_eq_stftFun, Gabor.stftFun_apply,
      Gabor.stftFun_apply]
    refine integral_congr_ae (hHp.coeFn_toLp.mono fun t ht ↦ ?_)
    dsimp only
    rw [ht]
  have hmain := simple_main_theorem_lp hp hB hb0 hb hFp hFsupp hGp hGsupp
  dsimp only at hmain
  refine hphase_iff.trans (hmain.trans ?_)
  constructor
  · intro h n k
    rw [← hstft_eq hFp (n : ℝ) ((k : ℝ) * b), ← hstft_eq hGp (n : ℝ) ((k : ℝ) * b)]
    exact h n k
  · intro h n k
    rw [hstft_eq hFp (n : ℝ) ((k : ℝ) * b), hstft_eq hGp (n : ℝ) ((k : ℝ) * b)]
    exact h n k

/-- Operator injectivity formulation of Theorem 1.1 (`thm:simplemaintheorem`): for `1 ≤ p`,
`B > 0`, and `0 < b < (4 * B)⁻¹`, the sampled Gabor phase retrieval operator
`phaseRetrievalOp ((Set.range fun n : ℕ ↦ (n : ℝ)) ×ˢ Set.range fun k : ℤ ↦ (k : ℝ) * b)`
is injective on `(𝓕_0 L^p([-B, B])) / ~`. -/
theorem simple_main_theorem_phaseRetrievalOp {p : ℝ≥0∞} (hp : 1 ≤ p) {B b : ℝ} (hB : 0 < B)
    (hb0 : 0 < b) (hb : b < (4 * B)⁻¹) :
    Set.InjOn
      (phaseRetrievalOp
        ((Set.range fun n : ℕ ↦ (n : ℝ)) ×ˢ (Set.range fun k : ℤ ↦ (k : ℝ) * b)))
      (Quotient.mk phaseSetoid '' {f : TemperedDistribution ℝ ℂ | InFrftLpSpace 0 B p f}) := by
  rw [injective_phaseRetrievalOp_on_iff]
  intro f hf g hg hmag
  refine (simple_main_theorem hp hB hb0 hb hf hg).mpr fun n k ↦ ?_
  exact hmag ((n : ℝ), (k : ℝ) * b) (Set.mk_mem_prod ⟨n, rfl⟩ ⟨k, rfl⟩)

/-! ### Non-Vacuity and Subcritical-Lattice Sharpness Witnesses -/

/-- Joint non-vacuity witness for `main_theorem`: for `B = 1`, `p = 2`,
`X = (1 / 5) • ℤ`, and `Ω = ℕ`, all hypotheses of `main_theorem` hold simultaneously and there
exist `f, g ∈ PW_1^2` that are not `PhaseEquiv` and have distinct Gabor magnitudes on `X × Ω`. -/
theorem nonvacuity_main_theorem :
    let B : ℝ := 1
    let X : Set ℝ := Set.range fun k : ℤ ↦ (1 / 5 : ℝ) * (k : ℝ)
    let Ω : Set ℝ := Set.range fun n : ℕ ↦ (n : ℝ)
    0 < B ∧ Metric.IsUniformlyDiscrete X ∧ 4 * B < Real.lowerUniformDensity X ∧
      Ω.Countable ∧ ¬ Summable (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ 0} ↦ |ω.1|⁻¹) ∧
      ∃ f g : TemperedDistribution ℝ ℂ,
        IsPaleyWienerLp B 2 f ∧ IsPaleyWienerLp B 2 g ∧
        ¬ PhaseEquiv f g ∧
        ∃ x ∈ X, ∃ ω ∈ Ω, ‖Gabor.gaborDist f x ω‖ ≠ ‖Gabor.gaborDist g x ω‖ := by
  intro B X Ω
  have hB : 0 < B := zero_lt_one
  have hX_ud : Metric.IsUniformlyDiscrete X := by
    refine ⟨1 / 10, by norm_num, ?_⟩
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
    have hmn : m ≠ n := fun h ↦ hne (congrArg (fun k : ℤ ↦ (1 / 5 : ℝ) * (k : ℝ)) h)
    have habs1 : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
      have : (1 : ℤ) ≤ |m - n| := Int.one_le_abs (sub_ne_zero.mpr hmn)
      exact_mod_cast this
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)]
    nlinarith
  have hD : 4 * B < Real.lowerUniformDensity X := by
    have h1 := Real.lowerUniformDensity_int_mul (by norm_num : (0 : ℝ) < 1 / 5)
    change Real.lowerUniformDensity X = (1 / 5 : ℝ)⁻¹ at h1
    rw [h1]
    norm_num [B]
  have hΩ : Ω.Countable := Set.countable_range _
  have hΩ_div : ¬ Summable (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ 0} ↦ |ω.1|⁻¹) :=
    not_summable_natCast_inv_sub
  obtain ⟨g, hg_ne, hg_pw⟩ := exists_nonzero_isPaleyWienerLp hB (one_le_two : (1 : ℝ≥0∞) ≤ 2)
  have hf_pw : IsPaleyWienerLp B 2 (0 : TemperedDistribution ℝ ℂ) :=
    ⟨0, MemLp.zero, .of_forall fun _ _ ↦ rfl, fun φ ↦ by simp⟩
  have hnot_pe : ¬ PhaseEquiv (0 : TemperedDistribution ℝ ℂ) g := by
    rintro ⟨α, hα⟩
    have hunit : Complex.exp (Complex.I * (α : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hg0 : g = 0 := by
      have h1 := congrArg (fun h : TemperedDistribution ℝ ℂ ↦
        (Complex.exp (Complex.I * (α : ℂ)))⁻¹ • h) hα
      rw [smul_smul, inv_mul_cancel₀ hunit, one_smul] at h1
      rw [← h1]
      ext φ
      simp
    exact hg_ne hg0
  have hdiff_mag : ∃ x ∈ X, ∃ ω ∈ Ω,
      ‖Gabor.gaborDist (0 : TemperedDistribution ℝ ℂ) x ω‖ ≠ ‖Gabor.gaborDist g x ω‖ := by
    by_contra hall
    push Not at hall
    have hpe := (main_theorem (one_le_two : (1 : ℝ≥0∞) ≤ 2) hB hX_ud hD hΩ hΩ_div hf_pw hg_pw).mpr
      hall
    exact hnot_pe hpe
  exact ⟨hB, hX_ud, hD, hΩ, hΩ_div, 0, g, hf_pw, hg_pw, hnot_pe, hdiff_mag⟩

/-- Critical/subcritical Nyquist threshold witness: for every `B > 0` and every lattice spacing
`b ≥ (2 * B)⁻¹`, the lattice `b • ℤ` fails the Beurling sampling bound for `PW_B^1`. -/
theorem counterexample_subcritical_lattice {B b : ℝ} (hB : 0 < B) (hb : (2 * B)⁻¹ ≤ b) :
    ¬ IsPaleyWienerSamplingSet B (Set.range fun k : ℤ ↦ (k : ℝ) * b) :=
  Real.not_isPaleyWienerSamplingSet_int_mul_of_ge hB hb

private lemma exists_mem_of_ae_eq_zero_of_measure_ne_zero {u : ℝ → ℂ} (hu : u =ᵐ[volume] 0)
    {s : Set ℝ} (hs : volume s ≠ 0) : ∃ t ∈ s, u t = 0 := by
  by_contra hnone
  push Not at hnone
  have hle : volume s ≤ volume {t : ℝ | u t ≠ 0} := measure_mono fun t ht ↦ hnone t ht
  have hzero : volume {t : ℝ | u t ≠ 0} = 0 := ae_iff.mp hu
  rw [hzero] at hle
  exact hs (nonpos_iff_eq_zero.mp hle)

private lemma integrable_frft_cexp_piece {u : ℝ → ℂ} (hm : Measurable u)
    (hsupp : ∀ t : ℝ, 1 < |t| → u t = 0)
    (hbdd : ∀ t : ℝ, ‖u t‖ ≤ Real.exp Real.pi) :
    ∀ p : ℝ≥0∞, MemLp u p volume := by
  intro p
  have : Fact (volume (Icc (-1 : ℝ) 1) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  have hind : u = (Icc (-1 : ℝ) 1).indicator u := by
    ext t
    by_cases ht : t ∈ Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]
      rw [mem_Icc, ← abs_le, not_le] at ht
      exact hsupp t ht
  rw [hind, memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet]
  refine (memLp_const ((Real.exp Real.pi : ℝ) : ℂ)).mono hm.aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  simpa [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] using hbdd t

private lemma stft_cexp_piece_integral (x : ℝ) (n : ℕ) (c₁ c₂ : ℂ) :
    let u : ℝ → ℂ := fun t ↦
      if t ∈ Ioo (-1 : ℝ) 0 then c₁ * ((Real.exp (Real.pi * t ^ 2) : ℝ) : ℂ)
      else if t ∈ Ioo (0 : ℝ) 1 then c₂ * ((Real.exp (Real.pi * t ^ 2) : ℝ) : ℂ)
      else 0
    (∫ t : ℝ, u t * star (Gabor.gaussianWindow (t - (-x))) *
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((n : ℝ) : ℂ))) =
      (((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ) *
        (c₁ + c₂ * ((Real.exp (-2 * Real.pi * x) : ℝ) : ℂ)) *
        (∫ s in Ioo (-1 : ℝ) 0,
          Complex.exp (-(((2 * Real.pi * x * s : ℝ) : ℂ)) -
            2 * Real.pi * Complex.I * (s : ℂ) * ((n : ℝ) : ℂ))) := by
  intro u
  let K : ℝ → ℂ := fun t ↦
    Complex.exp (-(((2 * Real.pi * x * t : ℝ) : ℂ)) -
      2 * Real.pi * Complex.I * (t : ℂ) * ((n : ℝ) : ℂ))
  let C₀ : ℂ := (((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ)
  have hK_cont : Continuous K := by
    dsimp [K]; fun_prop
  have hK_int1 : IntegrableOn K (Ioo (-1 : ℝ) 0) volume :=
    hK_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hK_int2 : IntegrableOn K (Ioo (0 : ℝ) 1) volume :=
    hK_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hpt : ∀ t : ℝ,
      u t * star (Gabor.gaussianWindow (t - (-x))) *
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((n : ℝ) : ℂ)) =
      (Ioo (-1 : ℝ) 0).indicator (fun s ↦ (C₀ * c₁) * K s) t +
        (Ioo (0 : ℝ) 1).indicator (fun s ↦ (C₀ * c₂) * K s) t := by
    intro t
    have hker : ((Real.exp (Real.pi * t ^ 2) : ℝ) : ℂ) *
          star (Gabor.gaussianWindow (t - (-x))) *
          Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((n : ℝ) : ℂ)) =
        C₀ * K t := by
      rw [Gabor.star_gaussianWindow, Gabor.gaussianWindow_apply]
      have h1 : Complex.exp (-((Real.pi * (t - -x) ^ 2 : ℝ) : ℂ)) =
          ((Real.exp (-Real.pi * (t + x) ^ 2) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_neg, Complex.ofReal_exp]; congr 2; ring
      have h2 : Complex.exp (-(((2 * Real.pi * x * t : ℝ) : ℂ))) =
          ((Real.exp (-2 * Real.pi * x * t) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_neg, Complex.ofReal_exp]
        congr 2
        ring
      rw [h1]
      have hreal : ((Real.exp (Real.pi * t ^ 2) : ℝ) : ℂ) *
            (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) * ((Real.exp (-Real.pi * (t + x) ^ 2) : ℝ) : ℂ)) =
          C₀ * ((Real.exp (-2 * Real.pi * x * t) : ℝ) : ℂ) := by
        dsimp only [C₀]
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        congr 1
        calc Real.exp (Real.pi * t ^ 2) *
              ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * (t + x) ^ 2))
            = (2 : ℝ) ^ (1 / 4 : ℝ) *
                (Real.exp (Real.pi * t ^ 2) * Real.exp (-Real.pi * (t + x) ^ 2)) := by ring
          _ = (2 : ℝ) ^ (1 / 4 : ℝ) *
                Real.exp ((-Real.pi * x ^ 2) + (-2 * Real.pi * x * t)) := by
              rw [← Real.exp_add]; congr 2; ring
          _ = ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * x ^ 2)) *
                Real.exp (-2 * Real.pi * x * t) := by
              rw [Real.exp_add]; ring
      calc ((Real.exp (Real.pi * t ^ 2) : ℝ) : ℂ) *
            (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) * ((Real.exp (-Real.pi * (t + x) ^ 2) : ℝ) : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((n : ℝ) : ℂ))
          = (C₀ * ((Real.exp (-2 * Real.pi * x * t) : ℝ) : ℂ)) *
              Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((n : ℝ) : ℂ)) := by
              rw [hreal]
        _ = C₀ * (Complex.exp (-(((2 * Real.pi * x * t : ℝ) : ℂ))) *
              Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((n : ℝ) : ℂ))) := by
              rw [h2]; ring
        _ = C₀ * K t := by
              dsimp only [K]
              rw [← Complex.exp_add]
              congr 2
              push_cast
              ring
    by_cases ht1 : t ∈ Ioo (-1 : ℝ) 0
    · have ht2 : t ∉ Ioo (0 : ℝ) 1 := fun h ↦ by linarith [ht1.2, h.1]
      dsimp only [u]
      split_ifs
      rw [Set.indicator_of_mem ht1, Set.indicator_of_notMem ht2, add_zero]
      calc (c₁ * ((Real.exp (Real.pi * t ^ 2) : ℝ) : ℂ)) *
            star (Gabor.gaussianWindow (t - (-x))) *
            Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((n : ℝ) : ℂ))
          = c₁ * (((Real.exp (Real.pi * t ^ 2) : ℝ) : ℂ) *
              star (Gabor.gaussianWindow (t - (-x))) *
              Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((n : ℝ) : ℂ))) := by ring
        _ = (C₀ * c₁) * K t := by rw [hker]; ring
    · by_cases ht2 : t ∈ Ioo (0 : ℝ) 1
      · dsimp only [u]
        split_ifs
        rw [Set.indicator_of_notMem ht1, Set.indicator_of_mem ht2, zero_add]
        calc (c₂ * ((Real.exp (Real.pi * t ^ 2) : ℝ) : ℂ)) *
              star (Gabor.gaussianWindow (t - (-x))) *
              Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((n : ℝ) : ℂ))
            = c₂ * (((Real.exp (Real.pi * t ^ 2) : ℝ) : ℂ) *
                star (Gabor.gaussianWindow (t - (-x))) *
                Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((n : ℝ) : ℂ))) := by ring
          _ = (C₀ * c₂) * K t := by rw [hker]; ring
      · dsimp only [u]
        split_ifs
        rw [Set.indicator_of_notMem ht1, Set.indicator_of_notMem ht2, zero_mul, zero_mul,
          add_zero]
  have hint1 : Integrable ((Ioo (-1 : ℝ) 0).indicator (fun s ↦ (C₀ * c₁) * K s)) volume :=
    IntegrableOn.integrable_indicator (hK_int1.const_mul (C₀ * c₁)) measurableSet_Ioo
  have hint2 : Integrable ((Ioo (0 : ℝ) 1).indicator (fun s ↦ (C₀ * c₂) * K s)) volume :=
    IntegrableOn.integrable_indicator (hK_int2.const_mul (C₀ * c₂)) measurableSet_Ioo
  simp_rw [hpt]
  rw [integral_add hint1 hint2, integral_indicator measurableSet_Ioo,
    integral_indicator measurableSet_Ioo, integral_const_mul, integral_const_mul]
  have hshift : ∫ t in Ioo (0 : ℝ) 1, K t =
      ((Real.exp (-2 * Real.pi * x) : ℝ) : ℂ) * ∫ s in Ioo (-1 : ℝ) 0, K s := by
    rw [← integral_indicator measurableSet_Ioo,
      ← integral_add_right_eq_self ((Ioo (0 : ℝ) 1).indicator K) 1,
      ← integral_indicator measurableSet_Ioo, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    dsimp only
    have hmem : s + 1 ∈ Ioo (0 : ℝ) 1 ↔ s ∈ Ioo (-1 : ℝ) 0 :=
      ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
       fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
    by_cases hs : s ∈ Ioo (-1 : ℝ) 0
    · rw [Set.indicator_of_mem (hmem.mpr hs), Set.indicator_of_mem hs]
      dsimp only [K]
      have hper : Complex.exp (-2 * Real.pi * Complex.I * ((n : ℝ) : ℂ)) = 1 := by
        rw [show (-2 : ℂ) * Real.pi * Complex.I * ((n : ℝ) : ℂ) =
            (((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) by push_cast; ring]
        exact Complex.exp_int_mul_two_pi_mul_I (-n)
      have hexp : Complex.exp (-(((2 * Real.pi * x * (s + 1) : ℝ) : ℂ)) -
            2 * Real.pi * Complex.I * ((s + 1 : ℝ) : ℂ) * ((n : ℝ) : ℂ)) =
          ((Real.exp (-2 * Real.pi * x) : ℝ) : ℂ) *
            Complex.exp (-(((2 * Real.pi * x * s : ℝ) : ℂ)) -
              2 * Real.pi * Complex.I * (s : ℂ) * ((n : ℝ) : ℂ)) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        have hstep : Complex.exp (-(((2 * Real.pi * x * (s + 1) : ℝ) : ℂ)) -
              2 * Real.pi * Complex.I * ((s + 1 : ℝ) : ℂ) * ((n : ℝ) : ℂ)) =
            Complex.exp ((-2 * Real.pi * x : ℂ) +
              (-(((2 * Real.pi * x * s : ℝ) : ℂ)) -
                2 * Real.pi * Complex.I * (s : ℂ) * ((n : ℝ) : ℂ))) *
              Complex.exp (-2 * Real.pi * Complex.I * ((n : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        rw [hstep, hper, mul_one]
        congr 2
        push_cast
        ring
      exact hexp
    · rw [Set.indicator_of_notMem (fun h ↦ hs (hmem.mp h)), Set.indicator_of_notMem hs, mul_zero]
  rw [hshift]
  dsimp only [C₀, K]
  ring

/-- Joint non-vacuity witness for `generalised_main_theorem` at a non-trivial rotation angle
`θ = π / 4`: all hypotheses of `generalised_main_theorem` hold simultaneously for `B = 1`, `p = 2`,
`X = (1 / 5) • ℤ`, and `Ω = ℕ`, and there exist `f, g ∈ 𝓕_{π/4} L^2([-1, 1])` that are not
`PhaseEquiv` and have distinct Gabor magnitudes on `R_{-π/4}(Ω × X)`. -/
theorem nonvacuity_generalised_main_theorem :
    let B : ℝ := 1
    let θ : ℝ := Real.pi / 4
    let X : Set ℝ := Set.range fun k : ℤ ↦ (k : ℝ) * (1 / 5 : ℝ)
    let Ω : Set ℝ := Set.range fun n : ℕ ↦ (n : ℝ)
    0 < B ∧ IsPaleyWienerUniquenessSet (2 * B) 1 X ∧ Ω.Countable ∧
      ¬ Summable (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ 0} ↦ |ω.1|⁻¹) ∧
      ∃ f g : TemperedDistribution ℝ ℂ,
        InFrftLpSpace θ B 2 f ∧ InFrftLpSpace θ B 2 g ∧ ¬ PhaseEquiv f g ∧
        ∃ u ∈ Gabor.planarRotation (-θ) '' (Ω ×ˢ X),
          ‖Gabor.gaborDist f u.1 u.2‖ ≠ ‖Gabor.gaborDist g u.1 u.2‖ := by
  intro B θ X Ω
  have hB : 0 < B := zero_lt_one
  have hX : IsPaleyWienerUniquenessSet (2 * B) 1 X :=
    Real.isPaleyWienerUniquenessSet_int_mul (by positivity) le_rfl (by norm_num)
      (by norm_num [B])
  have hΩ : Ω.Countable := Set.countable_range _
  have hΩ_div : ¬ Summable (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ 0} ↦ |ω.1|⁻¹) :=
    not_summable_natCast_inv_sub
  let u₁ : ℝ → ℂ := fun t ↦ if t ∈ Ioo (-1 : ℝ) 0 then 1 else 0
  have hu₁_meas : Measurable u₁ :=
    Measurable.ite measurableSet_Ioo measurable_const measurable_const
  have hu₁_supp : ∀ t : ℝ, 1 < |t| → u₁ t = 0 := fun t ht ↦ by
    have hnot : t ∉ Ioo (-1 : ℝ) 0 := fun h ↦ by
      rcases lt_abs.mp ht with _ | _ <;> linarith [h.1, h.2]
    simp only [u₁, hnot, ↓reduceIte]
  have hu₁_bdd : ∀ t : ℝ, ‖u₁ t‖ ≤ Real.exp Real.pi := fun t ↦ by
    dsimp only [u₁]
    split_ifs
    · simpa using Real.one_le_exp Real.pi_pos.le
    · rw [norm_zero]
      exact (Real.exp_pos Real.pi).le
  have hu₁_p : ∀ p : ℝ≥0∞, MemLp u₁ p volume :=
    integrable_frft_cexp_piece hu₁_meas hu₁_supp hu₁_bdd
  have hu₁_int : Integrable u₁ volume := memLp_one_iff_integrable.mp (hu₁_p 1)
  let d₁ : TemperedDistribution ℝ ℂ :=
    Lp.toTemperedDistribution (hu₁_int.toL1 u₁ : Lp ℂ 1 (volume : Measure ℝ))
  have hd₁_pair : ∀ φ : 𝓢(ℝ, ℂ), d₁ φ = ∫ t : ℝ, φ t * u₁ t := fun φ ↦ by
    dsimp only [d₁]
    rw [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (hu₁_int.coeFn_toL1.mono fun t ht ↦ ?_)
    dsimp only; rw [ht, smul_eq_mul]
  let g : TemperedDistribution ℝ ℂ := Gabor.fractionalFourierDist θ d₁
  have hf_pw : InFrftLpSpace θ B 2 (0 : TemperedDistribution ℝ ℂ) :=
    ⟨0, MemLp.zero, .of_forall fun _ _ ↦ rfl, 0, fun φ ↦ by simp, (map_zero _).symm⟩
  have hg_pw : InFrftLpSpace θ B 2 g :=
    ⟨u₁, hu₁_p 2, .of_forall fun t ht ↦ hu₁_supp t ht, d₁, hd₁_pair, rfl⟩
  have hnot_pe : ¬ PhaseEquiv (0 : TemperedDistribution ℝ ℂ) g := by
    rintro ⟨α, hα⟩
    have hg0 : g = 0 := by
      have h1 := congrArg (fun h : TemperedDistribution ℝ ℂ ↦
        (Complex.exp (Complex.I * (α : ℂ)))⁻¹ • h) hα
      rw [smul_smul, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_smul] at h1
      rw [← h1]
      ext φ
      simp
    have hd0 : d₁ = 0 := by
      calc d₁ = Gabor.fractionalFourierDist (-θ) g :=
            (Gabor.fractionalFourierDist_neg_comp θ d₁).symm
        _ = Gabor.fractionalFourierDist (-θ) 0 := by rw [hg0]
        _ = 0 := map_zero _
    have hu_ae0 : u₁ =ᵐ[volume] 0 := by
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
        hu₁_int.locallyIntegrable fun ψ _ hψ ↦ ?_
      have h1 : HasCompactSupport (Complex.ofRealCLM ∘ ψ) := hψ.comp_left rfl
      have h2 : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ ψ) := by fun_prop
      let ψC : 𝓢(ℝ, ℂ) := h1.toSchwartzMap h2
      have hpair0 : d₁ ψC = 0 := by rw [hd0]; rfl
      rw [hd₁_pair ψC] at hpair0
      simpa [ψC, Complex.real_smul, mul_comm] using hpair0
    have hpos_vol : volume (Ioo (-1 : ℝ) 0) ≠ 0 := by simp
    obtain ⟨t, ht, h0⟩ := exists_mem_of_ae_eq_zero_of_measure_ne_zero hu_ae0 hpos_vol
    dsimp only [u₁] at h0
    split_ifs at h0
    exact one_ne_zero h0
  have hdiff : ∃ u ∈ Gabor.planarRotation (-θ) '' (Ω ×ˢ X),
      ‖Gabor.gaborDist (0 : TemperedDistribution ℝ ℂ) u.1 u.2‖ ≠ ‖Gabor.gaborDist g u.1 u.2‖ := by
    by_contra hall
    push Not at hall
    exact hnot_pe ((generalised_main_theorem (one_le_two : (1 : ℝ≥0∞) ≤ 2) hB θ hX hΩ hΩ_div
      hf_pw hg_pw).mpr hall)
  exact ⟨hB, hX, hΩ, hΩ_div, 0, g, hf_pw, hg_pw, hnot_pe, hdiff⟩

/-- Joint non-vacuity witness for `simple_main_theorem` and `simple_main_theorem_lp_stft`: for
`p = 2`, `B = 1`, and `b = 1 / 5` (so `0 < b < (4 * B)⁻¹` and the sampling lattice `ℕ × bℤ` is
non-trivial), there exist nonzero functions `F, G ∈ L^2(ℝ, ℂ)` supported in `[-B, B]` that are
not `Gabor.LpPhaseEquiv` and have distinct STFT magnitudes at some `(n, k) ∈ ℕ × ℤ`. -/
theorem nonvacuity_simple_main_theorem :
    let p : ℝ≥0∞ := 2
    let B : ℝ := 1
    let b : ℝ := 1 / 5
    1 ≤ p ∧ 0 < B ∧ 0 < b ∧ b < (4 * B)⁻¹ ∧
      ∃ (F G : ℝ → ℂ) (hFp : MemLp F p volume) (hGp : MemLp G p volume),
        (∀ᵐ ξ ∂volume, B < |ξ| → F ξ = 0) ∧
        (∀ᵐ ξ ∂volume, B < |ξ| → G ξ = 0) ∧
        hFp.toLp F ≠ 0 ∧ hGp.toLp G ≠ 0 ∧
        ¬ Gabor.LpPhaseEquiv (hFp.toLp F) (hGp.toLp G) ∧
        ∃ (n : ℕ) (k : ℤ),
          ‖Gabor.stftFun Gabor.gaussianWindow F (n : ℝ) ((k : ℝ) * b)‖ ≠
            ‖Gabor.stftFun Gabor.gaussianWindow G (n : ℝ) ((k : ℝ) * b)‖ := by
  intro p B b
  have hp : 1 ≤ p := one_le_two
  have hB : 0 < B := zero_lt_one
  have hb0 : 0 < b := by dsimp only [b]; norm_num
  have hb : b < (4 * B)⁻¹ := by dsimp only [B, b]; norm_num
  let F : ℝ → ℂ := fun t ↦ if t ∈ Ioo (-1 : ℝ) 1 then 1 else 0
  let G : ℝ → ℂ := fun t ↦ if t ∈ Ioo (-1 : ℝ) 0 then 1 else 0
  have hF_meas : Measurable F :=
    Measurable.ite measurableSet_Ioo measurable_const measurable_const
  have hG_meas : Measurable G :=
    Measurable.ite measurableSet_Ioo measurable_const measurable_const
  have hF_supp : ∀ t : ℝ, 1 < |t| → F t = 0 := fun t ht ↦ by
    have hnot : t ∉ Ioo (-1 : ℝ) 1 := fun h ↦ by
      rcases lt_abs.mp ht with _ | _ <;> linarith [h.1, h.2]
    simp only [F, hnot, ↓reduceIte]
  have hG_supp : ∀ t : ℝ, 1 < |t| → G t = 0 := fun t ht ↦ by
    have hnot : t ∉ Ioo (-1 : ℝ) 0 := fun h ↦ by
      rcases lt_abs.mp ht with _ | _ <;> linarith [h.1, h.2]
    simp only [G, hnot, ↓reduceIte]
  have hF_bdd : ∀ t : ℝ, ‖F t‖ ≤ Real.exp Real.pi := fun t ↦ by
    dsimp only [F]
    split_ifs
    · simpa using Real.one_le_exp Real.pi_pos.le
    · rw [norm_zero]; exact (Real.exp_pos Real.pi).le
  have hG_bdd : ∀ t : ℝ, ‖G t‖ ≤ Real.exp Real.pi := fun t ↦ by
    dsimp only [G]
    split_ifs
    · simpa using Real.one_le_exp Real.pi_pos.le
    · rw [norm_zero]; exact (Real.exp_pos Real.pi).le
  have hFp : MemLp F p volume := integrable_frft_cexp_piece hF_meas hF_supp hF_bdd p
  have hGp : MemLp G p volume := integrable_frft_cexp_piece hG_meas hG_supp hG_bdd p
  have hF_ne0 : hFp.toLp F ≠ 0 := by
    intro h0
    have hae0 : F =ᵐ[volume] 0 := by
      have hcoe := hFp.coeFn_toLp
      rw [h0] at hcoe
      exact hcoe.symm.trans (Lp.coeFn_zero ℂ p volume)
    obtain ⟨t, ht, hFt⟩ :=
      exists_mem_of_ae_eq_zero_of_measure_ne_zero hae0 (by simp : volume (Ioo (-1 : ℝ) 1) ≠ 0)
    dsimp only [F] at hFt
    split_ifs at hFt
    exact one_ne_zero hFt
  have hG_ne0 : hGp.toLp G ≠ 0 := by
    intro h0
    have hae0 : G =ᵐ[volume] 0 := by
      have hcoe := hGp.coeFn_toLp
      rw [h0] at hcoe
      exact hcoe.symm.trans (Lp.coeFn_zero ℂ p volume)
    obtain ⟨t, ht, hGt⟩ :=
      exists_mem_of_ae_eq_zero_of_measure_ne_zero hae0 (by simp : volume (Ioo (-1 : ℝ) 0) ≠ 0)
    dsimp only [G] at hGt
    split_ifs at hGt
    exact one_ne_zero hGt
  have hnot_pe : ¬ Gabor.LpPhaseEquiv (hFp.toLp F) (hGp.toLp G) := by
    intro hpe
    obtain ⟨α, hα⟩ := (Gabor.lpPhaseEquiv_iff_ae_phaseEquiv _ _).mp hpe
    have hdiff_ae : (fun t : ℝ ↦ F t - Complex.exp (Complex.I * (α : ℂ)) * G t) =ᵐ[volume] 0 := by
      filter_upwards [hFp.coeFn_toLp, hGp.coeFn_toLp, hα] with t htF htG htα
      rw [← htF, ← htG, htα, sub_self]
      rfl
    obtain ⟨t, ht, hzero⟩ :=
      exists_mem_of_ae_eq_zero_of_measure_ne_zero hdiff_ae (by simp : volume (Ioo (0 : ℝ) 1) ≠ 0)
    have htF : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have htG : t ∉ Ioo (-1 : ℝ) 0 := fun h ↦ by linarith [ht.1, h.2]
    simp only [F, G, htF, htG, ↓reduceIte, mul_zero, sub_zero] at hzero
    exact one_ne_zero hzero
  have hdiff : ∃ (n : ℕ) (k : ℤ),
      ‖Gabor.stftFun Gabor.gaussianWindow F (n : ℝ) ((k : ℝ) * b)‖ ≠
        ‖Gabor.stftFun Gabor.gaussianWindow G (n : ℝ) ((k : ℝ) * b)‖ := by
    by_contra hall
    push Not at hall
    exact hnot_pe ((simple_main_theorem_lp_stft hp hB hb0 hb hFp
      (.of_forall hF_supp) hGp (.of_forall hG_supp)).mpr hall)
  exact ⟨hp, hB, hb0, hb, F, G, hFp, hGp, .of_forall hF_supp, .of_forall hG_supp,
    hF_ne0, hG_ne0, hnot_pe, hdiff⟩

/-- Disproof of the literal printed statement of Theorem 3.2 (`thm:generalised_main_thm`,
`arXiv:2112.10136v4`, line 629) under all standing hypotheses: at `B = 1`, `θ = π / 4`,
`X = (1 / 5) • ℤ` (a uniqueness set for `PW_2^1`), and `Ω = ℕ` (`∑ n⁻¹ = ∞`), there exist
distributions `f, g` belonging to `𝓕_{π/4} L^p([-1, 1])` for **every** `1 ≤ p ≤ ∞` such that
`‖𝒢f(u)‖ = ‖𝒢g(u)‖` for all `u ∈ R_{π/4}(Ω × X)`, yet `¬ PhaseEquiv f g`. -/
theorem counterexample_wellershoff_theorem_3_2 :
    let B : ℝ := 1
    let θ : ℝ := Real.pi / 4
    let X : Set ℝ := Set.range fun k : ℤ ↦ (k : ℝ) * (1 / 5 : ℝ)
    let Ω : Set ℝ := Set.range fun n : ℕ ↦ (n : ℝ)
    0 < B ∧ IsPaleyWienerUniquenessSet (2 * B) 1 X ∧ Ω.Countable ∧
      ¬ Summable (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ 0} ↦ |ω.1|⁻¹) ∧
      ∃ f g : TemperedDistribution ℝ ℂ,
        (∀ p : ℝ≥0∞, 1 ≤ p → InFrftLpSpace θ B p f ∧ InFrftLpSpace θ B p g) ∧
        (∀ u ∈ Gabor.planarRotation θ '' (Ω ×ˢ X),
          ‖Gabor.gaborDist f u.1 u.2‖ = ‖Gabor.gaborDist g u.1 u.2‖) ∧
        ¬ PhaseEquiv f g := by
  intro B θ X Ω
  have hB : 0 < B := zero_lt_one
  have hX : IsPaleyWienerUniquenessSet (2 * B) 1 X :=
    Real.isPaleyWienerUniquenessSet_int_mul (by positivity) le_rfl (by norm_num)
      (by norm_num [B])
  have hΩ : Ω.Countable := Set.countable_range _
  have hΩ_div : ¬ Summable (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ 0} ↦ |ω.1|⁻¹) :=
    not_summable_natCast_inv_sub
  let u₁ : ℝ → ℂ := fun t ↦
    if t ∈ Ioo (-1 : ℝ) 0 then ((Real.exp (Real.pi * t ^ 2) : ℝ) : ℂ)
    else if t ∈ Ioo (0 : ℝ) 1 then Complex.I * ((Real.exp (Real.pi * t ^ 2) : ℝ) : ℂ)
    else 0
  let u₂ : ℝ → ℂ := fun t ↦
    if t ∈ Ioo (-1 : ℝ) 0 then ((Real.exp (Real.pi * t ^ 2) : ℝ) : ℂ)
    else if t ∈ Ioo (0 : ℝ) 1 then (-Complex.I) * ((Real.exp (Real.pi * t ^ 2) : ℝ) : ℂ)
    else 0
  have hexp_meas : Measurable fun t : ℝ ↦ ((Real.exp (Real.pi * t ^ 2) : ℝ) : ℂ) :=
    (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).measurable
  have hu₁_meas : Measurable u₁ :=
    Measurable.ite measurableSet_Ioo hexp_meas
      (Measurable.ite measurableSet_Ioo (measurable_const.mul hexp_meas) measurable_const)
  have hu₂_meas : Measurable u₂ :=
    Measurable.ite measurableSet_Ioo hexp_meas
      (Measurable.ite measurableSet_Ioo (measurable_const.mul hexp_meas) measurable_const)
  have hsupp_gen : ∀ (c₁ c₂ : ℂ) (t : ℝ), 1 < |t| →
      (if t ∈ Ioo (-1 : ℝ) 0 then c₁ * ((Real.exp (Real.pi * t ^ 2) : ℝ) : ℂ)
      else if t ∈ Ioo (0 : ℝ) 1 then c₂ * ((Real.exp (Real.pi * t ^ 2) : ℝ) : ℂ)
      else 0) = 0 := fun c₁ c₂ t ht ↦ by
    have h1 : t ∉ Ioo (-1 : ℝ) 0 := fun h ↦ by
      rcases lt_abs.mp ht with _ | _ <;> linarith [h.1, h.2]
    have h2 : t ∉ Ioo (0 : ℝ) 1 := fun h ↦ by
      rcases lt_abs.mp ht with _ | _ <;> linarith [h.1, h.2]
    simp only [h1, h2, ↓reduceIte]
  have hu₁_supp : ∀ t : ℝ, 1 < |t| → u₁ t = 0 := fun t ht ↦ by
    simpa [u₁] using hsupp_gen 1 Complex.I t ht
  have hu₂_supp : ∀ t : ℝ, 1 < |t| → u₂ t = 0 := fun t ht ↦ by
    simpa [u₂] using hsupp_gen 1 (-Complex.I) t ht
  have hbdd_exp : ∀ {t : ℝ}, t ∈ Ioo (-1 : ℝ) 0 ∨ t ∈ Ioo (0 : ℝ) 1 →
      ‖((Real.exp (Real.pi * t ^ 2) : ℝ) : ℂ)‖ ≤ Real.exp Real.pi := fun {t} ht ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have hsq : t ^ 2 ≤ 1 := by
      rcases ht with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> nlinarith
    nlinarith [Real.pi_pos]
  have hu₁_bdd : ∀ t : ℝ, ‖u₁ t‖ ≤ Real.exp Real.pi := fun t ↦ by
    dsimp only [u₁]
    split_ifs with h1 h2
    · exact hbdd_exp (Or.inl h1)
    · rw [norm_mul, Complex.norm_I, one_mul]
      exact hbdd_exp (Or.inr h2)
    · rw [norm_zero]
      exact (Real.exp_pos Real.pi).le
  have hu₂_bdd : ∀ t : ℝ, ‖u₂ t‖ ≤ Real.exp Real.pi := fun t ↦ by
    dsimp only [u₂]
    split_ifs with h1 h2
    · exact hbdd_exp (Or.inl h1)
    · rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
      exact hbdd_exp (Or.inr h2)
    · rw [norm_zero]
      exact (Real.exp_pos Real.pi).le
  have hu₁_p : ∀ p : ℝ≥0∞, MemLp u₁ p volume :=
    integrable_frft_cexp_piece hu₁_meas hu₁_supp hu₁_bdd
  have hu₂_p : ∀ p : ℝ≥0∞, MemLp u₂ p volume :=
    integrable_frft_cexp_piece hu₂_meas hu₂_supp hu₂_bdd
  have hu₁_int : Integrable u₁ volume := memLp_one_iff_integrable.mp (hu₁_p 1)
  have hu₂_int : Integrable u₂ volume := memLp_one_iff_integrable.mp (hu₂_p 1)
  let d₁ : TemperedDistribution ℝ ℂ :=
    Lp.toTemperedDistribution (hu₁_int.toL1 u₁ : Lp ℂ 1 (volume : Measure ℝ))
  let d₂ : TemperedDistribution ℝ ℂ :=
    Lp.toTemperedDistribution (hu₂_int.toL1 u₂ : Lp ℂ 1 (volume : Measure ℝ))
  have hd₁_pair : ∀ φ : 𝓢(ℝ, ℂ), d₁ φ = ∫ t : ℝ, φ t * u₁ t := fun φ ↦ by
    dsimp only [d₁]; rw [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (hu₁_int.coeFn_toL1.mono fun t ht ↦ ?_)
    dsimp only; rw [ht, smul_eq_mul]
  have hd₂_pair : ∀ φ : 𝓢(ℝ, ℂ), d₂ φ = ∫ t : ℝ, φ t * u₂ t := fun φ ↦ by
    dsimp only [d₂]; rw [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (hu₂_int.coeFn_toL1.mono fun t ht ↦ ?_)
    dsimp only; rw [ht, smul_eq_mul]
  let f : TemperedDistribution ℝ ℂ := Gabor.fractionalFourierDist θ d₁
  let g : TemperedDistribution ℝ ℂ := Gabor.fractionalFourierDist θ d₂
  refine ⟨hB, hX, hΩ, hΩ_div, f, g, fun p _ ↦ ⟨⟨u₁, hu₁_p p, .of_forall fun t ht ↦
    hu₁_supp t ht, d₁, hd₁_pair, rfl⟩, ⟨u₂, hu₂_p p, .of_forall fun t ht ↦ hu₂_supp t ht,
    d₂, hd₂_pair, rfl⟩⟩, ?_, ?_⟩
  · rintro _ ⟨⟨ω, x⟩, ⟨⟨n, rfl⟩, ⟨k, rfl⟩⟩, rfl⟩
    let x' : ℝ := (k : ℝ) * (1 / 5 : ℝ)
    change ‖Gabor.gaborDist f (Gabor.planarRotation θ (↑n, x')).1
        (Gabor.planarRotation θ (↑n, x')).2‖ =
      ‖Gabor.gaborDist g (Gabor.planarRotation θ (↑n, x')).1
        (Gabor.planarRotation θ (↑n, x')).2‖
    dsimp only [f, g]
    rw [norm_gabor_fractionalFourier, norm_gabor_fractionalFourier]
    have hrot : Gabor.planarRotation θ (Gabor.planarRotation θ ((n : ℝ), x')) = (-x', (n : ℝ)) := by
      rw [← Gabor.planarRotation_add]
      have hth : θ + θ = Real.pi / 2 := by dsimp [θ]; ring
      rw [hth]
      ext <;> simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
    rw [hrot]
    have hd₁_stft : Gabor.gaborDist d₁ (-x') (n : ℝ) =
        ∫ t : ℝ, u₁ t * star (Gabor.gaussianWindow (t - (-x'))) *
          Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((n : ℝ) : ℂ)) := by
      dsimp only [d₁]
      rw [Gabor.gaborDist_lpToTemperedDistribution_eq_stftFun, Gabor.stftFun_apply]
      refine integral_congr_ae (hu₁_int.coeFn_toL1.mono fun t ht ↦ ?_)
      dsimp only; rw [ht]
    have hd₂_stft : Gabor.gaborDist d₂ (-x') (n : ℝ) =
        ∫ t : ℝ, u₂ t * star (Gabor.gaussianWindow (t - (-x'))) *
          Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((n : ℝ) : ℂ)) := by
      dsimp only [d₂]
      rw [Gabor.gaborDist_lpToTemperedDistribution_eq_stftFun, Gabor.stftFun_apply]
      refine integral_congr_ae (hu₂_int.coeFn_toL1.mono fun t ht ↦ ?_)
      dsimp only; rw [ht]
    have hstft1 := stft_cexp_piece_integral x' n 1 Complex.I
    have hstft2 := stft_cexp_piece_integral x' n 1 (-Complex.I)
    have hu₁_eq : u₁ = fun t ↦
        if t ∈ Ioo (-1 : ℝ) 0 then 1 * ((Real.exp (Real.pi * t ^ 2) : ℝ) : ℂ)
        else if t ∈ Ioo (0 : ℝ) 1 then Complex.I * ((Real.exp (Real.pi * t ^ 2) : ℝ) : ℂ)
        else 0 := by ext t; simp [u₁]
    have hu₂_eq : u₂ = fun t ↦
        if t ∈ Ioo (-1 : ℝ) 0 then 1 * ((Real.exp (Real.pi * t ^ 2) : ℝ) : ℂ)
        else if t ∈ Ioo (0 : ℝ) 1 then (-Complex.I) * ((Real.exp (Real.pi * t ^ 2) : ℝ) : ℂ)
        else 0 := by ext t; simp [u₂]
    rw [hd₁_stft, hd₂_stft, hu₁_eq, hu₂_eq, hstft1, hstft2, norm_mul, norm_mul, norm_mul,
      norm_mul]
    congr 1
    congr 1
    have hconj : ‖(1 : ℂ) + (-Complex.I) * ((Real.exp (-2 * Real.pi * x') : ℝ) : ℂ)‖ =
        ‖star ((1 : ℂ) + Complex.I * ((Real.exp (-2 * Real.pi * x') : ℝ) : ℂ))‖ := by
      congr 1
      simp only [map_add, map_one, map_mul, Complex.star_def, Complex.conj_I,
        Complex.conj_ofReal]
    rw [hconj, norm_star]
  · rintro ⟨α, hα⟩
    let τ : ℂ := Complex.exp (Complex.I * (α : ℂ))
    have hd_eq : d₁ = τ • d₂ := by
      calc d₁ = Gabor.fractionalFourierDist (-θ) f :=
            (Gabor.fractionalFourierDist_neg_comp θ d₁).symm
        _ = Gabor.fractionalFourierDist (-θ) (τ • g) := by rw [hα]
        _ = τ • Gabor.fractionalFourierDist (-θ) g := map_smul _ _ _
        _ = τ • d₂ := by rw [Gabor.fractionalFourierDist_neg_comp]
    have hsub_ae0 : (fun t : ℝ ↦ u₁ t - τ * u₂ t) =ᵐ[volume] 0 := by
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (hu₁_int.sub (hu₂_int.const_mul τ)).locallyIntegrable fun ψ _ hψ ↦ ?_
      have h1 : HasCompactSupport (Complex.ofRealCLM ∘ ψ) := hψ.comp_left rfl
      have h2 : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ ψ) := by fun_prop
      let ψC : 𝓢(ℝ, ℂ) := h1.toSchwartzMap h2
      have hdiff_pair : d₁ ψC - τ * d₂ ψC = 0 := by
        have hp := congrArg (fun h : TemperedDistribution ℝ ℂ ↦ h ψC) hd_eq
        exact sub_eq_zero.mpr hp
      have hint1 : Integrable (fun t : ℝ ↦ ψC t * u₁ t) volume :=
        ((ψC.integrable (μ := volume)).norm.const_mul (Real.exp Real.pi)).mono'
          (ψC.continuous.aestronglyMeasurable.mul hu₁_meas.aestronglyMeasurable)
          (.of_forall fun t ↦ by
            rw [norm_mul, mul_comm (Real.exp Real.pi)]
            exact mul_le_mul_of_nonneg_left (hu₁_bdd t) (norm_nonneg _))
      have hint2 : Integrable (fun t : ℝ ↦ ψC t * (τ * u₂ t)) volume :=
        ((ψC.integrable (μ := volume)).norm.const_mul (‖τ‖ * Real.exp Real.pi)).mono'
          (ψC.continuous.aestronglyMeasurable.mul (hu₂_meas.const_mul τ).aestronglyMeasurable)
          (.of_forall fun t ↦ by
            rw [norm_mul, norm_mul, mul_comm (‖τ‖ * Real.exp Real.pi)]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hu₂_bdd t) (norm_nonneg τ)) (norm_nonneg _))
      have hpt : (fun t : ℝ ↦ ψ t • (u₁ t - τ * u₂ t)) =
          fun t : ℝ ↦ ψC t * u₁ t - ψC t * (τ * u₂ t) := by
        funext t
        simp only [ψC, Complex.real_smul, HasCompactSupport.toSchwartzMap_toFun,
          Function.comp_apply, Complex.ofRealCLM_apply]
        ring
      rw [hpt, integral_sub hint1 hint2, ← hd₁_pair ψC]
      have hmul2 : ∫ t : ℝ, ψC t * (τ * u₂ t) = τ * d₂ ψC := by
        rw [hd₂_pair ψC, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun t ↦ by ring)
      rw [hmul2, hdiff_pair]
    have hvol1 : volume (Ioo (-1 : ℝ) 0) ≠ 0 := by simp
    have hvol2 : volume (Ioo (0 : ℝ) 1) ≠ 0 := by simp
    obtain ⟨t₁, ht₁, heq₁⟩ := exists_mem_of_ae_eq_zero_of_measure_ne_zero hsub_ae0 hvol1
    obtain ⟨t₂, ht₂, heq₂⟩ := exists_mem_of_ae_eq_zero_of_measure_ne_zero hsub_ae0 hvol2
    have ht₂' : t₂ ∉ Ioo (-1 : ℝ) 0 := fun h ↦ by linarith [ht₂.1, h.2]
    simp only [u₁, u₂, ht₁, ht₂, ht₂', ↓reduceIte] at heq₁ heq₂
    have hexp1 : ((Real.exp (Real.pi * t₁ ^ 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    have hexp2 : ((Real.exp (Real.pi * t₂ ^ 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    have htau1 : τ = 1 := by
      have h1 : (1 - τ) * ((Real.exp (Real.pi * t₁ ^ 2) : ℝ) : ℂ) = 0 := by
        linear_combination heq₁
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hexp1)).symm
    have htau_neg1 : τ = -1 := by
      have h2 : (1 + τ) * (Complex.I * ((Real.exp (Real.pi * t₂ ^ 2) : ℝ) : ℂ)) = 0 := by
        linear_combination heq₂
      have hsum0 : 1 + τ = 0 :=
        (mul_eq_zero.mp h2).resolve_right (mul_ne_zero Complex.I_ne_zero hexp2)
      exact eq_neg_of_add_eq_zero_right hsum0
    rw [htau1] at htau_neg1
    norm_num at htau_neg1

end MainTheorems
end Papers.arxiv_2112_10136
