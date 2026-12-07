module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bayan Al-Nahhas, Mohanad Obeed, Anas
   Chaaban, Md. Jahangir Hossain, "RIS-Aided Cell-Free Massive MIMO: Performance Analysis and
   Competitiveness", arXiv:2105.02986 (v2), https://arxiv.org/abs/2105.02986. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.UncorrelatedAdditiveNoise
public import Papers.arxiv_2105_02986.DownlinkDefs

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Independence.Integration
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Downlink Power Constraint, Effective-Noise Variance Decomposition, and Shannon Lower Bound

This module proves the probabilistic downlink signal identities, effective-noise orthogonality and
variance decomposition, automatic mutual-information finiteness, worst-case uncorrelated-noise
Shannon achievable-rate lower bound, and Section V metric properties of `arXiv:2105.02986v2` under
standard Lean axioms.

## Main declarations

* `integral_norm_sq_downlinkTransmitSignal`, `integral_norm_sq_downlinkTransmitSignal_le_iff`:
  AP transmit power $\mathbb{E}[\|x_m\|^2] = p_d \sum_k \eta_{m,k} \gamma_k$ and power-constraint
  equivalence $\mathbb{E}[\|x_m\|^2] \le p_d \iff \sum_k \eta_{m,k} \gamma_k \le 1$ ($p_d > 0$).
* `memLp_beamformingUncertainty`, `integral_beamformingUncertainty_eq_zero`,
  `memLp_multiUserInterference`, `memLp_effectiveNoise`, `integral_effectiveNoise_eq_zero`,
  `uncorrelated_effectiveNoise_symbol`, `uncorrelated_effectiveNoise_desiredSignal`,
  `effectiveNoiseVar_eq_integral_norm_sq`, `effectiveNoiseVar_eq_decomp`,
  `one_le_effectiveNoiseVar`, `effectiveNoiseVar_pos`:
  $L^2$ regularity, zero mean, uncorrelatedness with $s_k$ and $\mathcal{D}_k s_k$, exact variance
  decomposition, and $\mathrm{Var}(E_k) \ge 1 > 0$.
* `mutualInfoRV_downlinkReceivedSignal_ne_top`, `ofReal_achievableRate_mul_log_two_le_mutualInfoRV`,
  `achievableRate_le_mutualInfoRV_div_log_two`:
  automatic finiteness $I(s_k; r_k) < \infty$ and Shannon bound $R_k \le I(s_k; r_k) / \log 2$.
* `achievableRate_nonneg`, `largeScaleFading_nonneg`, `largeScaleFading_pos`, `sumRate_nonneg`,
  `minUserRate_le`, `le_minUserRate_iff`, `perUserThroughput_nonneg`,
  `integrable_coherentErgodicRate_integrand`, `coherentErgodicRate_nonneg`:
  Section V metric positivity, order, integrability, and nonnegativity properties.

## Source correspondence

* Section IV (`ICC_B_arxiv.tex`, lines 122–148, Eqs. (9)–(11)) and Appendix A (line 281):
  `integral_norm_sq_downlinkTransmitSignal`, `integral_norm_sq_downlinkTransmitSignal_le_iff`,
  `uncorrelated_effectiveNoise_symbol`, `uncorrelated_effectiveNoise_desiredSignal`,
  `effectiveNoiseVar_eq_decomp`, `mutualInfoRV_downlinkReceivedSignal_ne_top`,
  `ofReal_achievableRate_mul_log_two_le_mutualInfoRV`, `achievableRate_le_mutualInfoRV_div_log_two`.
* Section V (`ICC_B_arxiv.tex`, lines 179–251, Eqs. (14)–(15)):
  `largeScaleFading_nonneg`, `largeScaleFading_pos`, `achievableRate_nonneg`,
  `sumRate_nonneg`, `minUserRate_le`, `le_minUserRate_iff`, `perUserThroughput_nonneg`,
  `integrable_coherentErgodicRate_integrand`, `coherentErgodicRate_nonneg`.

-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ComplexOrder Matrix

namespace Papers.arxiv_2105_02986

/-! ### Private `L^2`, orthogonality, and Gaussian-noise helpers -/

section Helpers
private lemma memLp_star_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℂ} {p : ℝ≥0∞} (hU : MemLp U p P) : MemLp (fun ω ↦ star (U ω)) p P :=
  hU.norm.mono' (continuous_star.comp_aestronglyMeasurable hU.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ (norm_star (U ω)).le)
private lemma integrable_mul_star_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → ℂ} (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    Integrable (fun ω ↦ U ω * star (V ω)) P := hU.integrable_mul (memLp_star_of_memLp hV)
private lemma integral_star_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℂ} (hZ : ∫ ω, Z ω ∂P = 0) : ∫ ω, star (Z ω) ∂P = 0 := by
  simp only [Complex.star_def, integral_conj, hZ, map_zero]
private lemma memLp_and_integral_norm_sq_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U V : Ω → ℂ} (hUV : U ⟂ᵢ[P] V) (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    MemLp (fun ω ↦ U ω * V ω) 2 P ∧
      ∫ ω, ‖U ω * V ω‖ ^ 2 ∂P = (∫ ω, ‖U ω‖ ^ 2 ∂P) * ∫ ω, ‖V ω‖ ^ 2 ∂P := by
  have hU_sq := (memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).mp hU
  have hV_sq := (memLp_two_iff_integrable_sq_norm hV.aestronglyMeasurable).mp hV
  have hsq : (fun ω ↦ ‖U ω‖ ^ 2) ⟂ᵢ[P] (fun ω ↦ ‖V ω‖ ^ 2) :=
    hUV.comp (φ := fun z : ℂ ↦ ‖z‖ ^ 2) (ψ := fun z : ℂ ↦ ‖z‖ ^ 2) (by fun_prop) (by fun_prop)
  have hmul : (fun ω ↦ ‖U ω * V ω‖ ^ 2) = fun ω ↦ ‖U ω‖ ^ 2 * ‖V ω‖ ^ 2 := by
    funext ω; rw [norm_mul, mul_pow]
  refine ⟨(memLp_two_iff_integrable_sq_norm (hU.aestronglyMeasurable.mul
    hV.aestronglyMeasurable)).mpr (hmul ▸ hsq.integrable_mul hU_sq hV_sq), ?_⟩
  rw [hmul]; exact hsq.integral_fun_mul_eq_mul_integral hU_sq.aestronglyMeasurable
    hV_sq.aestronglyMeasurable
private lemma norm_add_sq_complex (u v : ℂ) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * (u * star v).re + ‖v‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
private lemma integral_norm_add_sq_of_uncorr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → ℂ} (hU : MemLp U 2 P) (hV : MemLp V 2 P) (horth : ∫ ω, U ω * star (V ω) ∂P = 0) :
    ∫ ω, ‖U ω + V ω‖ ^ 2 ∂P = (∫ ω, ‖U ω‖ ^ 2 ∂P) + ∫ ω, ‖V ω‖ ^ 2 ∂P := by
  have hU_sq := (memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).mp hU
  have hV_sq := (memLp_two_iff_integrable_sq_norm hV.aestronglyMeasurable).mp hV
  have hUV_int := integrable_mul_star_of_memLp hU hV
  have hre_int : Integrable (fun ω ↦ (U ω * star (V ω)).re) P :=
    Complex.reCLM.integrable_comp hUV_int
  have h12 : Integrable (fun ω ↦ ‖U ω‖ ^ 2 + 2 * (U ω * star (V ω)).re) P :=
    hU_sq.add (hre_int.const_mul 2)
  have hre_zero : ∫ ω, (U ω * star (V ω)).re ∂P = 0 := by
    change ∫ ω, Complex.reCLM (U ω * star (V ω)) ∂P = 0
    rw [Complex.reCLM.integral_comp_comm hUV_int, horth, map_zero]
  rw [funext fun ω ↦ norm_add_sq_complex (U ω) (V ω), integral_add h12 hV_sq,
    integral_add hU_sq (hre_int.const_mul 2), integral_const_mul, hre_zero, mul_zero, add_zero]
private lemma integral_norm_sum_sq_of_pairwise_uncorr {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (I : Finset ι) {F : ι → Ω → ℂ} (hF : ∀ i ∈ I, MemLp (F i) 2 P)
    (horth : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∫ ω, F i ω * star (F j ω) ∂P = 0) :
    ∫ ω, ‖∑ i ∈ I, F i ω‖ ^ 2 ∂P = ∑ i ∈ I, ∫ ω, ‖F i ω‖ ^ 2 ∂P := by
  induction I using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have ha_mem := hF a (Finset.mem_cons_self a s)
    have hs_mem : ∀ i ∈ s, MemLp (F i) 2 P := fun i hi ↦ hF i (Finset.mem_cons_of_mem hi)
    have hcross : ∫ ω, F a ω * star (∑ i ∈ s, F i ω) ∂P = 0 := by
      rw [(by funext ω; rw [star_sum, Finset.mul_sum] :
          (fun ω ↦ F a ω * star (∑ i ∈ s, F i ω)) = fun ω ↦ ∑ i ∈ s, F a ω * star (F i ω)),
        integral_finsetSum s fun i hi ↦ integrable_mul_star_of_memLp ha_mem (hs_mem i hi)]
      exact Finset.sum_eq_zero fun i hi ↦ horth a (Finset.mem_cons_self a s) i
        (Finset.mem_cons_of_mem hi) (fun h ↦ ha (h ▸ hi))
    simp only [Finset.sum_cons]
    rw [integral_norm_add_sq_of_uncorr ha_mem (memLp_finsetSum s hs_mem) hcross,
      ih hs_mem fun i hi j hj hij ↦ horth i (Finset.mem_cons_of_mem hi)
        j (Finset.mem_cons_of_mem hj) hij]
private lemma memLp_and_moments_of_hasLaw_complexGaussian1D_unit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℂ} (hZ : HasLaw Z (complexGaussian1D 0 1) P) :
    MemLp Z 2 P ∧ (∫ ω, Z ω ∂P = 0) ∧ ∫ ω, ‖Z ω‖ ^ 2 ∂P = 1 :=
  ⟨hZ.memLp (memLp_id_complexGaussian1D 0 1 2 (by simp)),
    by rw [← integral_map hZ.aemeasurable (f := fun z : ℂ ↦ z) aestronglyMeasurable_id,
      hZ.map_eq, integral_id_complexGaussian1D],
    by rw [← integral_map hZ.aemeasurable (f := fun z : ℂ ↦ ‖z‖ ^ 2) (by fun_prop),
      hZ.map_eq, integral_norm_sq_complexGaussian1D zero_le_one]⟩
private lemma integral_mul_star_eq_zero_of_ne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : ℕ} {s : Fin K → Ω → ℂ} (hs_mem : ∀ k', MemLp (s k') 2 P)
    (hs_mean : ∀ k', ∫ ω, s k' ω ∂P = 0) (hs_indep : iIndepFun s P)
    {k₁ k₂ : Fin K} (hne : k₁ ≠ k₂) : ∫ ω, s k₁ ω * star (s k₂ ω) ∂P = 0 := by
  have hind : s k₁ ⟂ᵢ[P] fun ω ↦ star (s k₂ ω) :=
    (hs_indep.indepFun hne).comp measurable_id continuous_star.measurable
  rw [hind.integral_fun_mul_eq_mul_integral (hs_mem k₁).aestronglyMeasurable
    (memLp_star_of_memLp (hs_mem k₂)).aestronglyMeasurable, hs_mean k₁, zero_mul]
private lemma integral_norm_sum_mul_symbol_sq {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {K : ℕ} {G : Ω → α} {C s : Fin K → Ω → ℂ}
    (hC_meas : ∀ k', ∃ φ : α → ℂ, Measurable φ ∧ C k' = φ ∘ G)
    (hC_mem : ∀ k', MemLp (C k') 2 P) (hs_mem : ∀ k', MemLp (s k') 2 P)
    (hs_mean : ∀ k', ∫ ω, s k' ω ∂P = 0) (hs_var : ∀ k', ∫ ω, ‖s k' ω‖ ^ 2 ∂P = 1)
    (hs_indep : iIndepFun s P) (hG_s : G ⟂ᵢ[P] (fun ω k' ↦ s k' ω)) :
    ∫ ω, ‖∑ k' : Fin K, C k' ω * s k' ω‖ ^ 2 ∂P = ∑ k' : Fin K, ∫ ω, ‖C k' ω‖ ^ 2 ∂P := by
  choose φ hφ_m hφ_eq using hC_meas
  have hCs : ∀ k', C k' ⟂ᵢ[P] s k' :=
    fun k' ↦ hφ_eq k' ▸ hG_s.comp (hφ_m k') (measurable_pi_apply _)
  have hF_mem : ∀ k', MemLp (fun ω ↦ C k' ω * s k' ω) 2 P :=
    fun k' ↦ (memLp_and_integral_norm_sq_mul_of_indepFun (hCs k') (hC_mem k') (hs_mem k')).1
  have hF_orth : ∀ k₁ ∈ (Finset.univ : Finset (Fin K)),
      ∀ k₂ ∈ (Finset.univ : Finset (Fin K)), k₁ ≠ k₂ →
        ∫ ω, (C k₁ ω * s k₁ ω) * star (C k₂ ω * s k₂ ω) ∂P = 0 := by
    intro k₁ _ k₂ _ hne
    have hleft : (fun ω ↦ C k₁ ω * star (C k₂ ω)) = (fun a ↦ φ k₁ a * star (φ k₂ a)) ∘ G := by
      funext ω; simp [Function.comp_apply, hφ_eq]
    have hind : (fun ω ↦ C k₁ ω * star (C k₂ ω)) ⟂ᵢ[P] (fun ω ↦ s k₁ ω * star (s k₂ ω)) :=
      hleft ▸ hG_s.comp (ψ := fun z : Fin K → ℂ ↦ z k₁ * star (z k₂))
        ((hφ_m k₁).mul (continuous_star.measurable.comp (hφ_m k₂))) (by fun_prop)
    rw [(by funext ω; rw [star_mul']; ring :
        (fun ω ↦ (C k₁ ω * s k₁ ω) * star (C k₂ ω * s k₂ ω)) =
          fun ω ↦ (C k₁ ω * star (C k₂ ω)) * (s k₁ ω * star (s k₂ ω))),
      hind.integral_fun_mul_eq_mul_integral
        ((hC_mem k₁).aestronglyMeasurable.mul
          (memLp_star_of_memLp (hC_mem k₂)).aestronglyMeasurable)
        ((hs_mem k₁).aestronglyMeasurable.mul
          (memLp_star_of_memLp (hs_mem k₂)).aestronglyMeasurable),
      integral_mul_star_eq_zero_of_ne hs_mem hs_mean hs_indep hne, mul_zero]
  rw [integral_norm_sum_sq_of_pairwise_uncorr Finset.univ (fun k' _ ↦ hF_mem k') hF_orth]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  rw [(memLp_and_integral_norm_sq_mul_of_indepFun (hCs k') (hC_mem k') (hs_mem k')).2,
    hs_var k', mul_one]
private lemma norm_ofReal_sqrt_sq {x : ℝ} (hx : 0 ≤ x) : ‖(Real.sqrt x : ℂ)‖ ^ 2 = x := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg x), Real.sq_sqrt hx]
private lemma map_add_const_complexGaussian1D_zero_one (c : ℂ) :
    (complexGaussian1D 0 1).map (fun e : ℂ ↦ c + e) = complexGaussian1D c 1 := by
  let C : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ (1 : ℂ)
  have hC : C.PosSemidef := (show C = Matrix.diagonal fun _ : Unit ↦ (1 : ℂ) by ext; simp [C]) ▸
    Matrix.PosSemidef.diagonal fun _ ↦ Complex.nonneg_iff.mpr ⟨zero_le_one, rfl⟩
  have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure
    (fun _ : Unit ↦ (0 : ℂ)) hC (1 : Matrix Unit Unit ℂ) (fun _ : Unit ↦ c)
  have hmap : (fun e : ℂ ↦ c + e) ∘ (fun z : Unit → ℂ ↦ z ()) = (fun z : Unit → ℂ ↦ z ()) ∘
      (fun z : Unit → ℂ ↦ (1 : Matrix Unit Unit ℂ) *ᵥ z + fun _ : Unit ↦ c) := by
    funext z; simp [add_comm]
  have hm : Measurable (fun z : Unit → ℂ ↦ z ()) := measurable_pi_apply ()
  rw [complexGaussian1D_def, Measure.map_map (by fun_prop) hm, hmap,
    ← Measure.map_map hm (by fun_prop), Complex.ofReal_one, haff,
    (by ext ⟨⟩; simp : (1 : Matrix Unit Unit ℂ) *ᵥ (fun _ ↦ (0 : ℂ)) + (fun _ ↦ c) = fun _ ↦ c),
    (by ext ⟨⟩ ⟨⟩; simp [C] : (1 : Matrix Unit Unit ℂ) * C * (1 : Matrix Unit Unit ℂ)ᴴ =
      Matrix.of fun _ _ ↦ ((1 : ℝ) : ℂ)), ← complexGaussian1D_def]
end Helpers

/-! ### Section IV: Access-point average transmit power and constraint equivalence -/

/-- Average AP transmit power $\mathbb{E}[\|x_m\|^2] = p_d \sum_{k=1}^K \eta_{m,k}\gamma_k$. -/
theorem integral_norm_sq_downlinkTransmitSignal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M K : ℕ} {pd : ℝ} (hpd : 0 ≤ pd)
    {η : Fin M → Fin K → ℝ} {m : Fin M} (hη : ∀ k, 0 ≤ η m k) {γ : Fin K → ℝ}
    {gHat : Fin M → Fin K → Ω → ℂ} {s : Fin K → Ω → ℂ}
    (hgHat_mem : ∀ k, MemLp (gHat m k) 2 P) (hgHat_var : ∀ k, ∫ ω, ‖gHat m k ω‖ ^ 2 ∂P = γ k)
    (hs_mem : ∀ k, MemLp (s k) 2 P) (hs_mean : ∀ k, ∫ ω, s k ω ∂P = 0)
    (hs_var : ∀ k, ∫ ω, ‖s k ω‖ ^ 2 ∂P = 1) (hs_indep : iIndepFun s P)
    (hgHat_s : (fun ω k ↦ gHat m k ω) ⟂ᵢ[P] (fun ω k ↦ s k ω)) :
    ∫ ω, ‖downlinkTransmitSignal pd η gHat s m ω‖ ^ 2 ∂P = pd * ∑ k : Fin K, η m k * γ k := by
  let A : Fin K → Ω → ℂ := fun k ω ↦ (Real.sqrt (η m k) : ℂ) * star (gHat m k ω)
  have hA_meas : ∀ k, ∃ φ : (Fin K → ℂ) → ℂ, Measurable φ ∧ A k = φ ∘ fun ω j ↦ gHat m j ω :=
    fun k ↦ ⟨fun z ↦ (Real.sqrt (η m k) : ℂ) * star (z k), by fun_prop, rfl⟩
  have hA_mem : ∀ k, MemLp (A k) 2 P := fun k ↦ (memLp_star_of_memLp (hgHat_mem k)).const_mul _
  rw [(by funext ω; rw [downlinkTransmitSignal_apply, norm_mul, mul_pow, norm_ofReal_sqrt_sq hpd] :
      (fun ω ↦ ‖downlinkTransmitSignal pd η gHat s m ω‖ ^ 2) =
        fun ω ↦ pd * ‖∑ k : Fin K, A k ω * s k ω‖ ^ 2), integral_const_mul,
    integral_norm_sum_mul_symbol_sq hA_meas hA_mem hs_mem hs_mean hs_var hs_indep hgHat_s]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(by funext ω; dsimp only [A]; rw [norm_mul, norm_star, mul_pow, norm_ofReal_sqrt_sq (hη k)] :
      (fun ω ↦ ‖A k ω‖ ^ 2) = fun ω ↦ η m k * ‖gHat m k ω‖ ^ 2), integral_const_mul, hgHat_var k]

/-- For $p_d > 0$, $\mathbb{E}[\|x_m\|^2] \le p_d \iff \sum_{k=1}^K \eta_{m,k} \gamma_k \le 1$. -/
theorem integral_norm_sq_downlinkTransmitSignal_le_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M K : ℕ} {pd : ℝ} (hpd : 0 < pd)
    {η : Fin M → Fin K → ℝ} {m : Fin M} (hη : ∀ k, 0 ≤ η m k) {γ : Fin K → ℝ}
    {gHat : Fin M → Fin K → Ω → ℂ} {s : Fin K → Ω → ℂ}
    (hgHat_mem : ∀ k, MemLp (gHat m k) 2 P) (hgHat_var : ∀ k, ∫ ω, ‖gHat m k ω‖ ^ 2 ∂P = γ k)
    (hs_mem : ∀ k, MemLp (s k) 2 P) (hs_mean : ∀ k, ∫ ω, s k ω ∂P = 0)
    (hs_var : ∀ k, ∫ ω, ‖s k ω‖ ^ 2 ∂P = 1) (hs_indep : iIndepFun s P)
    (hgHat_s : (fun ω k ↦ gHat m k ω) ⟂ᵢ[P] (fun ω k ↦ s k ω)) :
    ∫ ω, ‖downlinkTransmitSignal pd η gHat s m ω‖ ^ 2 ∂P ≤ pd ↔
      ∑ k : Fin K, η m k * γ k ≤ 1 := by
  rw [integral_norm_sq_downlinkTransmitSignal hpd.le hη hgHat_mem hgHat_var hs_mem hs_mean
    hs_var hs_indep hgHat_s]
  nth_rw 2 [← mul_one pd]; exact mul_le_mul_iff_right₀ hpd

/-! ### Section IV & Appendix A: Effective-noise orthogonality and variance decomposition -/

/-- Beamforming gain uncertainty $\mathcal{B}_k$ belongs to $L^2(P)$. -/
theorem memLp_beamformingUncertainty {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M K : ℕ} (pd : ℝ) (η : Fin M → Fin K → ℝ)
    {g gHat : Fin M → Fin K → Ω → ℂ} (k : Fin K)
    (hbi_mem : ∀ m, MemLp (fun ω ↦ g m k ω * star (gHat m k ω)) 2 P) :
    MemLp (beamformingUncertainty P pd η g gHat k) 2 P := by
  have hsum := memLp_finsetSum Finset.univ fun m _ ↦
    (hbi_mem m).const_mul (Real.sqrt (η m k) : ℂ)
  have hrew : beamformingUncertainty P pd η g gHat k = fun ω ↦ (Real.sqrt pd : ℂ) *
      ((∑ m : Fin M, (Real.sqrt (η m k) : ℂ) * (g m k ω * star (gHat m k ω))) -
        ∫ ω', (∑ m : Fin M, (Real.sqrt (η m k) : ℂ) * g m k ω' * star (gHat m k ω')) ∂P) := by
    funext ω; rw [beamformingUncertainty_apply]; simp only [mul_assoc]
  exact hrew ▸ (hsum.sub (memLp_const _)).const_mul _

/-- Beamforming gain uncertainty $\mathcal{B}_k$ has zero expectation under $P$. -/
theorem integral_beamformingUncertainty_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M K : ℕ} (pd : ℝ) (η : Fin M → Fin K → ℝ)
    {g gHat : Fin M → Fin K → Ω → ℂ} (k : Fin K)
    (hbi_mem : ∀ m, MemLp (fun ω ↦ g m k ω * star (gHat m k ω)) 2 P) :
    ∫ ω, beamformingUncertainty P pd η g gHat k ω ∂P = 0 := by
  have hZ_int : Integrable
      (fun ω ↦ ∑ m : Fin M, (Real.sqrt (η m k) : ℂ) * g m k ω * star (gHat m k ω)) P :=
    integrable_finsetSum Finset.univ fun m _ ↦ by
      simpa only [mul_assoc] using ((hbi_mem m).integrable one_le_two).const_mul _
  rw [funext (beamformingUncertainty_apply P pd η g gHat k), integral_const_mul,
    integral_sub hZ_int (integrable_const _), integral_const, probReal_univ, one_smul, sub_self,
    mul_zero]

/-- Multi-user interference coefficient $\mathcal{U}_{kk'}$ belongs to $L^2(P)$. -/
theorem memLp_multiUserInterference {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M K : ℕ} (pd : ℝ) (η : Fin M → Fin K → ℝ)
    {g gHat : Fin M → Fin K → Ω → ℂ} (k k' : Fin K)
    (hbi_mem : ∀ m, MemLp (fun ω ↦ g m k ω * star (gHat m k' ω)) 2 P) :
    MemLp (multiUserInterference pd η g gHat k k') 2 P := by
  have hrew : multiUserInterference pd η g gHat k k' = fun ω ↦ (Real.sqrt pd : ℂ) *
      ∑ m : Fin M, (Real.sqrt (η m k') : ℂ) * (g m k ω * star (gHat m k' ω)) := by
    funext ω; rw [multiUserInterference_apply]; simp only [mul_assoc]
  exact hrew ▸ (memLp_finsetSum Finset.univ fun m _ ↦ (hbi_mem m).const_mul _).const_mul _

/-- Achievable user rate $R_k$ is nonnegative whenever $\mathrm{Var}(E_k) > 0$. -/
theorem achievableRate_nonneg {Ω : Type*} [MeasurableSpace Ω] {M K : ℕ}
    {P : Measure Ω} {pd : ℝ} {η : Fin M → Fin K → ℝ}
    {g gHat : Fin M → Fin K → Ω → ℂ} {s n : Fin K → Ω → ℂ} {k : Fin K}
    (hvar : 0 < effectiveNoiseVar P pd η g gHat s n k) :
    0 ≤ achievableRate P pd η g gHat s n k := by
  rw [achievableRate_apply, Real.logb]
  exact div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hvar.le)))
    (Real.log_pos one_lt_two).le

section EffectiveNoiseAndShannon
private noncomputable def uiMap {M K : ℕ} (pd : ℝ) (η : Fin M → Fin K → ℝ) (k k' : Fin K)
    (p : (Fin M → Fin K → ℂ) × (Fin M → Fin K → ℂ)) : ℂ :=
  (Real.sqrt pd : ℂ) * ∑ m : Fin M, (Real.sqrt (η m k') : ℂ) * p.1 m k * star (p.2 m k')
private lemma measurable_uiMap {M K : ℕ} (pd : ℝ) (η : Fin M → Fin K → ℝ) (k k' : Fin K) :
    Measurable (uiMap pd η k k') := by
  change Measurable fun p : (Fin M → Fin K → ℂ) × (Fin M → Fin K → ℂ) ↦
    (Real.sqrt pd : ℂ) * ∑ m : Fin M, (Real.sqrt (η m k') : ℂ) * p.1 m k * star (p.2 m k')
  fun_prop
private noncomputable def channelGainCoeff {Ω : Type*} [MeasurableSpace Ω] {M K : ℕ}
    (P : Measure Ω) (pd : ℝ) (η : Fin M → Fin K → ℝ) (g gHat : Fin M → Fin K → Ω → ℂ)
    (k k' : Fin K) : Ω → ℂ :=
  if k' = k then beamformingUncertainty P pd η g gHat k
  else multiUserInterference pd η g gHat k k'
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M K : ℕ}
  (pd : ℝ) (η : Fin M → Fin K → ℝ) {g gHat : Fin M → Fin K → Ω → ℂ}
  {s n : Fin K → Ω → ℂ} (k : Fin K)
private noncomputable def interfSum (P : Measure Ω) (pd : ℝ) (η : Fin M → Fin K → ℝ)
    (g gHat : Fin M → Fin K → Ω → ℂ) (s : Fin K → Ω → ℂ) (k : Fin K) (ω : Ω) : ℂ :=
  ∑ k' : Fin K, channelGainCoeff P pd η g gHat k k' ω * s k' ω
private lemma effectiveNoise_eq_interfSum_add_noise (ω : Ω) :
    effectiveNoise P pd η g gHat s n k ω = interfSum P pd η g gHat s k ω + n k ω := by
  rw [effectiveNoise_eq_decomp, interfSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  congr 1; congr 1
  · simp [channelGainCoeff]
  · exact Finset.sum_congr rfl fun k' hk' ↦ by simp [channelGainCoeff, Finset.ne_of_mem_erase hk']
private lemma measurable_channelGainCoeff_map (k' : Fin K) :
    ∃ φ : ((Fin M → Fin K → ℂ) × (Fin M → Fin K → ℂ)) → ℂ, Measurable φ ∧
      channelGainCoeff P pd η g gHat k k' =
        φ ∘ fun ω ↦ (fun m j ↦ g m j ω, fun m j ↦ gHat m j ω) := by
  by_cases h : k' = k
  · let c : ℂ := ∫ ω',
      (∑ m : Fin M, (Real.sqrt (η m k) : ℂ) * g m k ω' * star (gHat m k ω')) ∂P
    refine ⟨fun p ↦ uiMap pd η k k p - (Real.sqrt pd : ℂ) * c,
      (measurable_uiMap pd η k k).sub measurable_const, ?_⟩
    funext ω; simp [channelGainCoeff, h, beamformingUncertainty_apply, uiMap, mul_sub, c]
  · refine ⟨uiMap pd η k k', measurable_uiMap pd η k k', ?_⟩
    funext ω; simp [channelGainCoeff, h, multiUserInterference_apply, uiMap]
private lemma indepFun_channelGainCoeff_symbol (k' : Fin K)
    {β : Type*} [MeasurableSpace β] {ψ : (Fin K → ℂ) → β} (hψ : Measurable ψ)
    (hgh_s : (fun ω ↦ (fun m j ↦ g m j ω, fun m j ↦ gHat m j ω)) ⟂ᵢ[P] (fun ω j ↦ s j ω)) :
    channelGainCoeff P pd η g gHat k k' ⟂ᵢ[P] (fun ω ↦ ψ (fun j ↦ s j ω)) := by
  obtain ⟨φ, hφ_meas, hφ_eq⟩ :=
    measurable_channelGainCoeff_map (P := P) pd η (g := g) (gHat := gHat) k k'
  exact hφ_eq ▸ hgh_s.comp hφ_meas hψ
private lemma indepFun_interfSum_sub_noise (c : ℂ)
    (hghs_n : (fun ω ↦ ((fun m j ↦ g m j ω, fun m j ↦ gHat m j ω), fun j ↦ s j ω)) ⟂ᵢ[P] n k) :
    (fun ω ↦ interfSum P pd η g gHat s k ω - c) ⟂ᵢ[P] (fun ω ↦ star (n k ω)) := by
  choose φ hφ_meas hφ_eq using
    fun k' ↦ measurable_channelGainCoeff_map (P := P) pd η (g := g) (gHat := gHat) k k'
  have heq : (fun ω ↦ interfSum P pd η g gHat s k ω - c) =
      (fun q : ((Fin M → Fin K → ℂ) × (Fin M → Fin K → ℂ)) × (Fin K → ℂ) ↦
        (∑ k' : Fin K, φ k' q.1 * q.2 k') - c) ∘
      fun ω ↦ ((fun m j ↦ g m j ω, fun m j ↦ gHat m j ω), fun j ↦ s j ω) := by
    funext ω; simp only [interfSum, Function.comp_apply, hφ_eq]
  exact heq ▸ hghs_n.comp (by fun_prop) continuous_star.measurable
variable [IsProbabilityMeasure P]
private lemma memLp_channelGainCoeff (k' : Fin K)
    (hbi_mem : ∀ m k', MemLp (fun ω ↦ g m k ω * star (gHat m k' ω)) 2 P) :
    MemLp (channelGainCoeff P pd η g gHat k k') 2 P := by
  by_cases h : k' = k
  · simp only [channelGainCoeff, h, ↓reduceIte]
    exact memLp_beamformingUncertainty pd η k fun m ↦ hbi_mem m k
  · simp only [channelGainCoeff, h, ↓reduceIte]
    exact memLp_multiUserInterference pd η k k' fun m ↦ hbi_mem m k'
private lemma memLp_channelGainCoeff_mul (k' : Fin K)
    (hbi_mem : ∀ m k', MemLp (fun ω ↦ g m k ω * star (gHat m k' ω)) 2 P)
    (hs_mem : ∀ k', MemLp (s k') 2 P)
    (hgh_s : (fun ω ↦ (fun m j ↦ g m j ω, fun m j ↦ gHat m j ω)) ⟂ᵢ[P] (fun ω j ↦ s j ω)) :
    MemLp (fun ω ↦ channelGainCoeff P pd η g gHat k k' ω * s k' ω) 2 P :=
  (memLp_and_integral_norm_sq_mul_of_indepFun
    (indepFun_channelGainCoeff_symbol pd η k k' (measurable_pi_apply k') hgh_s)
    (memLp_channelGainCoeff pd η k k' hbi_mem) (hs_mem k')).1
private lemma memLp_interfSum
    (hbi_mem : ∀ m k', MemLp (fun ω ↦ g m k ω * star (gHat m k' ω)) 2 P)
    (hs_mem : ∀ k', MemLp (s k') 2 P)
    (hgh_s : (fun ω ↦ (fun m j ↦ g m j ω, fun m j ↦ gHat m j ω)) ⟂ᵢ[P] (fun ω j ↦ s j ω)) :
    MemLp (interfSum P pd η g gHat s k) 2 P :=
  memLp_finsetSum Finset.univ fun k' _ ↦ memLp_channelGainCoeff_mul pd η k k' hbi_mem hs_mem hgh_s

/-- Effective downlink noise $E_k$ belongs to $L^2(P)$. -/
theorem memLp_effectiveNoise
    (hbi_mem : ∀ m k', MemLp (fun ω ↦ g m k ω * star (gHat m k' ω)) 2 P)
    (hs_mem : ∀ k', MemLp (s k') 2 P) (hn_law : HasLaw (n k) (complexGaussian1D 0 1) P)
    (hgh_s : (fun ω ↦ (fun m j ↦ g m j ω, fun m j ↦ gHat m j ω)) ⟂ᵢ[P] (fun ω j ↦ s j ω)) :
    MemLp (effectiveNoise P pd η g gHat s n k) 2 P := by
  rw [funext (effectiveNoise_eq_interfSum_add_noise pd η k)]
  exact (memLp_interfSum pd η k hbi_mem hs_mem hgh_s).add
    (memLp_and_moments_of_hasLaw_complexGaussian1D_unit hn_law).1

/-- Effective downlink noise $E_k$ has zero expectation $\mathbb{E}[E_k] = 0$. -/
theorem integral_effectiveNoise_eq_zero
    (hbi_mem : ∀ m k', MemLp (fun ω ↦ g m k ω * star (gHat m k' ω)) 2 P)
    (hs_mem : ∀ k', MemLp (s k') 2 P) (hs_mean : ∀ k', ∫ ω, s k' ω ∂P = 0)
    (hn_law : HasLaw (n k) (complexGaussian1D 0 1) P)
    (hgh_s : (fun ω ↦ (fun m j ↦ g m j ω, fun m j ↦ gHat m j ω)) ⟂ᵢ[P] (fun ω j ↦ s j ω)) :
    ∫ ω, effectiveNoise P pd η g gHat s n k ω ∂P = 0 := by
  obtain ⟨hn_mem, hn_mean, _⟩ := memLp_and_moments_of_hasLaw_complexGaussian1D_unit hn_law
  have hterm_int : ∀ k', Integrable (fun ω ↦ channelGainCoeff P pd η g gHat k k' ω * s k' ω) P :=
    fun k' ↦ (memLp_channelGainCoeff_mul pd η k k' hbi_mem hs_mem hgh_s).integrable one_le_two
  rw [funext (effectiveNoise_eq_interfSum_add_noise pd η k),
    integral_add ((memLp_interfSum pd η k hbi_mem hs_mem hgh_s).integrable one_le_two)
      (hn_mem.integrable one_le_two)]
  dsimp only [interfSum]
  rw [integral_finsetSum Finset.univ fun k' _ ↦ hterm_int k', hn_mean, add_zero]
  refine Finset.sum_eq_zero fun k' _ ↦ ?_
  rw [(indepFun_channelGainCoeff_symbol pd η k k' (measurable_pi_apply k')
      hgh_s).integral_fun_mul_eq_mul_integral
    (memLp_channelGainCoeff pd η k k' hbi_mem).aestronglyMeasurable
    (hs_mem k').aestronglyMeasurable, hs_mean k', mul_zero]

/-- Effective noise $E_k$ is uncorrelated with $s_k$: $\mathbb{E}[E_k\overline{s_k}] = 0$. -/
theorem uncorrelated_effectiveNoise_symbol
    (hbi_mem : ∀ m k', MemLp (fun ω ↦ g m k ω * star (gHat m k' ω)) 2 P)
    (hs_mem : ∀ k', MemLp (s k') 2 P) (hs_mean : ∀ k', ∫ ω, s k' ω ∂P = 0)
    (hs_indep : iIndepFun s P) (hn_law : HasLaw (n k) (complexGaussian1D 0 1) P)
    (hgh_s : (fun ω ↦ (fun m j ↦ g m j ω, fun m j ↦ gHat m j ω)) ⟂ᵢ[P] (fun ω j ↦ s j ω))
    (hghs_n : (fun ω ↦ ((fun m j ↦ g m j ω, fun m j ↦ gHat m j ω), fun j ↦ s j ω)) ⟂ᵢ[P] n k) :
    ∫ ω, effectiveNoise P pd η g gHat s n k ω * star (s k ω) ∂P = 0 := by
  obtain ⟨hn_mem, hn_mean, _⟩ := memLp_and_moments_of_hasLaw_complexGaussian1D_unit hn_law
  have hsk_star := memLp_star_of_memLp (hs_mem k)
  have hterm_int : ∀ k', Integrable
      (fun ω ↦ (channelGainCoeff P pd η g gHat k k' ω * s k' ω) * star (s k ω)) P :=
    fun k' ↦ integrable_mul_star_of_memLp
      (memLp_channelGainCoeff_mul pd η k k' hbi_mem hs_mem hgh_s) (hs_mem k)
  rw [(by funext ω; rw [effectiveNoise_eq_interfSum_add_noise, interfSum, add_mul, Finset.sum_mul] :
      (fun ω ↦ effectiveNoise P pd η g gHat s n k ω * star (s k ω)) = fun ω ↦
        (∑ k' : Fin K, (channelGainCoeff P pd η g gHat k k' ω * s k' ω) * star (s k ω)) +
          n k ω * star (s k ω)),
    integral_add (integrable_finsetSum Finset.univ fun k' _ ↦ hterm_int k')
      (integrable_mul_star_of_memLp hn_mem (hs_mem k)),
    integral_finsetSum Finset.univ fun k' _ ↦ hterm_int k']
  have hsum_zero : (∑ k' : Fin K,
      ∫ ω, (channelGainCoeff P pd η g gHat k k' ω * s k' ω) * star (s k ω) ∂P) = 0 := by
    refine Finset.sum_eq_zero fun k' _ ↦ ?_
    have hind := indepFun_channelGainCoeff_symbol pd η k k'
      (ψ := fun z : Fin K → ℂ ↦ z k' * star (z k)) (by fun_prop) hgh_s
    rw [funext fun _ ↦ mul_assoc _ _ _, hind.integral_fun_mul_eq_mul_integral
      (memLp_channelGainCoeff pd η k k' hbi_mem).aestronglyMeasurable
      ((hs_mem k').aestronglyMeasurable.mul hsk_star.aestronglyMeasurable)]
    by_cases hkk' : k' = k
    · subst hkk'; simp only [channelGainCoeff, ↓reduceIte]
      rw [integral_beamformingUncertainty_eq_zero pd η k' fun m ↦ hbi_mem m k', zero_mul]
    · rw [integral_mul_star_eq_zero_of_ne hs_mem hs_mean hs_indep hkk', mul_zero]
  have hns_indep : n k ⟂ᵢ[P] (fun ω ↦ star (s k ω)) :=
    (hghs_n.comp (φ := fun q : ((Fin M → Fin K → ℂ) × (Fin M → Fin K → ℂ)) × (Fin K → ℂ) ↦
      star (q.2 k)) (ψ := id) (by fun_prop) measurable_id).symm
  rw [hsum_zero, hns_indep.integral_fun_mul_eq_mul_integral hn_mem.aestronglyMeasurable
    hsk_star.aestronglyMeasurable, hn_mean, zero_mul, add_zero]

/-- Effective noise $E_k$ is uncorrelated with $\mathcal{D}_k s_k$. -/
theorem uncorrelated_effectiveNoise_desiredSignal
    (hbi_mem : ∀ m k', MemLp (fun ω ↦ g m k ω * star (gHat m k' ω)) 2 P)
    (hs_mem : ∀ k', MemLp (s k') 2 P) (hs_mean : ∀ k', ∫ ω, s k' ω ∂P = 0)
    (hs_indep : iIndepFun s P) (hn_law : HasLaw (n k) (complexGaussian1D 0 1) P)
    (hgh_s : (fun ω ↦ (fun m j ↦ g m j ω, fun m j ↦ gHat m j ω)) ⟂ᵢ[P] (fun ω j ↦ s j ω))
    (hghs_n : (fun ω ↦ ((fun m j ↦ g m j ω, fun m j ↦ gHat m j ω), fun j ↦ s j ω)) ⟂ᵢ[P] n k) :
    ∫ ω, effectiveNoise P pd η g gHat s n k ω *
      star (desiredSignalGain P pd η g gHat k * s k ω) ∂P = 0 := by
  rw [(by funext ω; rw [star_mul']; ring :
      (fun ω ↦ effectiveNoise P pd η g gHat s n k ω *
          star (desiredSignalGain P pd η g gHat k * s k ω)) =
        fun ω ↦ star (desiredSignalGain P pd η g gHat k) *
          (effectiveNoise P pd η g gHat s n k ω * star (s k ω))),
    integral_const_mul,
    uncorrelated_effectiveNoise_symbol pd η k hbi_mem hs_mem hs_mean hs_indep hn_law hgh_s hghs_n,
    mul_zero]

/-- Because $\mathbb{E}[E_k] = 0$, `effectiveNoiseVar` equals $\int \|E_k(\omega)\|^2\,dP$. -/
theorem effectiveNoiseVar_eq_integral_norm_sq
    (hbi_mem : ∀ m k', MemLp (fun ω ↦ g m k ω * star (gHat m k' ω)) 2 P)
    (hs_mem : ∀ k', MemLp (s k') 2 P) (hs_mean : ∀ k', ∫ ω, s k' ω ∂P = 0)
    (hn_law : HasLaw (n k) (complexGaussian1D 0 1) P)
    (hgh_s : (fun ω ↦ (fun m j ↦ g m j ω, fun m j ↦ gHat m j ω)) ⟂ᵢ[P] (fun ω j ↦ s j ω)) :
    effectiveNoiseVar P pd η g gHat s n k =
      ∫ ω, ‖effectiveNoise P pd η g gHat s n k ω‖ ^ 2 ∂P := by
  rw [effectiveNoiseVar_apply, integral_effectiveNoise_eq_zero pd η k hbi_mem hs_mem hs_mean
    hn_law hgh_s]; simp only [sub_zero]

/-- Exact Appendix A orthogonal variance decomposition of the effective downlink noise $E_k$. -/
theorem effectiveNoiseVar_eq_decomp
    (hbi_mem : ∀ m k', MemLp (fun ω ↦ g m k ω * star (gHat m k' ω)) 2 P)
    (hs_mem : ∀ k', MemLp (s k') 2 P) (hs_mean : ∀ k', ∫ ω, s k' ω ∂P = 0)
    (hs_var : ∀ k', ∫ ω, ‖s k' ω‖ ^ 2 ∂P = 1) (hs_indep : iIndepFun s P)
    (hn_law : HasLaw (n k) (complexGaussian1D 0 1) P)
    (hgh_s : (fun ω ↦ (fun m j ↦ g m j ω, fun m j ↦ gHat m j ω)) ⟂ᵢ[P] (fun ω j ↦ s j ω))
    (hghs_n : (fun ω ↦ ((fun m j ↦ g m j ω, fun m j ↦ gHat m j ω), fun j ↦ s j ω)) ⟂ᵢ[P] n k) :
    effectiveNoiseVar P pd η g gHat s n k =
      (∫ ω, ‖beamformingUncertainty P pd η g gHat k ω‖ ^ 2 ∂P) +
        (∑ k' ∈ Finset.univ.erase k,
          ∫ ω, ‖multiUserInterference pd η g gHat k k' ω‖ ^ 2 ∂P) + 1 := by
  obtain ⟨hn_mem, hn_mean, hn_var⟩ := memLp_and_moments_of_hasLaw_complexGaussian1D_unit hn_law
  have hW_mem := memLp_interfSum pd η k hbi_mem hs_mem hgh_s
  have hWn_orth : ∫ ω, interfSum P pd η g gHat s k ω * star (n k ω) ∂P = 0 := by
    have hind := indepFun_interfSum_sub_noise (P := P) pd η (g := g) (gHat := gHat)
      (s := s) (n := n) k 0 hghs_n
    simp only [sub_zero] at hind
    rw [hind.integral_fun_mul_eq_mul_integral hW_mem.aestronglyMeasurable
      (memLp_star_of_memLp hn_mem).aestronglyMeasurable, integral_star_eq_zero hn_mean, mul_zero]
  rw [effectiveNoiseVar_eq_integral_norm_sq pd η k hbi_mem hs_mem hs_mean hn_law hgh_s,
    (funext fun ω ↦ by rw [effectiveNoise_eq_interfSum_add_noise] :
      (fun ω ↦ ‖effectiveNoise P pd η g gHat s n k ω‖ ^ 2) =
        fun ω ↦ ‖interfSum P pd η g gHat s k ω + n k ω‖ ^ 2),
    integral_norm_add_sq_of_uncorr hW_mem hn_mem hWn_orth, hn_var]
  dsimp only [interfSum]
  rw [integral_norm_sum_mul_symbol_sq
      (fun k' ↦ measurable_channelGainCoeff_map (P := P) pd η (g := g) (gHat := gHat) k k')
      (fun k' ↦ memLp_channelGainCoeff pd η k k' hbi_mem) hs_mem hs_mean hs_var hs_indep hgh_s]
  congr 1; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]; congr 1
  · simp [channelGainCoeff]
  · exact Finset.sum_congr rfl fun k' hk' ↦ by simp [channelGainCoeff, Finset.ne_of_mem_erase hk']

/-- Independent $\mathcal{CN}(0, 1)$ receiver noise $n_k$ enforces $1 \le \mathrm{Var}(E_k)$. -/
theorem one_le_effectiveNoiseVar
    (hbi_mem : ∀ m k', MemLp (fun ω ↦ g m k ω * star (gHat m k' ω)) 2 P)
    (hs_mem : ∀ k', MemLp (s k') 2 P) (hn_law : HasLaw (n k) (complexGaussian1D 0 1) P)
    (hgh_s : (fun ω ↦ (fun m j ↦ g m j ω, fun m j ↦ gHat m j ω)) ⟂ᵢ[P] (fun ω j ↦ s j ω))
    (hghs_n : (fun ω ↦ ((fun m j ↦ g m j ω, fun m j ↦ gHat m j ω), fun j ↦ s j ω)) ⟂ᵢ[P] n k) :
    1 ≤ effectiveNoiseVar P pd η g gHat s n k := by
  obtain ⟨hn_mem, hn_mean, hn_var⟩ := memLp_and_moments_of_hasLaw_complexGaussian1D_unit hn_law
  have hW_mem := memLp_interfSum pd η k hbi_mem hs_mem hgh_s
  let Wc : Ω → ℂ := fun ω ↦ interfSum P pd η g gHat s k ω - ∫ ω', interfSum P pd η g gHat s k ω' ∂P
  have hWc_mem : MemLp Wc 2 P := hW_mem.sub (memLp_const _)
  have hE_sub : (fun ω ↦ ‖effectiveNoise P pd η g gHat s n k ω -
        ∫ ω', effectiveNoise P pd η g gHat s n k ω' ∂P‖ ^ 2) = fun ω ↦ ‖Wc ω + n k ω‖ ^ 2 := by
    have hmean : ∫ ω', effectiveNoise P pd η g gHat s n k ω' ∂P =
        ∫ ω', interfSum P pd η g gHat s k ω' ∂P := by
      rw [funext (effectiveNoise_eq_interfSum_add_noise pd η k),
        integral_add (hW_mem.integrable one_le_two) (hn_mem.integrable one_le_two), hn_mean,
        add_zero]
    funext ω; rw [effectiveNoise_eq_interfSum_add_noise, hmean]; dsimp only [Wc]; ring_nf
  have hWcn_orth : ∫ ω, Wc ω * star (n k ω) ∂P = 0 := by
    rw [(indepFun_interfSum_sub_noise (P := P) pd η (g := g) (gHat := gHat)
        (s := s) (n := n) k _ hghs_n).integral_fun_mul_eq_mul_integral
      hWc_mem.aestronglyMeasurable (memLp_star_of_memLp hn_mem).aestronglyMeasurable,
      integral_star_eq_zero hn_mean, mul_zero]
  rw [effectiveNoiseVar_apply, hE_sub, integral_norm_add_sq_of_uncorr hWc_mem hn_mem hWcn_orth,
    hn_var]
  exact le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _)

/-- The effective downlink noise variance is strictly positive: $0 < \mathrm{Var}(E_k)$. -/
theorem effectiveNoiseVar_pos
    (hbi_mem : ∀ m k', MemLp (fun ω ↦ g m k ω * star (gHat m k' ω)) 2 P)
    (hs_mem : ∀ k', MemLp (s k') 2 P) (hn_law : HasLaw (n k) (complexGaussian1D 0 1) P)
    (hgh_s : (fun ω ↦ (fun m j ↦ g m j ω, fun m j ↦ gHat m j ω)) ⟂ᵢ[P] (fun ω j ↦ s j ω))
    (hghs_n : (fun ω ↦ ((fun m j ↦ g m j ω, fun m j ↦ gHat m j ω), fun j ↦ s j ω)) ⟂ᵢ[P] n k) :
    0 < effectiveNoiseVar P pd η g gHat s n k :=
  zero_lt_one.trans_le (one_le_effectiveNoiseVar pd η k hbi_mem hs_mem hn_law hgh_s hghs_n)

/-! ### Section IV: Automatic mutual-information finiteness and Shannon lower bound -/

/-- Under $L^2$ channel-estimate products and independent $\mathcal{CN}(0, 1)$ receiver noise $n_k$,
the mutual information $I(s_k; r_k)$ is automatically finite. -/
theorem mutualInfoRV_downlinkReceivedSignal_ne_top
    (hbi_mem : ∀ m k', MemLp (fun ω ↦ g m k ω * star (gHat m k' ω)) 2 P)
    (hs_law : ∀ k', HasLaw (s k') (complexGaussian1D 0 1) P)
    (hn_law : HasLaw (n k) (complexGaussian1D 0 1) P)
    (hgh_s : (fun ω ↦ (fun m j ↦ g m j ω, fun m j ↦ gHat m j ω)) ⟂ᵢ[P] (fun ω j ↦ s j ω))
    (hghs_n : (fun ω ↦ ((fun m j ↦ g m j ω, fun m j ↦ gHat m j ω), fun j ↦ s j ω)) ⟂ᵢ[P] n k) :
    mutualInfoRV (s k) (downlinkReceivedSignal pd η g gHat s n k) P ≠ ∞ := by
  let X : Ω → ℂ := fun ω ↦ ∑ k' : Fin K, multiUserInterference pd η g gHat k k' ω * s k' ω
  have hX_add : downlinkReceivedSignal pd η g gHat s n k = fun ω ↦ X ω + n k ω := by
    funext ω; rw [downlinkReceivedSignal_eq_doubleSum, Finset.sum_comm]; congr 1
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k' _ ↦ by
      rw [multiUserInterference_apply, mul_assoc, Finset.sum_mul]
  have hs_mem : ∀ k', MemLp (s k') 2 P :=
    fun k' ↦ (memLp_and_moments_of_hasLaw_complexGaussian1D_unit (hs_law k')).1
  have hU_eq : ∀ k', multiUserInterference pd η g gHat k k' =
      uiMap pd η k k' ∘ fun ω ↦ (fun m j ↦ g m j ω, fun m j ↦ gHat m j ω) := fun k' ↦ by
    funext ω; simp [multiUserInterference_apply, uiMap]
  have hX_mem : MemLp X 2 P := memLp_finsetSum Finset.univ fun k' _ ↦
    (memLp_and_integral_norm_sq_mul_of_indepFun
      (hU_eq k' ▸ hgh_s.comp (measurable_uiMap pd η k k') (measurable_pi_apply k'))
      (memLp_multiUserInterference pd η k k' fun m ↦ hbi_mem m k') (hs_mem k')).1
  have hSX_n : (fun ω ↦ (s k ω, X ω)) ⟂ᵢ[P] n k := by
    have hSX_eq : (fun ω ↦ (s k ω, X ω)) =
        (fun q : ((Fin M → Fin K → ℂ) × (Fin M → Fin K → ℂ)) × (Fin K → ℂ) ↦
          (q.2 k, ∑ k' : Fin K, uiMap pd η k k' q.1 * q.2 k')) ∘
          fun ω ↦ ((fun m j ↦ g m j ω, fun m j ↦ gHat m j ω), fun j ↦ s j ω) := by
      funext ω; simp [X, multiUserInterference_apply, uiMap]
    exact hSX_eq ▸ hghs_n.comp (((measurable_pi_apply k).comp measurable_snd).prodMk
      (Finset.measurable_sum _ fun k' _ ↦ ((measurable_uiMap pd η k k').comp measurable_fst).mul
        ((measurable_pi_apply k').comp measurable_snd))) measurable_id
  have hSX_meas := (hs_law k).aemeasurable.prodMk hX_mem.aestronglyMeasurable.aemeasurable
  let μSX : Measure (ℂ × ℂ) := P.map fun ω ↦ (s k ω, X ω)
  have _ : IsProbabilityMeasure μSX :=
    (Measure.isProbabilityMeasure_map_iff hSX_meas).mpr inferInstance
  let κ : Kernel (ℂ × ℂ) ℂ := (complexAWGNKernel 1 1).comap Prod.snd measurable_snd
  let η₀ : Kernel (ℂ × ℂ) ℂ := Kernel.const (ℂ × ℂ) (complexGaussian1D 0 1)
  let Ψ : (ℂ × ℂ) × ℂ → (ℂ × ℂ) × ℂ := fun q ↦ (q.1, q.1.2 + q.2)
  let proj : (ℂ × ℂ) × ℂ → ℂ × ℂ := Prod.map Prod.fst id
  have hΨ : Measurable Ψ := by fun_prop
  have hproj : Measurable proj := measurable_fst.prodMap measurable_id
  have hshear : (μSX.prod (complexGaussian1D 0 1)).map Ψ = μSX ⊗ₘ κ := by
    ext A hA; rw [Measure.map_apply hΨ hA, Measure.prod_apply (hΨ hA), Measure.compProd_apply hA]
    refine lintegral_congr fun p ↦ ?_
    change (complexGaussian1D 0 1) ((fun e : ℂ ↦ p.2 + e) ⁻¹' (Prod.mk p ⁻¹' A)) = _
    rw [← Measure.map_apply (by fun_prop) (hA.preimage measurable_prodMk_left),
      map_add_const_complexGaussian1D_zero_one p.2, Kernel.comap_apply, complexAWGNKernel_apply,
      one_mul]
  let ρ : Measure (ℂ × ℂ) := P.map fun ω ↦ (s k ω, downlinkReceivedSignal pd η g gHat s n k ω)
  have hY_meas : AEMeasurable (downlinkReceivedSignal pd η g gHat s n k) P :=
    hX_add ▸ hX_mem.aestronglyMeasurable.aemeasurable.add hn_law.aemeasurable
  have _ : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff ((hs_law k).aemeasurable.prodMk hY_meas)).mpr
      inferInstance
  have hmap_κ : (μSX ⊗ₘ κ).map proj = ρ := by
    rw [← hshear, Measure.map_map hproj hΨ, ← hn_law.map_eq,
      ← hSX_n.map_prod_eq_prod_map_map hSX_meas hn_law.aemeasurable,
      AEMeasurable.map_map_of_aemeasurable (hproj.comp hΨ).aemeasurable
        (hSX_meas.prodMk hn_law.aemeasurable)]
    dsimp only [ρ]; rw [hX_add]; rfl
  have hmap_η₀ : (μSX ⊗ₘ η₀).map proj = ρ.fst.prod (complexGaussian1D 0 1) := by
    rw [Measure.compProd_const, ← Measure.map_prod_map _ _ measurable_fst measurable_id,
      Measure.map_id, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hSX_meas,
      Measure.fst_map_prodMk₀ (hs_law k).aemeasurable hY_meas]; rfl
  have hkl_slice : ∀ p : ℂ × ℂ, klDiv (κ p) (η₀ p) = ENNReal.ofReal (‖p.2‖ ^ 2) := fun p ↦ by
    rw [Kernel.comap_apply, Kernel.const_apply, complexAWGNKernel_apply, one_mul,
      klDiv_complexGaussian1D p.2 0 zero_lt_one zero_lt_one]
    congr 1; rw [div_self one_ne_zero, Real.log_one, sub_zero, div_one]; ring
  have hX_sq_int := (memLp_two_iff_integrable_sq_norm hX_mem.aestronglyMeasurable).mp hX_mem
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∫ ω, ‖X ω‖ ^ 2 ∂P)) ?_
  calc
    mutualInfoRV (s k) (downlinkReceivedSignal pd η g gHat s n k) P = mutualInfo ρ :=
        mutualInfoRV_def _ _ _
    _ ≤ klDiv ρ (ρ.fst.prod (complexGaussian1D 0 1)) := mutualInfo_le_klDiv_fst_prod ρ _
    _ = klDiv ((μSX ⊗ₘ κ).map proj) ((μSX ⊗ₘ η₀).map proj) := by rw [hmap_κ, hmap_η₀]
    _ ≤ klDiv (μSX ⊗ₘ κ) (μSX ⊗ₘ η₀) := klDiv_map_le (μSX ⊗ₘ κ) (μSX ⊗ₘ η₀) hproj
    _ = ∫⁻ p, klDiv (κ p) (η₀ p) ∂μSX := TauCeti.klDiv_compProd_right
    _ = ∫⁻ p, ENNReal.ofReal (‖p.2‖ ^ 2) ∂μSX := lintegral_congr hkl_slice
    _ = ∫⁻ ω, ENNReal.ofReal (‖X ω‖ ^ 2) ∂P := lintegral_map'
        ((by fun_prop : Measurable fun p : ℂ × ℂ ↦ ENNReal.ofReal (‖p.2‖ ^ 2)).aemeasurable)
        hSX_meas
    _ = ENNReal.ofReal (∫ ω, ‖X ω‖ ^ 2 ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hX_sq_int (ae_of_all _ fun _ ↦ sq_nonneg _)).symm

/-- **Shannon mutual-information lower bound** (in nats, `ℝ≥0∞` form):
$\mathrm{ofReal}(R_k \log 2) \le I(s_k; r_k)$. -/
theorem ofReal_achievableRate_mul_log_two_le_mutualInfoRV
    (hbi_mem : ∀ m k', MemLp (fun ω ↦ g m k ω * star (gHat m k' ω)) 2 P)
    (hs_law : ∀ k', HasLaw (s k') (complexGaussian1D 0 1) P) (hs_indep : iIndepFun s P)
    (hn_law : HasLaw (n k) (complexGaussian1D 0 1) P)
    (hgh_s : (fun ω ↦ (fun m j ↦ g m j ω, fun m j ↦ gHat m j ω)) ⟂ᵢ[P] (fun ω j ↦ s j ω))
    (hghs_n : (fun ω ↦ ((fun m j ↦ g m j ω, fun m j ↦ gHat m j ω), fun j ↦ s j ω)) ⟂ᵢ[P] n k) :
    ENNReal.ofReal (achievableRate P pd η g gHat s n k * Real.log 2) ≤
      mutualInfoRV (s k) (downlinkReceivedSignal pd η g gHat s n k) P := by
  have hs_mem : ∀ k', MemLp (s k') 2 P :=
    fun k' ↦ (memLp_and_moments_of_hasLaw_complexGaussian1D_unit (hs_law k')).1
  have hs_mean : ∀ k', ∫ ω, s k' ω ∂P = 0 :=
    fun k' ↦ (memLp_and_moments_of_hasLaw_complexGaussian1D_unit (hs_law k')).2.1
  have hbound := ofReal_complexAWGNCapacityNats_le_mutualInfoRV_unit_of_uncorrelated
    (desiredSignalGain P pd η g gHat k) (effectiveNoiseVar_pos pd η k hbi_mem hs_mem hn_law hgh_s
      hghs_n) (hs_law k) (memLp_effectiveNoise pd η k hbi_mem hs_mem hn_law hgh_s)
    (effectiveNoiseVar_eq_integral_norm_sq pd η k hbi_mem hs_mem hs_mean hn_law hgh_s).symm.le
    (uncorrelated_effectiveNoise_symbol pd η k hbi_mem hs_mem hs_mean hs_indep hn_law hgh_s hghs_n)
  have hsig : (fun ω ↦ desiredSignalGain P pd η g gHat k * s k ω +
        effectiveNoise P pd η g gHat s n k ω) = downlinkReceivedSignal pd η g gHat s n k :=
    funext fun ω ↦ (downlinkReceivedSignal_eq_desired_add_effectiveNoise
      P pd η g gHat s n k ω).symm
  have hcap : achievableRate P pd η g gHat s n k * Real.log 2 =
      complexAWGNCapacityNats (desiredSignalGain P pd η g gHat k) 1
        (effectiveNoiseVar P pd η g gHat s n k) := by
    rw [achievableRate_apply, Real.logb, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne',
      complexAWGNCapacityNats_def, one_mul]
  rwa [hsig, ← hcap] at hbound

/-- **Shannon achievable-rate lower bound** (in bits, `ℝ` form):
$R_k \le I(s_k; r_k) / \log 2$. -/
theorem achievableRate_le_mutualInfoRV_div_log_two
    (hbi_mem : ∀ m k', MemLp (fun ω ↦ g m k ω * star (gHat m k' ω)) 2 P)
    (hs_law : ∀ k', HasLaw (s k') (complexGaussian1D 0 1) P) (hs_indep : iIndepFun s P)
    (hn_law : HasLaw (n k) (complexGaussian1D 0 1) P)
    (hgh_s : (fun ω ↦ (fun m j ↦ g m j ω, fun m j ↦ gHat m j ω)) ⟂ᵢ[P] (fun ω j ↦ s j ω))
    (hghs_n : (fun ω ↦ ((fun m j ↦ g m j ω, fun m j ↦ gHat m j ω), fun j ↦ s j ω)) ⟂ᵢ[P] n k) :
    achievableRate P pd η g gHat s n k ≤
      (mutualInfoRV (s k) (downlinkReceivedSignal pd η g gHat s n k) P).toReal / Real.log 2 := by
  have hle := ENNReal.toReal_mono
    (mutualInfoRV_downlinkReceivedSignal_ne_top pd η k hbi_mem hs_law hn_law hgh_s hghs_n)
    (ofReal_achievableRate_mul_log_two_le_mutualInfoRV pd η k hbi_mem hs_law hs_indep hn_law
      hgh_s hghs_n)
  have hs_mem : ∀ k', MemLp (s k') 2 P :=
    fun k' ↦ (memLp_and_moments_of_hasLaw_complexGaussian1D_unit (hs_law k')).1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hR_nn := achievableRate_nonneg (effectiveNoiseVar_pos pd η k hbi_mem hs_mem hn_law hgh_s
    hghs_n)
  rw [ENNReal.toReal_ofReal (mul_nonneg hR_nn hlog2.le)] at hle
  exact (le_div_iff₀ hlog2).mpr hle
end EffectiveNoiseAndShannon

/-! ### Section V: Large-scale fading, sum rate, minimum rate, throughput, and coherent rate -/

/-- Large-scale fading $\beta$ is nonnegative whenever pathloss $\mathcal{P} \ge 0$. -/
theorem largeScaleFading_nonneg {pathLoss : ℝ} (hpl : 0 ≤ pathLoss) (σSh z : ℝ) :
    0 ≤ largeScaleFading pathLoss σSh z := by
  rw [largeScaleFading_apply]; exact mul_nonneg hpl (Real.rpow_nonneg (by norm_num) _)

/-- Large-scale fading $\beta$ is strictly positive whenever pathloss $\mathcal{P} > 0$. -/
theorem largeScaleFading_pos {pathLoss : ℝ} (hpl : 0 < pathLoss) (σSh z : ℝ) :
    0 < largeScaleFading pathLoss σSh z := by
  rw [largeScaleFading_apply]; exact mul_pos hpl (Real.rpow_pos_of_pos (by norm_num) _)

private lemma downlinkFraction_nonneg {τc τ : ℕ} (hτ : τc < τ) :
    0 ≤ (1 - (τc : ℝ) / (τ : ℝ)) / 2 :=
  div_nonneg (sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hτ))).mpr
    (Nat.cast_le.mpr hτ.le))) zero_le_two

/-- Downlink sum rate $R_{\mathrm{sum}}$ is nonnegative when $\tau_c < \tau$ and $R_k \ge 0$. -/
theorem sumRate_nonneg {K : ℕ} {τc τ : ℕ} (hτ : τc < τ) {R : Fin K → ℝ} (hR : ∀ k, 0 ≤ R k) :
    0 ≤ sumRate τc τ R := by
  rw [sumRate_apply]
  exact mul_nonneg (downlinkFraction_nonneg hτ) (Finset.sum_nonneg fun k _ ↦ hR k)

/-- Minimum per-user rate `minUserRate hK R` is bounded above by every user's rate $R_k$. -/
theorem minUserRate_le {K : ℕ} (hK : (Finset.univ : Finset (Fin K)).Nonempty)
    (R : Fin K → ℝ) (k : Fin K) : minUserRate hK R ≤ R k := by
  rw [minUserRate_apply]; exact Finset.inf'_le R (Finset.mem_univ k)

/-- A threshold $c$ bounds `minUserRate hK R` from below if and only if $c \le R_k$ for all $k$. -/
theorem le_minUserRate_iff {K : ℕ} (hK : (Finset.univ : Finset (Fin K)).Nonempty)
    (R : Fin K → ℝ) {c : ℝ} : c ≤ minUserRate hK R ↔ ∀ k : Fin K, c ≤ R k := by
  rw [minUserRate_apply, Finset.le_inf'_iff]; simp

/-- Per-user throughput $S_k$ is nonnegative when $B \ge 0$, $\tau_c < \tau$, and $R_k \ge 0$. -/
theorem perUserThroughput_nonneg {B : ℝ} (hB : 0 ≤ B) {τc τ : ℕ} (hτ : τc < τ)
    {Rk : ℝ} (hRk : 0 ≤ Rk) : 0 ≤ perUserThroughput B τc τ Rk := by
  rw [perUserThroughput_apply]
  exact mul_nonneg (mul_nonneg hB (downlinkFraction_nonneg hτ)) hRk

/-- The instantaneous log-SINR integrand inside `coherentErgodicRate` is Bochner-integrable. -/
theorem integrable_coherentErgodicRate_integrand {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M K : ℕ} (pd : ℝ) (η : Fin M → Fin K → ℝ)
    {g gHat : Fin M → Fin K → Ω → ℂ} (k : Fin K)
    (hbi_mem : ∀ m k', MemLp (fun ω ↦ g m k ω * star (gHat m k' ω)) 2 P) :
    Integrable (fun ω ↦ Real.logb 2
      (1 + ‖multiUserInterference pd η g gHat k k ω‖ ^ 2 /
        ((∑ k' ∈ Finset.univ.erase k,
          ‖multiUserInterference pd η g gHat k k' ω‖ ^ 2) + 1))) P := by
  let num : Ω → ℝ := fun ω ↦ ‖multiUserInterference pd η g gHat k k ω‖ ^ 2
  let interfer : Ω → ℝ :=
    fun ω ↦ ∑ k' ∈ Finset.univ.erase k, ‖multiUserInterference pd η g gHat k k' ω‖ ^ 2
  let den : Ω → ℝ := fun ω ↦ interfer ω + 1
  have hU_mem : ∀ k', MemLp (multiUserInterference pd η g gHat k k') 2 P :=
    fun k' ↦ memLp_multiUserInterference pd η k k' fun m ↦ hbi_mem m k'
  have hnum_int : Integrable num P :=
    (memLp_two_iff_integrable_sq_norm (hU_mem k).aestronglyMeasurable).mp (hU_mem k)
  have hinterfer_int : Integrable interfer P := integrable_finsetSum (Finset.univ.erase k)
    fun k' _ ↦ (memLp_two_iff_integrable_sq_norm (hU_mem k').aestronglyMeasurable).mp (hU_mem k')
  let G : ℝ × ℝ → ℝ := fun p ↦ Real.log (1 + |p.1| / (|p.2| + 1)) / Real.log 2
  have hG_cont : Continuous G := (Real.continuousOn_log.comp_continuous
    (continuous_const.add ((continuous_abs.comp continuous_fst).div
      ((continuous_abs.comp continuous_snd).add continuous_const)
      fun p ↦ (by positivity : 0 < |p.2| + 1).ne'))
    fun p ↦ (by positivity : 0 < 1 + |p.1| / (|p.2| + 1)).ne').div_const _
  have hf_meas : AEStronglyMeasurable (fun ω ↦ Real.logb 2 (1 + num ω / den ω)) P := by
    have heq : (fun ω ↦ Real.logb 2 (1 + num ω / den ω)) = fun ω ↦ G (num ω, interfer ω) := by
      funext ω; dsimp only [G, den]
      rw [Real.logb, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact heq ▸ hG_cont.comp_aestronglyMeasurable
      (hnum_int.aestronglyMeasurable.prodMk hinterfer_int.aestronglyMeasurable)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine (hnum_int.div_const (Real.log 2)).mono' hf_meas (Eventually.of_forall fun ω ↦ ?_)
  have hden_ge_one : 1 ≤ den ω := le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hquot_nn : 0 ≤ num ω / den ω :=
    div_nonneg (sq_nonneg _) (zero_lt_one.trans_le hden_ge_one).le
  have hf_nn : 0 ≤ Real.logb 2 (1 + num ω / den ω) := by
    rw [Real.logb]; exact div_nonneg (Real.log_nonneg (le_add_of_nonneg_right hquot_nn)) hlog2.le
  rw [Real.norm_of_nonneg hf_nn, Real.logb]
  exact div_le_div_of_nonneg_right
    ((Real.log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg zero_lt_one hquot_nn)).trans
      ((add_sub_cancel_left 1 _).trans_le (div_le_self (sq_nonneg _) hden_ge_one))) hlog2.le

/-- Coherent side-information ergodic rate $\tilde{R}_k$ is nonnegative. -/
theorem coherentErgodicRate_nonneg {Ω : Type*} [MeasurableSpace Ω] {M K : ℕ}
    (P : Measure Ω) (pd : ℝ) (η : Fin M → Fin K → ℝ)
    (g gHat : Fin M → Fin K → Ω → ℂ) (k : Fin K) :
    0 ≤ coherentErgodicRate P pd η g gHat k := by
  rw [coherentErgodicRate_apply]; refine integral_nonneg fun ω ↦ ?_
  have hden : 0 < (∑ k' ∈ Finset.univ.erase k,
      ‖multiUserInterference pd η g gHat k k' ω‖ ^ 2) + 1 :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_lt_one
  rw [Real.logb]
  exact div_nonneg
    (Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hden.le)))
    (Real.log_pos one_lt_two).le

end Papers.arxiv_2105_02986
