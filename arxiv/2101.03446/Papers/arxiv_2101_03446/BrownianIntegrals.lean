module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Foster, Terry Lyons, Harald
   Oberhauser, "The shifted ODE method for underdamped Langevin MCMC", arXiv:2101.03446 (v2),
   https://arxiv.org/abs/2101.03446. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03446.PiecewisePaths
public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.GaussianMoments

import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic
import PaperLib.Probability.StochasticIntegration.WienerIntegral.IntegrationByParts
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Moments.Covariance
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Distribution and Independence of Brownian Integrals `(W, H, K)` (`thm:hk_st`)

Formalizes the distribution and independence of Brownian integrals (`thm:hk_st`): under a
standard `d`-dimensional Brownian motion `W`, for every `0 ≤ s ≤ t`:
* `W_{s,t} ~ N(0, (t - s) I_d)`,
* `H_{s,t} ~ N(0, ((t - s) / 12) I_d)`,
* `K_{s,t} ~ N(0, ((t - s) / 720) I_d)`,
* `(W_{s,t}, H_{s,t}, K_{s,t})` are mutually independent (`iIndepFun`).

The proof represents the coordinates of `(W_{s,t}, H_{s,t}, K_{s,t})` as Paley–Wiener–Zygmund
integrals against orthogonal shifted polynomials `φ₀, φ₁, φ₂` via `L²` integration by parts
(`wienerIntegralL2_contDiff_eq_sub_intervalIntegral`), and establishes measurability of the path
integrals via explicit Riemann-sum `EReal.toReal ∘ limsup` functionals.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped InnerProductSpace ENNReal NNReal Real Topology MatrixOrder

namespace Papers.arxiv_2101_03446

section GaussianLawsAndIndependence

private lemma hasLaw_multivariateGaussian_of_coord_indep {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → Euc d} {v : ℝ≥0}
    (hZ_meas : ∀ i : Fin d, Measurable (fun ω ↦ Z ω i))
    (hZ_indep : iIndepFun (fun (i : Fin d) ω ↦ Z ω i) P)
    (hZ_law : ∀ i : Fin d, HasLaw (fun ω ↦ Z ω i) (gaussianReal 0 v) P) :
    HasLaw Z (multivariateGaussian 0 ((v : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  have hP : IsProbabilityMeasure P := hZ_indep.isProbabilityMeasure
  have hZm : Measurable Z := by
    have hcomp : Z = (WithLp.toLp 2) ∘ (fun ω (i : Fin d) ↦ Z ω i) := by ext; rfl
    rw [hcomp]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp (.of_eval hZ_meas)
  refine ⟨hZm.aemeasurable, ?_⟩
  have hpi : P.map (fun ω (i : Fin d) ↦ Z ω i) = Measure.pi (fun _ : Fin d ↦ gaussianReal 0 v) := by
    rw [hZ_indep.map_fun_eq_pi_map fun i ↦ (hZ_meas i).aemeasurable]
    congr 1; funext i; exact (hZ_law i).map_eq
  have hscale : Measure.pi (fun _ : Fin d ↦ gaussianReal 0 v) =
      (Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)).map
        fun (x : Fin d → ℝ) i ↦ √(v : ℝ) * x i := by
    symm
    rw [Measure.pi_map_pi fun _ : Fin d ↦ (measurable_const_mul √(v : ℝ)).aemeasurable]
    congr 1; funext i
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [Real.sq_sqrt v.coe_nonneg]
  have hcomp : Z = (WithLp.toLp 2) ∘ (fun ω (i : Fin d) ↦ Z ω i) := by ext; rfl
  have hsqrt : CFC.sqrt ((v : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      √(v : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    refine CFC.sqrt_unique (a := (v : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))
      (b := √(v : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) ?_ ?_
    · rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, Real.mul_self_sqrt v.coe_nonneg]
    · exact (Matrix.PosSemidef.one.smul (Real.sqrt_nonneg _)).nonneg
  have hmg : multivariateGaussian (0 : Euc d) ((v : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      (stdGaussian (Euc d)).map (fun x : Euc d ↦ √(v : ℝ) • x) := by
    rw [multivariateGaussian, hsqrt]
    congr 1; ext x i; simp
  rw [hmg, hcomp, ← Measure.map_map (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
    (.of_eval hZ_meas), hpi, hscale, Measure.map_map (by fun_prop) (by fun_prop),
    ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private lemma multivariateGaussian_zero_cov {d : ℕ} :
    multivariateGaussian (0 : Euc d) (0 : Matrix (Fin d) (Fin d) ℝ) = Measure.dirac 0 := by
  simp [multivariateGaussian, CFC.sqrt_zero]

private lemma iIndepFun_const_fun {ι Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] (c : ι → α) :
    iIndepFun (fun i (_ : Ω) ↦ c i) P := by
  rw [iIndepFun_iff]
  intro s f hf
  by_cases hmem : ∀ i ∈ s, univ = f i
  · have h_int : (⋂ i ∈ s, f i) = univ := by
      ext ω; simp only [mem_iInter, mem_univ, iff_true]; exact fun i hi ↦ (hmem i hi) ▸ trivial
    have hprod : ∏ i ∈ s, P (f i) = 1 := Finset.prod_eq_one fun i hi ↦ by
      rw [← hmem i hi, measure_univ]
    rw [h_int, measure_univ, hprod]
  · push Not at hmem
    obtain ⟨i₀, hi₀, hne⟩ := hmem
    obtain ⟨B, -, hB⟩ := hf i₀ hi₀
    have h_empty : f i₀ = ∅ := by
      rw [← hB]
      by_cases hc : c i₀ ∈ B
      · exfalso; exact hne (by ext ω; rw [← hB]; simp [hc])
      · ext ω; simp [hc]
    have h_int : (⋂ i ∈ s, f i) = ∅ := Set.eq_empty_of_subset_empty (by
      intro ω hω; rw [Set.mem_iInter₂] at hω; exact h_empty ▸ hω i₀ hi₀)
    have hprod : ∏ i ∈ s, P (f i) = 0 := Finset.prod_eq_zero hi₀ (by rw [h_empty, measure_empty])
    rw [h_int, measure_empty, hprod]

private noncomputable def riemannWeightSeq (ψ : ℝ → ℝ) (s t : ℝ) (N : ℕ) (g : ℝ≥0 → ℝ) : ℝ :=
  ((t - s) / (N + 1 : ℝ)) * ∑ k ∈ Finset.range (N + 1),
    ψ (s + (k : ℝ) * ((t - s) / (N + 1 : ℝ))) *
      g (s + (k : ℝ) * ((t - s) / (N + 1 : ℝ))).toNNReal

private noncomputable def pathIntFunctional (ψ : ℝ → ℝ) (s t : ℝ) (g : ℝ≥0 → ℝ) : ℝ :=
  EReal.toReal (Filter.limsup (fun N : ℕ ↦ ((riemannWeightSeq ψ s t N g : ℝ) : EReal)) atTop)

private lemma measurable_pathIntFunctional (ψ : ℝ → ℝ) (s t : ℝ) :
    Measurable (pathIntFunctional ψ s t) := by
  refine measurable_ereal_toReal.comp (Measurable.limsup fun N ↦ ?_)
  refine measurable_coe_real_ereal.comp ?_
  refine measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ ?_)
  exact measurable_const.mul (measurable_pi_apply _)

private lemma pathIntFunctional_eq_integral {ψ g₀ : ℝ → ℝ} {s t : ℝ} (hst : s < t)
    (hψ : ContinuousOn ψ (Icc s t)) (hg₀ : ContinuousOn g₀ (Icc s t)) (g : ℝ≥0 → ℝ)
    (hg : ∀ r ∈ Icc s t, g r.toNNReal = g₀ r) :
    pathIntFunctional ψ s t g = ∫ r in s..t, ψ r * g₀ r := by
  have hcont : ContinuousOn (fun r ↦ ψ r * g r.toNNReal) (Icc s t) := by
    refine (hψ.mul hg₀).congr fun r hr ↦ ?_
    change ψ r * g r.toNNReal = ψ r * g₀ r
    rw [hg r hr]
  have htend := tendsto_riemannSum_integral hst hcont
  have heq : (fun N : ℕ ↦ riemannWeightSeq ψ s t N g) = fun N : ℕ ↦
      ((t - s) / (N + 1 : ℝ)) • ∑ k ∈ Finset.range (N + 1),
        (fun r ↦ ψ r * g r.toNNReal) (s + (k : ℝ) * ((t - s) / (N + 1 : ℝ))) := by
    ext N; simp [riemannWeightSeq, smul_eq_mul]
  have hlim_ereal : Tendsto (fun N : ℕ ↦ ((riemannWeightSeq ψ s t N g : ℝ) : EReal)) atTop
      (𝓝 ((∫ r in s..t, ψ r * g r.toNNReal : ℝ) : EReal)) :=
    (EReal.continuous_coe_iff.2 continuous_id |>.tendsto _).comp (heq ▸ htend)
  have hint_eq : ∫ r in s..t, ψ r * g r.toNNReal = ∫ r in s..t, ψ r * g₀ r := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hst.le] at hr
    rw [hg r hr]
  rw [pathIntFunctional, hlim_ereal.limsup_eq, EReal.toReal_coe, hint_eq]

private lemma integral_timeMeasure_eq_intervalIntegral' (T : ℝ≥0) (f : ℝ → ℝ) :
    ∫ s, f (s : ℝ) ∂timeMeasure T = ∫ u in (0 : ℝ)..T, f u := by
  have hsub : Ioc (0 : ℝ) T ⊆ Ici (0 : ℝ) := fun u hu ↦ mem_Ici.mpr hu.1.le
  have hmap : (timeMeasure T).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioc (0 : ℝ) T) := by
    rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
      Measure.restrict_restrict measurableSet_Ici, inter_eq_right.mpr hsub]
  by_cases hint : IntegrableOn f (Ioc (0 : ℝ) T) volume
  · rw [intervalIntegral.integral_of_le T.coe_nonneg, ← hmap,
      integral_map NNReal.continuous_coe.measurable.aemeasurable
        (by rw [hmap]; exact hint.aestronglyMeasurable)]
  · have hnot_dom : ¬ Integrable (fun s : ℝ≥0 ↦ f (s : ℝ)) (timeMeasure T) := fun h ↦
      hint (by rw [IntegrableOn, ← hmap]
               exact (NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff).mpr h)
    rw [intervalIntegral.integral_of_le T.coe_nonneg, integral_undef hnot_dom, integral_undef hint]

private lemma lp_coeFn_finsetSum_smul' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → Lp ℝ 2 μ) :
    ⇑(∑ i ∈ s, c i • f i) =ᵐ[μ] fun x ↦ ∑ i ∈ s, c i * ⇑(f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx; simpa using hx
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (c a • f a) (∑ i ∈ s, c i • f i),
      Lp.coeFn_smul (c a) (f a), ih] with x hadd hsmul hih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, Pi.add_apply, hsmul, Pi.smul_apply,
      smul_eq_mul, hih]

private lemma intervalIntegral_smul_toL2_ae_eq' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    {h : ℝ≥0} (hh : 0 < h) :
    ⇑(∫ u in (0 : ℝ)..(h : ℝ), ψ u • hB.toIsPreBrownianReal.toL2 u.toNNReal) =ᵐ[P]
      fun ω ↦ ∫ u in (0 : ℝ)..(h : ℝ), ψ u * B u.toNNReal ω := by
  have hh_pos : (0 : ℝ) < h := NNReal.coe_pos.mpr hh
  let w (n : ℕ) : ℝ := (h : ℝ) / ((n : ℝ) + 1)
  let pt (n k : ℕ) : ℝ := 0 + (k : ℝ) * ((h : ℝ) / ((n : ℝ) + 1))
  have hlim_L2 : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1),
      (w n * ψ (pt n k)) • hB.toIsPreBrownianReal.toL2 (pt n k).toNNReal) atTop
      (𝓝 (∫ u in (0 : ℝ)..(h : ℝ), ψ u • hB.toIsPreBrownianReal.toL2 u.toNNReal)) := by
    have hcont_L2 : Continuous fun u : ℝ ↦ ψ u • hB.toIsPreBrownianReal.toL2 u.toNNReal :=
      hψ.smul hB.toIsPreBrownianReal.continuous_toL2_toNNReal
    have ht := tendsto_riemannSum_integral hh_pos hcont_L2.continuousOn
    simpa only [w, pt, sub_zero, Finset.smul_sum, smul_smul] using ht
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hlim_L2).exists_seq_tendsto_ae
  have hcoe_n (n : ℕ) : ⇑(∑ k ∈ Finset.range (n + 1),
      (w n * ψ (pt n k)) • hB.toIsPreBrownianReal.toL2 (pt n k).toNNReal) =ᵐ[P]
      fun ω ↦ ∑ k ∈ Finset.range (n + 1), w n * (ψ (pt n k) * B (pt n k).toNNReal ω) := by
    filter_upwards [lp_coeFn_finsetSum_smul' (Finset.range (n + 1)) (fun k ↦ w n * ψ (pt n k))
      (fun k ↦ hB.toIsPreBrownianReal.toL2 (pt n k).toNNReal),
      ae_all_iff.mpr fun k ↦ hB.toIsPreBrownianReal.coeFn_toL2 (pt n k).toNNReal] with ω hs hk
    rw [hs]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hk k, mul_assoc]
  filter_upwards [hB.cont, hns_ae, ae_all_iff.mpr hcoe_n] with ω hcont hω_L2 hω_coe
  have hcont_ω : ContinuousOn (fun u : ℝ ↦ ψ u * B u.toNNReal ω) (Icc 0 (h : ℝ)) :=
    (hψ.mul (hcont.comp continuous_real_toNNReal)).continuousOn
  have hpath := (tendsto_riemannSum_integral hh_pos hcont_ω).comp hns_mono.tendsto_atTop
  have hpath_eq : (fun j : ℕ ↦ (((h : ℝ) - 0) / ((ns j : ℝ) + 1)) •
      ∑ k ∈ Finset.range (ns j + 1),
        ψ (0 + (k : ℝ) * (((h : ℝ) - 0) / ((ns j : ℝ) + 1))) *
          B (0 + (k : ℝ) * (((h : ℝ) - 0) / ((ns j : ℝ) + 1))).toNNReal ω) =
      fun j : ℕ ↦ ∑ k ∈ Finset.range (ns j + 1),
        w (ns j) * (ψ (pt (ns j) k) * B (pt (ns j) k).toNNReal ω) := by
    ext j; simp [w, pt, smul_eq_mul, Finset.mul_sum]
  change Tendsto (fun j ↦ (((h : ℝ) - 0) / ((ns j : ℝ) + 1)) • _) atTop _ at hpath
  rw [hpath_eq] at hpath
  exact tendsto_nhds_unique (by simpa only [w, pt, hω_coe] using hω_L2) hpath

private lemma hasDerivAt_sub_pow' (s : ℝ) (n : ℕ) (r : ℝ) :
    HasDerivAt (fun x ↦ (x - s) ^ n) ((n : ℝ) * (r - s) ^ (n - 1)) r := by
  have h : HasDerivAt (fun x ↦ x - s) 1 r := HasDerivAt.sub_const s (hasDerivAt_id r)
  simpa using HasDerivAt.fun_pow h n

private lemma integral_poly4_div {h : ℝ} (hh : h ≠ 0) (c0 c1 c2 c3 c4 : ℝ) :
    ∫ u in (0 : ℝ)..h,
        (c0 + c1 * (u / h) + c2 * (u / h) ^ 2 + c3 * (u / h) ^ 3 + c4 * (u / h) ^ 4) =
      h * (c0 + c1 / 2 + c2 / 3 + c3 / 4 + c4 / 5) := by
  let F : ℝ → ℝ := fun u ↦
    c0 * u + (c1 / (2 * h)) * u ^ 2 + (c2 / (3 * h ^ 2)) * u ^ 3 +
      (c3 / (4 * h ^ 3)) * u ^ 4 + (c4 / (5 * h ^ 4)) * u ^ 5
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) h,
      HasDerivAt F (c0 + c1 * (u / h) + c2 * (u / h) ^ 2 + c3 * (u / h) ^ 3 + c4 * (u / h) ^ 4)
        u := by
    intro u _
    have hid : HasDerivAt (fun x : ℝ ↦ x) 1 u := hasDerivAt_id u
    have d0 : HasDerivAt (fun x ↦ c0 * x) c0 u := by simpa using HasDerivAt.const_mul c0 hid
    have d1 : HasDerivAt (fun x ↦ (c1 / (2 * h)) * x ^ 2) (c1 * (u / h)) u := by
      convert HasDerivAt.const_mul (c1 / (2 * h)) (hasDerivAt_pow 2 u) using 1
      field_simp [hh]; ring
    have d2 : HasDerivAt (fun x ↦ (c2 / (3 * h ^ 2)) * x ^ 3) (c2 * (u / h) ^ 2) u := by
      convert HasDerivAt.const_mul (c2 / (3 * h ^ 2)) (hasDerivAt_pow 3 u) using 1
      field_simp [hh]; ring
    have d3 : HasDerivAt (fun x ↦ (c3 / (4 * h ^ 3)) * x ^ 4) (c3 * (u / h) ^ 3) u := by
      convert HasDerivAt.const_mul (c3 / (4 * h ^ 3)) (hasDerivAt_pow 4 u) using 1
      field_simp [hh]; ring
    have d4 : HasDerivAt (fun x ↦ (c4 / (5 * h ^ 4)) * x ^ 5) (c4 * (u / h) ^ 4) u := by
      convert HasDerivAt.const_mul (c4 / (5 * h ^ 4)) (hasDerivAt_pow 5 u) using 1
      field_simp [hh]; ring
    exact (((d0.add d1).add d2).add d3).add d4
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 h)]
  dsimp [F]; field_simp [hh]; ring

private noncomputable def phi0 : ℝ → ℝ := fun _ ↦ 1
private noncomputable def phi1 (h : ℝ) : ℝ → ℝ := fun u ↦ 1 / 2 - u / h
private noncomputable def phi2 (h : ℝ) : ℝ → ℝ :=
  fun u ↦ (1 / 2) * (u / h) ^ 2 - (1 / 2) * (u / h) + 1 / 12

private lemma continuous_phi1_nnreal (h : ℝ≥0) : Continuous (fun u : ℝ≥0 ↦ phi1 h (u : ℝ)) := by
  dsimp [phi1]; fun_prop

private lemma continuous_phi2_nnreal (h : ℝ≥0) : Continuous (fun u : ℝ≥0 ↦ phi2 h (u : ℝ)) := by
  dsimp [phi2]; fun_prop

private lemma inner_phi_eq {h : ℝ≥0} (hh : 0 < h) :
    let ph0 : Lp ℝ 2 (timeMeasure h) :=
      (IsPreBrownianReal.memLp_continuous_timeMeasure h continuous_const).toLp (fun _ ↦ 1)
    let ph1 : Lp ℝ 2 (timeMeasure h) :=
      (IsPreBrownianReal.memLp_continuous_timeMeasure h (continuous_phi1_nnreal h)).toLp _
    let ph2 : Lp ℝ 2 (timeMeasure h) :=
      (IsPreBrownianReal.memLp_continuous_timeMeasure h (continuous_phi2_nnreal h)).toLp _
    ⟪ph0, ph0⟫_ℝ = (h : ℝ) ∧ ⟪ph1, ph1⟫_ℝ = (h : ℝ) / 12 ∧ ⟪ph2, ph2⟫_ℝ = (h : ℝ) / 720 ∧
      ⟪ph0, ph1⟫_ℝ = 0 ∧ ⟪ph0, ph2⟫_ℝ = 0 ∧ ⟪ph1, ph2⟫_ℝ = 0 := by
  have hh_ne : (h : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hh).ne'
  intro ph0 ph1 ph2
  have h0_ae : ⇑ph0 =ᵐ[timeMeasure h] fun u : ℝ≥0 ↦ phi0 u :=
    (IsPreBrownianReal.memLp_continuous_timeMeasure h continuous_const).coeFn_toLp
  have h1_ae : ⇑ph1 =ᵐ[timeMeasure h] fun u : ℝ≥0 ↦ phi1 h u :=
    (IsPreBrownianReal.memLp_continuous_timeMeasure h (continuous_phi1_nnreal h)).coeFn_toLp
  have h2_ae : ⇑ph2 =ᵐ[timeMeasure h] fun u : ℝ≥0 ↦ phi2 h u :=
    (IsPreBrownianReal.memLp_continuous_timeMeasure h (continuous_phi2_nnreal h)).coeFn_toLp
  have hin : ∀ (f g : Lp ℝ 2 (timeMeasure h)) (F G : ℝ → ℝ),
      (⇑f =ᵐ[timeMeasure h] fun u : ℝ≥0 ↦ F u) →
      (⇑g =ᵐ[timeMeasure h] fun u : ℝ≥0 ↦ G u) →
      ⟪f, g⟫_ℝ = ∫ u in (0 : ℝ)..h, F u * G u := by
    intro f g F G hf hg
    rw [L2.inner_def]
    have hae : (fun u ↦ ⟪f u, g u⟫_ℝ) =ᵐ[timeMeasure h] fun u : ℝ≥0 ↦ F u * G u := by
      filter_upwards [hf, hg] with u hfu hgu
      rw [hfu, hgu, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [integral_congr_ae hae, integral_timeMeasure_eq_intervalIntegral' h (fun u ↦ F u * G u)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hin ph0 ph0 phi0 phi0 h0_ae h0_ae]
    have hpt : (fun u : ℝ ↦ phi0 u * phi0 u) =
        fun u : ℝ ↦ 1 + 0 * (u / (h : ℝ)) + 0 * (u / (h : ℝ)) ^ 2 +
          0 * (u / (h : ℝ)) ^ 3 + 0 * (u / (h : ℝ)) ^ 4 := by
      ext u; simp [phi0]
    rw [hpt, integral_poly4_div hh_ne]; norm_num
  · rw [hin ph1 ph1 (phi1 h) (phi1 h) h1_ae h1_ae]
    have hpt : (fun u : ℝ ↦ phi1 h u * phi1 h u) =
        fun u : ℝ ↦ (1 / 4) + (-1) * (u / (h : ℝ)) + 1 * (u / (h : ℝ)) ^ 2 +
          0 * (u / (h : ℝ)) ^ 3 + 0 * (u / (h : ℝ)) ^ 4 := by
      ext u; dsimp [phi1]; ring
    rw [hpt, integral_poly4_div hh_ne]; ring
  · rw [hin ph2 ph2 (phi2 h) (phi2 h) h2_ae h2_ae]
    have hpt : (fun u : ℝ ↦ phi2 h u * phi2 h u) =
        fun u : ℝ ↦ (1 / 144) + (-1 / 12) * (u / (h : ℝ)) + (1 / 3) * (u / (h : ℝ)) ^ 2 +
          (-1 / 2) * (u / (h : ℝ)) ^ 3 + (1 / 4) * (u / (h : ℝ)) ^ 4 := by
      ext u; dsimp [phi2]; ring
    rw [hpt, integral_poly4_div hh_ne]; ring
  · rw [hin ph0 ph1 phi0 (phi1 h) h0_ae h1_ae]
    have hpt : (fun u : ℝ ↦ phi0 u * phi1 h u) =
        fun u : ℝ ↦ (1 / 2) + (-1) * (u / (h : ℝ)) + 0 * (u / (h : ℝ)) ^ 2 +
          0 * (u / (h : ℝ)) ^ 3 + 0 * (u / (h : ℝ)) ^ 4 := by
      ext u; dsimp [phi0, phi1]; ring
    rw [hpt, integral_poly4_div hh_ne]; norm_num
  · rw [hin ph0 ph2 phi0 (phi2 h) h0_ae h2_ae]
    have hpt : (fun u : ℝ ↦ phi0 u * phi2 h u) =
        fun u : ℝ ↦ (1 / 12) + (-1 / 2) * (u / (h : ℝ)) + (1 / 2) * (u / (h : ℝ)) ^ 2 +
          0 * (u / (h : ℝ)) ^ 3 + 0 * (u / (h : ℝ)) ^ 4 := by
      ext u; dsimp [phi0, phi2]; ring
    rw [hpt, integral_poly4_div hh_ne]; norm_num
  · rw [hin ph1 ph2 (phi1 h) (phi2 h) h1_ae h2_ae]
    have hpt : (fun u : ℝ ↦ phi1 h u * phi2 h u) =
        fun u : ℝ ↦ (1 / 24) + (-1 / 3) * (u / (h : ℝ)) + (3 / 4) * (u / (h : ℝ)) ^ 2 +
          (-1 / 2) * (u / (h : ℝ)) ^ 3 + 0 * (u / (h : ℝ)) ^ 4 := by
      ext u; dsimp [phi1, phi2]; ring
    rw [hpt, integral_poly4_div hh_ne]; norm_num

private lemma shifted_coord_eq_wienerIntegral {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ → Ω → Euc d} {P : Measure Ω} (hW : IsStandardBrownianVec W P) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s < t) (i : Fin d) :
    let h' : ℝ≥0 := ⟨t - s, sub_nonneg.2 hst.le⟩
    let s' : ℝ≥0 := ⟨s, hs⟩
    let B : ℝ≥0 → Ω → ℝ := fun u ω ↦ W ((s' + u : ℝ≥0) : ℝ) ω i - W (s' : ℝ) ω i
    let hB : IsPreBrownianReal B P := (hW.coord_preBrownian i).shift s'
    let ph0 : Lp ℝ 2 (timeMeasure h') :=
      (IsPreBrownianReal.memLp_continuous_timeMeasure h' continuous_const).toLp (fun _ ↦ 1)
    let ph1 : Lp ℝ 2 (timeMeasure h') :=
      (IsPreBrownianReal.memLp_continuous_timeMeasure h' (continuous_phi1_nnreal h')).toLp _
    let ph2 : Lp ℝ 2 (timeMeasure h') :=
      (IsPreBrownianReal.memLp_continuous_timeMeasure h' (continuous_phi2_nnreal h')).toLp _
    (⇑(hB.wienerIntegralL2 h' ph0) =ᵐ[P] fun ω ↦ W t ω i - W s ω i) ∧
      (⇑(hB.wienerIntegralL2 h' ph1) =ᵐ[P] fun ω ↦ brownianH (fun r ↦ W r ω) s t i) ∧
      (⇑(hB.wienerIntegralL2 h' ph2) =ᵐ[P] fun ω ↦ brownianK (fun r ↦ W r ω) s t i) := by
  intro h' s' B hB ph0 ph1 ph2
  have hh_pos : 0 < h' := by exact_mod_cast sub_pos.2 hst
  have hh_ne : (h' : ℝ) ≠ 0 := sub_ne_zero.mpr hst.ne'
  have hBrown : IsBrownianReal B P := ⟨hB, .of_forall fun ω ↦ by
    have hc : Continuous (fun u : ℝ≥0 ↦ W ((s' + u : ℝ≥0) : ℝ) ω) :=
      (hW.continuous_path ω).comp
        (continuous_const.add NNReal.continuous_coe : Continuous fun u : ℝ≥0 ↦ s + (u : ℝ))
    exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hc).sub continuous_const⟩
  have hB_end : ∀ ω, B h' ω = W t ω i - W s ω i := fun ω ↦ by
    have ht' : ((s' + h' : ℝ≥0) : ℝ) = t := by
      change s + (t - s) = t
      ring
    have hs' : (s' : ℝ) = s := rfl
    simp only [B, ht', hs']
  have h0_ae : ⇑ph0 =ᵐ[timeMeasure h'] fun _ : ℝ≥0 ↦ (1 : ℝ) :=
    (IsPreBrownianReal.memLp_continuous_timeMeasure h' continuous_const).coeFn_toLp
  have h1_ae : ⇑ph1 =ᵐ[timeMeasure h'] fun u : ℝ≥0 ↦ phi1 h' u :=
    (IsPreBrownianReal.memLp_continuous_timeMeasure h' (continuous_phi1_nnreal h')).coeFn_toLp
  have h2_ae : ⇑ph2 =ᵐ[timeMeasure h'] fun u : ℝ≥0 ↦ phi2 h' u :=
    (IsPreBrownianReal.memLp_continuous_timeMeasure h' (continuous_phi2_nnreal h')).coeFn_toLp
  have hH_coord : ∀ ω, brownianH (fun r ↦ W r ω) s t i =
      (1 / (t - s)) * (∫ u in (0 : ℝ)..(h' : ℝ), B u.toNNReal ω) -
        (1 / 2) * (W t ω i - W s ω i) := by
    intro ω
    let proj : Euc d →L[ℝ] ℝ := EuclideanSpace.proj i
    have hcont : Continuous fun r ↦ (W r ω - W s ω) - ((r - s) / (t - s)) • (W t ω - W s ω) :=
      ((hW.continuous_path ω).sub continuous_const).sub
        (((continuous_id.sub continuous_const).div_const _).smul continuous_const)
    have hcomm := proj.intervalIntegral_comp_comm (hcont.intervalIntegrable s t (μ := volume))
    have hH_apply : brownianH (fun r ↦ W r ω) s t i =
        (1 / (t - s)) * ∫ r in s..t,
          ((W r ω i - W s ω i) - ((r - s) / (t - s)) * (W t ω i - W s ω i)) := by
      change proj (brownianH (fun r ↦ W r ω) s t) = _
      rw [brownianH_def, map_smul, smul_eq_mul, ← hcomm]
      exact congrArg ((1 / (t - s)) * ·)
        (intervalIntegral.integral_congr fun r _ ↦ by simp [proj])
    rw [hH_apply]
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun r ↦ (W r ω i - W s ω i) - ((r - s) / (t - s)) * (W t ω i - W s ω i))
      s (a := 0) (b := t - s)
    simp only [add_zero, add_sub_cancel] at hcomp
    rw [← hcomp]
    have hi1 : IntervalIntegrable (fun u : ℝ ↦ W (s + u) ω i - W s ω i) volume 0 (t - s) :=
      (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
        ((hW.continuous_path ω).comp (continuous_const.add continuous_id))).sub
        continuous_const).intervalIntegrable 0 (t - s)
    have hi2 : IntervalIntegrable (fun u : ℝ ↦ (u / (t - s)) * (W t ω i - W s ω i))
        volume 0 (t - s) :=
      (by fun_prop : Continuous fun u : ℝ ↦ (u / (t - s)) * (W t ω i - W s ω i)).intervalIntegrable
        0 (t - s)
    have hcongr_B : ∫ u in (0 : ℝ)..(t - s), (W (s + u) ω i - W s ω i) =
        ∫ u in (0 : ℝ)..(h' : ℝ), B u.toNNReal ω := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le (sub_nonneg.2 hst.le)] at hu
      have hs_coe : (s' : ℝ) = s := rfl
      have hu_eq : ((s' + u.toNNReal : ℝ≥0) : ℝ) = s + u := by
        rw [NNReal.coe_add, hs_coe, Real.coe_toNNReal u hu.1]
      simp only [B, hu_eq, hs_coe]
    have hlin : ∫ u in (0 : ℝ)..(t - s), (u / (t - s)) * (W t ω i - W s ω i) =
        ((1 / 2) * (t - s)) * (W t ω i - W s ω i) := by
      rw [intervalIntegral.integral_mul_const]
      have h1 : ∫ u in (0 : ℝ)..(t - s), u / (t - s) = (1 / 2) * (t - s) := by
        have hderiv : ∀ u ∈ uIcc (0 : ℝ) (t - s),
            HasDerivAt (fun x ↦ (1 / (2 * (t - s))) * x ^ 2) (u / (t - s)) u := by
          intro u _
          convert HasDerivAt.const_mul (1 / (2 * (t - s))) (hasDerivAt_pow 2 u) using 1
          field_simp [hh_ne]; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (Continuous.intervalIntegrable (by fun_prop) 0 (t - s))]
        field_simp [hh_ne]; ring
      rw [h1]
    have hpt : (fun u : ℝ ↦ (W (s + u) ω i - W s ω i) -
        ((s + u - s) / (t - s)) * (W t ω i - W s ω i)) =
        fun u ↦ (W (s + u) ω i - W s ω i) - (u / (t - s)) * (W t ω i - W s ω i) := by
      ext u; simp
    rw [hpt, intervalIntegral.integral_sub hi1 hi2, hcongr_B, hlin]
    change (1 / (t - s)) * ((∫ u in (0 : ℝ)..(h' : ℝ), B u.toNNReal ω) -
      (1 / 2 * (t - s)) * (W t ω i - W s ω i)) = _
    have hh_eq : (h' : ℝ) = t - s := rfl
    rw [hh_eq]
    field_simp [hh_ne]
  have hK_coord : ∀ ω, brownianK (fun r ↦ W r ω) s t i =
      (1 / (h' : ℝ) ^ 2) * (∫ u in (0 : ℝ)..(h' : ℝ), ((h' : ℝ) / 2 - u) * B u.toNNReal ω) +
        (1 / 12) * (W t ω i - W s ω i) := by
    intro ω
    let proj : Euc d →L[ℝ] ℝ := EuclideanSpace.proj i
    have hcont : Continuous fun r ↦ ((1 / 2) * (t - s) - (r - s)) •
        ((W r ω - W s ω) - ((r - s) / (t - s)) • (W t ω - W s ω)) :=
      ((continuous_const.sub (continuous_id.sub continuous_const)).smul
        (((hW.continuous_path ω).sub continuous_const).sub
          (((continuous_id.sub continuous_const).div_const _).smul continuous_const)))
    have hcomm := proj.intervalIntegral_comp_comm (hcont.intervalIntegrable s t (μ := volume))
    have hK_apply : brownianK (fun r ↦ W r ω) s t i =
        (1 / (t - s) ^ 2) * ∫ r in s..t, ((1 / 2) * (t - s) - (r - s)) *
          ((W r ω i - W s ω i) - ((r - s) / (t - s)) * (W t ω i - W s ω i)) := by
      change proj (brownianK (fun r ↦ W r ω) s t) = _
      rw [brownianK_def, map_smul, smul_eq_mul, ← hcomm]
      exact congrArg ((1 / (t - s) ^ 2) * ·)
        (intervalIntegral.integral_congr fun r _ ↦ by simp [proj])
    rw [hK_apply]
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun r ↦ ((1 / 2) * (t - s) - (r - s)) *
        ((W r ω i - W s ω i) - ((r - s) / (t - s)) * (W t ω i - W s ω i)))
      s (a := 0) (b := t - s)
    simp only [add_zero, add_sub_cancel] at hcomp
    rw [← hcomp]
    have hi1 : IntervalIntegrable (fun u : ℝ ↦ ((t - s) / 2 - u) * (W (s + u) ω i - W s ω i))
        volume 0 (t - s) :=
      ((continuous_const.sub continuous_id).mul
        (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
          ((hW.continuous_path ω).comp (continuous_const.add continuous_id))).sub
          continuous_const)).intervalIntegrable 0 (t - s)
    have hi2 : IntervalIntegrable
        (fun u : ℝ ↦ ((t - s) / 2 - u) * (u / (t - s)) * (W t ω i - W s ω i)) volume 0 (t - s) :=
      (by fun_prop : Continuous fun u : ℝ ↦
        ((t - s) / 2 - u) * (u / (t - s)) * (W t ω i - W s ω i)).intervalIntegrable 0 (t - s)
    have hpt : (fun u : ℝ ↦ ((1 / 2) * (t - s) - (s + u - s)) *
        ((W (s + u) ω i - W s ω i) - ((s + u - s) / (t - s)) * (W t ω i - W s ω i))) =
        fun u ↦ ((t - s) / 2 - u) * (W (s + u) ω i - W s ω i) -
          ((t - s) / 2 - u) * (u / (t - s)) * (W t ω i - W s ω i) := by
      ext u; ring
    have hcongr_B : ∫ u in (0 : ℝ)..(t - s), ((t - s) / 2 - u) * (W (s + u) ω i - W s ω i) =
        ∫ u in (0 : ℝ)..(h' : ℝ), ((h' : ℝ) / 2 - u) * B u.toNNReal ω := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le (sub_nonneg.2 hst.le)] at hu
      have hs_coe : (s' : ℝ) = s := rfl
      have hh_eq : (h' : ℝ) = t - s := rfl
      have hu_eq : ((s' + u.toNNReal : ℝ≥0) : ℝ) = s + u := by
        rw [NNReal.coe_add, hs_coe, Real.coe_toNNReal u hu.1]
      simp only [B, hu_eq, hs_coe, hh_eq]
    have hlin : ∫ u in (0 : ℝ)..(t - s), ((t - s) / 2 - u) * (u / (t - s)) * (W t ω i - W s ω i) =
        (-(1 / 12) * (t - s) ^ 2) * (W t ω i - W s ω i) := by
      rw [intervalIntegral.integral_mul_const]
      have h1 : ∫ u in (0 : ℝ)..(t - s), ((t - s) / 2 - u) * (u / (t - s)) =
          -(1 / 12) * (t - s) ^ 2 := by
        have hderiv : ∀ u ∈ uIcc (0 : ℝ) (t - s),
            HasDerivAt (fun x ↦ (1 / 4) * x ^ 2 - (1 / (3 * (t - s))) * x ^ 3)
              (((t - s) / 2 - u) * (u / (t - s))) u := by
          intro u _
          have d1 := HasDerivAt.const_mul (1 / 4 : ℝ) (hasDerivAt_pow 2 u)
          have d2 := HasDerivAt.const_mul (1 / (3 * (t - s))) (hasDerivAt_pow 3 u)
          convert d1.sub d2 using 1
          field_simp [hh_ne]; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (Continuous.intervalIntegrable (by fun_prop) 0 (t - s))]
        field_simp [hh_ne]; ring
      rw [h1]
    rw [hpt, intervalIntegral.integral_sub hi1 hi2, hcongr_B, hlin]
    change (1 / (h' : ℝ) ^ 2) * ((∫ u in (0 : ℝ)..(h' : ℝ), ((h' : ℝ) / 2 - u) * B u.toNNReal ω) -
      (-(1 / 12) * (h' : ℝ) ^ 2) * (W t ω i - W s ω i)) = _
    field_simp [hh_ne]; ring
  refine ⟨?_, ?_, ?_⟩
  · have hibp := hB.wienerIntegralL2_contDiff_eq_sub_intervalIntegral h'
      (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ ↦ (1 : ℝ))) h0_ae
    have hderiv0 : (fun u : ℝ ↦ deriv (fun _ : ℝ ↦ (1 : ℝ)) u • hB.toL2 u.toNNReal) = 0 := by
      ext u; simp
    have hiz :
        (∫ u in (0 : ℝ)..(h' : ℝ), deriv (fun _ : ℝ ↦ (1 : ℝ)) u • hB.toL2 u.toNNReal) = 0 := by
      rw [hderiv0]
      exact intervalIntegral.integral_zero
    rw [hibp, hiz, one_smul, sub_zero]
    filter_upwards [hB.coeFn_toL2 h'] with ω hω
    rw [hω, hB_end ω]
  · have hφ1 : ContDiff ℝ 1 (phi1 h') := by
      have h : phi1 h' = fun u ↦ 1 / 2 - u / (h' : ℝ) := rfl
      rw [h]; fun_prop
    have hibp := hB.wienerIntegralL2_contDiff_eq_sub_intervalIntegral h' hφ1 h1_ae
    have hderiv1 : deriv (phi1 h') = fun _ : ℝ ↦ -(1 / (h' : ℝ)) := by
      ext u
      have hid : HasDerivAt (fun x : ℝ ↦ x) 1 u := hasDerivAt_id u
      have hd : HasDerivAt (phi1 h') (-(1 / (h' : ℝ))) u := by
        have h :=
          HasDerivAt.sub (hasDerivAt_const u (1 / 2 : ℝ)) (HasDerivAt.div_const hid (h' : ℝ))
        convert h using 1
        · ext x; rfl
        · ring
      exact hd.deriv
    have hint_smul : (∫ u in (0 : ℝ)..(h' : ℝ), deriv (phi1 h') u • hB.toL2 u.toNNReal) =
        (-(1 / (h' : ℝ))) • ∫ u in (0 : ℝ)..(h' : ℝ), (1 : ℝ) • hB.toL2 u.toNNReal := by
      rw [hderiv1, ← intervalIntegral.integral_smul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by simp
    rw [hibp, hint_smul]
    let I_L2 := ∫ u in (0 : ℝ)..(h' : ℝ), (1 : ℝ) • hB.toL2 u.toNNReal
    have hphi1_end : phi1 h' (h' : ℝ) = -(1 / 2 : ℝ) := by
      dsimp [phi1]; rw [div_self hh_ne]; norm_num
    filter_upwards [Lp.coeFn_sub (phi1 h' (h' : ℝ) • hB.toL2 h') ((-(1 / (h' : ℝ))) • I_L2),
      Lp.coeFn_smul (phi1 h' (h' : ℝ)) (hB.toL2 h'),
      Lp.coeFn_smul (-(1 / (h' : ℝ))) I_L2,
      hB.coeFn_toL2 h',
      intervalIntegral_smul_toL2_ae_eq' hBrown continuous_const hh_pos] with ω hs h1 h2 hBω hIω
    rw [hs, Pi.sub_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      hBω, hB_end ω, hphi1_end, hIω, hH_coord ω]
    simp only [one_mul]
    have hh_eq : (h' : ℝ) = t - s := rfl
    rw [hh_eq]
    field_simp [hh_ne]; ring
  · have hφ2 : ContDiff ℝ 1 (phi2 h') := by
      have h : phi2 h' = fun u ↦ (1 / 2) * (u / (h' : ℝ)) ^ 2 - (1 / 2) * (u / (h' : ℝ)) + 1 / 12 :=
        rfl
      rw [h]; fun_prop
    have hibp := hB.wienerIntegralL2_contDiff_eq_sub_intervalIntegral h' hφ2 h2_ae
    have hderiv2 : deriv (phi2 h') = fun u : ℝ ↦ -(1 / (h' : ℝ) ^ 2) * ((h' : ℝ) / 2 - u) := by
      ext u
      have d1 := HasDerivAt.const_mul (1 / (2 * (h' : ℝ) ^ 2)) (hasDerivAt_pow 2 u)
      have d2 := HasDerivAt.const_mul (1 / (2 * (h' : ℝ))) (hasDerivAt_id u)
      have hd : HasDerivAt (phi2 h') (-(1 / (h' : ℝ) ^ 2) * ((h' : ℝ) / 2 - u)) u := by
        convert (d1.sub d2).add_const (1 / 12 : ℝ) using 1
        · ext x; dsimp [phi2]; ring
        · field_simp [hh_ne]; ring
      exact hd.deriv
    have hint_smul : (∫ u in (0 : ℝ)..(h' : ℝ), deriv (phi2 h') u • hB.toL2 u.toNNReal) =
        (-(1 / (h' : ℝ) ^ 2)) •
          ∫ u in (0 : ℝ)..(h' : ℝ), ((h' : ℝ) / 2 - u) • hB.toL2 u.toNNReal := by
      rw [hderiv2, ← intervalIntegral.integral_smul]
      exact intervalIntegral.integral_congr fun u _ ↦ (smul_smul _ _ _).symm
    rw [hibp, hint_smul]
    let I_L2 := ∫ u in (0 : ℝ)..(h' : ℝ), ((h' : ℝ) / 2 - u) • hB.toL2 u.toNNReal
    have hphi2_end : phi2 h' (h' : ℝ) = 1 / 12 := by
      dsimp [phi2]; rw [div_self hh_ne]; norm_num
    have hcontψ : Continuous (fun u : ℝ ↦ (h' : ℝ) / 2 - u) := continuous_const.sub continuous_id
    filter_upwards [Lp.coeFn_sub (phi2 h' (h' : ℝ) • hB.toL2 h') ((-(1 / (h' : ℝ) ^ 2)) • I_L2),
      Lp.coeFn_smul (phi2 h' (h' : ℝ)) (hB.toL2 h'),
      Lp.coeFn_smul (-(1 / (h' : ℝ) ^ 2)) I_L2,
      hB.coeFn_toL2 h',
      intervalIntegral_smul_toL2_ae_eq' hBrown hcontψ hh_pos] with ω hs h1 h2 hBω hIω
    have hIω' : ⇑I_L2 ω = ∫ u in (0 : ℝ)..(h' : ℝ), ((h' : ℝ) / 2 - u) * B u.toNNReal ω := hIω
    rw [hs, Pi.sub_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      hBω, hB_end ω, hphi2_end, hIω', hK_coord ω]
    ring

private lemma hk_st_coord_measurable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ → Ω → Euc d} {P : Measure Ω} (hW : IsStandardBrownianVec W P) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s < t) :
    let t' : ℝ≥0 := ⟨t, hs.trans hst.le⟩
    let s' : ℝ≥0 := ⟨s, hs⟩
    let Φ : (ℝ≥0 → ℝ) → (Fin 3 → ℝ) := fun g ↦ ![
      g t' - g s',
      pathIntFunctional (fun _ ↦ 1 / (t - s)) s t g - g s' - (1 / 2) * (g t' - g s'),
      pathIntFunctional (fun r ↦ ((1 / 2) * (t - s) - (r - s)) / (t - s) ^ 2) s t g +
        (1 / 12) * (g t' - g s')]
    Measurable Φ ∧ ∀ (i : Fin d) ω,
      Φ (fun (r : ℝ≥0) ↦ W r ω i) 0 = W t ω i - W s ω i ∧
      Φ (fun (r : ℝ≥0) ↦ W r ω i) 1 = brownianH (fun r ↦ W r ω) s t i ∧
      Φ (fun (r : ℝ≥0) ↦ W r ω i) 2 = brownianK (fun r ↦ W r ω) s t i := by
  intro t' s' Φ
  have hne : t - s ≠ 0 := sub_ne_zero.mpr hst.ne'
  have hmeas0 : Measurable (fun g : ℝ≥0 → ℝ ↦ g t' - g s') :=
    (measurable_pi_apply t').sub (measurable_pi_apply s')
  have hmeas1 : Measurable (fun g : ℝ≥0 → ℝ ↦
      pathIntFunctional (fun _ ↦ 1 / (t - s)) s t g - g s' - (1 / 2) * (g t' - g s')) :=
    ((measurable_pathIntFunctional _ s t).sub (measurable_pi_apply s')).sub
      (measurable_const.mul hmeas0)
  have hmeas2 : Measurable (fun g : ℝ≥0 → ℝ ↦
      pathIntFunctional (fun r ↦ ((1 / 2) * (t - s) - (r - s)) / (t - s) ^ 2) s t g +
        (1 / 12) * (g t' - g s')) :=
    (measurable_pathIntFunctional _ s t).add (measurable_const.mul hmeas0)
  have hΦ_meas : Measurable Φ := Measurable.of_eval fun k ↦ by
    fin_cases k
    · exact hmeas0
    · exact hmeas1
    · exact hmeas2
  refine ⟨hΦ_meas, fun i ω ↦ ⟨rfl, ?_, ?_⟩⟩
  · have hcomp_eq : (fun r : ℝ ↦ W r ω i) = (fun x : Euc d ↦ x i) ∘ (fun r ↦ W r ω) := rfl
    have hint_eval : pathIntFunctional (fun _ ↦ 1 / (t - s)) s t (fun r : ℝ≥0 ↦ W r ω i) =
        ∫ r in s..t, (1 / (t - s)) * W r ω i := by
      refine pathIntFunctional_eq_integral hst continuousOn_const
        (by rw [hcomp_eq]; exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
          (hW.continuous_path ω)).continuousOn)
        (fun r : ℝ≥0 ↦ W r ω i) fun r hr ↦ ?_
      change W (r.toNNReal : ℝ) ω i = W r ω i
      rw [Real.coe_toNNReal r (hs.trans hr.1)]
    let proj : Euc d →L[ℝ] ℝ := EuclideanSpace.proj i
    have hcont : Continuous fun r ↦ (W r ω - W s ω) - ((r - s) / (t - s)) • (W t ω - W s ω) :=
      ((hW.continuous_path ω).sub continuous_const).sub
        (((continuous_id.sub continuous_const).div_const _).smul continuous_const)
    have hcomm := proj.intervalIntegral_comp_comm (hcont.intervalIntegrable s t (μ := volume))
    have hH_apply : brownianH (fun r ↦ W r ω) s t i =
        (1 / (t - s)) * ∫ r in s..t,
          ((W r ω i - W s ω i) - ((r - s) / (t - s)) * (W t ω i - W s ω i)) := by
      change proj (brownianH (fun r ↦ W r ω) s t) = _
      rw [brownianH_def, map_smul, smul_eq_mul, ← hcomm]
      exact congrArg ((1 / (t - s)) * ·) (intervalIntegral.integral_congr fun r _ ↦ by simp [proj])
    have hi1 : IntervalIntegrable (fun r ↦ W r ω i) volume s t :=
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
        (hW.continuous_path ω)).intervalIntegrable s t
    have hi2 : IntervalIntegrable (fun _ : ℝ ↦ W s ω i) volume s t := intervalIntegrable_const
    have hi3 : IntervalIntegrable (fun r : ℝ ↦ ((r - s) / (t - s)) * (W t ω i - W s ω i))
        volume s t :=
      (by fun_prop : Continuous fun r : ℝ ↦
        ((r - s) / (t - s)) * (W t ω i - W s ω i)).intervalIntegrable s t
    have hlin : ∫ r in s..t, ((r - s) / (t - s)) * (W t ω i - W s ω i) =
        ((t - s) / 2) * (W t ω i - W s ω i) := by
      rw [intervalIntegral.integral_mul_const]
      have hderiv : ∀ r ∈ uIcc s t,
          HasDerivAt (fun x ↦ (1 / (2 * (t - s))) * (x - s) ^ 2) ((r - s) / (t - s)) r := by
        intro r _
        convert HasDerivAt.const_mul (1 / (2 * (t - s))) (hasDerivAt_sub_pow' s 2 r) using 1
        field_simp [hne]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) s t)]
      field_simp [hne]; ring
    have hmul_eval : ∫ r in s..t, (1 / (t - s)) * W r ω i = (1 / (t - s)) * ∫ r in s..t, W r ω i :=
      intervalIntegral.integral_const_mul _ _
    have hs_coe : (s' : ℝ) = s := rfl
    have ht_coe : (t' : ℝ) = t := rfl
    change pathIntFunctional (fun _ ↦ 1 / (t - s)) s t (fun r : ℝ≥0 ↦ W r ω i) - W s' ω i -
      (1 / 2) * (W t' ω i - W s' ω i) = _
    rw [hint_eval, hmul_eval, hs_coe, ht_coe, hH_apply,
      intervalIntegral.integral_sub (hi1.sub hi2) hi3,
      intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const, hlin, smul_eq_mul]
    field_simp [hne]
  · have hcomp_eq : (fun r : ℝ ↦ W r ω i) = (fun x : Euc d ↦ x i) ∘ (fun r ↦ W r ω) := rfl
    have hint_eval : pathIntFunctional (fun r ↦ ((1 / 2) * (t - s) - (r - s)) / (t - s) ^ 2) s t
        (fun r : ℝ≥0 ↦ W r ω i) =
        ∫ r in s..t, (((1 / 2) * (t - s) - (r - s)) / (t - s) ^ 2) * W r ω i := by
      refine pathIntFunctional_eq_integral hst (by fun_prop)
        (by rw [hcomp_eq]; exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
          (hW.continuous_path ω)).continuousOn)
        (fun r : ℝ≥0 ↦ W r ω i) fun r hr ↦ ?_
      change W (r.toNNReal : ℝ) ω i = W r ω i
      rw [Real.coe_toNNReal r (hs.trans hr.1)]
    let proj : Euc d →L[ℝ] ℝ := EuclideanSpace.proj i
    have hcont : Continuous fun r ↦ ((1 / 2) * (t - s) - (r - s)) •
        ((W r ω - W s ω) - ((r - s) / (t - s)) • (W t ω - W s ω)) :=
      ((continuous_const.sub (continuous_id.sub continuous_const)).smul
        (((hW.continuous_path ω).sub continuous_const).sub
          (((continuous_id.sub continuous_const).div_const _).smul continuous_const)))
    have hcomm := proj.intervalIntegral_comp_comm (hcont.intervalIntegrable s t (μ := volume))
    have hK_apply : brownianK (fun r ↦ W r ω) s t i =
        (1 / (t - s) ^ 2) * ∫ r in s..t, ((1 / 2) * (t - s) - (r - s)) *
          ((W r ω i - W s ω i) - ((r - s) / (t - s)) * (W t ω i - W s ω i)) := by
      change proj (brownianK (fun r ↦ W r ω) s t) = _
      rw [brownianK_def, map_smul, smul_eq_mul, ← hcomm]
      exact congrArg ((1 / (t - s) ^ 2) * ·)
        (intervalIntegral.integral_congr fun r _ ↦ by simp [proj])
    have hiA : IntervalIntegrable
        (fun r ↦ ((1 / 2) * (t - s) - (r - s)) * W r ω i) volume s t :=
      ((continuous_const.sub (continuous_id.sub continuous_const)).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
          (hW.continuous_path ω))).intervalIntegrable s t
    have hiB : IntervalIntegrable
        (fun r ↦ ((1 / 2) * (t - s) - (r - s)) * W s ω i) volume s t :=
      (by fun_prop : Continuous fun r ↦ ((1 / 2) * (t - s) - (r - s)) * W s ω i).intervalIntegrable
        s t
    have hiC : IntervalIntegrable
        (fun r ↦ ((1 / 2) * (t - s) - (r - s)) * (((r - s) / (t - s)) * (W t ω i - W s ω i)))
        volume s t := by
      have hc : Continuous fun r ↦
          ((1 / 2) * (t - s) - (r - s)) * (((r - s) / (t - s)) * (W t ω i - W s ω i)) := by
        fun_prop
      exact hc.intervalIntegrable s t
    have hB0 : ∫ r in s..t, ((1 / 2) * (t - s) - (r - s)) * W s ω i = 0 := by
      rw [intervalIntegral.integral_mul_const]
      have h1 : ∫ r in s..t, ((1 / 2) * (t - s) - (r - s)) = 0 := by
        have hderiv : ∀ r ∈ uIcc s t,
            HasDerivAt (fun x ↦ (1 / 2) * (t - s) * (x - s) - (x - s) ^ 2 / 2)
              ((1 / 2) * (t - s) - (r - s)) r := by
          intro r _
          have hs' : HasDerivAt (fun x ↦ x - s) 1 r := HasDerivAt.sub_const s (hasDerivAt_id r)
          have d1 := HasDerivAt.const_mul ((1 / 2) * (t - s)) hs'
          have d2 := HasDerivAt.div_const (hasDerivAt_sub_pow' s 2 r) 2
          convert d1.sub d2 using 1; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (Continuous.intervalIntegrable (by fun_prop) s t)]
        ring
      rw [h1, zero_mul]
    have hC0 : ∫ r in s..t,
        ((1 / 2) * (t - s) - (r - s)) * (((r - s) / (t - s)) * (W t ω i - W s ω i)) =
        -(1 / 12) * (t - s) ^ 2 * (W t ω i - W s ω i) := by
      have heq : (fun r ↦
          ((1 / 2) * (t - s) - (r - s)) * (((r - s) / (t - s)) * (W t ω i - W s ω i))) =
          fun r ↦ (((1 / 2) * (t - s) - (r - s)) * ((r - s) / (t - s))) * (W t ω i - W s ω i) := by
        ext r; ring
      rw [heq, intervalIntegral.integral_mul_const]
      have h1 : ∫ r in s..t, ((1 / 2) * (t - s) - (r - s)) * ((r - s) / (t - s)) =
          -(1 / 12) * (t - s) ^ 2 := by
        have hderiv : ∀ r ∈ uIcc s t,
            HasDerivAt (fun x ↦ (1 / 4) * (x - s) ^ 2 - (1 / (3 * (t - s))) * (x - s) ^ 3)
              (((1 / 2) * (t - s) - (r - s)) * ((r - s) / (t - s))) r := by
          intro r _
          have d1 := HasDerivAt.const_mul (1 / 4 : ℝ) (hasDerivAt_sub_pow' s 2 r)
          have d2 := HasDerivAt.const_mul (1 / (3 * (t - s))) (hasDerivAt_sub_pow' s 3 r)
          convert d1.sub d2 using 1
          field_simp [hne]; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (Continuous.intervalIntegrable (by fun_prop) s t)]
        field_simp [hne]; ring
      rw [h1]
    have hpt : (fun r ↦ ((1 / 2) * (t - s) - (r - s)) *
        ((W r ω i - W s ω i) - ((r - s) / (t - s)) * (W t ω i - W s ω i))) =
        fun r ↦ (((1 / 2) * (t - s) - (r - s)) * W r ω i -
          ((1 / 2) * (t - s) - (r - s)) * W s ω i) -
          ((1 / 2) * (t - s) - (r - s)) * (((r - s) / (t - s)) * (W t ω i - W s ω i)) := by
      ext r; ring
    have hmul_eval : ∫ r in s..t, (((1 / 2) * (t - s) - (r - s)) / (t - s) ^ 2) * W r ω i =
        (1 / (t - s) ^ 2) * ∫ r in s..t, ((1 / 2) * (t - s) - (r - s)) * W r ω i := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun r _ ↦ by ring
    have hs_coe : (s' : ℝ) = s := rfl
    have ht_coe : (t' : ℝ) = t := rfl
    change pathIntFunctional (fun r ↦ ((1 / 2) * (t - s) - (r - s)) / (t - s) ^ 2) s t
        (fun r : ℝ≥0 ↦ W r ω i) + (1 / 12) * (W t' ω i - W s' ω i) = _
    rw [hint_eval, hmul_eval, hs_coe, ht_coe, hK_apply, hpt,
      intervalIntegral.integral_sub (hiA.sub hiB) hiC,
      intervalIntegral.integral_sub hiA hiB, hB0, sub_zero, hC0]
    field_simp [hne]; ring

/-- **Distribution and independence of Brownian integrals (`thm:hk_st`)**: Under a standard
`d`-dimensional Brownian motion `W`, for any `0 ≤ s ≤ t` (`h = t - s`):
1. `W_{s,t} ~ N(0, h I_d)`, `H_{s,t} ~ N(0, (h / 12) I_d)`, `K_{s,t} ~ N(0, (h / 720) I_d)`,
2. `(W_{s,t}, H_{s,t}, K_{s,t})` are mutually independent (`iIndepFun`). -/
theorem hk_st_laws_and_indep {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {W : ℝ → Ω → Euc d}
    {P : Measure Ω} (hW : IsStandardBrownianVec W P) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    HasLaw (fun ω ↦ W t ω - W s ω)
        (multivariateGaussian 0 ((t - s) • (1 : Matrix (Fin d) (Fin d) ℝ))) P ∧
      HasLaw (fun ω ↦ brownianH (fun r ↦ W r ω) s t)
        (multivariateGaussian 0 (((t - s) / 12) • (1 : Matrix (Fin d) (Fin d) ℝ))) P ∧
      HasLaw (fun ω ↦ brownianK (fun r ↦ W r ω) s t)
        (multivariateGaussian 0 (((t - s) / 720) • (1 : Matrix (Fin d) (Fin d) ℝ))) P ∧
      iIndepFun ![fun ω ↦ W t ω - W s ω,
        fun ω ↦ brownianH (fun r ↦ W r ω) s t,
        fun ω ↦ brownianK (fun r ↦ W r ω) s t] P := by
  have hP : IsProbabilityMeasure P := hW.isProbabilityMeasure
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp only [sub_self, zero_div, zero_smul, brownianH_self, brownianK_self]
    rw [multivariateGaussian_zero_cov]
    have hDir : HasLaw (fun _ : Ω ↦ (0 : Euc d)) (Measure.dirac 0) P :=
      ⟨aemeasurable_const, by simp⟩
    refine ⟨hDir, hDir, hDir, ?_⟩
    exact (iIndepFun_const_fun (P := P) (fun _ : Fin 3 ↦ (0 : Euc d))).congr
      fun k ↦ ae_of_all P fun _ ↦ by fin_cases k <;> rfl
  have hW_law := hW.hasLaw_sub hs hlt.le
  obtain ⟨hΦ_meas, hΦ_eq⟩ := hk_st_coord_measurable hW hs hlt
  let h' : ℝ≥0 := ⟨t - s, sub_nonneg.2 hlt.le⟩
  let s' : ℝ≥0 := ⟨s, hs⟩
  have hh_pos : 0 < h' := by exact_mod_cast sub_pos.2 hlt
  let Φ : (ℝ≥0 → ℝ) → (Fin 3 → ℝ) := fun g ↦ ![
    g ⟨t, hs.trans hlt.le⟩ - g s',
    pathIntFunctional (fun _ ↦ 1 / (t - s)) s t g - g s' -
      (1 / 2) * (g ⟨t, hs.trans hlt.le⟩ - g s'),
    pathIntFunctional (fun r ↦ ((1 / 2) * (t - s) - (r - s)) / (t - s) ^ 2) s t g +
      (1 / 12) * (g ⟨t, hs.trans hlt.le⟩ - g s')]
  let X : Fin d → Ω → (Fin 3 → ℝ) := fun i ω ↦ Φ (fun (r : ℝ≥0) ↦ W r ω i)
  have hX_indep : iIndepFun X P := hW.coord_indep.comp (fun _ ↦ Φ) (fun _ ↦ hΦ_meas)
  have hX_gauss : ∀ i : Fin d, HasGaussianLaw (X i) P := by
    intro i
    let B : ℝ≥0 → Ω → ℝ := fun u ω ↦ W ((s' + u : ℝ≥0) : ℝ) ω i - W (s' : ℝ) ω i
    let hB : IsPreBrownianReal B P := (hW.coord_preBrownian i).shift s'
    let ph0 : Lp ℝ 2 (timeMeasure h') :=
      (IsPreBrownianReal.memLp_continuous_timeMeasure h' continuous_const).toLp (fun _ ↦ 1)
    let ph1 : Lp ℝ 2 (timeMeasure h') :=
      (IsPreBrownianReal.memLp_continuous_timeMeasure h' (continuous_phi1_nnreal h')).toLp _
    let ph2 : Lp ℝ 2 (timeMeasure h') :=
      (IsPreBrownianReal.memLp_continuous_timeMeasure h' (continuous_phi2_nnreal h')).toLp _
    obtain ⟨he0, he1, he2⟩ := shifted_coord_eq_wienerIntegral hW hs hlt i
    have hmX : Measurable (X i) := hΦ_meas.comp (.of_eval fun r : ℝ≥0 ↦
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hW.measurable_eval r))
    refine ⟨hmX.aemeasurable, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
    let c0 : ℝ := L (Pi.single 0 1)
    let c1 : ℝ := L (Pi.single 1 1)
    let c2 : ℝ := L (Pi.single 2 1)
    have hL_eq : ∀ x : Fin 3 → ℝ, L x = c0 * x 0 + c1 * x 1 + c2 * x 2 := fun x ↦ by
      have hx : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 + x 2 • Pi.single 2 1 := by
        ext k; fin_cases k <;> simp
      conv_lhs => rw [hx, map_add, map_add, map_smul, map_smul, map_smul]
      simp [c0, c1, c2, mul_comm]
    let fcomb : Lp ℝ 2 (timeMeasure h') := c0 • ph0 + c1 • ph1 + c2 • ph2
    refine ⟨0, ‖fcomb‖₊ ^ 2, ?_⟩
    have hae_L : L ∘ X i =ᵐ[P] hB.wienerIntegralL2 h' fcomb := by
      have hlin : hB.wienerIntegralL2 h' fcomb =
          c0 • hB.wienerIntegralL2 h' ph0 + c1 • hB.wienerIntegralL2 h' ph1 +
            c2 • hB.wienerIntegralL2 h' ph2 := by
        simp [fcomb, map_add, map_smul]
      rw [hlin]
      filter_upwards [he0, he1, he2,
        Lp.coeFn_add (c0 • hB.wienerIntegralL2 h' ph0 + c1 • hB.wienerIntegralL2 h' ph1)
          (c2 • hB.wienerIntegralL2 h' ph2),
        Lp.coeFn_add (c0 • hB.wienerIntegralL2 h' ph0) (c1 • hB.wienerIntegralL2 h' ph1),
        Lp.coeFn_smul c0 (hB.wienerIntegralL2 h' ph0),
        Lp.coeFn_smul c1 (hB.wienerIntegralL2 h' ph1),
        Lp.coeFn_smul c2 (hB.wienerIntegralL2 h' ph2)] with ω h0 h1 h2 ha12 ha01 hs0 hs1 hs2
      obtain ⟨q0, q1, q2⟩ := hΦ_eq i ω
      have q0' : Φ (fun r : ℝ≥0 ↦ W r ω i) 0 = W t ω i - W s ω i := q0
      have q1' : Φ (fun r : ℝ≥0 ↦ W r ω i) 1 = brownianH (fun r ↦ W r ω) s t i := q1
      have q2' : Φ (fun r : ℝ≥0 ↦ W r ω i) 2 = brownianK (fun r ↦ W r ω) s t i := q2
      simp only [Function.comp_apply, hL_eq]
      rw [ha12, Pi.add_apply, ha01, Pi.add_apply, hs0, hs1, hs2]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [h0, h1, h2]
      change c0 * (Φ (fun r : ℝ≥0 ↦ W r ω i) 0) + c1 * (Φ (fun r : ℝ≥0 ↦ W r ω i) 1) +
        c2 * (Φ (fun r : ℝ≥0 ↦ W r ω i) 2) = _
      rw [q0', q1', q2']
    rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hmX.aemeasurable,
      Measure.map_congr hae_L, (hB.hasLaw_wienerIntegralL2 h' fcomb).map_eq]
  have hJoint : HasGaussianLaw (fun ω (i : Fin d) ↦ X i ω) P := hX_indep.hasGaussianLaw hX_gauss
  let transEquiv : (Fin d → Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → Fin d → ℝ) :=
    { toFun := fun f k i ↦ f i k
      invFun := fun g i k ↦ g k i
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_pi fun _ ↦ continuous_pi fun _ ↦
        (continuous_apply _).comp (continuous_apply _)
      continuous_invFun := continuous_pi fun _ ↦ continuous_pi fun _ ↦
        (continuous_apply _).comp (continuous_apply _) }
  have hJointT : HasGaussianLaw (fun ω (k : Fin 3) (i : Fin d) ↦ X i ω k) P :=
    hJoint.map_equiv transEquiv
  have hcov_zero : ∀ k₁ k₂ : Fin 3, k₁ ≠ k₂ → ∀ i₁ i₂ : Fin d,
      cov[fun ω ↦ X i₁ ω k₁, fun ω ↦ X i₂ ω k₂; P] = 0 := by
    intro k₁ k₂ hk i₁ i₂
    by_cases hi : i₁ = i₂
    · subst hi
      let B : ℝ≥0 → Ω → ℝ := fun u ω ↦ W ((s' + u : ℝ≥0) : ℝ) ω i₁ - W (s' : ℝ) ω i₁
      let hB : IsPreBrownianReal B P := (hW.coord_preBrownian i₁).shift s'
      let ph0 : Lp ℝ 2 (timeMeasure h') :=
        (IsPreBrownianReal.memLp_continuous_timeMeasure h' continuous_const).toLp (fun _ ↦ 1)
      let ph1 : Lp ℝ 2 (timeMeasure h') :=
        (IsPreBrownianReal.memLp_continuous_timeMeasure h' (continuous_phi1_nnreal h')).toLp _
      let ph2 : Lp ℝ 2 (timeMeasure h') :=
        (IsPreBrownianReal.memLp_continuous_timeMeasure h' (continuous_phi2_nnreal h')).toLp _
      obtain ⟨he0, he1, he2⟩ := shifted_coord_eq_wienerIntegral hW hs hlt i₁
      obtain ⟨_, _, _, h01, h02, h12⟩ := inner_phi_eq hh_pos
      have hcoord_eq : ∀ k : Fin 3, (fun ω ↦ X i₁ ω k) =ᵐ[P] match k with
          | 0 => ⇑(hB.wienerIntegralL2 h' ph0)
          | 1 => ⇑(hB.wienerIntegralL2 h' ph1)
          | 2 => ⇑(hB.wienerIntegralL2 h' ph2) := by
        intro k
        refine .symm ?_
        have hpt : ∀ ω, X i₁ ω k = match k with
            | 0 => W t ω i₁ - W s ω i₁
            | 1 => brownianH (fun r ↦ W r ω) s t i₁
            | 2 => brownianK (fun r ↦ W r ω) s t i₁ := fun ω ↦ by
          obtain ⟨q0, q1, q2⟩ := hΦ_eq i₁ ω
          have q0' : X i₁ ω 0 = W t ω i₁ - W s ω i₁ := q0
          have q1' : X i₁ ω 1 = brownianH (fun r ↦ W r ω) s t i₁ := q1
          have q2' : X i₁ ω 2 = brownianK (fun r ↦ W r ω) s t i₁ := q2
          fin_cases k
          · exact q0'
          · exact q1'
          · exact q2'
        simp_rw [funext hpt]
        fin_cases k
        · exact he0
        · exact he1
        · exact he2
      rw [TauCeti.covariance_congr_ae (hcoord_eq k₁) (hcoord_eq k₂)]
      fin_cases k₁ <;> fin_cases k₂ <;> try exact absurd rfl hk
      · rw [hB.covariance_wienerIntegralL2]; exact h01
      · rw [hB.covariance_wienerIntegralL2]; exact h02
      · rw [real_inner_comm] at h01; rw [hB.covariance_wienerIntegralL2]; exact h01
      · rw [hB.covariance_wienerIntegralL2]; exact h12
      · rw [real_inner_comm] at h02; rw [hB.covariance_wienerIntegralL2]; exact h02
      · rw [real_inner_comm] at h12; rw [hB.covariance_wienerIntegralL2]; exact h12
    · have hind_pair := hX_indep.indepFun hi
      have hcomp_ind : IndepFun (fun ω ↦ X i₁ ω k₁) (fun ω ↦ X i₂ ω k₂) P :=
        hind_pair.comp (measurable_pi_apply k₁) (measurable_pi_apply k₂)
      exact hcomp_ind.covariance_eq_zero ((hX_gauss i₁).eval k₁).memLp_two
        ((hX_gauss i₂).eval k₂).memLp_two
  have hind_k : iIndepFun (fun (k : Fin 3) ω (i : Fin d) ↦ X i ω k) P :=
    hJointT.iIndepFun_of_covariance_eval hcov_zero
  have hind_vec : iIndepFun ![fun ω ↦ W t ω - W s ω,
      fun ω ↦ brownianH (fun r ↦ W r ω) s t,
      fun ω ↦ brownianK (fun r ↦ W r ω) s t] P := by
    have hcomp : iIndepFun (fun (k : Fin 3) ω ↦ WithLp.toLp 2 (fun i : Fin d ↦ X i ω k)) P :=
      hind_k.comp (fun _ ↦ WithLp.toLp 2)
        (fun _ ↦ (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable)
    refine hcomp.congr fun k ↦ ae_of_all P fun ω ↦ ?_
    ext i
    obtain ⟨q0, q1, q2⟩ := hΦ_eq i ω
    fin_cases k
    · exact q0
    · exact q1
    · exact q2
  have hH_law : HasLaw (fun ω ↦ brownianH (fun r ↦ W r ω) s t)
      (multivariateGaussian 0 (((t - s) / 12) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
    let vH : ℝ≥0 := ⟨(t - s) / 12, by positivity⟩
    have hvH : (vH : ℝ) = (t - s) / 12 := rfl
    rw [← hvH]
    refine hasLaw_multivariateGaussian_of_coord_indep (fun i ↦ ?_) ?_ (fun i ↦ ?_)
    · have heq : (fun ω ↦ brownianH (fun r ↦ W r ω) s t i) = fun ω ↦ X i ω 1 :=
        funext fun ω ↦ (hΦ_eq i ω).2.1.symm
      rw [heq]
      exact (measurable_pi_apply 1).comp (hΦ_meas.comp (.of_eval fun r : ℝ≥0 ↦
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hW.measurable_eval r)))
    · have heq : (fun (i : Fin d) ω ↦ brownianH (fun r ↦ W r ω) s t i) = fun i ω ↦ X i ω 1 :=
        funext₂ fun i ω ↦ (hΦ_eq i ω).2.1.symm
      rw [heq]
      exact hX_indep.comp (fun _ f ↦ f 1) (fun _ ↦ measurable_pi_apply 1)
    · let B : ℝ≥0 → Ω → ℝ := fun u ω ↦ W ((s' + u : ℝ≥0) : ℝ) ω i - W (s' : ℝ) ω i
      let hB : IsPreBrownianReal B P := (hW.coord_preBrownian i).shift s'
      let ph1 : Lp ℝ 2 (timeMeasure h') :=
        (IsPreBrownianReal.memLp_continuous_timeMeasure h' (continuous_phi1_nnreal h')).toLp _
      obtain ⟨_, he1, _⟩ := shifted_coord_eq_wienerIntegral hW hs hlt i
      obtain ⟨_, hn1, _, _, _, _⟩ := inner_phi_eq hh_pos
      have hv_eq : ‖ph1‖₊ ^ 2 = vH := by
        ext
        rw [NNReal.coe_pow, coe_nnNorm, ← real_inner_self_eq_norm_sq, hn1]; rfl
      rw [← hv_eq]
      exact (hB.hasLaw_wienerIntegralL2 h' ph1).congr he1.symm
  have hK_law : HasLaw (fun ω ↦ brownianK (fun r ↦ W r ω) s t)
      (multivariateGaussian 0 (((t - s) / 720) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
    let vK : ℝ≥0 := ⟨(t - s) / 720, by positivity⟩
    have hvK : (vK : ℝ) = (t - s) / 720 := rfl
    rw [← hvK]
    refine hasLaw_multivariateGaussian_of_coord_indep (fun i ↦ ?_) ?_ (fun i ↦ ?_)
    · have heq : (fun ω ↦ brownianK (fun r ↦ W r ω) s t i) = fun ω ↦ X i ω 2 :=
        funext fun ω ↦ (hΦ_eq i ω).2.2.symm
      rw [heq]
      exact (measurable_pi_apply 2).comp (hΦ_meas.comp (.of_eval fun r : ℝ≥0 ↦
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hW.measurable_eval r)))
    · have heq : (fun (i : Fin d) ω ↦ brownianK (fun r ↦ W r ω) s t i) = fun i ω ↦ X i ω 2 :=
        funext₂ fun i ω ↦ (hΦ_eq i ω).2.2.symm
      rw [heq]
      exact hX_indep.comp (fun _ f ↦ f 2) (fun _ ↦ measurable_pi_apply 2)
    · let B : ℝ≥0 → Ω → ℝ := fun u ω ↦ W ((s' + u : ℝ≥0) : ℝ) ω i - W (s' : ℝ) ω i
      let hB : IsPreBrownianReal B P := (hW.coord_preBrownian i).shift s'
      let ph2 : Lp ℝ 2 (timeMeasure h') :=
        (IsPreBrownianReal.memLp_continuous_timeMeasure h' (continuous_phi2_nnreal h')).toLp _
      obtain ⟨_, _, he2⟩ := shifted_coord_eq_wienerIntegral hW hs hlt i
      obtain ⟨_, _, hn2, _, _, _⟩ := inner_phi_eq hh_pos
      have hv_eq : ‖ph2‖₊ ^ 2 = vK := by
        ext
        rw [NNReal.coe_pow, coe_nnNorm, ← real_inner_self_eq_norm_sq, hn2]; rfl
      rw [← hv_eq]
      exact (hB.hasLaw_wienerIntegralL2 h' ph2).congr he2.symm
  exact ⟨hW_law, hH_law, hK_law, hind_vec⟩

end GaussianLawsAndIndependence

end Papers.arxiv_2101_03446
