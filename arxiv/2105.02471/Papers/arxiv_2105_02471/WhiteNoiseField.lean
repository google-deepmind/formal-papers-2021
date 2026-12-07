module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhroshekhar Ghosh, Meixia Lin, Dongfang
   Sun, "Signal Analysis via the Stochastic Geometry of Spectrogram Level Sets",
   arXiv:2105.02471 (v2), https://arxiv.org/abs/2105.02471, DOI:
   https://doi.org/10.1109/TSP.2022.3153596. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties under
   Section 4(b) of CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2105_02471.WhiteNoiseMeasure

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Random Entire Gabor Field, Covariance, and Canonical Metric

This module formalizes Proposition 3 (``, eq. `\eqref{eq: def_Fxi}`),
Proposition 4 (``), and Proposition 5 (``) of Ghosh,
Lin, and Sun (`arXiv:2105.02471v2`):

1. **Random Entire Gabor Field (`whiteNoiseEntireSeries`, `whiteNoiseGabor`,
   `differentiable_whiteNoiseEntireSeries`, `tendsto_whiteNoiseGaborPartial_L2`)**:
   proves that `∑_{k=0}^∞ ⟨ξ, h_k⟩ (π^{k/2} z^k / √(k!))` is entire on `ℂ`, connects
   `ℱ[ξ](z)` with `√π V_g ξ(u, v)` (`whiteNoiseGabor_eq_sqrt_pi_mul_distStft`), and proves
   `L²(μ₁)` convergence of the partial sums.
2. **Covariance and Variance (`whiteNoiseCovariance_eq`, `whiteNoiseVariance_eq`)**:
   proves `K(z, w) = π exp(iπ u₁ v₁ - iπ u₂ v₂ - (π/2)|z|² - (π/2)|w|² + π z w̄)` and
   `σ²(z) = π`.
3. **Canonical Metric (`whiteNoiseCanonicalDist`, `whiteNoiseCanonicalDist_sq_eq`)**:
   proves `d²(z, w) = 2π [1 - cos(π(u₁ + u₂)(v₁ - v₂)) exp(-(π/2)|z - w|²)]`.

## Formalization Notes

* **`levelset.tex:293–298, 323` (`README.md#formalization-notes` §3)**: `levelset.tex:293` writes
  $\mathcal{F}[\xi](z) := V_g \xi(u, v)$, whereas eq. `\eqref{eq: def_Fxi}` (`levelset.tex:298`)
  includes a prefactor $\sqrt{\pi}$, giving $\mathcal{F}[\xi](u + i v) = \sqrt{\pi}\,V_g \xi(u, v)$
  and variance $\sigma^2(z) = \pi$ (`erratum_distStft_vs_whiteNoiseGabor_variance` in
  `SourceErrata.lean`). `whiteNoiseGabor` is defined by `\eqref{eq: def_Fxi}` and
  `whiteNoiseGabor_eq_sqrt_pi_mul_distStft` records the exact $\sqrt{\pi}$ relation.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology InnerProductSpace
open scoped Real ENNReal NNReal ComplexConjugate SchwartzMap

namespace Papers.arxiv_2105_02471

/-! ### 1. L² Convergence of Gaussian Series -/

private lemma integral_coord_mul_coord_infinitePi (k l : ℕ) :
    ∫ ω : ℕ → ℝ, ω k * ω l ∂(Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)) =
      if k = l then 1 else 0 := by
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  have hmp : ∀ m : ℕ, MeasurePreserving (fun ω : ℕ → ℝ ↦ ω m) P₀ (gaussianReal 0 1) :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  have hmem : ∀ m : ℕ, MemLp (fun ω : ℕ → ℝ ↦ ω m) 2 P₀ := fun m ↦
    IsGaussian.memLp_two_id.comp_measurePreserving (hmp m)
  have hint_m : ∀ m : ℕ, Integrable (fun ω : ℕ → ℝ ↦ ω m) P₀ := fun m ↦
    (hmem m).integrable one_le_two
  split_ifs with hkl
  · subst hkl
    have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).integrable_norm_rpow
          two_ne_zero ENNReal.ofNat_ne_top
    have heq : ∫ ω : ℕ → ℝ, ω k * ω k ∂P₀ = ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) := by
      simp_rw [← sq]
      have hmap : ∫ x : ℝ, x ^ 2 ∂(Measure.map (fun ω : ℕ → ℝ ↦ ω k) P₀) =
          ∫ ω : ℕ → ℝ, ω k ^ 2 ∂P₀ :=
        integral_map (measurable_pi_apply k).aemeasurable
          (measurable_id.pow_const 2).aestronglyMeasurable
      rw [(hmp k).map_eq] at hmap
      exact hmap.symm
    rw [heq]
    have hv := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_sub IsGaussian.memLp_two_id] at hv
    simpa using hv
  · have hindep : IndepFun (fun ω : ℕ → ℝ ↦ ω k) (fun ω : ℕ → ℝ ↦ ω l) P₀ :=
      (iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id).indepFun hkl
    have hmul : ∫ ω : ℕ → ℝ, ω k * ω l ∂P₀ =
        (∫ ω : ℕ → ℝ, ω k ∂P₀) * (∫ ω : ℕ → ℝ, ω l ∂P₀) :=
      hindep.integral_mul_eq_mul_integral (hint_m k).aestronglyMeasurable
        (hint_m l).aestronglyMeasurable
    rw [hmul]
    have hm0 : ∫ ω : ℕ → ℝ, ω k ∂P₀ = 0 := by
      have hmap : ∫ x : ℝ, x ∂(Measure.map (fun ω : ℕ → ℝ ↦ ω k) P₀) =
          ∫ ω : ℕ → ℝ, ω k ∂P₀ :=
        integral_map (measurable_pi_apply k).aemeasurable measurable_id.aestronglyMeasurable
      rw [(hmp k).map_eq] at hmap
      simp only [integral_id_gaussianReal] at hmap
      exact hmap.symm
    rw [hm0, zero_mul]

private lemma integrable_coord_mul_coord_infinitePi (k l : ℕ) :
    Integrable (fun ω : ℕ → ℝ ↦ ω k * ω l)
      (Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)) := by
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  have hmp : ∀ m : ℕ, MeasurePreserving (fun ω : ℕ → ℝ ↦ ω m) P₀ (gaussianReal 0 1) :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  have hmem : ∀ m : ℕ, MemLp (fun ω : ℕ → ℝ ↦ ω m) 2 P₀ := fun m ↦
    IsGaussian.memLp_two_id.comp_measurePreserving (hmp m)
  exact (hmem k).integrable_mul (hmem l)

private lemma integral_finset_sum_gaussian_mul_star (s : Finset ℕ) (a b : ℕ → ℂ) :
    ∫ ω : ℕ → ℝ,
        (∑ k ∈ s, ((ω k : ℝ) : ℂ) * a k) * star (∑ l ∈ s, ((ω l : ℝ) : ℂ) * b l)
        ∂(Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)) =
      ∑ k ∈ s, a k * star (b k) := by
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  have hfun : (fun ω : ℕ → ℝ ↦
      (∑ k ∈ s, ((ω k : ℝ) : ℂ) * a k) * star (∑ l ∈ s, ((ω l : ℝ) : ℂ) * b l)) =
      fun ω : ℕ → ℝ ↦ ∑ k ∈ s, ∑ l ∈ s, (((ω k * ω l : ℝ) : ℂ) * (a k * star (b l))) := by
    ext ω
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [star_mul, Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  rw [hfun, integral_finsetSum _ fun k _ ↦
    integrable_finsetSum _ fun l _ ↦
      ((integrable_coord_mul_coord_infinitePi k l).ofReal.mul_const _)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_finsetSum _ fun l _ ↦
    ((integrable_coord_mul_coord_infinitePi k l).ofReal.mul_const _)]
  have hinner : ∀ l ∈ s,
      (∫ ω : ℕ → ℝ, (((ω k * ω l : ℝ) : ℂ) * (a k * star (b l))) ∂P₀) =
        if k = l then a k * star (b k) else 0 := by
    intro l _
    rw [integral_mul_const, integral_complex_ofReal, integral_coord_mul_coord_infinitePi k l]
    split_ifs with hkl
    · subst hkl; simp
    · simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq s k]
  simp [hk]

private lemma memLp_finset_sum_gaussian (s : Finset ℕ) (a : ℕ → ℂ) :
    MemLp (fun ω : ℕ → ℝ ↦ ∑ k ∈ s, ((ω k : ℝ) : ℂ) * a k) 2
      (Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)) := by
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  have hmp : ∀ k : ℕ, MeasurePreserving (fun ω : ℕ → ℝ ↦ ω k) P₀ (gaussianReal 0 1) :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  refine memLp_finsetSum s fun k _ ↦ ?_
  have hk_real : MemLp (fun ω : ℕ → ℝ ↦ ω k) 2 P₀ :=
    IsGaussian.memLp_two_id.comp_measurePreserving (hmp k)
  have hk_cplx : MemLp (fun ω : ℕ → ℝ ↦ ((ω k : ℝ) : ℂ)) 2 P₀ :=
    hk_real.of_le (Complex.measurable_ofReal.comp (measurable_pi_apply k)).aestronglyMeasurable
      (.of_forall fun ω ↦ by simp)
  exact hk_cplx.mul_const (a k)

private lemma eLpNorm_sq_finset_sum_gaussian (s : Finset ℕ) (a : ℕ → ℂ) :
    (eLpNorm (fun ω : ℕ → ℝ ↦ ∑ k ∈ s, ((ω k : ℝ) : ℂ) * a k) 2
      (Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1))).toReal ^ 2 =
      ∑ k ∈ s, ‖a k‖ ^ 2 := by
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  have hmem := memLp_finset_sum_gaussian s a
  have hint_sq : Integrable (fun ω : ℕ → ℝ ↦ ‖∑ k ∈ s, ((ω k : ℝ) : ℂ) * a k‖ ^ 2) P₀ := by
    simpa using hmem.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hnorm_eq : (eLpNorm (fun ω : ℕ → ℝ ↦ ∑ k ∈ s, ((ω k : ℝ) : ℂ) * a k) 2 P₀).toReal ^ 2 =
      ∫ ω : ℕ → ℝ, ‖∑ k ∈ s, ((ω k : ℝ) : ℂ) * a k‖ ^ 2 ∂P₀ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hmem.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat,
      ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one,
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
        hint_sq.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun ω ↦ ?_
    rw [← ofReal_norm, show ENNReal.ofReal ‖∑ k ∈ s, ((ω k : ℝ) : ℂ) * a k‖ ^ (2 : ℝ) =
      ENNReal.ofReal ‖∑ k ∈ s, ((ω k : ℝ) : ℂ) * a k‖ ^ (2 : ℕ) from ENNReal.rpow_natCast _ 2,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hnorm_eq]
  have hre_eq : (fun ω : ℕ → ℝ ↦ ‖∑ k ∈ s, ((ω k : ℝ) : ℂ) * a k‖ ^ 2) =
      fun ω : ℕ → ℝ ↦
        ((∑ k ∈ s, ((ω k : ℝ) : ℂ) * a k) * star (∑ l ∈ s, ((ω l : ℝ) : ℂ) * a l)).re := by
    ext ω
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hint_prod : Integrable (fun ω : ℕ → ℝ ↦
      (∑ k ∈ s, ((ω k : ℝ) : ℂ) * a k) * star (∑ l ∈ s, ((ω l : ℝ) : ℂ) * a l)) P₀ := by
    have hfun : (fun ω : ℕ → ℝ ↦
        (∑ k ∈ s, ((ω k : ℝ) : ℂ) * a k) * star (∑ l ∈ s, ((ω l : ℝ) : ℂ) * a l)) =
        fun ω : ℕ → ℝ ↦ ∑ k ∈ s, ∑ l ∈ s, (((ω k * ω l : ℝ) : ℂ) * (a k * star (a l))) := by
      ext ω
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [star_mul, Complex.star_def, Complex.conj_ofReal]
      push_cast
      ring
    rw [hfun]
    exact integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
      ((integrable_coord_mul_coord_infinitePi k l).ofReal.mul_const _)
  have hre_int : ∫ ω : ℕ → ℝ,
      ((∑ k ∈ s, ((ω k : ℝ) : ℂ) * a k) * star (∑ l ∈ s, ((ω l : ℝ) : ℂ) * a l)).re ∂P₀ =
      (∫ ω : ℕ → ℝ,
        (∑ k ∈ s, ((ω k : ℝ) : ℂ) * a k) * star (∑ l ∈ s, ((ω l : ℝ) : ℂ) * a l) ∂P₀).re := by
    simpa only [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hint_prod
  rw [hre_eq, hre_int, integral_finset_sum_gaussian_mul_star s a a, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private lemma tendsto_sum_gaussian_L2 (a : ℕ → ℂ) (ha : Summable (fun k ↦ ‖a k‖ ^ 2)) :
    ∃ F : Lp ℂ 2 (Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)),
      Tendsto (fun N : ℕ ↦
        (memLp_finset_sum_gaussian (Finset.range N) a).toLp
          (fun ω : ℕ → ℝ ↦ ∑ k ∈ Finset.range N, ((ω k : ℝ) : ℂ) * a k))
        atTop (𝓝 F) := by
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  let seq : ℕ → Lp ℂ 2 P₀ := fun N ↦
    (memLp_finset_sum_gaussian (Finset.range N) a).toLp
      (fun ω : ℕ → ℝ ↦ ∑ k ∈ Finset.range N, ((ω k : ℝ) : ℂ) * a k)
  suffices hcauchy : CauchySeq seq from cauchySeq_tendsto_of_complete hcauchy
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ha.hasSum.tendsto_sum_nat (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N₀, fun m hm n hn ↦ ?_⟩
  wlog hmn : m ≤ n generalizing m n
  · rw [dist_comm]
    exact this n hn m hm (le_of_not_ge hmn)
  have hdiff_eq : seq n - seq m =
      (memLp_finset_sum_gaussian (Finset.Ico m n) a).toLp
        (fun ω : ℕ → ℝ ↦ ∑ k ∈ Finset.Ico m n, ((ω k : ℝ) : ℂ) * a k) := by
    ext1
    filter_upwards [Lp.coeFn_sub (seq n) (seq m),
      (memLp_finset_sum_gaussian (Finset.range n) a).coeFn_toLp,
      (memLp_finset_sum_gaussian (Finset.range m) a).coeFn_toLp,
      (memLp_finset_sum_gaussian (Finset.Ico m n) a).coeFn_toLp] with ω h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4, ← Finset.sum_range_add_sum_Ico _ hmn, add_sub_cancel_left]
  rw [dist_eq_norm, ← norm_neg, neg_sub, hdiff_eq,
    Lp.norm_toLp _ (memLp_finset_sum_gaussian (Finset.Ico m n) a)]
  have hsq := eLpNorm_sq_finset_sum_gaussian (Finset.Ico m n) a
  have hsum_ico : ∑ k ∈ Finset.Ico m n, ‖a k‖ ^ 2 < ε ^ 2 := by
    have h1 := hN₀ m hm
    have h2 := hN₀ n hn
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (ha.sum_le_tsum (Finset.range m)
      (fun _ _ ↦ sq_nonneg _)))] at h1
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (ha.sum_le_tsum (Finset.range n)
      (fun _ _ ↦ sq_nonneg _)))] at h2
    have hadd : ∑ k ∈ Finset.range m, ‖a k‖ ^ 2 + ∑ k ∈ Finset.Ico m n, ‖a k‖ ^ 2 =
        ∑ k ∈ Finset.range n, ‖a k‖ ^ 2 := Finset.sum_range_add_sum_Ico _ hmn
    have hle_tsum : ∑ k ∈ Finset.range n, ‖a k‖ ^ 2 ≤ ∑' k : ℕ, ‖a k‖ ^ 2 :=
      ha.sum_le_tsum (Finset.range n) (fun _ _ ↦ sq_nonneg _)
    linarith
  have hnorm_sq : (eLpNorm (fun ω : ℕ → ℝ ↦ ∑ k ∈ Finset.Ico m n, ((ω k : ℝ) : ℂ) * a k) 2
      P₀).toReal ^ 2 < ε ^ 2 := hsq.trans_lt hsum_ico
  exact (abs_lt_of_sq_lt_sq' hnorm_sq hε.le).2

private lemma exists_Lp_limit_sum_gaussian (a : ℕ → ℂ) (ha : Summable (fun k ↦ ‖a k‖ ^ 2))
    (X : (ℕ → ℝ) → ℂ)
    (hX_lim : ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)),
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ((ω k : ℝ) : ℂ) * a k) atTop (𝓝 (X ω))) :
    ∃ F : Lp ℂ 2 (Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)),
      (F : (ℕ → ℝ) → ℂ) =ᵐ[Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)] X ∧
      Tendsto (fun N : ℕ ↦
        (memLp_finset_sum_gaussian (Finset.range N) a).toLp
          (fun ω : ℕ → ℝ ↦ ∑ k ∈ Finset.range N, ((ω k : ℝ) : ℂ) * a k))
        atTop (𝓝 F) := by
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  let seq : ℕ → Lp ℂ 2 P₀ := fun N ↦
    (memLp_finset_sum_gaussian (Finset.range N) a).toLp
      (fun ω : ℕ → ℝ ↦ ∑ k ∈ Finset.range N, ((ω k : ℝ) : ℂ) * a k)
  obtain ⟨F, hF⟩ := tendsto_sum_gaussian_L2 a ha
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  have hseq_coe : ∀ N : ℕ, (seq N : (ℕ → ℝ) → ℂ) =ᵐ[P₀]
      fun ω : ℕ → ℝ ↦ ∑ k ∈ Finset.range N, ((ω k : ℝ) : ℂ) * a k :=
    fun N ↦ (memLp_finset_sum_gaussian (Finset.range N) a).coeFn_toLp
  have hFX : (F : (ℕ → ℝ) → ℂ) =ᵐ[P₀] X := by
    filter_upwards [hφ_ae, ae_all_iff.mpr fun n ↦ hseq_coe (φ n), hX_lim] with ω h1 h2 h3
    have h1' : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (φ n), ((ω k : ℝ) : ℂ) * a k)
        atTop (𝓝 ((F : (ℕ → ℝ) → ℂ) ω)) := h1.congr h2
    exact tendsto_nhds_unique h1' (h3.comp hφ_mono.tendsto_atTop)
  exact ⟨F, hFX, hF⟩

/-! ### 2. Gabor Transform of White Noise as a Random Entire Function -/

/-- The `k`-th Hermite-Taylor term `⟨ξ, h_k⟩ * (π^{k/2} z^k / √(k!))` of the random entire
series. -/
def whiteNoiseEntireTerm (ξ : 𝓢'(ℝ, ℂ)) (k : ℕ) (z : ℂ) : ℂ :=
  ξ (paperHermiteSchwartz k) *
    (((Real.pi ^ ((k : ℝ) / 2) : ℝ) : ℂ) * z ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))

/-- Random entire power series `∑_{k=0}^∞ ⟨ξ, h_k⟩ (π^{k/2} z^k / √(k!))`. -/
def whiteNoiseEntireSeries (ξ : 𝓢'(ℝ, ℂ)) (z : ℂ) : ℂ :=
  ∑' k : ℕ, whiteNoiseEntireTerm ξ k z

/-- Random Gabor field
`ℱ[ξ](z) = √π exp(iπ u v - (π/2)‖z‖²) ∑_{k=0}^∞ ⟨ξ, h_k⟩ (π^{k/2} z^k / √(k!))`
for `z = u + i v ∈ ℂ`. -/
def whiteNoiseGabor (ξ : 𝓢'(ℝ, ℂ)) (z : ℂ) : ℂ :=
  ((Real.sqrt Real.pi : ℝ) : ℂ) *
    Complex.exp (Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) -
      (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)) *
    whiteNoiseEntireSeries ξ z

/-- `N`-th partial sum of `whiteNoiseGabor`. -/
def whiteNoiseGaborPartial (N : ℕ) (ξ : 𝓢'(ℝ, ℂ)) (z : ℂ) : ℂ :=
  ((Real.sqrt Real.pi : ℝ) : ℂ) *
    Complex.exp (Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) -
      (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)) *
    ∑ k ∈ Finset.range N, whiteNoiseEntireTerm ξ k z

/-- Unfolding lemma for `whiteNoiseEntireTerm`. -/
theorem whiteNoiseEntireTerm_def (ξ : 𝓢'(ℝ, ℂ)) (k : ℕ) (z : ℂ) :
    whiteNoiseEntireTerm ξ k z =
      ξ (paperHermiteSchwartz k) *
        (((Real.pi ^ ((k : ℝ) / 2) : ℝ) : ℂ) * z ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) :=
  rfl

/-- Unfolding lemma for `whiteNoiseEntireSeries`. -/
theorem whiteNoiseEntireSeries_def (ξ : 𝓢'(ℝ, ℂ)) (z : ℂ) :
    whiteNoiseEntireSeries ξ z = ∑' k : ℕ, whiteNoiseEntireTerm ξ k z :=
  rfl

/-- Unfolding lemma for `whiteNoiseGabor`. -/
theorem whiteNoiseGabor_def (ξ : 𝓢'(ℝ, ℂ)) (z : ℂ) :
    whiteNoiseGabor ξ z =
      ((Real.sqrt Real.pi : ℝ) : ℂ) *
        Complex.exp (Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) -
          (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)) *
        whiteNoiseEntireSeries ξ z :=
  rfl

/-- Unfolding lemma for `whiteNoiseGaborPartial`. -/
theorem whiteNoiseGaborPartial_def (N : ℕ) (ξ : 𝓢'(ℝ, ℂ)) (z : ℂ) :
    whiteNoiseGaborPartial N ξ z =
      ((Real.sqrt Real.pi : ℝ) : ℂ) *
        Complex.exp (Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) -
          (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)) *
        ∑ k ∈ Finset.range N, whiteNoiseEntireTerm ξ k z :=
  rfl

private lemma summable_poly_mul_pow_div_sqrt_factorial (d : ℕ) {B : ℝ} (hB : 0 < B) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ d * B ^ k / Real.sqrt (k.factorial : ℝ)) := by
  let u : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ d * B ^ k / Real.sqrt (k.factorial : ℝ)
  have hu_pos : ∀ k : ℕ, 0 < u k := fun k ↦ by
    dsimp only [u]
    positivity
  let N₀ : ℕ := Nat.ceil ((2 ^ (d + 1) * B) ^ 2)
  have hratio : ∀ k : ℕ, N₀ ≤ k → u (k + 1) ≤ (1 / 2 : ℝ) * u k := by
    intro k hk
    have hk_ge : (2 ^ (d + 1) * B) ^ 2 ≤ (k : ℝ) + 1 := by
      have h1 : (2 ^ (d + 1) * B) ^ 2 ≤ (N₀ : ℝ) := Nat.le_ceil _
      have h2 : (N₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hsqrt_ge : 2 ^ (d + 1) * B ≤ Real.sqrt ((k : ℝ) + 1) := by
      have h := Real.sqrt_le_sqrt hk_ge
      rwa [Real.sqrt_sq (by positivity)] at h
    have hpow_le : (((k + 1 : ℕ) : ℝ) + 1) ^ d ≤ 2 ^ d * ((k : ℝ) + 1) ^ d := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ d
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hfac : Real.sqrt (((k + 1).factorial : ℝ)) =
        Real.sqrt ((k : ℝ) + 1) * Real.sqrt (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity),
        Nat.cast_add, Nat.cast_one]
    have hstep : u (k + 1) =
        ((((k + 1 : ℕ) : ℝ) + 1) ^ d / ((k : ℝ) + 1) ^ d) *
          (B / Real.sqrt ((k : ℝ) + 1)) * u k := by
      dsimp only [u]
      rw [hfac, pow_succ]
      have hk1 : ((k : ℝ) + 1) ^ d ≠ 0 := pow_ne_zero d (by positivity)
      have hsk1 : Real.sqrt ((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hsfac : Real.sqrt (k.factorial : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))).ne'
      field_simp [hk1, hsk1, hsfac]
    rw [hstep]
    refine mul_le_mul_of_nonneg_right ?_ (hu_pos k).le
    have h1 : (((k + 1 : ℕ) : ℝ) + 1) ^ d / ((k : ℝ) + 1) ^ d ≤ 2 ^ d := by
      rw [div_le_iff₀ (by positivity)]
      exact hpow_le
    have h2 : B / Real.sqrt ((k : ℝ) + 1) ≤ (2 ^ (d + 1) : ℝ)⁻¹ := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity)),
        inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    calc ((((k + 1 : ℕ) : ℝ) + 1) ^ d / ((k : ℝ) + 1) ^ d) * (B / Real.sqrt ((k : ℝ) + 1))
        ≤ 2 ^ d * (2 ^ (d + 1) : ℝ)⁻¹ :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 1 / 2 := by
          rw [pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, one_div]
  have hgeom : ∀ m : ℕ, u (N₀ + m) ≤ u N₀ * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc, pow_succ]
      calc u (N₀ + m + 1)
          ≤ (1 / 2 : ℝ) * u (N₀ + m) := hratio (N₀ + m) (Nat.le_add_right N₀ m)
        _ ≤ (1 / 2 : ℝ) * (u N₀ * (1 / 2 : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = u N₀ * ((1 / 2 : ℝ) ^ m * (1 / 2 : ℝ)) := by ring
  have hgeom' : ∀ m : ℕ, u (m + N₀) ≤ u N₀ * (1 / 2 : ℝ) ^ m := fun m ↦ by
    simpa [add_comm] using hgeom m
  rw [← summable_nat_add_iff N₀]
  exact Summable.of_nonneg_of_le (fun m ↦ (hu_pos (m + N₀)).le) hgeom'
    ((summable_geometric_two).mul_left (u N₀))

private lemma summable_whiteNoiseEntireTerm (ξ : 𝓢'(ℝ, ℂ)) (z : ℂ) :
    Summable (fun k : ℕ ↦ whiteNoiseEntireTerm ξ k z) := by
  obtain ⟨d, C, hCnn, hbd⟩ := exists_poly_bound_temperedDistribution_paperHermite ξ
  let B : ℝ := Real.sqrt Real.pi * (‖z‖ + 1)
  have hB : 0 < B := mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (by positivity)
  have hsum := (summable_poly_mul_pow_div_sqrt_factorial d hB).mul_left C
  refine Summable.of_norm_bounded hsum fun k ↦ ?_
  dsimp only [whiteNoiseEntireTerm]
  rw [norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg Real.pi_pos.le _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hpi : Real.pi ^ ((k : ℝ) / 2) = (Real.sqrt Real.pi) ^ k := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    ring_nf
  have hz : ‖z‖ ^ k ≤ (‖z‖ + 1) ^ k := pow_le_pow_left₀ (norm_nonneg z) (by linarith) k
  have hnum : Real.pi ^ ((k : ℝ) / 2) * ‖z‖ ^ k ≤ B ^ k := by
    rw [hpi, mul_pow]
    exact mul_le_mul_of_nonneg_left hz (pow_nonneg (Real.sqrt_nonneg _) k)
  calc ‖ξ (paperHermiteSchwartz k)‖ *
        (Real.pi ^ ((k : ℝ) / 2) * ‖z‖ ^ k / Real.sqrt (k.factorial : ℝ))
      ≤ (C * ((k : ℝ) + 1) ^ d) * (B ^ k / Real.sqrt (k.factorial : ℝ)) :=
        mul_le_mul (hbd k) (div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _))
          (by positivity) (by positivity)
    _ = C * (((k : ℝ) + 1) ^ d * B ^ k / Real.sqrt (k.factorial : ℝ)) := by ring

/-- For every tempered distribution `ξ ∈ 𝓢'(ℝ, ℂ)`, the power series
`z ↦ ∑_{k=0}^∞ ⟨ξ, h_k⟩ (π^{k/2} z^k / √(k!))` is entire on `ℂ`. -/
theorem differentiable_whiteNoiseEntireSeries (ξ : 𝓢'(ℝ, ℂ)) :
    Differentiable ℂ (whiteNoiseEntireSeries ξ) := by
  intro z₀
  obtain ⟨d, C, hCnn, hbd⟩ := exists_poly_bound_temperedDistribution_paperHermite ξ
  let R : ℝ := ‖z₀‖ + 1
  have hR : 0 < R := by positivity
  let B : ℝ := Real.sqrt Real.pi * R
  have hB : 0 < B := mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hR
  let u : ℕ → ℝ := fun k ↦ C * (((k : ℝ) + 1) ^ d * B ^ k / Real.sqrt (k.factorial : ℝ))
  have hu : Summable u := (summable_poly_mul_pow_div_sqrt_factorial d hB).mul_left C
  have hdiffOn : DifferentiableOn ℂ (whiteNoiseEntireSeries ξ) (Metric.ball 0 R) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu (fun k z _ ↦ ?_)
      Metric.isOpen_ball (fun k z hz ↦ ?_)
    · refine DifferentiableAt.differentiableWithinAt ?_
      unfold whiteNoiseEntireTerm
      fun_prop
    · dsimp only [whiteNoiseEntireTerm, u]
      rw [norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg Real.pi_pos.le _),
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hzR : ‖z‖ ≤ R := (mem_ball_zero_iff.mp hz).le
      have hpi : Real.pi ^ ((k : ℝ) / 2) = (Real.sqrt Real.pi) ^ k := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
        ring_nf
      have hnum : Real.pi ^ ((k : ℝ) / 2) * ‖z‖ ^ k ≤ B ^ k := by
        rw [hpi, mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzR k)
          (pow_nonneg (Real.sqrt_nonneg _) k)
      calc ‖ξ (paperHermiteSchwartz k)‖ *
            (Real.pi ^ ((k : ℝ) / 2) * ‖z‖ ^ k / Real.sqrt (k.factorial : ℝ))
          ≤ (C * ((k : ℝ) + 1) ^ d) * (B ^ k / Real.sqrt (k.factorial : ℝ)) :=
            mul_le_mul (hbd k) (div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _))
              (by positivity) (by positivity)
        _ = C * (((k : ℝ) + 1) ^ d * B ^ k / Real.sqrt (k.factorial : ℝ)) := by ring
  exact hdiffOn.differentiableAt
    (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (lt_add_one ‖z₀‖)))

/-- `whiteNoiseMeasure`-almost surely, `whiteNoiseEntireSeries ξ` defines an entire function on
`ℂ`. -/
theorem ae_differentiable_whiteNoiseEntireSeries :
    ∀ᵐ ξ ∂whiteNoiseMeasure, Differentiable ℂ (whiteNoiseEntireSeries ξ) :=
  .of_forall differentiable_whiteNoiseEntireSeries

/-- For every `ξ ∈ 𝓢'(ℝ, ℂ)`, `z ↦ whiteNoiseGabor ξ z` is continuous on `ℂ`. -/
theorem continuous_whiteNoiseGabor (ξ : 𝓢'(ℝ, ℂ)) :
    Continuous (whiteNoiseGabor ξ) := by
  unfold whiteNoiseGabor
  refine (continuous_const.mul (Complex.continuous_exp.comp ?_)).mul
    (differentiable_whiteNoiseEntireSeries ξ).continuous
  refine ((continuous_const.mul (Complex.continuous_ofReal.comp Complex.continuous_re)).mul
    (Complex.continuous_ofReal.comp Complex.continuous_im)).sub ?_
  exact continuous_const.mul (Complex.continuous_ofReal.comp (continuous_norm.pow 2))

private lemma ofReal_pi_rpow_div_two (k : ℕ) :
    ((Real.pi ^ ((k : ℝ) / 2) : ℝ) : ℂ) = (Real.pi : ℂ) ^ ((k : ℂ) / 2) := by
  rw [Complex.ofReal_cpow Real.pi_pos.le]
  push_cast
  rfl

/-- Exact relation between the `√π`-normalized random Gabor field `whiteNoiseGabor ξ (u + i v)`
and the unit-window distributional Gabor transform `distStft gaussianWindowSchwartz ξ u v`. -/
theorem whiteNoiseGabor_eq_sqrt_pi_mul_distStft (ξ : 𝓢'(ℝ, ℂ)) (u v : ℝ) :
    whiteNoiseGabor ξ ((u : ℂ) + (v : ℂ) * Complex.I) =
      ((Real.sqrt Real.pi : ℝ) : ℂ) * distStft gaussianWindowSchwartz ξ u v := by
  let z : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
  have hz_re : z.re = u := by simp [z]
  have hz_im : z.im = v := by simp [z]
  have hsum := temperedDistribution_hasSum_paperHermite ξ
    (schwartzTimeFreqShift u v gaussianWindowSchwartz)
  have hterm : (fun k : ℕ ↦
      ⟪paperHermiteLp k, (schwartzTimeFreqShift u v gaussianWindowSchwartz).toLp 2 volume⟫_ℂ *
        ξ (paperHermiteSchwartz k)) =
      fun k : ℕ ↦
        Complex.exp (Real.pi * Complex.I * (u : ℂ) * (v : ℂ) -
          (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)) * whiteNoiseEntireTerm ξ k z := by
    ext k
    have hcoeff : ⟪paperHermiteLp k,
        (schwartzTimeFreqShift u v gaussianWindowSchwartz).toLp 2 volume⟫_ℂ =
        distStft gaussianWindowSchwartz (paperHermiteLp k : 𝓢'(ℝ, ℂ)) u v := by
      rw [inner_paperHermiteLp_toLp_eq_integral, distStft_apply,
        MeasureTheory.Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      have hae : ((paperHermiteLp k : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] paperHermite k := by
        rw [paperHermiteLp_eq_toLp]
        exact (memLp_two_paperHermite k).coeFn_toLp
      filter_upwards [hae] with t ht
      rw [ht, paperHermite_def, smul_eq_mul, mul_comm]
    rw [hcoeff, distStft_gaussianWindow_paperHermite k u v]
    dsimp only [z, whiteNoiseEntireTerm]
    rw [ofReal_pi_rpow_div_two]
    ring
  rw [hterm] at hsum
  have hseries := (summable_whiteNoiseEntireTerm ξ z).hasSum.mul_left
    (Complex.exp (Real.pi * Complex.I * (u : ℂ) * (v : ℂ) -
      (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)))
  have hdist : distStft gaussianWindowSchwartz ξ u v =
      Complex.exp (Real.pi * Complex.I * (u : ℂ) * (v : ℂ) -
        (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)) * whiteNoiseEntireSeries ξ z :=
    hsum.unique hseries
  rw [hdist]
  dsimp only [whiteNoiseGabor]
  rw [hz_re, hz_im]
  ring

private lemma measurable_evalSchwartz_field (φ : 𝓢(ℝ, ℂ)) :
    Measurable[borel 𝓢'(ℝ, ℂ)] (fun ξ : 𝓢'(ℝ, ℂ) ↦ ξ φ) := by
  have h := (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ φ).continuous.borel_measurable
  rwa [← BorelSpace.measurable_eq (α := ℂ)] at h

/-- For every `z : ℂ`, `ξ ↦ whiteNoiseGabor ξ z` is Borel measurable on `𝓢'(ℝ, ℂ)`. -/
theorem measurable_whiteNoiseGabor (z : ℂ) :
    Measurable (fun ξ : 𝓢'(ℝ, ℂ) ↦ whiteNoiseGabor ξ z) := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have hfun : (fun ξ : 𝓢'(ℝ, ℂ) ↦ whiteNoiseGabor ξ z) =
      fun ξ : 𝓢'(ℝ, ℂ) ↦
        ((Real.sqrt Real.pi : ℝ) : ℂ) *
          ξ (schwartzTimeFreqShift z.re z.im gaussianWindowSchwartz) := by
    ext ξ
    conv_lhs => rw [hz]
    rw [whiteNoiseGabor_eq_sqrt_pi_mul_distStft, distStft_apply]
  rw [hfun]
  exact measurable_const.mul (measurable_evalSchwartz_field _)

/-- Measurability of Schwartz evaluation `ξ ↦ ξ φ` on `𝓢'(ℝ, ℂ)`. -/
theorem measurable_evalSchwartz (φ : 𝓢(ℝ, ℂ)) :
    Measurable (fun ξ : 𝓢'(ℝ, ℂ) ↦ ξ φ) :=
  measurable_evalSchwartz_field φ

/-- The `k`-th orthonormal Hermite-Taylor coefficient of the random Gabor field, giving
`whiteNoiseGabor ξ z = ∑' k, ⟨ξ, h_k⟩ * whiteNoiseTaylorCoeff z k`. -/
def whiteNoiseTaylorCoeff (z : ℂ) (k : ℕ) : ℂ :=
  ((Real.sqrt Real.pi : ℝ) : ℂ) *
    Complex.exp (Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) -
      (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)) *
    (((Real.pi ^ ((k : ℝ) / 2) : ℝ) : ℂ) * z ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))

/-- Unfolding lemma for `whiteNoiseTaylorCoeff`. -/
theorem whiteNoiseTaylorCoeff_def (z : ℂ) (k : ℕ) :
    whiteNoiseTaylorCoeff z k =
      ((Real.sqrt Real.pi : ℝ) : ℂ) *
        Complex.exp (Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) -
          (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)) *
        (((Real.pi ^ ((k : ℝ) / 2) : ℝ) : ℂ) * z ^ k /
          ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) :=
  rfl

private lemma whiteNoiseTaylorCoeff_mul_star (z w : ℂ) (k : ℕ) :
    whiteNoiseTaylorCoeff z k * star (whiteNoiseTaylorCoeff w k) =
      (Real.pi : ℂ) *
        Complex.exp (Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) -
          Real.pi * Complex.I * (w.re : ℂ) * (w.im : ℂ) -
          (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) -
          (Real.pi / 2 : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ)) *
        (((Real.pi : ℂ) * z * star w) ^ k / (k.factorial : ℂ)) := by
  dsimp only [whiteNoiseTaylorCoeff]
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
  have hconj_div :
      starRingEnd ℂ (((Real.pi ^ ((k : ℝ) / 2) : ℝ) : ℂ) * w ^ k /
        ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) =
      ((Real.pi ^ ((k : ℝ) / 2) : ℝ) : ℂ) * (star w) ^ k /
        ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) := by
    rw [map_div₀, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_ofReal]
    rfl
  rw [hconj_div]
  have hsqrt_pi :
      ((Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hpi_pow :
      ((Real.pi ^ ((k : ℝ) / 2) : ℝ) : ℂ) * ((Real.pi ^ ((k : ℝ) / 2) : ℝ) : ℂ) =
      (Real.pi : ℂ) ^ k := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add Real.pi_pos, add_halves,
      Real.rpow_natCast, Complex.ofReal_pow]
  have hsqrt_fac :
      ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) * ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) =
      (k.factorial : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hexp_conj :
      starRingEnd ℂ (Real.pi * Complex.I * (w.re : ℂ) * (w.im : ℂ) -
        (Real.pi / 2 : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ)) =
      -Real.pi * Complex.I * (w.re : ℂ) * (w.im : ℂ) -
        (Real.pi / 2 : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, map_div₀, map_ofNat]
    ring
  rw [hexp_conj]
  calc (((Real.sqrt Real.pi : ℝ) : ℂ) *
          Complex.exp (Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) -
            (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)) *
          (((Real.pi ^ ((k : ℝ) / 2) : ℝ) : ℂ) * z ^ k /
            ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))) *
        ((((Real.pi ^ ((k : ℝ) / 2) : ℝ) : ℂ) * (star w) ^ k /
            ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) *
          (Complex.exp (-Real.pi * Complex.I * (w.re : ℂ) * (w.im : ℂ) -
            (Real.pi / 2 : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ)) *
           ((Real.sqrt Real.pi : ℝ) : ℂ)))
      = (((Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ)) *
          (Complex.exp (Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) -
            (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)) *
           Complex.exp (-Real.pi * Complex.I * (w.re : ℂ) * (w.im : ℂ) -
            (Real.pi / 2 : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ))) *
          ((((Real.pi ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
            ((Real.pi ^ ((k : ℝ) / 2) : ℝ) : ℂ)) * z ^ k * (star w) ^ k /
            (((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) *
              ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))) := by ring
    _ = (Real.pi : ℂ) *
          Complex.exp (Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) -
            Real.pi * Complex.I * (w.re : ℂ) * (w.im : ℂ) -
            (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) -
            (Real.pi / 2 : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ)) *
          (((Real.pi : ℂ) * z * star w) ^ k / (k.factorial : ℂ)) := by
          have hexp_eq :
              Complex.exp (Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) -
                (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)) *
              Complex.exp (-Real.pi * Complex.I * (w.re : ℂ) * (w.im : ℂ) -
                (Real.pi / 2 : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ)) =
              Complex.exp (Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) -
                Real.pi * Complex.I * (w.re : ℂ) * (w.im : ℂ) -
                (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) -
                (Real.pi / 2 : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]
            congr 1
            ring
          rw [hsqrt_pi, hexp_eq, hpi_pow, hsqrt_fac, mul_pow, mul_pow]

/-- Exact series identity
`∑' k, whiteNoiseTaylorCoeff z k * star (whiteNoiseTaylorCoeff w k) = K(z, w)`. -/
theorem hasSum_whiteNoiseTaylorCoeff_mul_star (z w : ℂ) :
    HasSum (fun k : ℕ ↦ whiteNoiseTaylorCoeff z k * star (whiteNoiseTaylorCoeff w k))
      ((Real.pi : ℂ) *
        Complex.exp (Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) -
          Real.pi * Complex.I * (w.re : ℂ) * (w.im : ℂ) -
          (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) -
          (Real.pi / 2 : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ) +
          (Real.pi : ℂ) * z * star w)) := by
  have hexp := NormedSpace.expSeries_div_hasSum_exp ((Real.pi : ℂ) * z * star w)
  rw [← Complex.exp_eq_exp_ℂ] at hexp
  have hmul := hexp.mul_left ((Real.pi : ℂ) *
    Complex.exp (Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) -
      Real.pi * Complex.I * (w.re : ℂ) * (w.im : ℂ) -
      (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) -
      (Real.pi / 2 : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ)))
  have hsum' := hmul.congr_fun fun k ↦ by
    simpa [mul_assoc] using whiteNoiseTaylorCoeff_mul_star z w k
  have hlim :
      (Real.pi : ℂ) *
        Complex.exp (Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) -
          Real.pi * Complex.I * (w.re : ℂ) * (w.im : ℂ) -
          (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) -
          (Real.pi / 2 : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ)) *
        Complex.exp ((Real.pi : ℂ) * z * star w) =
      (Real.pi : ℂ) *
        Complex.exp (Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) -
          Real.pi * Complex.I * (w.re : ℂ) * (w.im : ℂ) -
          (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) -
          (Real.pi / 2 : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ) +
          (Real.pi : ℂ) * z * star w) := by
    rw [mul_assoc, ← Complex.exp_add]
  rw [← hlim]
  convert hsum'
  rfl

/-- Summability of `k ↦ ‖whiteNoiseTaylorCoeff z k‖ ^ 2`. -/
theorem summable_norm_sq_whiteNoiseTaylorCoeff (z : ℂ) :
    Summable (fun k : ℕ ↦ ‖whiteNoiseTaylorCoeff z k‖ ^ 2) := by
  have hre :=
    (hasSum_whiteNoiseTaylorCoeff_mul_star z z).map Complex.reCLM Complex.reCLM.continuous
  refine hre.summable.congr fun k ↦ ?_
  change (whiteNoiseTaylorCoeff z k * star (whiteNoiseTaylorCoeff z k)).re = _
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private lemma gabor_pullback_data (z : ℂ) :
    ∃ (X : (ℕ → ℝ) → ℂ) (F : Lp ℂ 2 (Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1))),
      Measurable X ∧
      (∀ᵐ ξ ∂whiteNoiseMeasure,
        whiteNoiseGabor ξ z = X (fun k : ℕ ↦ (ξ (paperHermiteSchwartz k)).re)) ∧
      (∀ N : ℕ, ∀ᵐ ξ ∂whiteNoiseMeasure,
        whiteNoiseGaborPartial N ξ z =
          ∑ k ∈ Finset.range N, ((ξ (paperHermiteSchwartz k)).re : ℂ) * whiteNoiseTaylorCoeff z k) ∧
      (F : (ℕ → ℝ) → ℂ) =ᵐ[Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)] X ∧
      Tendsto (fun N : ℕ ↦
        (memLp_finset_sum_gaussian (Finset.range N) (whiteNoiseTaylorCoeff z)).toLp
          (fun ω : ℕ → ℝ ↦ ∑ k ∈ Finset.range N, ((ω k : ℝ) : ℂ) * whiteNoiseTaylorCoeff z k))
        atTop (𝓝 F) := by
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  let c : ℕ → ℂ := fun k ↦
    ((Real.pi ^ ((k : ℝ) / 2) : ℝ) : ℂ) * z ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)
  let E : ℂ := ((Real.sqrt Real.pi : ℝ) : ℂ) *
    Complex.exp (Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) -
      (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ))
  have hc_summ : Summable (fun k : ℕ ↦ ‖c k‖) := by
    let B : ℝ := Real.sqrt Real.pi * (‖z‖ + 1)
    have hB : 0 < B := mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (by positivity)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (summable_poly_mul_pow_div_sqrt_factorial 0 hB)
    dsimp only [c]
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg Real.pi_pos.le _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _), pow_zero, one_mul]
    have hpi : Real.pi ^ ((k : ℝ) / 2) = (Real.sqrt Real.pi) ^ k := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
      ring_nf
    have hz : ‖z‖ ^ k ≤ (‖z‖ + 1) ^ k := pow_le_pow_left₀ (norm_nonneg z) (by linarith) k
    have hnum : Real.pi ^ ((k : ℝ) / 2) * ‖z‖ ^ k ≤ B ^ k := by
      rw [hpi, mul_pow]
      exact mul_le_mul_of_nonneg_left hz (pow_nonneg (Real.sqrt_nonneg _) k)
    exact div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)
  let X : (ℕ → ℝ) → ℂ := fun ω ↦ E * ∑' k : ℕ, ((ω k : ℝ) : ℂ) * c k
  have hX_meas : Measurable X := by
    refine measurable_const.mul (Measurable.tsum fun k ↦ ?_)
    exact (Complex.measurable_ofReal.comp (measurable_pi_apply k)).mul measurable_const
  have hae_lim : ∀ᵐ ω ∂P₀,
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ((ω k : ℝ) : ℂ) * whiteNoiseTaylorCoeff z k)
        atTop (𝓝 (X ω)) := by
    have hlim_prob : ∀ᵐ ω ∂P₀, ∃ M : ℕ, ∀ k : ℕ, |ω k| ≤ (M : ℝ) * ((k : ℝ) + 1) := by
      let f : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun k ω ↦ ENNReal.ofReal ((ω k) ^ 2 / ((k : ℝ) + 1) ^ 2)
      have hf_meas : ∀ k : ℕ, Measurable (f k) := fun k ↦
        ENNReal.measurable_ofReal.comp
          (((measurable_pi_apply k).pow_const 2).div measurable_const)
      have hterm : ∀ k : ℕ, ∫⁻ ω, f k ω ∂P₀ = ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2) := by
        intro k
        have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) k
        have hint_k : Integrable (fun x : ℝ ↦ x ^ 2 / ((k : ℝ) + 1) ^ 2) (gaussianReal 0 1) := by
          have hid : MemLp id 2 (gaussianReal 0 1) := IsGaussian.memLp_two_id
          have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
            simpa [Real.norm_eq_abs, sq_abs] using
              hid.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
          exact hsq.div_const (((k : ℝ) + 1) ^ 2)
        have hcomp : ∫⁻ ω, f k ω ∂P₀ =
            ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2 / ((k : ℝ) + 1) ^ 2) ∂(gaussianReal 0 1) := by
          have hm : Measurable (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2 / ((k : ℝ) + 1) ^ 2)) :=
            ENNReal.measurable_ofReal.comp ((measurable_id.pow_const 2).div measurable_const)
          rw [← hmp.map_eq, lintegral_map hm (measurable_pi_apply k)]
        rw [hcomp, ← ofReal_integral_eq_lintegral_ofReal hint_k (.of_forall fun _ ↦ by positivity)]
        congr 1
        rw [integral_div]
        have hv := variance_id_gaussianReal (μ := 0) (v := 1)
        rw [variance_eq_sub IsGaussian.memLp_two_id] at hv
        have hvar : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by simpa using hv
        rw [hvar]
      have hsum_one : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) := by
        have h1 : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
          simpa only [one_div] using
            (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
        simpa [Nat.cast_add, Nat.cast_one] using h1
      have hlint_lt : ∫⁻ ω, (∑' k : ℕ, f k ω) ∂P₀ < ⊤ := by
        rw [lintegral_tsum fun k ↦ (hf_meas k).aemeasurable]
        simp_rw [hterm]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum_one]
        exact ENNReal.ofReal_lt_top
      filter_upwards [ae_lt_top (Measurable.tsum hf_meas) hlint_lt.ne] with ω hω
      obtain ⟨M, hM⟩ := exists_nat_ge (∑' k : ℕ, f k ω).toReal
      refine ⟨M + 1, fun k ↦ ?_⟩
      have hle_tsum : f k ω ≤ ∑' n : ℕ, f n ω := le_tsum (fun n ↦ f n ω) k
      have hreal : (ω k) ^ 2 / ((k : ℝ) + 1) ^ 2 ≤ (M : ℝ) := by
        have h1 := ENNReal.toReal_mono hω.ne hle_tsum
        rw [ENNReal.toReal_ofReal (by positivity)] at h1
        exact h1.trans hM
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hsq : (ω k) ^ 2 ≤ ((M + 1 : ℕ) : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2 := by
        have h2 : (ω k) ^ 2 ≤ (M : ℝ) * ((k : ℝ) + 1) ^ 2 :=
          (div_le_iff₀ (sq_pos_of_pos hk_pos)).mp hreal
        have hM2 : (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ 2 := by
          push_cast
          nlinarith
        exact h2.trans (mul_le_mul_of_nonneg_right hM2 (sq_nonneg _))
      have habs_sq : |ω k| ^ 2 ≤ (((M + 1 : ℕ) : ℝ) * ((k : ℝ) + 1)) ^ 2 := by
        rw [sq_abs, mul_pow]
        exact hsq
      exact (abs_le_of_sq_le_sq' habs_sq (by positivity)).2
    filter_upwards [hlim_prob] with ω ⟨M, hM⟩
    let B : ℝ := Real.sqrt Real.pi * (‖z‖ + 1)
    have hB : 0 < B := mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (by positivity)
    have hsumm_ω : Summable (fun k : ℕ ↦ ((ω k : ℝ) : ℂ) * c k) := by
      refine Summable.of_norm_bounded
        ((summable_poly_mul_pow_div_sqrt_factorial 1 hB).mul_left (M : ℝ)) fun k ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |ω k| ≤ (M : ℝ) * ((k : ℝ) + 1) ^ 1 := by simpa using hM k
      have h2 : ‖c k‖ ≤ B ^ k / Real.sqrt (k.factorial : ℝ) := by
        dsimp only [c]
        rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg Real.pi_pos.le _),
          Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have hpi : Real.pi ^ ((k : ℝ) / 2) = (Real.sqrt Real.pi) ^ k := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
          ring_nf
        have hz : ‖z‖ ^ k ≤ (‖z‖ + 1) ^ k := pow_le_pow_left₀ (norm_nonneg z) (by linarith) k
        have hnum : Real.pi ^ ((k : ℝ) / 2) * ‖z‖ ^ k ≤ B ^ k := by
          rw [hpi, mul_pow]
          exact mul_le_mul_of_nonneg_left hz (pow_nonneg (Real.sqrt_nonneg _) k)
        exact div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)
      calc |ω k| * ‖c k‖
          ≤ ((M : ℝ) * ((k : ℝ) + 1) ^ 1) * (B ^ k / Real.sqrt (k.factorial : ℝ)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = (M : ℝ) * (((k : ℝ) + 1) ^ 1 * B ^ k / Real.sqrt (k.factorial : ℝ)) := by ring
    have hhas : HasSum (fun k : ℕ ↦ ((ω k : ℝ) : ℂ) * whiteNoiseTaylorCoeff z k) (X ω) := by
      have hm := hsumm_ω.hasSum.mul_left E
      refine hm.congr_fun fun k ↦ ?_
      dsimp only [whiteNoiseTaylorCoeff, E, c]
      ring
    exact hhas.tendsto_sum_nat
  obtain ⟨F, hFX, hF⟩ :=
    exists_Lp_limit_sum_gaussian (whiteNoiseTaylorCoeff z)
      (summable_norm_sq_whiteNoiseTaylorCoeff z) X hae_lim
  refine ⟨X, F, hX_meas, ?_, ?_, hFX, hF⟩
  · filter_upwards [ae_isRealTempered_whiteNoiseMeasure] with ξ hξ
    dsimp only [whiteNoiseGabor, whiteNoiseEntireSeries, whiteNoiseEntireTerm, X, E, c]
    congr 1
    refine tsum_congr fun k ↦ ?_
    have hre_k : ξ (paperHermiteSchwartz k) = ((ξ (paperHermiteSchwartz k)).re : ℂ) :=
      isRealTempered_iff.mp hξ (paperHermiteSchwartzReal k)
    rw [hre_k]
    rfl
  · intro N
    filter_upwards [ae_isRealTempered_whiteNoiseMeasure] with ξ hξ
    dsimp only [whiteNoiseGaborPartial, whiteNoiseEntireTerm, whiteNoiseTaylorCoeff]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hre_k : ξ (paperHermiteSchwartz k) = ((ξ (paperHermiteSchwartz k)).re : ℂ) :=
      isRealTempered_iff.mp hξ (paperHermiteSchwartzReal k)
    conv_lhs => rw [hre_k]
    change ((Real.sqrt Real.pi : ℝ) : ℂ) *
        Complex.exp (Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) -
          (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)) *
        ((((ξ (paperHermiteSchwartz k)).re : ℝ) : ℂ) *
          (((Real.pi ^ ((k : ℝ) / 2) : ℝ) : ℂ) * z ^ k /
            ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))) = _
    ring

/-- For every `z : ℂ`, `ξ ↦ whiteNoiseGabor ξ z` belongs to `L²(μ₁)`. -/
theorem memLp_two_whiteNoiseGabor (z : ℂ) :
    MemLp (fun ξ : 𝓢'(ℝ, ℂ) ↦ whiteNoiseGabor ξ z) 2 whiteNoiseMeasure := by
  let evalRe : 𝓢'(ℝ, ℂ) → (ℕ → ℝ) := fun ξ k ↦ (ξ (paperHermiteSchwartz k)).re
  have hevalRe_meas : Measurable evalRe :=
    Measurable.of_eval fun k ↦ Complex.measurable_re.comp (measurable_evalSchwartz_field _)
  obtain ⟨X, F, hX_meas, hae_eq, _, hFX, _⟩ := gabor_pullback_data z
  have hX_mem : MemLp X 2 (whiteNoiseMeasure.map evalRe) := by
    rw [hasLaw_eval_paperHermite_whiteNoiseMeasure.map_eq]
    exact (Lp.memLp F).ae_eq hFX
  have hcomp_mem : MemLp (X ∘ evalRe) 2 whiteNoiseMeasure :=
    (memLp_map_measure_iff hX_meas.aestronglyMeasurable hevalRe_meas.aemeasurable).mp hX_mem
  exact hcomp_mem.ae_eq (hae_eq.mono fun ξ h ↦ h.symm)

/-- `L²(μ₁)` convergence of the partial sums of `ℱ[ξ](z)`. -/
theorem tendsto_whiteNoiseGaborPartial_L2 (z : ℂ) :
    Tendsto (fun N : ℕ ↦
      eLpNorm (fun ξ : 𝓢'(ℝ, ℂ) ↦ whiteNoiseGaborPartial N ξ z - whiteNoiseGabor ξ z) 2
        whiteNoiseMeasure) atTop (𝓝 0) := by
  let evalRe : 𝓢'(ℝ, ℂ) → (ℕ → ℝ) := fun ξ k ↦ (ξ (paperHermiteSchwartz k)).re
  have hevalRe_meas : Measurable evalRe :=
    Measurable.of_eval fun k ↦ Complex.measurable_re.comp (measurable_evalSchwartz_field _)
  obtain ⟨X, F, hX_meas, hae_eq, hae_part, hFX, hF⟩ := gabor_pullback_data z
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  let seq : ℕ → Lp ℂ 2 P₀ := fun N ↦
    (memLp_finset_sum_gaussian (Finset.range N) (whiteNoiseTaylorCoeff z)).toLp
      (fun ω : ℕ → ℝ ↦ ∑ k ∈ Finset.range N, ((ω k : ℝ) : ℂ) * whiteNoiseTaylorCoeff z k)
  have h_edist : Tendsto (fun N : ℕ ↦ edist (seq N) F) atTop (𝓝 0) :=
    tendsto_iff_edist_tendsto_0.mp hF
  refine h_edist.congr fun N ↦ ?_
  let gN : (ℕ → ℝ) → ℂ := fun ω ↦
    (∑ k ∈ Finset.range N, ((ω k : ℝ) : ℂ) * whiteNoiseTaylorCoeff z k) - X ω
  have hgN_meas : AEStronglyMeasurable gN P₀ := by
    have hsum_meas : Measurable
        (fun ω : ℕ → ℝ ↦ ∑ k ∈ Finset.range N, ((ω k : ℝ) : ℂ) * whiteNoiseTaylorCoeff z k) :=
      Finset.measurable_sum _ fun k _ ↦
        (Complex.measurable_ofReal.comp (measurable_pi_apply k)).mul measurable_const
    exact (hsum_meas.sub hX_meas).aestronglyMeasurable
  have heq_map : eLpNorm (gN ∘ evalRe) 2 whiteNoiseMeasure = eLpNorm gN 2 P₀ := by
    have hgN_meas' : AEStronglyMeasurable gN (Measure.map evalRe whiteNoiseMeasure) := by
      rwa [hasLaw_eval_paperHermite_whiteNoiseMeasure.map_eq]
    rw [← eLpNorm_map_measure hgN_meas' hevalRe_meas.aemeasurable]
    dsimp only [P₀]
    rw [hasLaw_eval_paperHermite_whiteNoiseMeasure.map_eq]
  have hae_diff : (fun ξ : 𝓢'(ℝ, ℂ) ↦
      whiteNoiseGaborPartial N ξ z - whiteNoiseGabor ξ z) =ᵐ[whiteNoiseMeasure]
      gN ∘ evalRe := by
    filter_upwards [hae_part N, hae_eq] with ξ h1 h2
    simp only [Function.comp_apply, gN, evalRe, h1, h2]
  rw [eLpNorm_congr_ae hae_diff, heq_map, Lp.edist_def]
  refine eLpNorm_congr_ae ?_
  filter_upwards [(memLp_finset_sum_gaussian (Finset.range N) (whiteNoiseTaylorCoeff z)).coeFn_toLp,
    hFX] with ω h1 h2
  dsimp only [gN]
  rw [Pi.sub_apply, h1, h2]

/-! ### 3. Covariance Function and Canonical Metric -/

/-- `ξ ↦ whiteNoiseGabor ξ z` is `μ₁`-integrable for every `z : ℂ`. -/
theorem integrable_whiteNoiseGabor (z : ℂ) :
    Integrable (fun ξ : 𝓢'(ℝ, ℂ) ↦ whiteNoiseGabor ξ z) whiteNoiseMeasure :=
  (memLp_two_whiteNoiseGabor z).integrable one_le_two

/-- `ℱ[ξ](z)` is centered (`𝔼[ℱ[ξ](z)] = 0`) for every `z : ℂ`. -/
theorem integral_whiteNoiseGabor (z : ℂ) :
    ∫ ξ : 𝓢'(ℝ, ℂ), whiteNoiseGabor ξ z ∂whiteNoiseMeasure = 0 := by
  let evalRe : 𝓢'(ℝ, ℂ) → (ℕ → ℝ) := fun ξ k ↦ (ξ (paperHermiteSchwartz k)).re
  have hevalRe_meas : Measurable evalRe :=
    Measurable.of_eval fun k ↦ Complex.measurable_re.comp (measurable_evalSchwartz_field _)
  obtain ⟨X, F, hX_meas, hae_eq, _, hFX, hF⟩ := gabor_pullback_data z
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  have hmap_int :
      ∫ ξ : 𝓢'(ℝ, ℂ), whiteNoiseGabor ξ z ∂whiteNoiseMeasure = ∫ ω : ℕ → ℝ, X ω ∂P₀ := by
    rw [integral_congr_ae hae_eq, ← integral_map hevalRe_meas.aemeasurable
      (by rw [hasLaw_eval_paperHermite_whiteNoiseMeasure.map_eq]
          exact hX_meas.aestronglyMeasurable)]
    dsimp only [P₀]
    rw [hasLaw_eval_paperHermite_whiteNoiseMeasure.map_eq]
  rw [hmap_int, ← integral_congr_ae hFX]
  let oneLp : Lp ℂ 2 P₀ := (memLp_const (1 : ℂ)).toLp (fun _ ↦ (1 : ℂ))
  have hinner_eq : ∀ G : Lp ℂ 2 P₀, ⟪oneLp, G⟫_ℂ = ∫ ω : ℕ → ℝ, (G : (ℕ → ℝ) → ℂ) ω ∂P₀ := by
    intro G
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_const (1 : ℂ)).coeFn_toLp] with ω h1
    rw [RCLike.inner_apply, h1, map_one, mul_one]
  rw [← hinner_eq F]
  let seq : ℕ → Lp ℂ 2 P₀ := fun N ↦
    (memLp_finset_sum_gaussian (Finset.range N) (whiteNoiseTaylorCoeff z)).toLp
      (fun ω : ℕ → ℝ ↦ ∑ k ∈ Finset.range N, ((ω k : ℝ) : ℂ) * whiteNoiseTaylorCoeff z k)
  have htend : Tendsto (fun N : ℕ ↦ ⟪oneLp, seq N⟫_ℂ) atTop (𝓝 ⟪oneLp, F⟫_ℂ) :=
    ((continuous_const.inner continuous_id).tendsto F).comp hF
  have hzero : ∀ N : ℕ, ⟪oneLp, seq N⟫_ℂ = 0 := by
    intro N
    rw [hinner_eq (seq N),
      integral_congr_ae
        (memLp_finset_sum_gaussian (Finset.range N) (whiteNoiseTaylorCoeff z)).coeFn_toLp]
    have hmp : ∀ k : ℕ, MeasurePreserving (fun ω : ℕ → ℝ ↦ ω k) P₀ (gaussianReal 0 1) :=
      measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
    have hint_k : ∀ k : ℕ,
        Integrable (fun ω : ℕ → ℝ ↦ ((ω k : ℝ) : ℂ) * whiteNoiseTaylorCoeff z k) P₀ :=
      fun k ↦ ((IsGaussian.memLp_two_id.comp_measurePreserving (hmp k)).integrable
        one_le_two).ofReal.mul_const _
    rw [integral_finsetSum _ fun k _ ↦ hint_k k]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [integral_mul_const, integral_complex_ofReal]
    have hm0 : ∫ ω : ℕ → ℝ, ω k ∂P₀ = 0 := by
      have hmap : ∫ x : ℝ, x ∂(Measure.map (fun ω : ℕ → ℝ ↦ ω k) P₀) =
          ∫ ω : ℕ → ℝ, ω k ∂P₀ :=
        integral_map (measurable_pi_apply k).aemeasurable measurable_id.aestronglyMeasurable
      rw [(hmp k).map_eq] at hmap
      simp only [integral_id_gaussianReal] at hmap
      exact hmap.symm
    rw [hm0, Complex.ofReal_zero, zero_mul]
  simp_rw [hzero] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

/-- Covariance function `K(z, w) = 𝔼[(ℱ[ξ](z) - 𝔼[ℱ[ξ](z)]) conj(ℱ[ξ](w) - 𝔼[ℱ[ξ](w)])]`
of the random Gabor field. -/
def whiteNoiseCovariance (z w : ℂ) : ℂ :=
  ∫ ξ : 𝓢'(ℝ, ℂ),
    (whiteNoiseGabor ξ z - ∫ η, whiteNoiseGabor η z ∂whiteNoiseMeasure) *
      star (whiteNoiseGabor ξ w - ∫ η, whiteNoiseGabor η w ∂whiteNoiseMeasure)
    ∂whiteNoiseMeasure

/-- Unfolding lemma for `whiteNoiseCovariance`. -/
theorem whiteNoiseCovariance_def (z w : ℂ) :
    whiteNoiseCovariance z w =
      ∫ ξ : 𝓢'(ℝ, ℂ),
        (whiteNoiseGabor ξ z - ∫ η, whiteNoiseGabor η z ∂whiteNoiseMeasure) *
          star (whiteNoiseGabor ξ w - ∫ η, whiteNoiseGabor η w ∂whiteNoiseMeasure)
        ∂whiteNoiseMeasure :=
  rfl

/-- Explicit formula for the covariance function `K(z, w)` of `{ℱ[ξ](z)}_{z ∈ ℂ}`. -/
theorem whiteNoiseCovariance_eq (u₁ v₁ u₂ v₂ : ℝ) :
    let z : ℂ := (u₁ : ℂ) + (v₁ : ℂ) * Complex.I
    let w : ℂ := (u₂ : ℂ) + (v₂ : ℂ) * Complex.I
    whiteNoiseCovariance z w =
      (Real.pi : ℂ) *
        Complex.exp (Real.pi * Complex.I * (u₁ : ℂ) * (v₁ : ℂ) -
          Real.pi * Complex.I * (u₂ : ℂ) * (v₂ : ℂ) -
          (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) -
          (Real.pi / 2 : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ) +
          (Real.pi : ℂ) * z * star w) := by
  intro z w
  have hz_re : z.re = u₁ := by simp [z]
  have hz_im : z.im = v₁ := by simp [z]
  have hw_re : w.re = u₂ := by simp [w]
  have hw_im : w.im = v₂ := by simp [w]
  unfold whiteNoiseCovariance
  rw [integral_whiteNoiseGabor z, integral_whiteNoiseGabor w]
  simp_rw [sub_zero]
  let evalRe : 𝓢'(ℝ, ℂ) → (ℕ → ℝ) := fun ξ k ↦ (ξ (paperHermiteSchwartz k)).re
  have hevalRe_meas : Measurable evalRe :=
    Measurable.of_eval fun k ↦ Complex.measurable_re.comp (measurable_evalSchwartz_field _)
  obtain ⟨Xz, Fz, hXz_meas, hae_z, _, hFXz, hFz⟩ := gabor_pullback_data z
  obtain ⟨Xw, Fw, hXw_meas, hae_w, _, hFXw, hFw⟩ := gabor_pullback_data w
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  have hae_prod : (fun ξ : 𝓢'(ℝ, ℂ) ↦
      whiteNoiseGabor ξ z * star (whiteNoiseGabor ξ w)) =ᵐ[whiteNoiseMeasure]
      fun ξ : 𝓢'(ℝ, ℂ) ↦ Xz (evalRe ξ) * star (Xw (evalRe ξ)) := by
    filter_upwards [hae_z, hae_w] with ξ h1 h2
    simp only [evalRe, h1, h2]
  have hmap_prod :
      ∫ ξ : 𝓢'(ℝ, ℂ), whiteNoiseGabor ξ z * star (whiteNoiseGabor ξ w) ∂whiteNoiseMeasure =
        ∫ ω : ℕ → ℝ, Xz ω * star (Xw ω) ∂P₀ := by
    rw [integral_congr_ae hae_prod,
      ← integral_map (f := fun ω : ℕ → ℝ ↦ Xz ω * star (Xw ω)) hevalRe_meas.aemeasurable
        (by rw [hasLaw_eval_paperHermite_whiteNoiseMeasure.map_eq]
            exact (hXz_meas.mul (continuous_star.measurable.comp hXw_meas)).aestronglyMeasurable)]
    dsimp only [P₀]
    rw [hasLaw_eval_paperHermite_whiteNoiseMeasure.map_eq]
  rw [hmap_prod]
  have hinner_eq : ∫ ω : ℕ → ℝ, Xz ω * star (Xw ω) ∂P₀ = ⟪Fw, Fz⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hFXz, hFXw] with ω h1 h2
    rw [h1, h2, RCLike.inner_apply, starRingEnd_apply, mul_comm]
  rw [hinner_eq]
  let seqZ : ℕ → Lp ℂ 2 P₀ := fun N ↦
    (memLp_finset_sum_gaussian (Finset.range N) (whiteNoiseTaylorCoeff z)).toLp
      (fun ω : ℕ → ℝ ↦ ∑ k ∈ Finset.range N, ((ω k : ℝ) : ℂ) * whiteNoiseTaylorCoeff z k)
  let seqW : ℕ → Lp ℂ 2 P₀ := fun N ↦
    (memLp_finset_sum_gaussian (Finset.range N) (whiteNoiseTaylorCoeff w)).toLp
      (fun ω : ℕ → ℝ ↦ ∑ k ∈ Finset.range N, ((ω k : ℝ) : ℂ) * whiteNoiseTaylorCoeff w k)
  have htend1 : Tendsto (fun N : ℕ ↦ ⟪seqW N, seqZ N⟫_ℂ) atTop (𝓝 ⟪Fw, Fz⟫_ℂ) :=
    ((continuous_fst.inner continuous_snd).tendsto (Fw, Fz)).comp (hFw.prodMk_nhds hFz)
  have hseq_inner : ∀ N : ℕ, ⟪seqW N, seqZ N⟫_ℂ =
      ∑ k ∈ Finset.range N, whiteNoiseTaylorCoeff z k * star (whiteNoiseTaylorCoeff w k) := by
    intro N
    rw [L2.inner_def]
    have hae : (fun ω : ℕ → ℝ ↦ ⟪(seqW N : (ℕ → ℝ) → ℂ) ω, (seqZ N : (ℕ → ℝ) → ℂ) ω⟫_ℂ) =ᵐ[P₀]
        fun ω : ℕ → ℝ ↦
          (∑ k ∈ Finset.range N, ((ω k : ℝ) : ℂ) * whiteNoiseTaylorCoeff z k) *
            star (∑ l ∈ Finset.range N, ((ω l : ℝ) : ℂ) * whiteNoiseTaylorCoeff w l) := by
      filter_upwards
        [(memLp_finset_sum_gaussian (Finset.range N) (whiteNoiseTaylorCoeff z)).coeFn_toLp,
         (memLp_finset_sum_gaussian (Finset.range N) (whiteNoiseTaylorCoeff w)).coeFn_toLp]
        with ω h1 h2
      rw [h1, h2, RCLike.inner_apply, starRingEnd_apply, mul_comm]
    rw [integral_congr_ae hae, integral_finset_sum_gaussian_mul_star]
  have htend2 : Tendsto (fun N : ℕ ↦ ⟪seqW N, seqZ N⟫_ℂ) atTop
      (𝓝 ((Real.pi : ℂ) *
        Complex.exp (Real.pi * Complex.I * (u₁ : ℂ) * (v₁ : ℂ) -
          Real.pi * Complex.I * (u₂ : ℂ) * (v₂ : ℂ) -
          (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) -
          (Real.pi / 2 : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ) +
          (Real.pi : ℂ) * z * star w))) := by
    have hsum := hasSum_whiteNoiseTaylorCoeff_mul_star z w
    rw [hz_re, hz_im, hw_re, hw_im] at hsum
    exact hsum.tendsto_sum_nat.congr fun N ↦ (hseq_inner N).symm
  exact tendsto_nhds_unique htend1 htend2

/-- Variance function `σ²(z) = 𝔼[‖ℱ[ξ](z) - 𝔼[ℱ[ξ](z)]‖²]` of the random Gabor field. -/
def whiteNoiseVariance (z : ℂ) : ℝ :=
  ∫ ξ : 𝓢'(ℝ, ℂ),
    ‖whiteNoiseGabor ξ z - ∫ η, whiteNoiseGabor η z ∂whiteNoiseMeasure‖ ^ 2
    ∂whiteNoiseMeasure

/-- Unfolding lemma for `whiteNoiseVariance`. -/
theorem whiteNoiseVariance_def (z : ℂ) :
    whiteNoiseVariance z =
      ∫ ξ : 𝓢'(ℝ, ℂ),
        ‖whiteNoiseGabor ξ z - ∫ η, whiteNoiseGabor η z ∂whiteNoiseMeasure‖ ^ 2
        ∂whiteNoiseMeasure :=
  rfl

/-- Constant variance `σ²(z) = π` of `{ℱ[ξ](z)}_{z ∈ ℂ}`. -/
theorem whiteNoiseVariance_eq (z : ℂ) :
    whiteNoiseVariance z = Real.pi := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have hcov := whiteNoiseCovariance_eq z.re z.im z.re z.im
  dsimp only at hcov
  rw [← hz] at hcov
  have hvar_re : (whiteNoiseCovariance z z).re = whiteNoiseVariance z := by
    unfold whiteNoiseCovariance whiteNoiseVariance
    have hint : Integrable (fun ξ : 𝓢'(ℝ, ℂ) ↦
        (whiteNoiseGabor ξ z - ∫ η, whiteNoiseGabor η z ∂whiteNoiseMeasure) *
          star (whiteNoiseGabor ξ z - ∫ η, whiteNoiseGabor η z ∂whiteNoiseMeasure))
        whiteNoiseMeasure := by
      have hmem : MemLp (fun ξ : 𝓢'(ℝ, ℂ) ↦
          whiteNoiseGabor ξ z - ∫ η, whiteNoiseGabor η z ∂whiteNoiseMeasure) 2
          whiteNoiseMeasure :=
        (memLp_two_whiteNoiseGabor z).sub (memLp_const _)
      exact hmem.integrable_mul hmem.star
    have hcomm : (∫ ξ : 𝓢'(ℝ, ℂ),
        (whiteNoiseGabor ξ z - ∫ η, whiteNoiseGabor η z ∂whiteNoiseMeasure) *
          star (whiteNoiseGabor ξ z - ∫ η, whiteNoiseGabor η z ∂whiteNoiseMeasure)
        ∂whiteNoiseMeasure).re =
        ∫ ξ : 𝓢'(ℝ, ℂ),
          ((whiteNoiseGabor ξ z - ∫ η, whiteNoiseGabor η z ∂whiteNoiseMeasure) *
            star (whiteNoiseGabor ξ z - ∫ η, whiteNoiseGabor η z ∂whiteNoiseMeasure)).re
          ∂whiteNoiseMeasure := by
      simpa only [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hint).symm
    rw [hcomm]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [← hvar_re, hcov]
  have hzz : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hexp_arg :
      Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) -
        Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) -
        (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) -
        (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) +
        (Real.pi : ℂ) * z * star z = 0 := by
    rw [mul_assoc (Real.pi : ℂ) z (star z), hzz]
    ring
  rw [hexp_arg, Complex.exp_zero, mul_one, Complex.ofReal_re]

private lemma whiteNoiseDiagExpArg_eq_zero (z : ℂ) :
    Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) -
      Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) -
      (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) -
      (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) +
      (Real.pi : ℂ) * z * star z = 0 := by
  have hzz : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [mul_assoc (Real.pi : ℂ) z (star z), hzz]
  ring

private lemma whiteNoiseCovExp_re_eq (u₁ v₁ u₂ v₂ : ℝ) :
    let z : ℂ := (u₁ : ℂ) + (v₁ : ℂ) * Complex.I
    let w : ℂ := (u₂ : ℂ) + (v₂ : ℂ) * Complex.I
    ((Real.pi : ℂ) *
      Complex.exp (Real.pi * Complex.I * (u₁ : ℂ) * (v₁ : ℂ) -
        Real.pi * Complex.I * (u₂ : ℂ) * (v₂ : ℂ) -
        (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) -
        (Real.pi / 2 : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ) +
        (Real.pi : ℂ) * z * star w)).re =
      Real.pi * Real.cos (Real.pi * (u₁ + u₂) * (v₁ - v₂)) *
        Real.exp (-Real.pi / 2 * ‖z - w‖ ^ 2) := by
  intro z w
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_re]
  have hzw_re : (z * star w).re = u₁ * u₂ + v₁ * v₂ := by
    simp [z, w, Complex.mul_re]
  have hzw_im : (z * star w).im = v₁ * u₂ - u₁ * v₂ := by
    simp [z, w, Complex.mul_im]
    ring
  have hz_norm : ‖z‖ ^ 2 = u₁ ^ 2 + v₁ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [z, Complex.normSq_apply]
    ring
  have hw_norm : ‖w‖ ^ 2 = u₂ ^ 2 + v₂ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [w, Complex.normSq_apply]
    ring
  have hzw_norm : ‖z - w‖ ^ 2 = (u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [z, w, Complex.normSq_apply]
    ring
  have hsplit : Real.pi * Complex.I * (u₁ : ℂ) * (v₁ : ℂ) -
      Real.pi * Complex.I * (u₂ : ℂ) * (v₂ : ℂ) -
      (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) -
      (Real.pi / 2 : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ) +
      (Real.pi : ℂ) * z * star w =
      Complex.I * (((Real.pi * u₁ * v₁ - Real.pi * u₂ * v₂ : ℝ) : ℂ)) -
        (((Real.pi / 2 * ‖z‖ ^ 2 + Real.pi / 2 * ‖w‖ ^ 2 : ℝ) : ℂ)) +
        (Real.pi : ℂ) * (z * star w) := by
    push_cast
    ring
  have hre_arg :
      (Complex.I * (((Real.pi * u₁ * v₁ - Real.pi * u₂ * v₂ : ℝ) : ℂ)) -
        (((Real.pi / 2 * ‖z‖ ^ 2 + Real.pi / 2 * ‖w‖ ^ 2 : ℝ) : ℂ)) +
        (Real.pi : ℂ) * (z * star w)).re = -Real.pi / 2 * ‖z - w‖ ^ 2 := by
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero, hzw_re, hz_norm,
      hw_norm, hzw_norm]
    ring
  have him_arg :
      (Complex.I * (((Real.pi * u₁ * v₁ - Real.pi * u₂ * v₂ : ℝ) : ℂ)) -
        (((Real.pi / 2 * ‖z‖ ^ 2 + Real.pi / 2 * ‖w‖ ^ 2 : ℝ) : ℂ)) +
        (Real.pi : ℂ) * (z * star w)).im = Real.pi * (u₁ + u₂) * (v₁ - v₂) := by
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, add_zero, sub_zero, hzw_im]
    ring
  rw [hsplit, hre_arg, him_arg]
  ring

/-- Canonical metric `d(z, w) = (𝔼[‖ℱ[ξ](z) - ℱ[ξ](w)‖²])^{1/2}` associated with the random
Gabor field `{ℱ[ξ](z)}_{z ∈ ℂ}`. -/
def whiteNoiseCanonicalDist (z w : ℂ) : ℝ :=
  Real.sqrt (∫ ξ : 𝓢'(ℝ, ℂ), ‖whiteNoiseGabor ξ z - whiteNoiseGabor ξ w‖ ^ 2 ∂whiteNoiseMeasure)

/-- Unfolding lemma for `whiteNoiseCanonicalDist`. -/
theorem whiteNoiseCanonicalDist_def (z w : ℂ) :
    whiteNoiseCanonicalDist z w =
      Real.sqrt
        (∫ ξ : 𝓢'(ℝ, ℂ), ‖whiteNoiseGabor ξ z - whiteNoiseGabor ξ w‖ ^ 2 ∂whiteNoiseMeasure) :=
  rfl

/-- `whiteNoiseCanonicalDist` is nonnegative. -/
theorem whiteNoiseCanonicalDist_nonneg (z w : ℂ) :
    0 ≤ whiteNoiseCanonicalDist z w :=
  Real.sqrt_nonneg _

/-- Explicit formula for the squared canonical metric `d²(z, w)`. -/
theorem whiteNoiseCanonicalDist_sq_eq (u₁ v₁ u₂ v₂ : ℝ) :
    let z : ℂ := (u₁ : ℂ) + (v₁ : ℂ) * Complex.I
    let w : ℂ := (u₂ : ℂ) + (v₂ : ℂ) * Complex.I
    whiteNoiseCanonicalDist z w ^ 2 =
      2 * Real.pi *
        (1 - Real.cos (Real.pi * (u₁ + u₂) * (v₁ - v₂)) *
          Real.exp (-Real.pi / 2 * ‖z - w‖ ^ 2)) := by
  intro z w
  have hint_z := memLp_two_whiteNoiseGabor z
  have hint_w := memLp_two_whiteNoiseGabor w
  have hnonneg : 0 ≤ ∫ ξ : 𝓢'(ℝ, ℂ), ‖whiteNoiseGabor ξ z - whiteNoiseGabor ξ w‖ ^ 2
      ∂whiteNoiseMeasure :=
    integral_nonneg fun _ ↦ sq_nonneg _
  unfold whiteNoiseCanonicalDist
  rw [Real.sq_sqrt hnonneg]
  have hint_norm_z :
      Integrable (fun ξ : 𝓢'(ℝ, ℂ) ↦ ‖whiteNoiseGabor ξ z‖ ^ 2) whiteNoiseMeasure := by
    simpa using hint_z.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hint_norm_w :
      Integrable (fun ξ : 𝓢'(ℝ, ℂ) ↦ ‖whiteNoiseGabor ξ w‖ ^ 2) whiteNoiseMeasure := by
    simpa using hint_w.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hint_prod : Integrable (fun ξ : 𝓢'(ℝ, ℂ) ↦ whiteNoiseGabor ξ z * star (whiteNoiseGabor ξ w))
      whiteNoiseMeasure :=
    hint_z.integrable_mul hint_w.star
  have h_expand : ∀ ξ : 𝓢'(ℝ, ℂ),
      ‖whiteNoiseGabor ξ z - whiteNoiseGabor ξ w‖ ^ 2 =
        ‖whiteNoiseGabor ξ z‖ ^ 2 + ‖whiteNoiseGabor ξ w‖ ^ 2 -
          2 * (whiteNoiseGabor ξ z * star (whiteNoiseGabor ξ w)).re := by
    intro ξ
    have h1 : (‖whiteNoiseGabor ξ z - whiteNoiseGabor ξ w‖ ^ 2 : ℝ) =
        ((whiteNoiseGabor ξ z - whiteNoiseGabor ξ w) *
          star (whiteNoiseGabor ξ z - whiteNoiseGabor ξ w)).re := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [h1, star_sub, mul_sub, sub_mul, sub_mul, Complex.sub_re, Complex.sub_re, Complex.sub_re]
    have hzz :
        (whiteNoiseGabor ξ z * star (whiteNoiseGabor ξ z)).re = ‖whiteNoiseGabor ξ z‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hww :
        (whiteNoiseGabor ξ w * star (whiteNoiseGabor ξ w)).re = ‖whiteNoiseGabor ξ w‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hconj_symm : (whiteNoiseGabor ξ w * star (whiteNoiseGabor ξ z)).re =
        (whiteNoiseGabor ξ z * star (whiteNoiseGabor ξ w)).re := by
      rw [← Complex.conj_re (whiteNoiseGabor ξ z * star (whiteNoiseGabor ξ w)),
        ← Complex.star_def, star_mul, star_star, mul_comm]
    rw [hzz, hww, hconj_symm]
    ring
  simp_rw [h_expand]
  have hint_norm_sum :
      Integrable (fun ξ : 𝓢'(ℝ, ℂ) ↦ ‖whiteNoiseGabor ξ z‖ ^ 2 + ‖whiteNoiseGabor ξ w‖ ^ 2)
        whiteNoiseMeasure :=
    hint_norm_z.add hint_norm_w
  have hint_prod_re :
      Integrable (fun ξ : 𝓢'(ℝ, ℂ) ↦ (whiteNoiseGabor ξ z * star (whiteNoiseGabor ξ w)).re)
        whiteNoiseMeasure :=
    Complex.reCLM.integrable_comp hint_prod
  have h_re_int :
      ∫ ξ : 𝓢'(ℝ, ℂ), (whiteNoiseGabor ξ z * star (whiteNoiseGabor ξ w)).re ∂whiteNoiseMeasure =
        (∫ ξ : 𝓢'(ℝ, ℂ),
          whiteNoiseGabor ξ z * star (whiteNoiseGabor ξ w) ∂whiteNoiseMeasure).re := by
    simpa only [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hint_prod
  rw [integral_sub hint_norm_sum (hint_prod_re.const_mul 2),
    integral_add hint_norm_z hint_norm_w, integral_const_mul, h_re_int]
  have hv_z : ∫ ξ : 𝓢'(ℝ, ℂ), ‖whiteNoiseGabor ξ z‖ ^ 2 ∂whiteNoiseMeasure = Real.pi := by
    have h := whiteNoiseVariance_eq z
    unfold whiteNoiseVariance at h
    rw [integral_whiteNoiseGabor z] at h
    simpa using h
  have hv_w : ∫ ξ : 𝓢'(ℝ, ℂ), ‖whiteNoiseGabor ξ w‖ ^ 2 ∂whiteNoiseMeasure = Real.pi := by
    have h := whiteNoiseVariance_eq w
    unfold whiteNoiseVariance at h
    rw [integral_whiteNoiseGabor w] at h
    simpa using h
  have hcov_eq : ∫ ξ : 𝓢'(ℝ, ℂ), whiteNoiseGabor ξ z * star (whiteNoiseGabor ξ w)
      ∂whiteNoiseMeasure = whiteNoiseCovariance z w := by
    unfold whiteNoiseCovariance
    rw [integral_whiteNoiseGabor z, integral_whiteNoiseGabor w]
    simp_rw [sub_zero]
  rw [hv_z, hv_w, hcov_eq, whiteNoiseCovariance_eq u₁ v₁ u₂ v₂]
  have hcov_re := whiteNoiseCovExp_re_eq u₁ v₁ u₂ v₂
  dsimp only at hcov_re
  rw [hcov_re]
  ring

/-- Parseval identity `∑' k, ‖whiteNoiseTaylorCoeff z k‖² = π` for every `z ∈ ℂ`. -/
theorem tsum_norm_sq_whiteNoiseTaylorCoeff (z : ℂ) :
    ∑' k : ℕ, ‖whiteNoiseTaylorCoeff z k‖ ^ 2 = Real.pi := by
  have hre :
      HasSum (fun k : ℕ ↦ ‖whiteNoiseTaylorCoeff z k‖ ^ 2)
        (Complex.reCLM
          ((Real.pi : ℂ) *
            Complex.exp (Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) -
              Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) -
              (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) -
              (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) +
              (Real.pi : ℂ) * z * star z))) :=
    ((hasSum_whiteNoiseTaylorCoeff_mul_star z z).map
      Complex.reCLM Complex.reCLM.continuous).congr_fun fun k ↦ by
      dsimp only [Function.comp_apply, Complex.reCLM_apply]
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simpa only [Complex.reCLM_apply, whiteNoiseDiagExpArg_eq_zero z, Complex.exp_zero, mul_one,
    Complex.ofReal_re] using hre.tsum_eq

/-- Exact Hilbert-space series identity
`∑' k, ‖whiteNoiseTaylorCoeff z k - whiteNoiseTaylorCoeff w k‖² = d(z, w)²`. -/
theorem tsum_norm_sub_sq_whiteNoiseTaylorCoeff (z w : ℂ) :
    ∑' k : ℕ, ‖whiteNoiseTaylorCoeff z k - whiteNoiseTaylorCoeff w k‖ ^ 2 =
      whiteNoiseCanonicalDist z w ^ 2 := by
  have hzz :=
    (hasSum_whiteNoiseTaylorCoeff_mul_star z z).map Complex.reCLM Complex.reCLM.continuous
  have hww :=
    (hasSum_whiteNoiseTaylorCoeff_mul_star w w).map Complex.reCLM Complex.reCLM.continuous
  have hzw :=
    (hasSum_whiteNoiseTaylorCoeff_mul_star z w).map Complex.reCLM Complex.reCLM.continuous
  have hcomb :
      HasSum (fun k : ℕ ↦ ‖whiteNoiseTaylorCoeff z k - whiteNoiseTaylorCoeff w k‖ ^ 2)
        (Complex.reCLM
            ((Real.pi : ℂ) *
              Complex.exp (Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) -
                Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) -
                (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) -
                (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) +
                (Real.pi : ℂ) * z * star z)) +
          Complex.reCLM
            ((Real.pi : ℂ) *
              Complex.exp (Real.pi * Complex.I * (w.re : ℂ) * (w.im : ℂ) -
                Real.pi * Complex.I * (w.re : ℂ) * (w.im : ℂ) -
                (Real.pi / 2 : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ) -
                (Real.pi / 2 : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ) +
                (Real.pi : ℂ) * w * star w)) -
          2 * Complex.reCLM
            ((Real.pi : ℂ) *
              Complex.exp (Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) -
                Real.pi * Complex.I * (w.re : ℂ) * (w.im : ℂ) -
                (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) -
                (Real.pi / 2 : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ) +
                (Real.pi : ℂ) * z * star w))) :=
    ((hzz.add hww).sub (hzw.mul_left 2)).congr_fun fun k ↦ by
      dsimp only [Function.comp_apply, Complex.reCLM_apply]
      have hsub : (‖whiteNoiseTaylorCoeff z k - whiteNoiseTaylorCoeff w k‖ ^ 2 : ℝ) =
          ((whiteNoiseTaylorCoeff z k - whiteNoiseTaylorCoeff w k) *
            star (whiteNoiseTaylorCoeff z k - whiteNoiseTaylorCoeff w k)).re := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have haa : (whiteNoiseTaylorCoeff z k * star (whiteNoiseTaylorCoeff z k)).re =
          ‖whiteNoiseTaylorCoeff z k‖ ^ 2 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have hbb : (whiteNoiseTaylorCoeff w k * star (whiteNoiseTaylorCoeff w k)).re =
          ‖whiteNoiseTaylorCoeff w k‖ ^ 2 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have hconj : (whiteNoiseTaylorCoeff w k * star (whiteNoiseTaylorCoeff z k)).re =
          (whiteNoiseTaylorCoeff z k * star (whiteNoiseTaylorCoeff w k)).re := by
        rw [← Complex.conj_re (whiteNoiseTaylorCoeff z k * star (whiteNoiseTaylorCoeff w k)),
          ← Complex.star_def, star_mul, star_star, mul_comm]
      rw [hsub, star_sub, mul_sub, sub_mul, sub_mul, Complex.sub_re, Complex.sub_re,
        Complex.sub_re, haa, hbb, hconj]
      ring
  rw [hcomb.tsum_eq]
  simp only [Complex.reCLM_apply, whiteNoiseDiagExpArg_eq_zero, Complex.exp_zero, mul_one,
    Complex.ofReal_re]
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have hw : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
  have hcov_re := whiteNoiseCovExp_re_eq z.re z.im w.re w.im
  dsimp only at hcov_re
  rw [← hz, ← hw] at hcov_re
  have hdist := whiteNoiseCanonicalDist_sq_eq z.re z.im w.re w.im
  dsimp only at hdist
  rw [← hz, ← hw] at hdist
  rw [hcov_re, hdist]
  ring

/-- Pointwise Hermite-Taylor expansion of `whiteNoiseGabor ξ z` for real-valued tempered
distributions `ξ`. -/
theorem hasSum_whiteNoiseGabor_of_isRealTempered {ξ : 𝓢'(ℝ, ℂ)} (hξ : IsRealTempered ξ)
    (z : ℂ) :
    HasSum (fun k : ℕ ↦ ((ξ (paperHermiteSchwartz k)).re : ℂ) * whiteNoiseTaylorCoeff z k)
      (whiteNoiseGabor ξ z) := by
  have hm := (summable_whiteNoiseEntireTerm ξ z).hasSum.mul_left
    (((Real.sqrt Real.pi : ℝ) : ℂ) *
      Complex.exp (Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) -
        (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)))
  have hval :
      ((Real.sqrt Real.pi : ℝ) : ℂ) *
        Complex.exp (Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) -
          (Real.pi / 2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ)) *
        (∑' k : ℕ, whiteNoiseEntireTerm ξ k z) = whiteNoiseGabor ξ z := by
    rw [whiteNoiseGabor_def, whiteNoiseEntireSeries_def]
  rw [hval] at hm
  refine hm.congr_fun fun k ↦ ?_
  have hre_k : ξ (paperHermiteSchwartz k) = ((ξ (paperHermiteSchwartz k)).re : ℂ) :=
    isRealTempered_iff.mp hξ (paperHermiteSchwartzReal k)
  rw [whiteNoiseEntireTerm_def, whiteNoiseTaylorCoeff_def]
  conv_rhs => rw [hre_k]
  ring

/-- Partial-sum expansion of `whiteNoiseGaborPartial N ξ z` in terms of `whiteNoiseTaylorCoeff`
for real-valued tempered distributions `ξ`. -/
theorem whiteNoiseGaborPartial_eq_sum_whiteNoiseTaylorCoeff {ξ : 𝓢'(ℝ, ℂ)}
    (hξ : IsRealTempered ξ) (N : ℕ) (z : ℂ) :
    whiteNoiseGaborPartial N ξ z =
      ∑ k ∈ Finset.range N, ((ξ (paperHermiteSchwartz k)).re : ℂ) * whiteNoiseTaylorCoeff z k := by
  rw [whiteNoiseGaborPartial_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hre_k : ξ (paperHermiteSchwartz k) = ((ξ (paperHermiteSchwartz k)).re : ℂ) :=
    isRealTempered_iff.mp hξ (paperHermiteSchwartzReal k)
  rw [whiteNoiseEntireTerm_def, whiteNoiseTaylorCoeff_def]
  conv_lhs => rw [hre_k]
  ring

/-- Measurability of the `N`-th partial sum `ξ ↦ whiteNoiseGaborPartial N ξ z` on `𝓢'(ℝ, ℂ)`. -/
theorem measurable_whiteNoiseGaborPartial (N : ℕ) (z : ℂ) :
    Measurable (fun ξ : 𝓢'(ℝ, ℂ) ↦ whiteNoiseGaborPartial N ξ z) := by
  simp_rw [whiteNoiseGaborPartial_def, whiteNoiseEntireTerm_def]
  refine measurable_const.mul (Finset.measurable_sum (Finset.range N) fun k _ ↦ ?_)
  exact (measurable_evalSchwartz (paperHermiteSchwartz k)).mul measurable_const

end Papers.arxiv_2105_02471
