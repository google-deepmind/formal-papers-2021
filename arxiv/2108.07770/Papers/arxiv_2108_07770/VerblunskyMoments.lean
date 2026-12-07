module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Javad Latifi Jebelli, "Lattice
   models and super telescoping formula", arXiv:2108.07770 (v2),
   https://arxiv.org/abs/2108.07770. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07770.GaussianMoments
public import Papers.arxiv_2108_07770.VerblunskyMatrix
public import PaperLib.Analysis.OrthogonalPolynomials.BernsteinSzego
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Verblunsky Beta Measure, $L^2$ Limit $\hat{x}_n$, and Appendix I Variance Equivalence

Formalizes the Verblunsky measure-recovery correspondence, disk Beta coordinate measure and
infinite product measure, multi-index and alternating-product moments, $L^2$ convergence of
$\hat{x}_{n, M}$, and the Appendix I equivalence proposition in
`main.tex` (`arXiv:2108.07770v2`).

## Main declarations

* `Papers.arxiv_2108_07770.bernsteinSzegoDensity_eq_paperVerblunsky`,
  `Papers.arxiv_2108_07770.tendsto_integral_circleHaar_verblunsky`,
  `Papers.arxiv_2108_07770.tendsto_bernsteinSzegoMeasure_verblunsky`:
  Bernstein–Szegő measure recovery (`main.tex:789-793`).
* `Papers.arxiv_2108_07770.complexBetaPDF`, `Papers.arxiv_2108_07770.complexBetaCoord`,
  `Papers.arxiv_2108_07770.map_norm_sq_complexBetaCoord`,
  `Papers.arxiv_2108_07770.integral_pow_mul_conj_pow_complexBetaCoord`:
  single-coordinate complex Beta measure (`main.tex:870-873, 929-946`).
* `Papers.arxiv_2108_07770.verblunskyBetaMeasure`,
  `Papers.arxiv_2108_07770.integral_verblunskyBetaMeasure_seqPow_mul_conj`,
  `Papers.arxiv_2108_07770.integral_verblunskyBetaMeasure_seqPow_mul_conj_ne_witness`:
  infinite product Verblunsky measure and multi-index moments (`main.tex:949-953`).
* `Papers.arxiv_2108_07770.integral_altAlphaProd_mul_conj`,
  `Papers.arxiv_2108_07770.integral_xHatCutoff_mul_conj_self`,
  `Papers.arxiv_2108_07770.xHatLimitLp`, `Papers.arxiv_2108_07770.xHatLimit`,
  `Papers.arxiv_2108_07770.integral_xHatLimit_mul_conj_self`,
  `Papers.arxiv_2108_07770.appendix_I_variance_iff_superTelescoping`:
  orthogonality of `altAlphaProd`, $L^2$ convergence of $\hat{x}_{n, M}$, and Appendix I
  Proposition (`main.tex:957-971`).

## Source correspondence

* `main.tex:789-793`: `bernsteinSzegoDensity_eq_paperVerblunsky`,
  `bernsteinSzegoMeasure_eq_withDensity_paperVerblunsky`,
  `tendsto_integral_circleHaar_verblunsky`, `tendsto_bernsteinSzegoMeasure_verblunsky`.
* `main.tex:870-873, 929-953` (`eq:alpha_dist`, `eq:alpha_moments`): `complexBetaPDF`,
  `complexBetaCoord`, `map_norm_sq_complexBetaCoord`,
  `integral_pow_mul_conj_pow_complexBetaCoord`, `verblunskyBetaMeasure`,
  `integral_verblunskyBetaMeasure_seqPow_mul_conj`.
* `main.tex:957-971`: `integral_altAlphaProd_mul_conj`, `integral_xHatCutoff_mul_conj_self`,
  `xHatLimit`, `integral_xHatLimit_mul_conj_self`, `appendix_I_variance_iff_superTelescoping`.

## Formalization Notes

1. At `main.tex:952`, the multi-index moment formula omits the Kronecker delta $\delta_{p, q}$;
   `integral_verblunskyBetaMeasure_seqPow_mul_conj` restores `if p = q then ... else 0` and
   `integral_verblunskyBetaMeasure_seqPow_mul_conj_ne_witness` records the $p = \delta_1, q = 0$
   counterexample.
2. At `main.tex:842, 957-961`, `xHatCutoff` is formalized in $L^2(\nu^{\alpha}_\beta)$ via
   `xHatLimit` since the cutoff sums converge in $L^2$ rather than pointwise everywhere.
-/

public section

namespace Papers.arxiv_2108_07770

open Filter Finset MeasureTheory Polynomial ProbabilityTheory
open scoped ComplexConjugate ENNReal InnerProductSpace Real Topology

/-! ### Section 1: Bernstein–Szegő Verblunsky Recovery (`main.tex:789-793`) -/

/-- Exact rewrite of `MeasureTheory.bernsteinSzegoDensity` in terms of `paperVerblunsky` and the
monic OPUC `opucPhi` (`main.tex:792`). -/
theorem bernsteinSzegoDensity_eq_paperVerblunsky {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hsupp : μ.support.Infinite) (N : ℕ) (z : ℂ) :
    bernsteinSzegoDensity μ N z =
      (∏ k ∈ Finset.range N, (1 - ‖paperVerblunsky μ (k + 1)‖ ^ 2)) /
        ‖(opucPhi μ N).eval z‖ ^ 2 := by
  rw [bernsteinSzegoDensity_def, opucOrthonormal_def, Polynomial.eval_mul, Polynomial.eval_C,
    norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
    Real.sq_sqrt (opucNormSq_nonneg μ N)]
  have hnorm : opucNormSq μ N = ∏ k ∈ Finset.range N, (1 - ‖paperVerblunsky μ (k + 1)‖ ^ 2) := by
    rw [opucNormSq_eq_mul_prod hsupp N, opucNormSq_zero, Measure.real_def, measure_univ,
      ENNReal.toReal_one, one_mul]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [opucGamma_def, norm_neg, Complex.norm_conj, paperVerblunsky_def, Complex.norm_conj]
  rw [← hnorm]
  by_cases hphi : ‖(opucPhi μ N).eval z‖ ^ 2 = 0
  · simp [hphi]
  · have hpos : opucNormSq μ N ≠ 0 := (opucNormSq_pos hsupp N).ne'
    field_simp [hphi, hpos]

/-- Explicit `circleHaar.withDensity` form of `bernsteinSzegoMeasure` in terms of `paperVerblunsky`
and `opucPhi` (`main.tex:792`). -/
theorem bernsteinSzegoMeasure_eq_withDensity_paperVerblunsky {μ : Measure Circle}
    [IsProbabilityMeasure μ] (hsupp : μ.support.Infinite) (N : ℕ) :
    bernsteinSzegoMeasure μ N =
      circleHaar.withDensity fun z : Circle ↦
        ENNReal.ofReal ((∏ k ∈ Finset.range N, (1 - ‖paperVerblunsky μ (k + 1)‖ ^ 2)) /
          ‖(opucPhi μ N).eval (z : ℂ)‖ ^ 2) := by
  let φ : ℂ → ℝ := fun z ↦
    (∏ k ∈ Finset.range N, (1 - ‖paperVerblunsky μ (k + 1)‖ ^ 2)) /
      ‖(opucPhi μ N).eval z‖ ^ 2
  have hfun : bernsteinSzegoDensity μ N = φ :=
    funext fun z ↦ bernsteinSzegoDensity_eq_paperVerblunsky hsupp N z
  have hφc : ContinuousOn φ (Metric.sphere (0 : ℂ) 1) := by
    refine continuousOn_const.div ((opucPhi μ N).continuous.norm.pow 2).continuousOn fun z hz ↦ ?_
    rw [Metric.mem_sphere, dist_zero_right] at hz
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr
      (opucPhi_eval_ne_zero_of_one_le_norm hsupp N (by rw [hz])))
  have hφnn : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 ≤ φ z := fun z _ ↦ by
    refine div_nonneg (Finset.prod_nonneg fun k _ ↦ ?_) (sq_nonneg _)
    have hlt := norm_verblunskyAlpha_lt_one hsupp k
    rw [paperVerblunsky_def, Complex.norm_conj]
    have hsq : ‖verblunskyAlpha μ (k + 1)‖ ^ 2 < 1 := by
      nlinarith [norm_nonneg (verblunskyAlpha μ (k + 1))]
    linarith
  rw [bernsteinSzegoMeasure_def, hfun]
  exact circleDensityMeasure_eq_withDensity hφc hφnn

/-- Weak-* convergence against continuous test functions using the Verblunsky density formula
(`main.tex:792`). -/
theorem tendsto_integral_circleHaar_verblunsky {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hsupp : μ.support.Infinite) (f : C(Circle, ℂ)) :
    Tendsto (fun N : ℕ ↦
        ∫ z : Circle,
          ((∏ k ∈ Finset.range N, (1 - ‖paperVerblunsky μ (k + 1)‖ ^ 2)) /
            ‖(opucPhi μ N).eval (z : ℂ)‖ ^ 2) • f z ∂circleHaar)
      atTop (𝓝 (∫ z : Circle, f z ∂μ)) := by
  have heq (N : ℕ) :
      (∫ z : Circle,
        ((∏ k ∈ Finset.range N, (1 - ‖paperVerblunsky μ (k + 1)‖ ^ 2)) /
          ‖(opucPhi μ N).eval (z : ℂ)‖ ^ 2) • f z ∂circleHaar) =
      ∫ z : Circle, f z ∂bernsteinSzegoMeasure μ N := by
    rw [bernsteinSzegoMeasure_eq_withDensity_paperVerblunsky hsupp N]
    have hmeas : Measurable (fun z : Circle ↦
        ENNReal.ofReal ((∏ k ∈ Finset.range N, (1 - ‖paperVerblunsky μ (k + 1)‖ ^ 2)) /
          ‖(opucPhi μ N).eval (z : ℂ)‖ ^ 2)) := by
      refine ENNReal.continuous_ofReal.measurable.comp ?_
      refine measurable_const.div ?_
      exact ((opucPhi μ N).continuous.comp continuous_subtype_val).norm.pow 2 |>.measurable
    have hnn (z : Circle) :
        0 ≤ (∏ k ∈ Finset.range N, (1 - ‖paperVerblunsky μ (k + 1)‖ ^ 2)) /
          ‖(opucPhi μ N).eval (z : ℂ)‖ ^ 2 := by
      refine div_nonneg (Finset.prod_nonneg fun k _ ↦ ?_) (sq_nonneg _)
      rw [paperVerblunsky_def, Complex.norm_conj]
      have hlt := norm_verblunskyAlpha_lt_one hsupp k
      nlinarith [norm_nonneg (verblunskyAlpha μ (k + 1))]
    rw [integral_withDensity_eq_integral_toReal_smul hmeas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun z : Circle ↦ ?_)
    dsimp only
    exact congrArg (· • f z) (ENNReal.toReal_ofReal (hnn z)).symm
  simp_rw [heq]
  exact tendsto_integral_bernsteinSzegoMeasure_continuous hsupp f

/-- Weak-* convergence in `ProbabilityMeasure Circle` for `bernsteinSzegoMeasure`
(`main.tex:792`). -/
theorem tendsto_bernsteinSzegoMeasure_verblunsky {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hsupp : μ.support.Infinite) :
    Tendsto (fun N : ℕ ↦ @Measure.toProbabilityMeasure Circle _ (bernsteinSzegoMeasure μ N)
        (isProbabilityMeasure_bernsteinSzegoMeasure hsupp N))
      atTop (𝓝 μ.toProbabilityMeasure) :=
  tendsto_bernsteinSzegoMeasure hsupp

/-! ### Section 2: Complex Beta Coordinate & Product Measure (`main.tex:870-873, 929-953`) -/

/-- Radial Beta density $\frac{c}{\pi} (1 - |z|^2)^{c - 1} \mathbf{1}_{|z| < 1}$ on $\mathbb{C}$
(`main.tex:871, 930`). -/
@[expose] noncomputable def complexBetaPDF (c : ℝ) (z : ℂ) : ℝ :=
  if ‖z‖ < 1 then (c / π) * (1 - ‖z‖ ^ 2) ^ (c - 1) else 0

/-- Definitional unfolding of `complexBetaPDF`. -/
theorem complexBetaPDF_def (c : ℝ) (z : ℂ) :
    complexBetaPDF c z = if ‖z‖ < 1 then (c / π) * (1 - ‖z‖ ^ 2) ^ (c - 1) else 0 := rfl

lemma complexBetaPDF_nonneg {c : ℝ} (hc : 0 ≤ c) (z : ℂ) : 0 ≤ complexBetaPDF c z := by
  rw [complexBetaPDF_def]
  split_ifs with hz
  · have h1 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    exact mul_nonneg (div_nonneg hc Real.pi_pos.le) (Real.rpow_nonneg h1 _)
  · exact le_rfl

lemma measurable_complexBetaPDF (c : ℝ) : Measurable (complexBetaPDF c) :=
  Measurable.ite (measurableSet_lt measurable_norm measurable_const)
    (measurable_const.mul ((measurable_const.sub (measurable_norm.pow_const 2)).pow_const _))
    measurable_const

/-- Single-coordinate complex Beta distribution $\frac{c}{\pi} (1 - |z|^2)^{c - 1}\,d\lambda(z)$
on the open unit disk $\Delta \subset \mathbb{C}$ (`main.tex:871`). -/
@[expose] noncomputable def complexBetaCoord (c : ℝ) : Measure ℂ :=
  volume.withDensity fun z : ℂ ↦ ENNReal.ofReal (complexBetaPDF c z)

/-- Definitional unfolding of `complexBetaCoord`. -/
theorem complexBetaCoord_def (c : ℝ) :
    complexBetaCoord c = volume.withDensity fun z : ℂ ↦ ENNReal.ofReal (complexBetaPDF c z) := rfl

lemma complexBetaCoord_eq_zero_of_nonpos {c : ℝ} (hc : c ≤ 0) : complexBetaCoord c = 0 := by
  have h0 : (fun z : ℂ ↦ ENNReal.ofReal (complexBetaPDF c z)) = 0 := by
    funext z; dsimp only [Pi.zero_apply]; rw [complexBetaPDF_def]
    split_ifs with hz
    · have h1 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      exact ENNReal.ofReal_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hc Real.pi_pos.le)
          (Real.rpow_nonneg h1 _))
    · simp
  rw [complexBetaCoord_def, h0, withDensity_zero]

private lemma beta_one_right (c : ℝ) (hc : 0 < c) : beta 1 c = c⁻¹ := by
  rw [beta, Real.Gamma_one, one_mul, add_comm 1 c, Real.Gamma_add_one hc.ne']
  have hgc : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc).ne'
  field_simp [hgc, hc.ne']

/-- Pushing `complexBetaCoord c` ($c > 0$) forward along $z \mapsto |z|^2$ yields the univariate
Beta law `betaMeasure 1 c` (`main.tex:930-942`). -/
theorem map_norm_sq_complexBetaCoord {c : ℝ} (hc : 0 < c) :
    (complexBetaCoord c).map (fun z : ℂ ↦ ‖z‖ ^ 2) = betaMeasure 1 c := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, complexBetaCoord_def,
    withDensity_apply _ ((by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2) hs),
    TauCeti.Probability.betaMeasure_eq_withDensity_ofReal, withDensity_apply _ hs]
  let g : ℝ → ℝ≥0∞ :=
    s.indicator fun u ↦ ENNReal.ofReal (if u < 1 then (c / π) * (1 - u) ^ (c - 1) else 0)
  have hg : Measurable g := Measurable.indicator
    (ENNReal.continuous_ofReal.measurable.comp
      (Measurable.ite (measurableSet_lt measurable_id measurable_const)
        (measurable_const.mul ((measurable_const.sub measurable_id).pow_const _)) measurable_const))
    hs
  have hpre : ((fun z : ℂ ↦ ‖z‖ ^ 2) ⁻¹' s).indicator
        (fun z : ℂ ↦ ENNReal.ofReal (complexBetaPDF c z)) = fun z : ℂ ↦ g (‖z‖ ^ 2) := by
    funext z
    by_cases hzs : ‖z‖ ^ 2 ∈ s
    · have hmem : z ∈ (fun z : ℂ ↦ ‖z‖ ^ 2) ⁻¹' s := hzs
      have hlt : ‖z‖ < 1 ↔ ‖z‖ ^ 2 < 1 := by
        constructor <;> intro h <;> nlinarith [norm_nonneg z]
      rw [Set.indicator_of_mem hmem]
      dsimp only [g]
      rw [Set.indicator_of_mem hzs, complexBetaPDF_def]
      by_cases h1 : ‖z‖ < 1
      · rw [ite_eq_left h1, ite_eq_left (hlt.mp h1)]
      · rw [ite_eq_right h1, ite_eq_right (mt hlt.mpr h1)]
    · have hnmem : z ∉ (fun z : ℂ ↦ ‖z‖ ^ 2) ⁻¹' s := hzs
      rw [Set.indicator_of_notMem hnmem]
      dsimp only [g]
      rw [Set.indicator_of_notMem hzs]
  rw [← lintegral_indicator ((by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2) hs),
    hpre, lintegral_radial_sq_eq hg, ← lintegral_const_mul _ hg]
  have hu_eq : Set.EqOn (fun u : ℝ ↦ ENNReal.ofReal π * g u)
      (s.indicator fun u ↦ ENNReal.ofReal (betaPDFReal 1 c u)) (Set.Ioi 0) := fun u hu ↦ by
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    by_cases hus : u ∈ s
    · rw [Set.indicator_of_mem hus]
      dsimp only [g]; rw [Set.indicator_of_mem hus, betaPDFReal]
      by_cases hu1 : u < 1
      · rw [ite_eq_left hu1, ite_eq_left (⟨hu_pos, hu1⟩ : 0 < u ∧ u < 1),
          ← ENNReal.ofReal_mul Real.pi_pos.le, beta_one_right c hc]
        congr 1; rw [sub_self, Real.rpow_zero]; field_simp [hc.ne', Real.pi_pos.ne']
      · rw [ite_eq_right hu1, ite_eq_right (fun h ↦ hu1 h.2)]; simp
    · dsimp only [g]; rw [Set.indicator_of_notMem hus, Set.indicator_of_notMem hus, mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi hu_eq, ← lintegral_indicator hs]
  have hzero : ∫⁻ u in (Set.Ioi (0 : ℝ))ᶜ,
      s.indicator (fun u ↦ ENNReal.ofReal (betaPDFReal 1 c u)) u = 0 := by
    refine setLIntegral_eq_zero measurableSet_Ioi.compl fun u hu ↦ ?_
    have hnp : u ≤ 0 := Set.notMem_Ioi.mp hu
    by_cases hus : u ∈ s
    · rw [Set.indicator_of_mem hus, betaPDFReal, ite_eq_right fun h ↦ absurd h.1 hnp.not_gt]
      simp
    · rw [Set.indicator_of_notMem hus]
      rfl
  have hadd := lintegral_add_compl (μ := volume)
    (s.indicator fun u ↦ ENNReal.ofReal (betaPDFReal 1 c u)) (measurableSet_Ioi (a := (0 : ℝ)))
  rw [← hadd, hzero, add_zero]

/-- For $c > 0$, `complexBetaCoord c` is a Borel probability measure on `ℂ`. -/
theorem isProbabilityMeasure_complexBetaCoord {c : ℝ} (hc : 0 < c) :
    IsProbabilityMeasure (complexBetaCoord c) := by
  have hp : IsProbabilityMeasure (betaMeasure 1 c) :=
    ProbabilityTheory.isProbabilityMeasureBeta one_pos hc
  rw [← map_norm_sq_complexBetaCoord hc] at hp
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mp hp

/-- Almost surely under `complexBetaCoord c`, $|z| < 1$ (`main.tex:780, 871`). -/
theorem ae_norm_lt_one_complexBetaCoord (c : ℝ) :
    ∀ᵐ z : ℂ ∂complexBetaCoord c, ‖z‖ < 1 := by
  rw [complexBetaCoord_def]
  change ∀ᵐ z : ℂ ∂volume.withDensity (ENNReal.ofReal ∘ complexBetaPDF c), ‖z‖ < 1
  rw [ae_withDensity_iff
    (ENNReal.continuous_ofReal.measurable.comp (measurable_complexBetaPDF c))]
  filter_upwards with z hnz
  by_contra hnot
  apply hnz
  change ENNReal.ofReal (complexBetaPDF c z) = 0
  rw [complexBetaPDF_def, ite_eq_right hnot, ENNReal.ofReal_zero]

/-- Integrability of mixed monomials $z^a (\bar z)^b$ under `complexBetaCoord c`. -/
theorem integrable_pow_mul_conj_pow_complexBetaCoord (c : ℝ) (a b : ℕ) :
    Integrable (fun z : ℂ ↦ z ^ a * (starRingEnd ℂ z) ^ b) (complexBetaCoord c) := by
  by_cases hc : 0 < c
  · have := isProbabilityMeasure_complexBetaCoord hc
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [ae_norm_lt_one_complexBetaCoord c] with z hz
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_conj, ← pow_add]
    exact pow_le_one₀ (norm_nonneg z) hz.le
  · rw [complexBetaCoord_eq_zero_of_nonpos (not_lt.mp hc)]
    exact integrable_zero_measure

private lemma prod_range_one_add_nat (a : ℕ) :
    (∏ j ∈ Finset.range a, ((1 : ℝ) + (j : ℝ))) = (a.factorial : ℝ) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul]; push_cast; ring

private lemma prod_range_one_add_add (c : ℝ) (a : ℕ) :
    (∏ j ∈ Finset.range a, (1 + c + (j : ℝ))) =
      ∏ j ∈ Finset.Icc 1 a, (c + (j : ℝ)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.prod_range_succ, ih, Finset.prod_Icc_succ_top (by omega : 1 ≤ a + 1),
      Nat.cast_add, Nat.cast_one]
    ring

/-- Complex Beta coordinate moments (`main.tex:940-945`, `\ref{eq:alpha_moments}`):
$$\int_{\mathbb{C}} z^a (\bar z)^b\,d\nu^\alpha_c(z) =
\delta_{a,b} \frac{a!}{\prod_{j=1}^a (c + j)}.$$ -/
theorem integral_pow_mul_conj_pow_complexBetaCoord {c : ℝ} (hc : 0 < c) (a b : ℕ) :
    ∫ z : ℂ, z ^ a * (starRingEnd ℂ z) ^ b ∂complexBetaCoord c =
      if a = b then
        (a.factorial : ℂ) / ∏ j ∈ Finset.Icc 1 a, ((c : ℂ) + (j : ℂ))
      else 0 := by
  split_ifs with hab
  · subst hab
    have heq : (fun z : ℂ ↦ z ^ a * (starRingEnd ℂ z) ^ a) =
        fun z : ℂ ↦ (((‖z‖ ^ 2) ^ a : ℝ) : ℂ) := by
      funext z
      rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow]
    have hmap : ∫ z : ℂ, (‖z‖ ^ 2) ^ a ∂complexBetaCoord c =
        ∫ u : ℝ, u ^ a ∂betaMeasure 1 c := by
      rw [← map_norm_sq_complexBetaCoord hc, integral_map (by fun_prop) (by fun_prop)]
    rw [heq, integral_complex_ofReal, hmap,
      TauCeti.Probability.integral_pow_betaMeasure_eq_prod one_pos hc a, Finset.prod_div_distrib,
      prod_range_one_add_nat, prod_range_one_add_add]
    push_cast; rfl
  · rw [complexBetaCoord_def, TauCeti.Probability.integral_withDensity_ofReal
      (measurable_complexBetaPDF c).aemeasurable
      (ae_of_all _ (complexBetaPDF_nonneg hc.le))]
    let w : ℝ → ℝ := fun r ↦ if r < 1 then (c / π) * (1 - r ^ 2) ^ (c - 1) else 0
    have hsimp : (fun z : ℂ ↦ complexBetaPDF c z • (z ^ a * (starRingEnd ℂ z) ^ b)) =
        fun z : ℂ ↦ (w ‖z‖ : ℂ) * (z ^ a * (starRingEnd ℂ z) ^ b) := by
      funext z
      simp only [complexBetaPDF_def, w, Complex.real_smul]
    rw [hsimp]
    have hint : Integrable (fun z : ℂ ↦ (w ‖z‖ : ℂ) * (z ^ a * (starRingEnd ℂ z) ^ b)) volume := by
      have hi := integrable_pow_mul_conj_pow_complexBetaCoord c a b
      rw [complexBetaCoord_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
        (measurable_complexBetaPDF c).aemeasurable
        (ae_of_all _ (complexBetaPDF_nonneg hc.le))] at hi
      simpa only [← hsimp] using hi
    exact integral_radial_mul_pow_mul_conj_pow hab hint

/-- Infinite product measure $\prod_{n=1}^\infty \frac{n\beta}{\pi} (1 - |\alpha_n|^2)^{n\beta - 1}
\,d\lambda(\alpha_n)$ on Verblunsky sequences $\alpha : \mathbb{N}^+ \to \mathbb{C}$
(`main.tex:871`, `\ref{eq:alpha_dist}`). Returns `0` for $\beta \le 0$. -/
@[expose] noncomputable def verblunskyBetaMeasure (β : ℝ) : Measure (ℕ+ → ℂ) :=
  if 0 < β then Measure.infinitePi fun n : ℕ+ ↦ complexBetaCoord ((n : ℝ) * β) else 0

/-- Definitional unfolding of `verblunskyBetaMeasure`. -/
theorem verblunskyBetaMeasure_def (β : ℝ) :
    verblunskyBetaMeasure β =
      if 0 < β then Measure.infinitePi fun n : ℕ+ ↦ complexBetaCoord ((n : ℝ) * β) else 0 := rfl

lemma verblunskyBetaMeasure_eq_infinitePi {β : ℝ} (hβ : 0 < β) :
    verblunskyBetaMeasure β = Measure.infinitePi fun n : ℕ+ ↦ complexBetaCoord ((n : ℝ) * β) := by
  rw [verblunskyBetaMeasure_def, ite_eq_left hβ]

lemma verblunskyBetaMeasure_eq_zero_of_nonpos {β : ℝ} (hβ : β ≤ 0) :
    verblunskyBetaMeasure β = 0 := by
  rw [verblunskyBetaMeasure_def, ite_eq_right (not_lt.mpr hβ)]

/-- For $\beta > 0$, `verblunskyBetaMeasure β` is a probability measure on `ℕ+ → ℂ`. -/
theorem isProbabilityMeasure_verblunskyBetaMeasure {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (verblunskyBetaMeasure β) := by
  have : ∀ n : ℕ+, IsProbabilityMeasure (complexBetaCoord ((n : ℝ) * β)) :=
    fun n ↦ isProbabilityMeasure_complexBetaCoord (mul_pos (Nat.cast_pos.mpr n.2) hβ)
  rw [verblunskyBetaMeasure_eq_infinitePi hβ]
  infer_instance

/-- Almost surely under `verblunskyBetaMeasure β` ($\beta > 0$), every coordinate lies in the open
unit disk: $|\alpha_n| < 1$ for all $n \in \mathbb{N}^+$ (`main.tex:780, 871`). -/
theorem ae_norm_lt_one_verblunskyBetaMeasure {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ α : ℕ+ → ℂ ∂verblunskyBetaMeasure β, ∀ n : ℕ+, ‖α n‖ < 1 := by
  rw [ae_all_iff]
  intro n
  have : ∀ k : ℕ+, IsProbabilityMeasure (complexBetaCoord ((k : ℝ) * β)) :=
    fun k ↦ isProbabilityMeasure_complexBetaCoord (mul_pos (Nat.cast_pos.mpr k.2) hβ)
  rw [ae_iff, verblunskyBetaMeasure_eq_infinitePi hβ]
  let t : ℕ+ → Set ℂ := fun _ ↦ {z : ℂ | ¬ ‖z‖ < 1}
  have hpi : {α : ℕ+ → ℂ | ¬ ‖α n‖ < 1} = Set.pi ({n} : Finset ℕ+) t := by
    ext α; simp [t]
  have hm : ∀ k ∈ ({n} : Finset ℕ+), MeasurableSet (t k) := fun _ _ ↦
    (measurableSet_lt measurable_norm measurable_const).compl
  rw [hpi, Measure.infinitePi_pi _ hm, Finset.prod_singleton]
  exact ae_iff.mp (ae_norm_lt_one_complexBetaCoord ((n : ℝ) * β))

private lemma seqPow_mul_conj_eq_restrict_beta (p q : ℕ+ →₀ ℕ) (α : ℕ+ → ℂ) :
    seqPow α p * starRingEnd ℂ (seqPow α q) =
      ∏ n : ↥(p.support ∪ q.support),
        ((p.support ∪ q.support).restrict α n ^ p n.1 *
          (starRingEnd ℂ ((p.support ∪ q.support).restrict α n)) ^ q n.1) := by
  let s : Finset ℕ+ := p.support ∪ q.support
  rw [seqPow_eq_prod_of_subset α Finset.subset_union_left,
    seqPow_eq_prod_of_subset α Finset.subset_union_right, map_prod,
    ← Finset.prod_mul_distrib, ← Finset.prod_coe_sort s]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  rw [map_pow]; rfl

/-- Integrability of any monomial $\alpha^p (\alpha^q)^*$ under `verblunskyBetaMeasure β`. -/
theorem integrable_verblunskyBetaMeasure_seqPow_mul_conj (β : ℝ) (p q : ℕ+ →₀ ℕ) :
    Integrable (fun α : ℕ+ → ℂ ↦ seqPow α p * starRingEnd ℂ (seqPow α q))
      (verblunskyBetaMeasure β) := by
  by_cases hβ : 0 < β
  · have : ∀ n : ℕ+, IsProbabilityMeasure (complexBetaCoord ((n : ℝ) * β)) :=
      fun n ↦ isProbabilityMeasure_complexBetaCoord (mul_pos (Nat.cast_pos.mpr n.2) hβ)
    let s : Finset ℕ+ := p.support ∪ q.support
    simp_rw [seqPow_mul_conj_eq_restrict_beta p q]
    let g : (Π n : s, ℂ) → ℂ := fun x ↦ ∏ n : s, (x n ^ p n.1 * (starRingEnd ℂ (x n)) ^ q n.1)
    change Integrable (g ∘ s.restrict) (verblunskyBetaMeasure β)
    refine Integrable.comp_measurable ?_ (Finset.measurable_restrict s)
    rw [verblunskyBetaMeasure_eq_infinitePi hβ, Measure.infinitePi_map_restrict]
    exact Integrable.fintype_prod fun n : s ↦
      integrable_pow_mul_conj_pow_complexBetaCoord ((n.1 : ℝ) * β) (p n.1) (q n.1)
  · rw [verblunskyBetaMeasure_eq_zero_of_nonpos (not_lt.mp hβ)]
    exact integrable_zero_measure

/-- Multi-index moment formula for the Beta–Verblunsky product measure (`main.tex:952`, restoring
the Kronecker delta $\delta_{p, q}$): for $\beta > 0$,
$$E\left[\alpha^p (\alpha^q)^*\right] =
\delta_{p, q} \prod_{n \ge 1} \frac{p(n)!}{\prod_{j=1}^{p(n)} (n\beta + j)}.$$ -/
theorem integral_verblunskyBetaMeasure_seqPow_mul_conj {β : ℝ} (hβ : 0 < β) (p q : ℕ+ →₀ ℕ) :
    ∫ α : ℕ+ → ℂ, seqPow α p * starRingEnd ℂ (seqPow α q) ∂verblunskyBetaMeasure β =
      if p = q then
        p.prod fun n k ↦
          (k.factorial : ℂ) / ∏ j ∈ Finset.Icc 1 k, ((n : ℂ) * (β : ℂ) + (j : ℂ))
      else 0 := by
  have : ∀ n : ℕ+, IsProbabilityMeasure (complexBetaCoord ((n : ℝ) * β)) :=
    fun n ↦ isProbabilityMeasure_complexBetaCoord (mul_pos (Nat.cast_pos.mpr n.2) hβ)
  let s : Finset ℕ+ := p.support ∪ q.support
  simp_rw [seqPow_mul_conj_eq_restrict_beta p q]
  let g : (Π n : s, ℂ) → ℂ := fun x ↦ ∏ n : s, (x n ^ p n.1 * (starRingEnd ℂ (x n)) ^ q n.1)
  change ∫ α : ℕ+ → ℂ, g (s.restrict α) ∂verblunskyBetaMeasure β = _
  have hint := integral_restrict_infinitePi
    (fun n : ℕ+ ↦ complexBetaCoord ((n : ℝ) * β)) (s := s) (f := g)
    (by fun_prop : Measurable g).aestronglyMeasurable
  rw [verblunskyBetaMeasure_eq_infinitePi hβ, hint]
  dsimp only [g]
  rw [integral_fintype_prod_eq_prod
    (fun (n : s) (z : ℂ) ↦ z ^ p n.1 * (starRingEnd ℂ z) ^ q n.1)]
  have hprod : (∏ n : s, ∫ z : ℂ, z ^ p n.1 * (starRingEnd ℂ z) ^ q n.1
      ∂complexBetaCoord ((n.1 : ℝ) * β)) =
      ∏ n : s, if p n.1 = q n.1 then
        ((p n.1).factorial : ℂ) /
          ∏ j ∈ Finset.Icc 1 (p n.1), ((n.1 : ℂ) * (β : ℂ) + (j : ℂ))
      else 0 := by
    refine Finset.prod_congr rfl fun n _ ↦ ?_
    have hmul : (((n.1 : ℕ) : ℂ) * (β : ℂ)) = (((((n.1 : ℕ) : ℝ) * β : ℝ) : ℂ)) := by
      push_cast; rfl
    rw [hmul]
    exact integral_pow_mul_conj_pow_complexBetaCoord
      (mul_pos (Nat.cast_pos.mpr n.1.2) hβ) (p n.1) (q n.1)
  rw [hprod]
  split_ifs with hpq
  · subst hpq
    simp only [↓reduceIte]
    rw [Finsupp.prod, Finset.prod_coe_sort s
      (fun a : ℕ+ ↦ ((p a).factorial : ℂ) /
        ∏ j ∈ Finset.Icc 1 (p a), ((a : ℂ) * (β : ℂ) + (j : ℂ)))]
    refine (Finset.prod_subset Finset.subset_union_left fun n _ hn ↦ ?_).symm
    rw [Finsupp.notMem_support_iff.mp hn]
    simp
  · obtain ⟨n, hn⟩ : ∃ n : ℕ+, p n ≠ q n := by
      by_contra h; exact hpq (Finsupp.ext fun n ↦ not_ne_iff.mp fun hne ↦ h ⟨n, hne⟩)
    have hns : n ∈ s := by
      by_contra hnot
      have h1 : p n = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hnot (Finset.mem_union_left _ h)
      have h2 : q n = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hnot (Finset.mem_union_right _ h)
      exact hn (h1.trans h2.symm)
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨n, hns⟩ : s)) (ite_eq_right hn)

/-- Discrepancy witness for `main.tex:952`: for $p = \delta_1$ and $q = 0$, the true expectation
$E[\alpha_1]$ is $0$ whereas the literal right-hand side omitting $\delta_{p, q}$ evaluates to
$(\beta + 1)^{-1} \neq 0$. -/
theorem integral_verblunskyBetaMeasure_seqPow_mul_conj_ne_witness {β : ℝ} (hβ : 0 < β) :
    let p : ℕ+ →₀ ℕ := Finsupp.single 1 1
    let q : ℕ+ →₀ ℕ := 0
    (∫ α : ℕ+ → ℂ, seqPow α p * starRingEnd ℂ (seqPow α q) ∂verblunskyBetaMeasure β = 0) ∧
      (p.prod fun n k ↦
        (k.factorial : ℂ) / ∏ j ∈ Finset.Icc 1 k, ((n : ℂ) * (β : ℂ) + (j : ℂ))) =
        ((β : ℂ) + 1)⁻¹ ∧
      (p.prod fun n k ↦
        (k.factorial : ℂ) / ∏ j ∈ Finset.Icc 1 k, ((n : ℂ) * (β : ℂ) + (j : ℂ))) ≠ 0 := by
  intro p q
  have hint : ∫ α : ℕ+ → ℂ, seqPow α p * starRingEnd ℂ (seqPow α q)
      ∂verblunskyBetaMeasure β = 0 := by
    rw [integral_verblunskyBetaMeasure_seqPow_mul_conj hβ p q, ite_eq_right]
    intro h
    have h1 := DFunLike.congr_fun h 1
    simp [p, q] at h1
  have hprod : (p.prod fun n k ↦
      (k.factorial : ℂ) / ∏ j ∈ Finset.Icc 1 k, ((n : ℂ) * (β : ℂ) + (j : ℂ))) =
      ((β : ℂ) + 1)⁻¹ := by
    simp [p]
  have hnz : (β : ℂ) + 1 ≠ 0 := by
    have : 0 < β + 1 := by linarith
    exact_mod_cast this.ne'
  exact ⟨hint, hprod, by rw [hprod]; exact inv_ne_zero hnz⟩

/-! ### Section 3: Orthogonality of `altAlphaProd`, $L^2$ Limit, and Appendix I Proposition -/

/-- Extend a sequence `α : ℕ+ → ℂ` on $\mathbb{N}^+$ to `ℕ → ℂ` by sending `0` to `0`. -/
@[expose] noncomputable def pnatExtend (α : ℕ+ → ℂ) (k : ℕ) : ℂ :=
  if h : 0 < k then α (⟨k, h⟩ : ℕ+) else 0

/-- Definitional unfolding of `pnatExtend`. -/
theorem pnatExtend_def (α : ℕ+ → ℂ) (k : ℕ) :
    pnatExtend α k = if h : 0 < k then α (⟨k, h⟩ : ℕ+) else 0 := rfl

@[simp]
theorem pnatExtend_zero (α : ℕ+ → ℂ) : pnatExtend α 0 = 0 := by simp [pnatExtend_def]

@[simp]
theorem pnatExtend_pnat (α : ℕ+ → ℂ) (n : ℕ+) : pnatExtend α (n : ℕ) = α n := by
  rw [pnatExtend_def]
  split_ifs with h
  · rfl
  · exact absurd n.2 h

private noncomputable def indFinsupp (s : Finset ℕ+) : ℕ+ →₀ ℕ :=
  ∑ i ∈ s, Finsupp.single i 1

private lemma indFinsupp_empty : indFinsupp ∅ = 0 := by
  simp [indFinsupp]

private lemma indFinsupp_apply (s : Finset ℕ+) (i : ℕ+) :
    indFinsupp s i = if i ∈ s then 1 else 0 := by
  classical
  rw [indFinsupp, Finsupp.coe_finsetSum, Finset.sum_apply]
  simp [Finsupp.single_apply, eq_comm]

private lemma indFinsupp_support (s : Finset ℕ+) : (indFinsupp s).support = s := by
  ext i
  rw [Finsupp.mem_support_iff, indFinsupp_apply]
  split_ifs with hi <;> simp [hi]

private lemma indFinsupp_union_of_disjoint {s t : Finset ℕ+} (h : Disjoint s t) :
    indFinsupp (s ∪ t) = indFinsupp s + indFinsupp t := by
  rw [indFinsupp, indFinsupp, indFinsupp, Finset.sum_union h]

private lemma indFinsupp_insert {i : ℕ+} {s : Finset ℕ+} (hi : i ∉ s) :
    indFinsupp (insert i s) = Finsupp.single i 1 + indFinsupp s := by
  rw [indFinsupp, indFinsupp, Finset.sum_insert hi]

private def mkPNat (k : ℕ) (hk : 0 < k) : ℕ+ := ⟨k, hk⟩

private def holoSuppList : List ℕ → Finset ℕ+
  | _ :: b :: rest => (if h : 0 < b then {mkPNat b h} else ∅) ∪ holoSuppList rest
  | _ => ∅

private def antiHoloSuppList : List ℕ → Finset ℕ+
  | a :: _ :: rest => (if h : 0 < a then {mkPNat a h} else ∅) ∪ antiHoloSuppList rest
  | _ => ∅

private lemma even_tail_list {a b : ℕ} {l : List ℕ} (h : Even (a :: b :: l).length) :
    Even l.length := by
  rcases h with ⟨k, hk⟩
  simp only [List.length_cons] at hk
  exact ⟨k - 1, by omega⟩

private lemma mem_holoSuppList_iff {l : List ℕ} {y : ℕ+} :
    y ∈ holoSuppList l → (y : ℕ) ∈ l := by
  match l with
  | [] | [_] => simp [holoSuppList]
  | _ :: b :: rest =>
    rw [holoSuppList, Finset.mem_union]
    rintro (hy | hy)
    · split_ifs at hy with hb
      · rw [Finset.mem_singleton] at hy; subst hy; simp [mkPNat]
      · simp at hy
    · simp [mem_holoSuppList_iff hy]

private lemma mem_antiHoloSuppList_iff {l : List ℕ} {y : ℕ+} :
    y ∈ antiHoloSuppList l → (y : ℕ) ∈ l := by
  match l with
  | [] | [_] => simp [antiHoloSuppList]
  | a :: _ :: rest =>
    rw [antiHoloSuppList, Finset.mem_union]
    rintro (hy | hy)
    · split_ifs at hy with ha
      · rw [Finset.mem_singleton] at hy; subst hy; simp [mkPNat]
      · simp at hy
    · simp [mem_antiHoloSuppList_iff hy]

private lemma holo_antiHolo_disjoint {l : List ℕ} (hl : l.SortedLT) (heven : Even l.length) :
    Disjoint (holoSuppList l) (antiHoloSuppList l) := by
  match l with
  | [] => simp [holoSuppList]
  | [_] => simp at heven
  | a :: b :: rest =>
    have hc1 := List.sortedLT_cons.mp hl
    have hc2 := List.sortedLT_cons.mp hc1.2
    have hab : a < b := hc1.1 b (by simp)
    have hrest := holo_antiHolo_disjoint hc2.2 (even_tail_list heven)
    rw [holoSuppList, antiHoloSuppList, Finset.disjoint_union_left,
      Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨?_, ?_⟩, ⟨?_, hrest⟩⟩
    · rw [Finset.disjoint_left]; intro y hy1 hy2
      split_ifs at hy1 with hb <;> split_ifs at hy2 with ha
      · rw [Finset.mem_singleton] at hy1 hy2
        subst hy1
        have : (mkPNat b hb : ℕ) = (mkPNat a ha : ℕ) := congrArg PNat.val hy2
        change b = a at this
        omega
      · simp at hy2
      · simp at hy1
      · simp at hy1
    · rw [Finset.disjoint_left]; intro y hy1 hy2
      split_ifs at hy1 with hb
      · rw [Finset.mem_singleton] at hy1
        subst hy1
        have hmem := mem_antiHoloSuppList_iff hy2
        have hlt := hc2.1 (mkPNat b hb : ℕ) hmem
        change b < b at hlt
        exact absurd hlt (lt_irrefl _)
      · simp at hy1
    · rw [Finset.disjoint_left]; intro y hy1 hy2
      have hmem := mem_holoSuppList_iff hy1
      split_ifs at hy2 with ha
      · rw [Finset.mem_singleton] at hy2
        subst hy2
        have hlt := hc1.1 (mkPNat a ha : ℕ) (by simp [hmem])
        change a < a at hlt
        exact absurd hlt (lt_irrefl _)
      · simp at hy2

private lemma mem_holo_union_antiHolo_iff {l : List ℕ} (hl : l.SortedLT) (heven : Even l.length)
    (y : ℕ+) :
    y ∈ holoSuppList l ∪ antiHoloSuppList l ↔ (y : ℕ) ∈ l := by
  match l with
  | [] => simp [holoSuppList, antiHoloSuppList]
  | [_] => simp at heven
  | a :: b :: rest =>
    have hc1 := List.sortedLT_cons.mp hl
    have hc2 := List.sortedLT_cons.mp hc1.2
    have hab : a < b := hc1.1 b (by simp)
    have hbpos : 0 < b := lt_of_le_of_lt (Nat.zero_le a) hab
    have ih := mem_holo_union_antiHolo_iff hc2.2 (even_tail_list heven) y
    simp only [holoSuppList, antiHoloSuppList, dite_eq_left hbpos, Finset.mem_union,
      List.mem_cons] at ih ⊢
    constructor
    · rintro ((hy | hy) | (hy | hy))
      · rw [Finset.mem_singleton] at hy; subst hy; right; left; rfl
      · right; right; exact ih.mp (Or.inl hy)
      · split_ifs at hy with ha
        · rw [Finset.mem_singleton] at hy; subst hy; left; rfl
        · simp at hy
      · right; right; exact ih.mp (Or.inr hy)
    · rintro (rfl | rfl | hy)
      · right; left; split_ifs with h
        · rw [Finset.mem_singleton]; exact Subtype.ext rfl
        · exact absurd y.2 h
      · left; left; rw [Finset.mem_singleton]; exact Subtype.ext rfl
      · rcases ih.mpr hy with h | h
        · left; right; exact h
        · right; right; exact h

private lemma altAlphaProdList_eq_seqPow {l : List ℕ} (hl : l.SortedLT) (heven : Even l.length)
    (α : ℕ+ → ℂ) :
    altAlphaProdList (pnatExtend α) l =
      seqPow α (indFinsupp (holoSuppList l)) *
        starRingEnd ℂ (seqPow α (indFinsupp (antiHoloSuppList l))) := by
  match l with
  | [] => simp [holoSuppList, antiHoloSuppList, indFinsupp_empty]
  | [_] => simp at heven
  | a :: b :: rest =>
    have hc1 := List.sortedLT_cons.mp hl
    have hc2 := List.sortedLT_cons.mp hc1.2
    have hab : a < b := hc1.1 b (by simp)
    have hbpos : 0 < b := lt_of_le_of_lt (Nat.zero_le a) hab
    have ih := altAlphaProdList_eq_seqPow hc2.2 (even_tail_list heven) α
    have hb_not : mkPNat b hbpos ∉ holoSuppList rest := fun h ↦
      absurd (hc2.1 b (mem_holoSuppList_iff h)) (lt_irrefl _)
    have hpb : pnatExtend α b = α (mkPNat b hbpos) := pnatExtend_pnat α (mkPNat b hbpos)
    rw [altAlphaProdList_cons_cons, ih, holoSuppList, dite_eq_left hbpos,
      ← Finset.insert_eq, indFinsupp_insert hb_not, seqPow_add, seqPow_single, pow_one, hpb]
    by_cases ha : 0 < a
    · have ha_not : mkPNat a ha ∉ antiHoloSuppList rest := fun h ↦
        absurd (hc1.1 a (List.mem_cons_of_mem b (mem_antiHoloSuppList_iff h))) (lt_irrefl _)
      have hpa : pnatExtend α a = α (mkPNat a ha) := pnatExtend_pnat α (mkPNat a ha)
      rw [antiHoloSuppList, dite_eq_left ha, ← Finset.insert_eq, indFinsupp_insert ha_not,
        seqPow_add, seqPow_single, pow_one, map_mul, ite_eq_right (Nat.ne_of_gt ha), hpa]
      ring
    · have ha0 : a = 0 := Nat.eq_zero_of_not_pos ha
      subst ha0
      simp only [antiHoloSuppList, lt_self_iff_false, ↓reduceDIte, Finset.empty_union,
        ↓reduceIte, one_mul]
      ring

private noncomputable def holoSupp (S : IntegerSubset) : Finset ℕ+ :=
  holoSuppList (S.boundary.sort (· ≤ ·))

private noncomputable def antiHoloSupp (S : IntegerSubset) : Finset ℕ+ :=
  antiHoloSuppList (S.boundary.sort (· ≤ ·))

private lemma disjoint_holoSupp_antiHoloSupp (S : IntegerSubset) :
    Disjoint (holoSupp S) (antiHoloSupp S) :=
  holo_antiHolo_disjoint (Finset.sortedLT_sort S.boundary) (by simpa using S.even_card_boundary)

private lemma map_val_holoSupp_union_antiHoloSupp (S : IntegerSubset) :
    (holoSupp S ∪ antiHoloSupp S).map ⟨PNat.val, PNat.coe_injective⟩ = S.boundary.erase 0 := by
  ext x
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_erase, ne_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.2.ne', ?_⟩
    rw [← Finset.mem_sort (· ≤ ·)]
    exact (mem_holo_union_antiHolo_iff (Finset.sortedLT_sort S.boundary)
      (by simpa using S.even_card_boundary) y).mp hy
  · rintro ⟨hx0, hx⟩
    have hpos : 0 < x := Nat.pos_of_ne_zero hx0
    refine ⟨mkPNat x hpos, ?_, rfl⟩
    rw [holoSupp, antiHoloSupp, mem_holo_union_antiHolo_iff (Finset.sortedLT_sort S.boundary)
      (by simpa using S.even_card_boundary), Finset.mem_sort]
    exact hx

private lemma altAlphaProd_eq_seqPow (S : IntegerSubset) (α : ℕ+ → ℂ) :
    altAlphaProd (pnatExtend α) S =
      seqPow α (indFinsupp (holoSupp S)) *
        starRingEnd ℂ (seqPow α (indFinsupp (antiHoloSupp S))) :=
  altAlphaProdList_eq_seqPow (Finset.sortedLT_sort S.boundary)
    (by simpa using S.even_card_boundary) α

private lemma integerSubset_eq_of_holo_antiHolo {S T : IntegerSubset}
    (hh : holoSupp S = holoSupp T) (ha : antiHoloSupp S = antiHoloSupp T) : S = T := by
  have herase : S.boundary.erase 0 = T.boundary.erase 0 := by
    rw [← map_val_holoSupp_union_antiHoloSupp S, ← map_val_holoSupp_union_antiHoloSupp T, hh, ha]
  have h0 : 0 ∈ S.boundary ↔ 0 ∈ T.boundary := by
    have hcard (U : IntegerSubset) : 0 ∈ U.boundary ↔ Odd (U.boundary.erase 0).card := by
      have heven : Even U.boundary.card := U.even_card_boundary
      rcases heven with ⟨k, hk⟩
      by_cases h0U : 0 ∈ U.boundary
      · have h1 := Finset.card_erase_add_one h0U
        exact iff_of_true h0U ⟨k - 1, by omega⟩
      · rw [Finset.erase_eq_of_notMem h0U]
        exact iff_of_false h0U (Nat.not_odd_iff_even.mpr ⟨k, hk⟩)
    rw [hcard S, hcard T, herase]
  have hbd : S.boundary = T.boundary := by
    ext i
    by_cases hi0 : i = 0
    · subst hi0; exact h0
    · have h := Finset.ext_iff.mp herase i
      simpa [Finset.mem_erase, hi0] using h
  rw [IntegerSubset.ext_iff, S.toSet_eq_unionIntervalList_boundary,
    T.toSet_eq_unionIntervalList_boundary, hbd]

private lemma eq_of_indFinsupp_add_eq {S T : IntegerSubset}
    (h : indFinsupp (holoSupp S) + indFinsupp (antiHoloSupp T) =
      indFinsupp (antiHoloSupp S) + indFinsupp (holoSupp T)) : S = T := by
  have hh : holoSupp S = holoSupp T := by
    ext i
    have hi := congrArg (fun f : ℕ+ →₀ ℕ ↦ f i) h
    simp only [Finsupp.coe_add, Pi.add_apply, indFinsupp_apply] at hi
    by_cases hs1 : i ∈ holoSupp S <;> by_cases hs2 : i ∈ antiHoloSupp S <;>
      by_cases ht1 : i ∈ holoSupp T <;> by_cases ht2 : i ∈ antiHoloSupp T
    all_goals first
      | exact absurd hs2 (Finset.disjoint_left.mp (disjoint_holoSupp_antiHoloSupp S) hs1)
      | exact absurd ht2 (Finset.disjoint_left.mp (disjoint_holoSupp_antiHoloSupp T) ht1)
      | simp_all
  have ha : antiHoloSupp S = antiHoloSupp T := by
    ext i
    have hi := congrArg (fun f : ℕ+ →₀ ℕ ↦ f i) h
    simp only [Finsupp.coe_add, Pi.add_apply, indFinsupp_apply] at hi
    by_cases hs1 : i ∈ holoSupp S <;> by_cases hs2 : i ∈ antiHoloSupp S <;>
      by_cases ht1 : i ∈ holoSupp T <;> by_cases ht2 : i ∈ antiHoloSupp T
    all_goals first
      | exact absurd hs2 (Finset.disjoint_left.mp (disjoint_holoSupp_antiHoloSupp S) hs1)
      | exact absurd ht2 (Finset.disjoint_left.mp (disjoint_holoSupp_antiHoloSupp T) ht1)
      | simp_all
  exact integerSubset_eq_of_holo_antiHolo hh ha

private lemma prod_holo_antiHolo_eq_paramWeight (β : ℂ) (S : IntegerSubset) :
    (indFinsupp (holoSupp S) + indFinsupp (antiHoloSupp S)).prod (fun n k ↦
        (k.factorial : ℂ) / ∏ j ∈ Finset.Icc 1 k, ((n : ℂ) * β + (j : ℂ))) =
      S.paramWeight β := by
  rw [← indFinsupp_union_of_disjoint (disjoint_holoSupp_antiHoloSupp S), Finsupp.prod,
    indFinsupp_support]
  have hsimp : (∏ n ∈ holoSupp S ∪ antiHoloSupp S,
        ((indFinsupp (holoSupp S ∪ antiHoloSupp S) n).factorial : ℂ) /
          ∏ j ∈ Finset.Icc 1 (indFinsupp (holoSupp S ∪ antiHoloSupp S) n),
            ((n : ℂ) * β + (j : ℂ))) =
      ∏ n ∈ holoSupp S ∪ antiHoloSupp S, ((n : ℂ) * β + 1)⁻¹ := by
    refine Finset.prod_congr rfl fun n hn ↦ ?_
    rw [indFinsupp_apply, ite_eq_left hn]
    simp
  have hmap : (∏ i ∈ S.boundary.erase 0, ((i : ℂ) * β + 1)⁻¹) =
      ∏ n ∈ holoSupp S ∪ antiHoloSupp S, ((n : ℂ) * β + 1)⁻¹ := by
    rw [← map_val_holoSupp_union_antiHoloSupp S, Finset.prod_map]
    rfl
  rw [hsimp, ← hmap, IntegerSubset.paramWeight_def]
  by_cases h0 : 0 ∈ S.boundary
  · rw [← Finset.mul_prod_erase S.boundary (fun i : ℕ ↦ ((i : ℂ) * β + 1)⁻¹) h0]
    simp
  · rw [Finset.erase_eq_of_notMem h0]

/-- Integrability of `altAlphaProd (pnatExtend α) S * conj (altAlphaProd (pnatExtend α) T)`
under `verblunskyBetaMeasure β`. -/
theorem integrable_altAlphaProd_mul_conj (β : ℝ) (S T : IntegerSubset) :
    Integrable (fun α : ℕ+ → ℂ ↦
        altAlphaProd (pnatExtend α) S * starRingEnd ℂ (altAlphaProd (pnatExtend α) T))
      (verblunskyBetaMeasure β) := by
  have heq : (fun α : ℕ+ → ℂ ↦
        altAlphaProd (pnatExtend α) S * starRingEnd ℂ (altAlphaProd (pnatExtend α) T)) =
      fun α ↦
        seqPow α (indFinsupp (holoSupp S) + indFinsupp (antiHoloSupp T)) *
          starRingEnd ℂ (seqPow α (indFinsupp (antiHoloSupp S) + indFinsupp (holoSupp T))) := by
    funext α
    rw [altAlphaProd_eq_seqPow S α, altAlphaProd_eq_seqPow T α, map_mul,
      starRingEnd_self_apply, seqPow_add, seqPow_add, map_mul]
    ring
  rw [heq]
  exact integrable_verblunskyBetaMeasure_seqPow_mul_conj β _ _

/-- Orthogonality of `altAlphaProd` on `IntegerSubset` under `verblunskyBetaMeasure β`
(`main.tex:959-960`): for $\beta > 0$ and $S, T \in \mathcal{A}$,
$$E[\mathrm{altAlphaProd}(\alpha, S)\,\overline{\mathrm{altAlphaProd}(\alpha, T)}] =
\delta_{S, T} \prod_{i \in \partial S} \frac{1}{i\beta + 1}.$$ -/
theorem integral_altAlphaProd_mul_conj {β : ℝ} (hβ : 0 < β) (S T : IntegerSubset) :
    ∫ α : ℕ+ → ℂ,
        altAlphaProd (pnatExtend α) S * starRingEnd ℂ (altAlphaProd (pnatExtend α) T)
        ∂verblunskyBetaMeasure β =
      if S = T then (S.realWeight β : ℂ) else 0 := by
  have heq : (fun α : ℕ+ → ℂ ↦
        altAlphaProd (pnatExtend α) S * starRingEnd ℂ (altAlphaProd (pnatExtend α) T)) =
      fun α ↦
        seqPow α (indFinsupp (holoSupp S) + indFinsupp (antiHoloSupp T)) *
          starRingEnd ℂ (seqPow α (indFinsupp (antiHoloSupp S) + indFinsupp (holoSupp T))) := by
    funext α
    rw [altAlphaProd_eq_seqPow S α, altAlphaProd_eq_seqPow T α, map_mul,
      starRingEnd_self_apply, seqPow_add, seqPow_add, map_mul]
    ring
  rw [heq, integral_verblunskyBetaMeasure_seqPow_mul_conj hβ]
  by_cases hST : S = T
  · subst hST
    rw [ite_eq_left (add_comm _ _), ite_eq_left rfl, prod_holo_antiHolo_eq_paramWeight,
      IntegerSubset.paramWeight_ofReal]
  · rw [ite_eq_right hST, ite_eq_right (fun h ↦ hST (eq_of_indFinsupp_add_eq h))]

/-- Finite-cutoff Verblunsky variance identity (`main.tex:959-960`): for $\beta > 0$ and
cutoffs $M, n \in \mathbb{N}$,
$$E[\hat{x}_{n, M} \hat{x}_{n, M}^*] =
\sum_{S \in \mathcal{A}_{n, M}} \prod_{i \in \partial S} \frac{1}{i\beta + 1}.$$ -/
theorem integral_xHatCutoff_mul_conj_self {β : ℝ} (hβ : 0 < β) (M n : ℕ) :
    ∫ α : ℕ+ → ℂ,
        xHatCutoff (pnatExtend α) M n * starRingEnd ℂ (xHatCutoff (pnatExtend α) M n)
        ∂verblunskyBetaMeasure β =
      ∑ S ∈ boundedLengthClass n M, (S.realWeight β : ℂ) := by
  have heq : (fun α : ℕ+ → ℂ ↦
        xHatCutoff (pnatExtend α) M n * starRingEnd ℂ (xHatCutoff (pnatExtend α) M n)) =
      fun α ↦ ∑ S ∈ boundedLengthClass n M, ∑ T ∈ boundedLengthClass n M,
        altAlphaProd (pnatExtend α) S * starRingEnd ℂ (altAlphaProd (pnatExtend α) T) := by
    funext α
    rw [xHatCutoff_eq_sum_boundedLengthClass, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ ↦ Finset.mul_sum _ _ _
  rw [heq, integral_finsetSum _ fun S _ ↦ integrable_finsetSum _ fun T _ ↦
    integrable_altAlphaProd_mul_conj β S T]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [integral_finsetSum _ fun T _ ↦ integrable_altAlphaProd_mul_conj β S T]
  simp_rw [integral_altAlphaProd_mul_conj hβ S]
  rw [Finset.sum_eq_single S (fun T _ hTS ↦ ite_eq_right hTS.symm) (fun h ↦ absurd hS h),
    ite_eq_left rfl]

private lemma card_half_le_intervalListLength :
    ∀ l : List ℕ, l.SortedLT → Even l.length → l.length / 2 ≤ intervalListLength l
  | [], _, _ => by simp
  | [_], _, he => by simp at he
  | a :: b :: rest, hl, he => by
    have hc1 := List.sortedLT_cons.mp hl
    have hc2 := List.sortedLT_cons.mp hc1.2
    have hab : a < b := hc1.1 b (by simp)
    have ih := card_half_le_intervalListLength rest hc2.2 (even_tail_list he)
    rw [List.length_cons, List.length_cons, intervalListLength_cons_cons]
    omega

private lemma realWeight_le_mul_weight {β : ℝ} (hβ : 0 < β) (S : IntegerSubset) :
    S.realWeight β ≤ (max 1 β⁻¹) ^ (2 * S.length) * S.weight := by
  let C : ℝ := max 1 β⁻¹
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCβ : β⁻¹ ≤ C := le_max_right _ _
  have hfac : ∀ i : ℕ, ((i : ℝ) * β + 1)⁻¹ ≤ C * ((i : ℝ) + 1)⁻¹ := fun i ↦ by
    have hp1 : 0 < (i : ℝ) * β + 1 := by positivity
    have hp2 : 0 < (i : ℝ) + 1 := by positivity
    rw [inv_le_iff_one_le_mul₀ hp1,
      show C * ((i : ℝ) + 1)⁻¹ * ((i : ℝ) * β + 1) = (C * ((i : ℝ) * β + 1)) / ((i : ℝ) + 1)
        by ring,
      one_le_div hp2]
    have hi : (i : ℝ) ≤ C * ((i : ℝ) * β) := by
      calc (i : ℝ) = ((i : ℝ) * β) * β⁻¹ := by field_simp [hβ.ne']
        _ ≤ ((i : ℝ) * β) * C := mul_le_mul_of_nonneg_left hCβ (by positivity)
        _ = C * ((i : ℝ) * β) := mul_comm _ _
    linarith
  have hcard : S.boundary.card ≤ 2 * S.length := by
    have hvol : S.numComponents ≤ S.length := by
      rw [IntegerSubset.numComponents_def, IntegerSubset.length_def]
      rw [← S.boundary.length_sort (· ≤ ·)]
      exact card_half_le_intervalListLength (S.boundary.sort (· ≤ ·))
        (Finset.sortedLT_sort S.boundary) (by simpa using S.even_card_boundary)
    rw [← S.two_mul_numComponents]; omega
  calc S.realWeight β = ∏ i ∈ S.boundary, ((i : ℝ) * β + 1)⁻¹ := S.realWeight_def β
    _ ≤ ∏ i ∈ S.boundary, (C * ((i : ℝ) + 1)⁻¹) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hfac i
    _ = C ^ S.boundary.card * S.weight := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, S.weight_def]
    _ ≤ C ^ (2 * S.length) * S.weight :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC1 hcard)
        (by rw [S.weight_def]; exact Finset.prod_nonneg fun _ _ ↦ by positivity)

/-- Summability of `S.realWeight β` over `lengthClass n` for $\beta > 0$, proved directly from the
$\beta = 1$ case `hasSum_weight_lengthClass` without assuming the closed-form value of
`eq:var-formula`. -/
theorem summable_realWeight_lengthClass {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    Summable (fun S : lengthClass n ↦ S.1.realWeight β) := by
  refine Summable.of_nonneg_of_le (fun S ↦ by
      rw [S.1.realWeight_def]; exact Finset.prod_nonneg fun _ _ ↦ by positivity)
    (fun S ↦ by
      have h := realWeight_le_mul_weight hβ S.1
      rw [mem_lengthClass_iff.mp S.2] at h
      exact h)
    ((hasSum_weight_lengthClass n).summable.mul_left ((max 1 β⁻¹) ^ (2 * n)))

/-- Measurable function representative $\alpha \mapsto \mathrm{altAlphaProd}(\alpha, S)$ on
`ℕ+ → ℂ`. -/
@[expose] noncomputable def altAlphaFun (S : IntegerSubset) (α : ℕ+ → ℂ) : ℂ :=
  altAlphaProd (pnatExtend α) S

/-- Definitional unfolding of `altAlphaFun`. -/
theorem altAlphaFun_def (S : IntegerSubset) (α : ℕ+ → ℂ) :
    altAlphaFun S α = altAlphaProd (pnatExtend α) S := rfl

lemma measurable_altAlphaFun (S : IntegerSubset) : Measurable (altAlphaFun S) := by
  have heq : altAlphaFun S = fun α : ℕ+ → ℂ ↦
      seqPow α (indFinsupp (holoSupp S)) *
        starRingEnd ℂ (seqPow α (indFinsupp (antiHoloSupp S))) :=
    funext fun α ↦ altAlphaProd_eq_seqPow S α
  rw [heq]
  have hm (p : ℕ+ →₀ ℕ) : Measurable (fun α : ℕ+ → ℂ ↦ seqPow α p) := by
    simp_rw [seqPow_def, Finsupp.prod]
    exact Finset.measurable_prod p.support fun j _ ↦ (measurable_pi_apply j).pow_const _
  exact (hm _).mul (Complex.continuous_conj.measurable.comp (hm _))

/-- Each `altAlphaFun S` belongs to $L^2(\nu^\alpha_\beta)$. -/
theorem altAlphaFun_memLp (β : ℝ) (S : IntegerSubset) :
    MemLp (altAlphaFun S) 2 (verblunskyBetaMeasure β) := by
  rw [memLp_two_iff_integrable_sq_norm (measurable_altAlphaFun S).aestronglyMeasurable]
  have hnorm : (fun α : ℕ+ → ℂ ↦ ‖altAlphaFun S α‖ ^ 2) =
      fun α ↦ (altAlphaFun S α * starRingEnd ℂ (altAlphaFun S α)).re := by
    funext α
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hnorm]
  exact (integrable_altAlphaProd_mul_conj β S S).re

/-- Element of $L^2(\nu^\alpha_\beta)$ represented by `altAlphaFun S`. -/
@[expose] noncomputable def altAlphaLp (β : ℝ) (S : IntegerSubset) :
    Lp ℂ 2 (verblunskyBetaMeasure β) :=
  (altAlphaFun_memLp β S).toLp (altAlphaFun S)

private lemma inner_altAlphaLp {β : ℝ} (hβ : 0 < β) (S T : IntegerSubset) :
    ⟪altAlphaLp β S, altAlphaLp β T⟫_ℂ = if S = T then (S.realWeight β : ℂ) else 0 := by
  rw [L2.inner_def]
  have hae :
      (fun α : ℕ+ → ℂ ↦ ⟪(altAlphaLp β S) α, (altAlphaLp β T) α⟫_ℂ) =ᵐ[verblunskyBetaMeasure β]
      fun α ↦ altAlphaFun T α * starRingEnd ℂ (altAlphaFun S α) := by
    filter_upwards [(altAlphaFun_memLp β S).coeFn_toLp,
      (altAlphaFun_memLp β T).coeFn_toLp] with α hS hT
    rw [altAlphaLp, hS, altAlphaLp, hT, RCLike.inner_apply]
  rw [integral_congr_ae hae]
  simp only [altAlphaFun_def]
  rw [integral_altAlphaProd_mul_conj hβ T S]
  by_cases hST : S = T
  · subst hST; simp
  · rw [ite_eq_right hST, ite_eq_right (Ne.symm hST)]

/-- Finite-cutoff sum $\hat{x}_{n, M}$ as an element of $L^2(\nu^\alpha_\beta)$. -/
@[expose] noncomputable def xHatCutoffLp (β : ℝ) (n M : ℕ) : Lp ℂ 2 (verblunskyBetaMeasure β) :=
  ∑ S ∈ boundedLengthClass n M, altAlphaLp β S

/-- Definitional unfolding of `xHatCutoffLp`. -/
theorem xHatCutoffLp_def (β : ℝ) (n M : ℕ) :
    xHatCutoffLp β n M = ∑ S ∈ boundedLengthClass n M, altAlphaLp β S := rfl

private lemma coeFn_finset_sum_Lp {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} {ι : Type*} (s : Finset ι)
    (f : ι → Lp E p μ) :
    ⇑(∑ i ∈ s, f i) =ᵐ[μ] fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero E p μ] with x hx
    rw [hx]; simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2, Finset.sum_insert hi]

/-- Almost-everywhere agreement of `xHatCutoffLp β n M` with
`fun α ↦ xHatCutoff (pnatExtend α) M n`. -/
theorem xHatCutoffLp_coeFn_ae (β : ℝ) (n M : ℕ) :
    ⇑(xHatCutoffLp β n M) =ᵐ[verblunskyBetaMeasure β]
      fun α ↦ xHatCutoff (pnatExtend α) M n := by
  rw [xHatCutoffLp_def]
  filter_upwards [coeFn_finset_sum_Lp (boundedLengthClass n M) (altAlphaLp β),
    ae_all_iff.mpr fun S : boundedLengthClass n M ↦
      (altAlphaFun_memLp β S.1).coeFn_toLp] with α hsum hS
  rw [hsum, xHatCutoff_eq_sum_boundedLengthClass]
  refine Finset.sum_congr rfl fun S hSm ↦ ?_
  exact hS ⟨S, hSm⟩

private lemma norm_sq_sum_altAlphaLp {β : ℝ} (hβ : 0 < β) (F : Finset IntegerSubset) :
    ‖∑ S ∈ F, altAlphaLp β S‖ ^ 2 = ∑ S ∈ F, S.realWeight β := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]
  simp_rw [inner_sum, inner_altAlphaLp hβ]
  have hsum : (∑ S ∈ F, ∑ T ∈ F, (if S = T then (S.realWeight β : ℂ) else 0)) =
      ∑ S ∈ F, (S.realWeight β : ℂ) := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [Finset.sum_eq_single S (fun T _ hTS ↦ ite_eq_right hTS.symm) (fun h ↦ absurd hS h),
      ite_eq_left rfl]
  rw [hsum, ← Complex.ofReal_sum, RCLike.re_to_complex, Complex.ofReal_re]

private noncomputable def boundedLengthEmbed (n M : ℕ) : Finset (lengthClass n) :=
  (boundedLengthClass n M).attach.map
    ⟨fun S : {S : IntegerSubset // S ∈ boundedLengthClass n M} ↦
        (⟨S.1, mem_lengthClass_iff.mpr (mem_boundedLengthClass_iff.mp S.2).1⟩ : lengthClass n),
      fun _ _ h ↦ Subtype.ext (congrArg (fun x : lengthClass n ↦ x.1) h)⟩

private lemma tendsto_boundedLengthEmbed (n : ℕ) :
    Tendsto (boundedLengthEmbed n) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun F ↦ ⟨F.sup (fun S ↦ S.1.boundary.sup id), fun M hM S hS ↦ ?_⟩
  simp only [boundedLengthEmbed, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  refine ⟨S.1, mem_boundedLengthClass_iff.mpr ⟨mem_lengthClass_iff.mp S.2,
    IntegerSubset.toSet_subset_Icc_iff.mpr fun i hi ↦ ?_⟩, Subtype.ext rfl⟩
  exact le_trans (Finset.le_sup (f := id) hi)
    (le_trans (Finset.le_sup (f := fun T : lengthClass n ↦ T.1.boundary.sup id) hS) hM)

private lemma sum_boundedLengthEmbed_realWeight (β : ℝ) (n M : ℕ) :
    (∑ S ∈ boundedLengthEmbed n M, S.1.realWeight β) =
      ∑ S ∈ boundedLengthClass n M, S.realWeight β := by
  simp only [boundedLengthEmbed, Finset.sum_map]
  exact Finset.sum_attach (boundedLengthClass n M) (fun S ↦ S.realWeight β)

private lemma boundedLengthClass_mono {n M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    boundedLengthClass n M₁ ⊆ boundedLengthClass n M₂ := fun S hS ↦ by
  rcases mem_boundedLengthClass_iff.mp hS with ⟨hlen, hsub⟩
  exact mem_boundedLengthClass_iff.mpr
    ⟨hlen, hsub.trans (Set.Icc_subset_Icc_right (Nat.cast_le.mpr hM))⟩

/-- For $\beta > 0$, the cutoff sequence `M ↦ xHatCutoffLp β n M` is Cauchy in
$L^2(\nu^\alpha_\beta)$. -/
theorem cauchySeq_xHatCutoffLp {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    CauchySeq (xHatCutoffLp β n) := by
  have hs := summable_realWeight_lengthClass hβ n
  have hlim : Tendsto (fun M ↦ ∑ S ∈ boundedLengthClass n M, S.realWeight β)
      atTop (𝓝 (∑' S : lengthClass n, S.1.realWeight β)) := by
    simp_rw [← sum_boundedLengthEmbed_realWeight β n]
    exact hs.hasSum.comp (tendsto_boundedLengthEmbed n)
  have hcau := hlim.cauchySeq
  rw [Metric.cauchySeq_iff] at hcau ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hcau (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun M₁ hM₁ M₂ hM₂ ↦ ?_⟩
  have hsq : ∀ A B : ℕ, N ≤ A → N ≤ B → A ≤ B →
      dist (xHatCutoffLp β n A) (xHatCutoffLp β n B) < ε := fun A B hA hB hAB ↦ by
    have hsub := boundedLengthClass_mono (n := n) hAB
    have hdiff : xHatCutoffLp β n B - xHatCutoffLp β n A =
        ∑ S ∈ boundedLengthClass n B \ boundedLengthClass n A, altAlphaLp β S := by
      rw [xHatCutoffLp_def, xHatCutoffLp_def, ← Finset.sum_sdiff hsub, add_sub_cancel_right]
    have hnorm : ‖xHatCutoffLp β n B - xHatCutoffLp β n A‖ ^ 2 =
        (∑ S ∈ boundedLengthClass n B, S.realWeight β) -
          (∑ S ∈ boundedLengthClass n A, S.realWeight β) := by
      rw [hdiff, norm_sq_sum_altAlphaLp hβ, ← Finset.sum_sdiff hsub (f := fun S ↦ S.realWeight β),
        add_sub_cancel_right]
    have hdist_sq : dist (xHatCutoffLp β n A) (xHatCutoffLp β n B) ^ 2 < ε ^ 2 := by
      rw [dist_comm, dist_eq_norm, hnorm]
      exact lt_of_le_of_lt (le_abs_self _) (by simpa [Real.dist_eq] using hN B hB A hA)
    nlinarith [dist_nonneg (x := xHatCutoffLp β n A) (y := xHatCutoffLp β n B)]
  rcases le_total M₁ M₂ with h12 | h21
  · exact hsq M₁ M₂ hM₁ hM₂ h12
  · rw [dist_comm]
    exact hsq M₂ M₁ hM₂ hM₁ h21

/-- $L^2(\nu^\alpha_\beta)$ limit element of the finite-cutoff Verblunsky sequence
$\hat{x}_{n, M}$ (`main.tex:959`). -/
@[expose] noncomputable def xHatLimitLp (β : ℝ) (n : ℕ) : Lp ℂ 2 (verblunskyBetaMeasure β) :=
  limUnder atTop (xHatCutoffLp β n)

/-- Definitional unfolding of `xHatLimitLp`. -/
theorem xHatLimitLp_def (β : ℝ) (n : ℕ) :
    xHatLimitLp β n = limUnder atTop (xHatCutoffLp β n) := rfl

/-- $L^2(\nu^\alpha_\beta)$ convergence of `xHatCutoffLp β n` to `xHatLimitLp β n`
(`main.tex:959`). -/
theorem tendsto_xHatCutoffLp {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    Tendsto (xHatCutoffLp β n) atTop (𝓝 (xHatLimitLp β n)) := by
  obtain ⟨f_lim, hf_lim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_xHatCutoffLp hβ n)
  rw [xHatLimitLp_def]
  exact tendsto_nhds_limUnder ⟨f_lim, hf_lim⟩

/-- Measurable $L^2$-representative $\hat{x}_n : (\mathbb{N}^+ \to \mathbb{C}) \to \mathbb{C}$
defined as the limit of `xHatCutoff (pnatExtend α) M n` in $L^2(\nu^\alpha_\beta)$
(`main.tex:842, 959`). -/
@[expose] noncomputable def xHatLimit (β : ℝ) (n : ℕ) : (ℕ+ → ℂ) → ℂ :=
  ⇑(xHatLimitLp β n)

/-- Definitional unfolding of `xHatLimit`. -/
theorem xHatLimit_def (β : ℝ) (n : ℕ) : xHatLimit β n = ⇑(xHatLimitLp β n) := rfl

/-- Explicit $L^2(\nu^\alpha_\beta)$ norm convergence
$\int |\hat{x}_{n, M} - \hat{x}_n|^2\,d\nu^\alpha_\beta \to 0$ as $M \to \infty$. -/
theorem tendsto_integral_norm_sq_xHatCutoff_sub {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    Tendsto (fun M : ℕ ↦
        ∫ α : ℕ+ → ℂ, ‖xHatCutoff (pnatExtend α) M n - xHatLimit β n α‖ ^ 2
          ∂verblunskyBetaMeasure β)
      atTop (𝓝 0) := by
  have hnorm (M : ℕ) :
      (∫ α : ℕ+ → ℂ, ‖xHatCutoff (pnatExtend α) M n - xHatLimit β n α‖ ^ 2
          ∂verblunskyBetaMeasure β) =
        ‖xHatCutoffLp β n M - xHatLimitLp β n‖ ^ 2 := by
    let u := xHatCutoffLp β n M - xHatLimitLp β n
    have hc : ((‖u‖ ^ 2 : ℝ) : ℂ) = ⟪u, u⟫_ℂ := by
      rw [Complex.ofReal_pow]
      exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u).symm
    have hi : ⟪u, u⟫_ℂ = ∫ α : ℕ+ → ℂ,
        (((‖xHatCutoff (pnatExtend α) M n - xHatLimit β n α‖ ^ 2 : ℝ)) : ℂ)
        ∂verblunskyBetaMeasure β := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (xHatCutoffLp β n M) (xHatLimitLp β n),
        xHatCutoffLp_coeFn_ae β n M] with α hsub hcut
      rw [hsub, Pi.sub_apply, hcut, xHatLimit_def, RCLike.inner_apply, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    rw [integral_complex_ofReal] at hi
    have hre : ‖u‖ ^ 2 =
        ∫ α : ℕ+ → ℂ, ‖xHatCutoff (pnatExtend α) M n - xHatLimit β n α‖ ^ 2
          ∂verblunskyBetaMeasure β := by
      exact_mod_cast hc.trans hi
    exact hre.symm
  simp_rw [hnorm]
  simpa using
    ((tendsto_xHatCutoffLp hβ n).sub (tendsto_const_nhds (x := xHatLimitLp β n))).norm.pow 2

/-- Second moment of the $L^2$ Verblunsky limit $\hat{x}_n$ (`main.tex:959-960`): for every
$\beta > 0$ and $n \in \mathbb{N}$,
$$E[\hat{x}_n \hat{x}_n^*] =
\sum_{S \in \mathcal{A}_n} \prod_{i \in \partial S} \frac{1}{i\beta + 1}.$$ -/
theorem integral_xHatLimit_mul_conj_self {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    ∫ α : ℕ+ → ℂ, xHatLimit β n α * starRingEnd ℂ (xHatLimit β n α)
        ∂verblunskyBetaMeasure β =
      ((∑' S : lengthClass n, S.1.realWeight β : ℝ) : ℂ) := by
  have hinner : (∫ α : ℕ+ → ℂ, xHatLimit β n α * starRingEnd ℂ (xHatLimit β n α)
      ∂verblunskyBetaMeasure β) = ((‖xHatLimitLp β n‖ ^ 2 : ℝ) : ℂ) := by
    have hsq : ((‖xHatLimitLp β n‖ ^ 2 : ℝ) : ℂ) = ⟪xHatLimitLp β n, xHatLimitLp β n⟫_ℂ := by
      rw [Complex.ofReal_pow]
      exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (xHatLimitLp β n)).symm
    rw [hsq, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun α ↦ ?_)
    dsimp only
    rw [xHatLimit_def, RCLike.inner_apply]
  have hlim1 : Tendsto (fun M ↦ ‖xHatCutoffLp β n M‖ ^ 2) atTop (𝓝 (‖xHatLimitLp β n‖ ^ 2)) :=
    ((tendsto_xHatCutoffLp hβ n).norm.pow 2)
  have hlim2 : Tendsto (fun M ↦ ‖xHatCutoffLp β n M‖ ^ 2) atTop
      (𝓝 (∑' S : lengthClass n, S.1.realWeight β)) := by
    simp_rw [xHatCutoffLp_def, norm_sq_sum_altAlphaLp hβ, ← sum_boundedLengthEmbed_realWeight β n]
    exact (summable_realWeight_lengthClass hβ n).hasSum.comp (tendsto_boundedLengthEmbed n)
  rw [hinner, tendsto_nhds_unique hlim1 hlim2]

/-- **Appendix I Proposition** (`main.tex:967-971`): for every $\beta > 0$ and $n \in \mathbb{N}$,
the variance identity $E[x_n x_n^*] = E[\hat{x}_n \hat{x}_n^*]$ holds if and only if the
super-telescoping identity
$\sum_{S \in \mathcal{A}_n} \prod_{i \in \partial S} \frac{1}{i\beta + 1} =
\binom{\beta^{-1} + n - 1}{n}$ holds. -/
theorem appendix_I_variance_iff_superTelescoping {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    (∫ f : ℕ+ → ℂ, xSeq f n * starRingEnd ℂ (xSeq f n) ∂gffMeasure β =
      ∫ α : ℕ+ → ℂ, xHatLimit β n α * starRingEnd ℂ (xHatLimit β n α)
        ∂verblunskyBetaMeasure β) ↔
      (∑' S : lengthClass n, S.1.realWeight β) = Ring.choose (β⁻¹ + (n : ℝ) - 1) n := by
  rw [integral_xSeq_mul_conj_self hβ n, integral_xHatLimit_mul_conj_self hβ n]
  have hcast : Ring.choose ((β : ℂ)⁻¹ + (n : ℂ) - 1) n =
      ((Ring.choose (β⁻¹ + (n : ℝ) - 1) n : ℝ) : ℂ) := by
    rw [Complex.ofReal_choose]; push_cast; rfl
  rw [hcast, eq_comm, Complex.ofReal_inj]

/-- Unconditional closed-form evaluation of $E[\hat{x}_n \hat{x}_n^*]$ combining
`integral_xHatLimit_mul_conj_self` with `hasSum_realWeight_lengthClass` (`main.tex:960, 969`). -/
theorem integral_xHatLimit_mul_conj_self_eq_choose {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    ∫ α : ℕ+ → ℂ, xHatLimit β n α * starRingEnd ℂ (xHatLimit β n α)
        ∂verblunskyBetaMeasure β =
      Ring.choose ((β : ℂ)⁻¹ + (n : ℂ) - 1) n := by
  rw [integral_xHatLimit_mul_conj_self hβ n,
    (hasSum_realWeight_lengthClass hβ.ne' (fun _ _ ↦ by positivity) n).tsum_eq,
    Complex.ofReal_choose]
  push_cast; rfl

/-- Unconditional GFF–Verblunsky variance equality $E[x_n x_n^*] = E[\hat{x}_n \hat{x}_n^*]$
(`main.tex:968`). -/
theorem integral_xSeq_eq_integral_xHatLimit {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    ∫ f : ℕ+ → ℂ, xSeq f n * starRingEnd ℂ (xSeq f n) ∂gffMeasure β =
      ∫ α : ℕ+ → ℂ, xHatLimit β n α * starRingEnd ℂ (xHatLimit β n α)
        ∂verblunskyBetaMeasure β :=
  (appendix_I_variance_iff_superTelescoping hβ n).mpr
    (hasSum_realWeight_lengthClass hβ.ne' (fun _ _ ↦ by positivity) n).tsum_eq

end Papers.arxiv_2108_07770
