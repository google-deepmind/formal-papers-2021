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

public import PaperLib.Probability.GenericChaining.Defs
public import Papers.arxiv_2105_02471.WhiteNoiseField

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Time-Frequency Box Geometry, Covering Numbers, and Metric Entropy Integral

This module formalizes the geometric and metric-entropy components of Section 3.2
(``) and Section 7.3 (``) of Ghosh, Lin,
and Sun (`arXiv:2105.02471v2`):

1. **Time-Frequency Box and Supremum Observables (`gaborBox`, `whiteNoiseGaborSup`,
   `whiteNoiseGaborReSup`, `whiteNoiseGaborImSup`)**:
   defines $\mathbb{B}_L = \{u + i v \in \mathbb{C} : \max\{|u|, |v|\} \le L\}$
   (eq. `\eqref{eq: def_BL}`), establishes compactness and nonemptiness for $L \ge 0$, and
   packages the supremum observables on $\mathbb{B}_L$.
2. **Canonical Pseudometric Geometry (`whiteNoiseCanonicalDist_le_two_mul_sqrt_pi`,
   `isPseudoQuasiMetric_whiteNoiseCanonicalDist`,
   `whiteNoiseCanonicalDist_le_linfty_of_mem_gaborBox`)**:
   establishes the global diameter bound $d(z, w) \le 2\sqrt{\pi}$, the $1$-pseudometric
   property (`IsPseudoQuasiMetric whiteNoiseCanonicalDist 1`), and the uniform $\ell_\infty$
   Lipschitz estimate $d(z, w) \le 3\sqrt{2\pi^3} L \max\{|u_1 - u_2|, |v_1 - v_2|\}$ on
   $\mathbb{B}_L$ for $L \ge \pi$.
3. **Internal Covering Number, Grid Covering, and Dudley Entropy Integral (`gaborCoveringNumber`,
   `gaborCoveringBound`, `hasExternalQuasiCover_gaborBox`, `gaborCoveringNumber_gaborBox_le`,
   `dudleyIntegral_coveringNumber_gaborBox_lt_fourteen_mul_sqrt_log`)**:
   defines the internal covering number $N(T, d, \varepsilon)$ (Definition 4), constructs explicit
   grid covers of $\mathbb{B}_L$, and proves the improper metric entropy integral bound
   $\int_0^{\infty} \sqrt{\log N(\mathbb{B}_L, d, \varepsilon)}\,d\varepsilon < 14\sqrt{\log L}$
   via Gordon's Mills' ratio inequality.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Real ENNReal NNReal ComplexConjugate SchwartzMap

namespace Papers.arxiv_2105_02471

/-! ### 1. The Time-Frequency Box $\mathbb{B}_L$ and Supremum Observables -/

/-- The time-frequency $L_\infty$ box
$\mathbb{B}_L = \{u + i v \in \mathbb{C} : \max\{|u|, |v|\} \le L\}$. -/
def gaborBox (L : ℝ) : Set ℂ :=
  {z : ℂ | max |z.re| |z.im| ≤ L}

/-- Unfolding lemma for `gaborBox`. -/
theorem gaborBox_def (L : ℝ) :
    gaborBox L = {z : ℂ | max |z.re| |z.im| ≤ L} :=
  rfl

/-- Membership characterization for `gaborBox L`. -/
@[simp, grind =]
theorem mem_gaborBox {L : ℝ} {z : ℂ} :
    z ∈ gaborBox L ↔ max |z.re| |z.im| ≤ L :=
  Iff.rfl

/-- `0` belongs to `gaborBox L` whenever `0 ≤ L`. -/
theorem zero_mem_gaborBox {L : ℝ} (hL : 0 ≤ L) : (0 : ℂ) ∈ gaborBox L := by
  simp [hL]

/-- `gaborBox L` is nonempty whenever `0 ≤ L`. -/
theorem gaborBox_nonempty {L : ℝ} (hL : 0 ≤ L) : (gaborBox L).Nonempty :=
  ⟨0, zero_mem_gaborBox hL⟩

/-- `gaborBox L` is compact in `ℂ` for every `L : ℝ`. -/
theorem isCompact_gaborBox (L : ℝ) : IsCompact (gaborBox L) := by
  have heq : gaborBox L =
      Complex.equivRealProdCLM ⁻¹' (Set.Icc (-L) L ×ˢ Set.Icc (-L) L) := by
    ext z
    simp only [mem_gaborBox, max_le_iff, abs_le, mem_preimage, Complex.equivRealProdCLM_apply,
      mem_prod, mem_Icc]
  rw [heq]
  exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
    (isCompact_Icc.prod isCompact_Icc)

/-- `gaborBox L` is separable as a subspace of `ℂ`. -/
instance instSeparableSpaceGaborBox (L : ℝ) : TopologicalSpace.SeparableSpace (gaborBox L) :=
  inferInstance

/-- Boundedness of `{‖whiteNoiseGabor ξ z‖ | z ∈ gaborBox L}` for every `ξ ∈ 𝓢'(ℝ, ℂ)`. -/
theorem bddAbove_image_norm_whiteNoiseGabor (ξ : 𝓢'(ℝ, ℂ)) (L : ℝ) :
    BddAbove ((fun z : ℂ ↦ ‖whiteNoiseGabor ξ z‖) '' gaborBox L) :=
  ((isCompact_gaborBox L).image (continuous_whiteNoiseGabor ξ).norm).bddAbove

/-- Boundedness of `{(whiteNoiseGabor ξ z).re | z ∈ gaborBox L}` for every `ξ ∈ 𝓢'(ℝ, ℂ)`. -/
theorem bddAbove_image_re_whiteNoiseGabor (ξ : 𝓢'(ℝ, ℂ)) (L : ℝ) :
    BddAbove ((fun z : ℂ ↦ (whiteNoiseGabor ξ z).re) '' gaborBox L) :=
  ((isCompact_gaborBox L).image
    (Complex.continuous_re.comp (continuous_whiteNoiseGabor ξ))).bddAbove

/-- Boundedness of `{(whiteNoiseGabor ξ z).im | z ∈ gaborBox L}` for every `ξ ∈ 𝓢'(ℝ, ℂ)`. -/
theorem bddAbove_image_im_whiteNoiseGabor (ξ : 𝓢'(ℝ, ℂ)) (L : ℝ) :
    BddAbove ((fun z : ℂ ↦ (whiteNoiseGabor ξ z).im) '' gaborBox L) :=
  ((isCompact_gaborBox L).image
    (Complex.continuous_im.comp (continuous_whiteNoiseGabor ξ))).bddAbove

/-- Supremum `sup_{z ∈ 𝔹_L} |ℱ[ξ](z)|` of the random Gabor field on `gaborBox L`. -/
def whiteNoiseGaborSup (L : ℝ) (ξ : 𝓢'(ℝ, ℂ)) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖whiteNoiseGabor ξ z‖) '' gaborBox L)

/-- Unfolding lemma for `whiteNoiseGaborSup`. -/
theorem whiteNoiseGaborSup_def (L : ℝ) (ξ : 𝓢'(ℝ, ℂ)) :
    whiteNoiseGaborSup L ξ =
      sSup ((fun z : ℂ ↦ ‖whiteNoiseGabor ξ z‖) '' gaborBox L) :=
  rfl

/-- Supremum `sup_{z ∈ 𝔹_L} ℱ_R[ξ](z)` of the real part of the random Gabor field on
`gaborBox L`. -/
def whiteNoiseGaborReSup (L : ℝ) (ξ : 𝓢'(ℝ, ℂ)) : ℝ :=
  sSup ((fun z : ℂ ↦ (whiteNoiseGabor ξ z).re) '' gaborBox L)

/-- Unfolding lemma for `whiteNoiseGaborReSup`. -/
theorem whiteNoiseGaborReSup_def (L : ℝ) (ξ : 𝓢'(ℝ, ℂ)) :
    whiteNoiseGaborReSup L ξ =
      sSup ((fun z : ℂ ↦ (whiteNoiseGabor ξ z).re) '' gaborBox L) :=
  rfl

/-- Supremum `sup_{z ∈ 𝔹_L} ℱ_I[ξ](z)` of the imaginary part of the random Gabor field on
`gaborBox L`. -/
def whiteNoiseGaborImSup (L : ℝ) (ξ : 𝓢'(ℝ, ℂ)) : ℝ :=
  sSup ((fun z : ℂ ↦ (whiteNoiseGabor ξ z).im) '' gaborBox L)

/-- Unfolding lemma for `whiteNoiseGaborImSup`. -/
theorem whiteNoiseGaborImSup_def (L : ℝ) (ξ : 𝓢'(ℝ, ℂ)) :
    whiteNoiseGaborImSup L ξ =
      sSup ((fun z : ℂ ↦ (whiteNoiseGabor ξ z).im) '' gaborBox L) :=
  rfl

/-- Pointwise bound `‖whiteNoiseGabor ξ z‖ ≤ whiteNoiseGaborSup L ξ` for `z ∈ gaborBox L`. -/
theorem norm_whiteNoiseGabor_le_sup {L : ℝ} {z : ℂ} (hz : z ∈ gaborBox L) (ξ : 𝓢'(ℝ, ℂ)) :
    ‖whiteNoiseGabor ξ z‖ ≤ whiteNoiseGaborSup L ξ :=
  le_csSup (bddAbove_image_norm_whiteNoiseGabor ξ L) ⟨z, hz, rfl⟩

/-- Pointwise bound `(whiteNoiseGabor ξ z).re ≤ whiteNoiseGaborReSup L ξ` for `z ∈ gaborBox L`. -/
theorem re_whiteNoiseGabor_le_sup {L : ℝ} {z : ℂ} (hz : z ∈ gaborBox L) (ξ : 𝓢'(ℝ, ℂ)) :
    (whiteNoiseGabor ξ z).re ≤ whiteNoiseGaborReSup L ξ :=
  le_csSup (bddAbove_image_re_whiteNoiseGabor ξ L) ⟨z, hz, rfl⟩

/-- Pointwise bound `(whiteNoiseGabor ξ z).im ≤ whiteNoiseGaborImSup L ξ` for `z ∈ gaborBox L`. -/
theorem im_whiteNoiseGabor_le_sup {L : ℝ} {z : ℂ} (hz : z ∈ gaborBox L) (ξ : 𝓢'(ℝ, ℂ)) :
    (whiteNoiseGabor ξ z).im ≤ whiteNoiseGaborImSup L ξ :=
  le_csSup (bddAbove_image_im_whiteNoiseGabor ξ L) ⟨z, hz, rfl⟩

/-- `whiteNoiseGaborSup L ξ` is nonnegative for `0 ≤ L`. -/
theorem whiteNoiseGaborSup_nonneg {L : ℝ} (hL : 0 ≤ L) (ξ : 𝓢'(ℝ, ℂ)) :
    0 ≤ whiteNoiseGaborSup L ξ :=
  (norm_nonneg _).trans (norm_whiteNoiseGabor_le_sup (zero_mem_gaborBox hL) ξ)

/-- `whiteNoiseGabor (-ξ) z = -whiteNoiseGabor ξ z`. -/
theorem whiteNoiseGabor_neg (ξ : 𝓢'(ℝ, ℂ)) (z : ℂ) :
    whiteNoiseGabor (-ξ) z = -whiteNoiseGabor ξ z := by
  rw [whiteNoiseGabor_def, whiteNoiseGabor_def, whiteNoiseEntireSeries_def,
    whiteNoiseEntireSeries_def]
  simp_rw [whiteNoiseEntireTerm_def]
  have hterm : ∀ k : ℕ, (-ξ) (paperHermiteSchwartz k) *
      (((Real.pi ^ ((k : ℝ) / 2) : ℝ) : ℂ) * z ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) =
      -(ξ (paperHermiteSchwartz k) *
        (((Real.pi ^ ((k : ℝ) / 2) : ℝ) : ℂ) * z ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))) :=
    fun k ↦ by simp
  simp_rw [hterm, tsum_neg, mul_neg]

/-- Upper bound on `whiteNoiseGaborSup L ξ` in terms of real and imaginary suprema of `±ξ`. -/
theorem whiteNoiseGaborSup_le_sqrt_two_mul_max {L : ℝ} (hL : 0 ≤ L) (ξ : 𝓢'(ℝ, ℂ)) :
    whiteNoiseGaborSup L ξ ≤
      Real.sqrt 2 *
        max (max (whiteNoiseGaborReSup L ξ) (whiteNoiseGaborReSup L (-ξ)))
            (max (whiteNoiseGaborImSup L ξ) (whiteNoiseGaborImSup L (-ξ))) := by
  let M : ℝ :=
    max (max (whiteNoiseGaborReSup L ξ) (whiteNoiseGaborReSup L (-ξ)))
        (max (whiteNoiseGaborImSup L ξ) (whiteNoiseGaborImSup L (-ξ)))
  have hM_nn : 0 ≤ M := by
    have h0 : (0 : ℝ) ≤ max (whiteNoiseGaborReSup L ξ) (whiteNoiseGaborReSup L (-ξ)) := by
      have hre0 : (whiteNoiseGabor ξ 0).re + (whiteNoiseGabor (-ξ) 0).re = 0 := by
        rw [whiteNoiseGabor_neg, Complex.neg_re, add_neg_cancel]
      have h1 := re_whiteNoiseGabor_le_sup (zero_mem_gaborBox hL) ξ
      have h2 := re_whiteNoiseGabor_le_sup (zero_mem_gaborBox hL) (-ξ)
      linarith [le_max_left (whiteNoiseGaborReSup L ξ) (whiteNoiseGaborReSup L (-ξ)),
        le_max_right (whiteNoiseGaborReSup L ξ) (whiteNoiseGaborReSup L (-ξ))]
    exact h0.trans (le_max_left _ _)
  refine csSup_le ⟨‖whiteNoiseGabor ξ 0‖, 0, zero_mem_gaborBox hL, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  have hre_abs : |(whiteNoiseGabor ξ z).re| ≤ M := by
    rw [abs_le]
    refine ⟨?_, (re_whiteNoiseGabor_le_sup hz ξ).trans ((le_max_left _ _).trans (le_max_left _ _))⟩
    have hneg := re_whiteNoiseGabor_le_sup hz (-ξ)
    rw [whiteNoiseGabor_neg, Complex.neg_re] at hneg
    linarith [le_max_right (whiteNoiseGaborReSup L ξ) (whiteNoiseGaborReSup L (-ξ)),
      le_max_left (max (whiteNoiseGaborReSup L ξ) (whiteNoiseGaborReSup L (-ξ)))
        (max (whiteNoiseGaborImSup L ξ) (whiteNoiseGaborImSup L (-ξ)))]
  have him_abs : |(whiteNoiseGabor ξ z).im| ≤ M := by
    rw [abs_le]
    refine ⟨?_, (im_whiteNoiseGabor_le_sup hz ξ).trans ((le_max_left _ _).trans (le_max_right _ _))⟩
    have hneg := im_whiteNoiseGabor_le_sup hz (-ξ)
    rw [whiteNoiseGabor_neg, Complex.neg_im] at hneg
    linarith [le_max_right (whiteNoiseGaborImSup L ξ) (whiteNoiseGaborImSup L (-ξ)),
      le_max_right (max (whiteNoiseGaborReSup L ξ) (whiteNoiseGaborReSup L (-ξ)))
        (max (whiteNoiseGaborImSup L ξ) (whiteNoiseGaborImSup L (-ξ)))]
  have hsq : ‖whiteNoiseGabor ξ z‖ ^ 2 ≤ (Real.sqrt 2 * M) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, mul_pow, Real.sq_sqrt zero_le_two]
    have h1 : (whiteNoiseGabor ξ z).re ^ 2 ≤ M ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg hM_nn])
    have h2 : (whiteNoiseGabor ξ z).im ^ 2 ≤ M ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg hM_nn])
    linarith
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-! ### 2. Canonical Metric Properties and Global Lipschitz Bound on $\mathbb{B}_L$ -/

/-- Global diameter bound `whiteNoiseCanonicalDist z w ≤ 2 * √π` for all `z, w ∈ ℂ`. -/
theorem whiteNoiseCanonicalDist_le_two_mul_sqrt_pi (z w : ℂ) :
    whiteNoiseCanonicalDist z w ≤ 2 * Real.sqrt Real.pi := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have hw : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
  have hsq := whiteNoiseCanonicalDist_sq_eq z.re z.im w.re w.im
  dsimp only at hsq
  rw [← hz, ← hw] at hsq
  have hcos : -1 ≤ Real.cos (Real.pi * (z.re + w.re) * (z.im - w.im)) := Real.neg_one_le_cos _
  have hexp_nn : 0 ≤ Real.exp (-Real.pi / 2 * ‖z - w‖ ^ 2) := Real.exp_nonneg _
  have hexp_le : Real.exp (-Real.pi / 2 * ‖z - w‖ ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [Real.pi_pos, sq_nonneg ‖z - w‖]
  have hprod : -1 ≤ Real.cos (Real.pi * (z.re + w.re) * (z.im - w.im)) *
      Real.exp (-Real.pi / 2 * ‖z - w‖ ^ 2) := by
    nlinarith
  have hdsq : whiteNoiseCanonicalDist z w ^ 2 ≤ (2 * Real.sqrt Real.pi) ^ 2 := by
    rw [hsq, mul_pow, Real.sq_sqrt Real.pi_pos.le]
    nlinarith [Real.pi_pos]
  exact (abs_le_of_sq_le_sq' hdsq (by positivity)).2

/-- `whiteNoiseCanonicalDist z z = 0`. -/
@[simp]
theorem whiteNoiseCanonicalDist_self (z : ℂ) : whiteNoiseCanonicalDist z z = 0 := by
  rw [whiteNoiseCanonicalDist_def]
  simp

/-- Symmetry of `whiteNoiseCanonicalDist`. -/
theorem whiteNoiseCanonicalDist_symm (z w : ℂ) :
    whiteNoiseCanonicalDist z w = whiteNoiseCanonicalDist w z := by
  rw [whiteNoiseCanonicalDist_def, whiteNoiseCanonicalDist_def]
  congr 1
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [norm_sub_rev]

/-- `whiteNoiseCanonicalDist` satisfies the triangle inequality via `L²(μ₁)` Minkowski. -/
theorem whiteNoiseCanonicalDist_triangle (z₁ z₂ z₃ : ℂ) :
    whiteNoiseCanonicalDist z₁ z₃ ≤
      whiteNoiseCanonicalDist z₁ z₂ + whiteNoiseCanonicalDist z₂ z₃ := by
  let X₁ : Lp ℂ 2 whiteNoiseMeasure :=
    (memLp_two_whiteNoiseGabor z₁).toLp (fun ξ ↦ whiteNoiseGabor ξ z₁)
  let X₂ : Lp ℂ 2 whiteNoiseMeasure :=
    (memLp_two_whiteNoiseGabor z₂).toLp (fun ξ ↦ whiteNoiseGabor ξ z₂)
  let X₃ : Lp ℂ 2 whiteNoiseMeasure :=
    (memLp_two_whiteNoiseGabor z₃).toLp (fun ξ ↦ whiteNoiseGabor ξ z₃)
  have hnorm : ∀ a b : ℂ,
      ‖(memLp_two_whiteNoiseGabor a).toLp (fun ξ ↦ whiteNoiseGabor ξ a) -
        (memLp_two_whiteNoiseGabor b).toLp (fun ξ ↦ whiteNoiseGabor ξ b)‖ =
      whiteNoiseCanonicalDist a b := by
    intro a b
    have hsub : (memLp_two_whiteNoiseGabor a).toLp (fun ξ ↦ whiteNoiseGabor ξ a) -
        (memLp_two_whiteNoiseGabor b).toLp (fun ξ ↦ whiteNoiseGabor ξ b) =
        ((memLp_two_whiteNoiseGabor a).sub (memLp_two_whiteNoiseGabor b)).toLp _ := by
      ext1
      filter_upwards [Lp.coeFn_sub
          ((memLp_two_whiteNoiseGabor a).toLp (fun ξ ↦ whiteNoiseGabor ξ a))
          ((memLp_two_whiteNoiseGabor b).toLp (fun ξ ↦ whiteNoiseGabor ξ b)),
        (memLp_two_whiteNoiseGabor a).coeFn_toLp,
        (memLp_two_whiteNoiseGabor b).coeFn_toLp,
        ((memLp_two_whiteNoiseGabor a).sub (memLp_two_whiteNoiseGabor b)).coeFn_toLp]
        with ξ h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply]
    have hnorm_sub :
        ‖((memLp_two_whiteNoiseGabor a).sub (memLp_two_whiteNoiseGabor b)).toLp _‖ =
        whiteNoiseCanonicalDist a b := by
      rw [Lp.norm_toLp _ ((memLp_two_whiteNoiseGabor a).sub (memLp_two_whiteNoiseGabor b)),
        whiteNoiseCanonicalDist_def]
      have hint_sq : Integrable
          (fun ξ : 𝓢'(ℝ, ℂ) ↦ ‖whiteNoiseGabor ξ a - whiteNoiseGabor ξ b‖ ^ 2)
          whiteNoiseMeasure := by
        simpa using ((memLp_two_whiteNoiseGabor a).sub
          (memLp_two_whiteNoiseGabor b)).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
      have hsq_eq : (eLpNorm ((fun ξ : 𝓢'(ℝ, ℂ) ↦ whiteNoiseGabor ξ a) -
          fun ξ ↦ whiteNoiseGabor ξ b) 2 whiteNoiseMeasure).toReal ^ 2 =
          ∫ ξ : 𝓢'(ℝ, ℂ), ‖whiteNoiseGabor ξ a - whiteNoiseGabor ξ b‖ ^ 2 ∂whiteNoiseMeasure := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          ((memLp_two_whiteNoiseGabor a).sub (memLp_two_whiteNoiseGabor b)).aestronglyMeasurable]
        simp only [ENNReal.toReal_ofNat, one_div, Pi.sub_apply]
        rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat,
          ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one,
          integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
            hint_sq.aestronglyMeasurable]
        congr 1
        refine lintegral_congr fun ξ ↦ ?_
        rw [← ofReal_norm,
          show ENNReal.ofReal ‖whiteNoiseGabor ξ a - whiteNoiseGabor ξ b‖ ^ (2 : ℝ) =
            ENNReal.ofReal ‖whiteNoiseGabor ξ a - whiteNoiseGabor ξ b‖ ^ (2 : ℕ) from
              ENNReal.rpow_natCast _ 2,
          ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [← hsq_eq, Real.sqrt_sq ENNReal.toReal_nonneg]
    rw [hsub, hnorm_sub]
  rw [← hnorm z₁ z₃, ← hnorm z₁ z₂, ← hnorm z₂ z₃]
  exact norm_sub_le_norm_sub_add_norm_sub X₁ X₂ X₃

/-- `whiteNoiseCanonicalDist` is a `1`-pseudometric (`IsPseudoQuasiMetric`). -/
theorem isPseudoQuasiMetric_whiteNoiseCanonicalDist :
    ProbabilityTheory.IsPseudoQuasiMetric whiteNoiseCanonicalDist 1 where
  one_le := le_rfl
  nonneg := whiteNoiseCanonicalDist_nonneg
  self := whiteNoiseCanonicalDist_self
  symm := whiteNoiseCanonicalDist_symm
  triangle z₁ z₂ z₃ := by
    simpa only [one_mul] using whiteNoiseCanonicalDist_triangle z₁ z₂ z₃

private lemma eight_pi_cube_add_pi_sq_le {L : ℝ} (hL : Real.pi ≤ L) :
    8 * Real.pi ^ 3 * L ^ 2 + Real.pi ^ 2 ≤ 9 * Real.pi ^ 3 * L ^ 2 := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hL2 : (9 : ℝ) ≤ L ^ 2 := by nlinarith
  have h1 : (1 : ℝ) ≤ Real.pi * L ^ 2 := by nlinarith
  have h2 : Real.pi ^ 2 * 1 ≤ Real.pi ^ 2 * (Real.pi * L ^ 2) :=
    mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  linarith

/-- Global $\ell_\infty$ Lipschitz bound on `gaborBox L` for `L ≥ π`:
`whiteNoiseCanonicalDist z w ≤ 3 * √(2 * π^3) * L * max |z.re - w.re| |z.im - w.im|`. -/
theorem whiteNoiseCanonicalDist_le_linfty_of_mem_gaborBox {L : ℝ} (hL : Real.pi ≤ L)
    {z w : ℂ} (hz : z ∈ gaborBox L) (hw : w ∈ gaborBox L) :
    whiteNoiseCanonicalDist z w ≤
      3 * Real.sqrt (2 * Real.pi ^ 3) * L * max |z.re - w.re| |z.im - w.im| := by
  let Δ : ℝ := max |z.re - w.re| |z.im - w.im|
  let C : ℝ := 3 * Real.sqrt (2 * Real.pi ^ 3) * L
  have hL_pos : 0 < L := lt_of_lt_of_le Real.pi_pos hL
  have hC_pos : 0 < C := by positivity
  have hΔ_nn : 0 ≤ Δ := le_trans (abs_nonneg _) (le_max_left _ _)
  by_cases hbig : 2 * Real.sqrt Real.pi ≤ C * Δ
  · exact (whiteNoiseCanonicalDist_le_two_mul_sqrt_pi z w).trans hbig
  · push Not at hbig
    have hz_re : |z.re| ≤ L := (le_max_left _ _).trans (mem_gaborBox.mp hz)
    have hw_re : |w.re| ≤ L := (le_max_left _ _).trans (mem_gaborBox.mp hw)
    have hdu : |z.re - w.re| ≤ Δ := le_max_left _ _
    have hdv : |z.im - w.im| ≤ Δ := le_max_right _ _
    have hsum_u : |z.re + w.re| ≤ 2 * L := by
      calc |z.re + w.re| ≤ |z.re| + |w.re| := abs_add_le _ _
        _ ≤ L + L := add_le_add hz_re hw_re
        _ = 2 * L := by ring
    let θ : ℝ := Real.pi * (z.re + w.re) * (z.im - w.im)
    have hθ_abs : |θ| ≤ 2 * Real.pi * L * Δ := by
      dsimp only [θ]
      rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
      calc Real.pi * |z.re + w.re| * |z.im - w.im|
          ≤ Real.pi * (2 * L) * Δ := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hsum_u Real.pi_pos.le) hdv
              (abs_nonneg _) (by positivity)
        _ = 2 * Real.pi * L * Δ := by ring
    have hθ_lt_one : |θ| < 1 := by
      have hC_sq : C ^ 2 = 18 * Real.pi ^ 3 * L ^ 2 := by
        dsimp only [C]
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        ring
      have hθ_sq_le : θ ^ 2 ≤ 4 * Real.pi ^ 2 * L ^ 2 * Δ ^ 2 := by
        calc θ ^ 2 = |θ| ^ 2 := (sq_abs θ).symm
          _ ≤ (2 * Real.pi * L * Δ) ^ 2 := pow_le_pow_left₀ (abs_nonneg θ) hθ_abs 2
          _ = 4 * Real.pi ^ 2 * L ^ 2 * Δ ^ 2 := by ring
      have hCD_sq4 : (C * Δ) ^ 2 < 4 * Real.pi := by
        have h1 : (C * Δ) ^ 2 < (2 * Real.sqrt Real.pi) ^ 2 :=
          sq_lt_sq.mpr (by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
            exact hbig)
        have h2 : (2 * Real.sqrt Real.pi) ^ 2 = 4 * Real.pi := by
          rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]
          ring
        linarith
      have h8pi : 9 * Real.pi * θ ^ 2 < 8 * Real.pi := by
        calc 9 * Real.pi * θ ^ 2
            ≤ 9 * Real.pi * (4 * Real.pi ^ 2 * L ^ 2 * Δ ^ 2) :=
              mul_le_mul_of_nonneg_left hθ_sq_le (by positivity)
          _ = 2 * (C ^ 2 * Δ ^ 2) := by rw [hC_sq]; ring
          _ = 2 * (C * Δ) ^ 2 := by ring
          _ < 2 * (4 * Real.pi) := mul_lt_mul_of_pos_left hCD_sq4 (by norm_num)
          _ = 8 * Real.pi := by ring
      have hθ_sq1 : θ ^ 2 < 1 := by
        have h9 : 9 * Real.pi * θ ^ 2 < 9 * Real.pi * 1 := by linarith [Real.pi_pos]
        exact lt_of_mul_lt_mul_left h9 (by positivity)
      have habs_sq1 : |θ| ^ 2 < 1 ^ 2 := by simpa [sq_abs] using hθ_sq1
      exact (abs_lt_of_sq_lt_sq' habs_sq1 zero_le_one).2
    have hcos_lb : 1 - θ ^ 2 ≤ Real.cos θ := by
      have hcos_ge := Real.one_sub_sq_div_two_le_cos (x := θ)
      nlinarith [sq_nonneg θ]
    have hcos_pos : 0 < 1 - θ ^ 2 := by
      have hsq1 : θ ^ 2 < 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg θ]
      linarith
    have hexp_lb : 1 - Real.pi / 2 * ‖z - w‖ ^ 2 ≤ Real.exp (-Real.pi / 2 * ‖z - w‖ ^ 2) := by
      have h1 := Real.one_sub_le_exp_neg (Real.pi / 2 * ‖z - w‖ ^ 2)
      convert h1 using 2
      ring
    have hexp_nn : 0 ≤ Real.exp (-Real.pi / 2 * ‖z - w‖ ^ 2) := Real.exp_nonneg _
    have hz_eq : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
    have hw_eq : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
    have hdsq := whiteNoiseCanonicalDist_sq_eq z.re z.im w.re w.im
    dsimp only at hdsq
    rw [← hz_eq, ← hw_eq] at hdsq
    have hprod_lb : (1 - θ ^ 2) * (1 - Real.pi / 2 * ‖z - w‖ ^ 2) ≤
        Real.cos θ * Real.exp (-Real.pi / 2 * ‖z - w‖ ^ 2) := by
      by_cases h1m : 0 ≤ 1 - Real.pi / 2 * ‖z - w‖ ^ 2
      · exact mul_le_mul hcos_lb hexp_lb h1m (hcos_pos.le.trans hcos_lb)
      · push Not at h1m
        exact (mul_nonpos_of_nonneg_of_nonpos hcos_pos.le h1m.le).trans
          (mul_nonneg (hcos_pos.le.trans hcos_lb) hexp_nn)
    have hzw_sq : ‖z - w‖ ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    have hzw_le : ‖z - w‖ ^ 2 ≤ 2 * Δ ^ 2 := by
      rw [hzw_sq]
      have h1 : (z.re - w.re) ^ 2 ≤ Δ ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hΔ_nn])
      have h2 : (z.im - w.im) ^ 2 ≤ Δ ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hΔ_nn])
      linarith
    have hθ_sq : θ ^ 2 ≤ 4 * Real.pi ^ 2 * L ^ 2 * (z.im - w.im) ^ 2 := by
      have h1 : θ ^ 2 = Real.pi ^ 2 * (z.re + w.re) ^ 2 * (z.im - w.im) ^ 2 := by
        dsimp only [θ]; ring
      rw [h1]
      have h2 : (z.re + w.re) ^ 2 ≤ (2 * L) ^ 2 := by
        refine sq_le_sq.mpr ?_
        rw [abs_of_nonneg (by positivity : 0 ≤ 2 * L)]
        exact hsum_u
      have h3 : Real.pi ^ 2 * (z.re + w.re) ^ 2 ≤ 4 * Real.pi ^ 2 * L ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    have hdsq_le : whiteNoiseCanonicalDist z w ^ 2 ≤ (C * Δ) ^ 2 := by
      rw [hdsq]
      have hstep1 : 1 - Real.cos θ * Real.exp (-Real.pi / 2 * ‖z - w‖ ^ 2) ≤
          θ ^ 2 + Real.pi / 2 * ‖z - w‖ ^ 2 := by
        have hmul_expand : (1 - θ ^ 2) * (1 - Real.pi / 2 * ‖z - w‖ ^ 2) =
            1 - θ ^ 2 - Real.pi / 2 * ‖z - w‖ ^ 2 + θ ^ 2 * (Real.pi / 2 * ‖z - w‖ ^ 2) := by
          ring
        have hnonneg : 0 ≤ θ ^ 2 * (Real.pi / 2 * ‖z - w‖ ^ 2) := by positivity
        linarith [hprod_lb, hmul_expand, hnonneg]
      have hstep2 : 2 * Real.pi * (θ ^ 2 + Real.pi / 2 * ‖z - w‖ ^ 2) ≤
          (8 * Real.pi ^ 3 * L ^ 2 + Real.pi ^ 2) * ‖z - w‖ ^ 2 := by
        have hdv2 : (z.im - w.im) ^ 2 ≤ ‖z - w‖ ^ 2 := by linarith [sq_nonneg (z.re - w.re)]
        have hθ_zw : θ ^ 2 ≤ 4 * Real.pi ^ 2 * L ^ 2 * ‖z - w‖ ^ 2 :=
          hθ_sq.trans (mul_le_mul_of_nonneg_left hdv2 (by positivity))
        calc 2 * Real.pi * (θ ^ 2 + Real.pi / 2 * ‖z - w‖ ^ 2)
            ≤ 2 * Real.pi * (4 * Real.pi ^ 2 * L ^ 2 * ‖z - w‖ ^ 2 +
                Real.pi / 2 * ‖z - w‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (add_le_add hθ_zw le_rfl) (by positivity)
          _ = (8 * Real.pi ^ 3 * L ^ 2 + Real.pi ^ 2) * ‖z - w‖ ^ 2 := by ring
      have hstep3 : 8 * Real.pi ^ 3 * L ^ 2 + Real.pi ^ 2 ≤ 9 * Real.pi ^ 3 * L ^ 2 :=
        eight_pi_cube_add_pi_sq_le hL
      have hC_sq : (C * Δ) ^ 2 = 9 * Real.pi ^ 3 * L ^ 2 * (2 * Δ ^ 2) := by
        dsimp only [C]
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        ring
      rw [hC_sq]
      calc 2 * Real.pi * (1 - Real.cos θ * Real.exp (-Real.pi / 2 * ‖z - w‖ ^ 2))
          ≤ 2 * Real.pi * (θ ^ 2 + Real.pi / 2 * ‖z - w‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hstep1 (by positivity)
        _ ≤ (8 * Real.pi ^ 3 * L ^ 2 + Real.pi ^ 2) * ‖z - w‖ ^ 2 := hstep2
        _ ≤ (9 * Real.pi ^ 3 * L ^ 2) * (2 * Δ ^ 2) :=
            mul_le_mul hstep3 hzw_le (sq_nonneg _) (by positivity)
    exact (abs_le_of_sq_le_sq' hdsq_le (by positivity)).2

/-! ### 3. Uniform Grid Covers, Metric Entropy Integral, and $\gamma_2$ Bound -/

private def gridCoord1D (L : ℝ) (M : ℕ) (i : Fin M) : ℝ :=
  -L + (2 * (i : ℝ) + 1) * L / (M : ℝ)

private lemma exists_gridCoord1D_near {L : ℝ} (hL : 0 ≤ L) {M : ℕ} (hM : 1 ≤ M)
    {x : ℝ} (hx : |x| ≤ L) :
    ∃ i : Fin M, |x - gridCoord1D L M i| ≤ L / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · have hx0 : x = 0 := abs_nonpos_iff.mp hx
    refine ⟨⟨0, by omega⟩, ?_⟩
    simp [hx0, gridCoord1D]
  · have hx_bounds : -L ≤ x ∧ x ≤ L := abs_le.mp hx
    let t : ℝ := (x + L) * (M : ℝ) / (2 * L)
    have ht_nn : 0 ≤ t := by
      dsimp only [t]
      have hnum : 0 ≤ (x + L) * (M : ℝ) := mul_nonneg (by linarith) hM_pos.le
      exact div_nonneg hnum (by positivity)
    have ht_le : t ≤ (M : ℝ) := by
      dsimp only [t]
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    let j : ℕ := min (M - 1) (Nat.floor t)
    have hj_lt : j < M := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (by omega)
    refine ⟨⟨j, hj_lt⟩, ?_⟩
    by_cases htop : M - 1 ≤ Nat.floor t
    · have hj_eq : j = M - 1 := Nat.min_eq_left htop
      have hM_sub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
        rw [Nat.cast_sub hM, Nat.cast_one]
      have ht_ge : (M : ℝ) - 1 ≤ t := by
        rw [← hM_sub]
        exact (Nat.cast_le.mpr htop).trans (Nat.floor_le ht_nn)
      have hx_ge : L - 2 * L / (M : ℝ) ≤ x := by
        dsimp only [t] at ht_ge
        rw [le_div_iff₀ (by positivity)] at ht_ge
        have h1 : (x + L) * (M : ℝ) = x * (M : ℝ) + L * (M : ℝ) := by ring
        have h2 : ((M : ℝ) - 1) * (2 * L) = 2 * L * (M : ℝ) - 2 * L := by ring
        have h3 : L * (M : ℝ) - 2 * L ≤ x * (M : ℝ) := by linarith
        calc L - 2 * L / (M : ℝ) = (L * (M : ℝ) - 2 * L) / (M : ℝ) := by
              field_simp [hM_pos.ne']
          _ ≤ x * (M : ℝ) / (M : ℝ) := div_le_div_of_nonneg_right h3 hM_pos.le
          _ = x := mul_div_cancel_right₀ x hM_pos.ne'
      have hgrid_eq : gridCoord1D L M ⟨j, hj_lt⟩ = L - L / (M : ℝ) := by
        dsimp only [gridCoord1D]
        rw [hj_eq, hM_sub]
        field_simp [hM_pos.ne']
        ring
      rw [hgrid_eq, abs_le]
      constructor
      · have hneg : -L / (M : ℝ) = -(L / (M : ℝ)) := neg_div _ _
        have hstep : L - 2 * L / (M : ℝ) = L - L / (M : ℝ) - L / (M : ℝ) := by ring
        linarith [show (0 : ℝ) < L / (M : ℝ) by positivity]
      · linarith [show (0 : ℝ) < L / (M : ℝ) by positivity]
    · push Not at htop
      have hj_eq : j = Nat.floor t := Nat.min_eq_right htop.le
      have hj_le_t : (j : ℝ) ≤ t := hj_eq ▸ Nat.floor_le ht_nn
      have ht_lt_j1 : t < (j : ℝ) + 1 := hj_eq ▸ Nat.lt_floor_add_one t
      have hx_lo : -L + 2 * (j : ℝ) * L / (M : ℝ) ≤ x := by
        dsimp only [t] at hj_le_t
        rw [le_div_iff₀ (by positivity)] at hj_le_t
        have h1 : 2 * (j : ℝ) * L - L * (M : ℝ) ≤ x * (M : ℝ) := by linarith
        calc -L + 2 * (j : ℝ) * L / (M : ℝ)
            = (2 * (j : ℝ) * L - L * (M : ℝ)) / (M : ℝ) := by field_simp [hM_pos.ne']; ring
          _ ≤ x * (M : ℝ) / (M : ℝ) := div_le_div_of_nonneg_right h1 hM_pos.le
          _ = x := mul_div_cancel_right₀ x hM_pos.ne'
      have hx_hi : x ≤ -L + 2 * ((j : ℝ) + 1) * L / (M : ℝ) := by
        dsimp only [t] at ht_lt_j1
        rw [div_lt_iff₀ (by positivity)] at ht_lt_j1
        have h1 : x * (M : ℝ) ≤ 2 * ((j : ℝ) + 1) * L - L * (M : ℝ) := by linarith
        calc x = x * (M : ℝ) / (M : ℝ) := (mul_div_cancel_right₀ x hM_pos.ne').symm
          _ ≤ (2 * ((j : ℝ) + 1) * L - L * (M : ℝ)) / (M : ℝ) :=
              div_le_div_of_nonneg_right h1 hM_pos.le
          _ = -L + 2 * ((j : ℝ) + 1) * L / (M : ℝ) := by field_simp [hM_pos.ne']; ring
      have hgrid_eq : gridCoord1D L M ⟨j, hj_lt⟩ =
          -L + 2 * (j : ℝ) * L / (M : ℝ) + L / (M : ℝ) := by
        dsimp only [gridCoord1D]
        field_simp [hM_pos.ne']
        ring
      rw [hgrid_eq, abs_le]
      constructor
      · linarith
      · have hstep : -L + 2 * ((j : ℝ) + 1) * L / (M : ℝ) =
            -L + 2 * (j : ℝ) * L / (M : ℝ) + 2 * (L / (M : ℝ)) := by
          field_simp [hM_pos.ne']
          ring
        linarith

/-- Uniform `M × M` grid covering of `gaborBox L` in `whiteNoiseCanonicalDist` for `L ≥ π`. -/
theorem hasExternalQuasiCover_gaborBox_grid {L : ℝ} (hL : Real.pi ≤ L) {M : ℕ} (hM : 1 ≤ M) :
    ProbabilityTheory.HasExternalQuasiCover (gaborBox L) whiteNoiseCanonicalDist (M ^ 2)
      (3 * Real.sqrt (2 * Real.pi ^ 3) * L ^ 2 / (M : ℝ)) := by
  classical
  have hL_nn : 0 ≤ L := Real.pi_pos.le.trans hL
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  let pts : Finset ℂ := (Finset.univ ×ˢ Finset.univ).image
    (fun p : Fin M × Fin M ↦ (gridCoord1D L M p.1 : ℂ) + (gridCoord1D L M p.2 : ℂ) * Complex.I)
  refine ⟨pts, ?_, fun z hz ↦ ?_⟩
  · calc pts.card ≤ (Finset.univ ×ˢ Finset.univ : Finset (Fin M × Fin M)).card :=
          Finset.card_image_le
      _ = M ^ 2 := by simp [sq]
  · obtain ⟨i, hi⟩ :=
      exists_gridCoord1D_near hL_nn hM ((le_max_left _ _).trans (mem_gaborBox.mp hz))
    obtain ⟨j, hj⟩ :=
      exists_gridCoord1D_near hL_nn hM ((le_max_right _ _).trans (mem_gaborBox.mp hz))
    let w : ℂ := (gridCoord1D L M i : ℂ) + (gridCoord1D L M j : ℂ) * Complex.I
    refine ⟨w, Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩, ?_⟩
    have hw_mem : w ∈ gaborBox L := by
      rw [mem_gaborBox, max_le_iff]
      have hcoord : ∀ a : Fin M, |gridCoord1D L M a| ≤ L := fun a ↦ by
        dsimp only [gridCoord1D]
        have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg _
        have haM : (a : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast a.2
        rw [abs_le]
        constructor
        · have : 0 ≤ (2 * (a : ℝ) + 1) * L / (M : ℝ) := by positivity
          linarith
        · have h1 : (2 * (a : ℝ) + 1) * L ≤ 2 * (M : ℝ) * L := by nlinarith
          have h2 : (2 * (a : ℝ) + 1) * L / (M : ℝ) ≤ 2 * L := by
            rw [div_le_iff₀ hM_pos]
            linarith
          linarith
      exact ⟨by simpa [w] using hcoord i, by simpa [w] using hcoord j⟩
    have hlip := whiteNoiseCanonicalDist_le_linfty_of_mem_gaborBox hL hz hw_mem
    have hmax : max |z.re - w.re| |z.im - w.im| ≤ L / (M : ℝ) := by
      rw [max_le_iff]
      exact ⟨by simpa [w] using hi, by simpa [w] using hj⟩
    calc whiteNoiseCanonicalDist z w
        ≤ 3 * Real.sqrt (2 * Real.pi ^ 3) * L * max |z.re - w.re| |z.im - w.im| := hlip
      _ ≤ 3 * Real.sqrt (2 * Real.pi ^ 3) * L * (L / (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hmax (by positivity)
      _ = 3 * Real.sqrt (2 * Real.pi ^ 3) * L ^ 2 / (M : ℝ) := by ring

/-- Internal covering number $N(T, d, \varepsilon)$: minimum cardinality of a finite subset
$S \subseteq T$ whose closed internal $d$-balls
$B_d(t, \varepsilon) = \{w \in T \mid d(t, w) \le \varepsilon\}$ cover $T$. -/
def gaborCoveringNumber {X : Type*} (d : X → X → ℝ) (T : Set X) (ε : ℝ) : ℕ :=
  sInf {n : ℕ | ∃ s : Finset X, (↑s : Set X) ⊆ T ∧ s.card ≤ n ∧
    T ⊆ ⋃ t ∈ s, ProbabilityTheory.quasiClosedBallOn d T t ε}

/-- Unfolding lemma for `gaborCoveringNumber`. -/
theorem gaborCoveringNumber_def {X : Type*} (d : X → X → ℝ) (T : Set X) (ε : ℝ) :
    gaborCoveringNumber d T ε =
      sInf {n : ℕ | ∃ s : Finset X, (↑s : Set X) ⊆ T ∧ s.card ≤ n ∧
        T ⊆ ⋃ t ∈ s, ProbabilityTheory.quasiClosedBallOn d T t ε} :=
  rfl

/-- Explicit external covering-number bound on `gaborBox L`. -/
def gaborCoveringBound (L ε : ℝ) : ℕ :=
  if 2 * Real.sqrt Real.pi ≤ ε then 1
  else (max 1 (Nat.ceil (3 * Real.sqrt (2 * Real.pi ^ 3) * L ^ 2 / ε))) ^ 2

/-- Unfolding lemma for `gaborCoveringBound`. -/
theorem gaborCoveringBound_def (L ε : ℝ) :
    gaborCoveringBound L ε =
      if 2 * Real.sqrt Real.pi ≤ ε then 1
      else (max 1 (Nat.ceil (3 * Real.sqrt (2 * Real.pi ^ 3) * L ^ 2 / ε))) ^ 2 :=
  rfl

/-- For every `L ≥ π` and `ε > 0`, `gaborBox L` admits an external `whiteNoiseCanonicalDist`-cover
of radius `ε` and cardinality at most `gaborCoveringBound L ε`. -/
theorem hasExternalQuasiCover_gaborBox {L ε : ℝ} (hL : Real.pi ≤ L) (hε : 0 < ε) :
    ProbabilityTheory.HasExternalQuasiCover (gaborBox L) whiteNoiseCanonicalDist
      (gaborCoveringBound L ε) ε := by
  dsimp only [gaborCoveringBound]
  split_ifs with hbig
  · refine ⟨{0}, by simp, fun z _ ↦ ⟨0, Finset.mem_singleton_self 0, ?_⟩⟩
    exact (whiteNoiseCanonicalDist_le_two_mul_sqrt_pi z 0).trans hbig
  · let M : ℕ := max 1 (Nat.ceil (3 * Real.sqrt (2 * Real.pi ^ 3) * L ^ 2 / ε))
    have hM1 : 1 ≤ M := le_max_left _ _
    have hM_ge : 3 * Real.sqrt (2 * Real.pi ^ 3) * L ^ 2 / ε ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    have hrad : 3 * Real.sqrt (2 * Real.pi ^ 3) * L ^ 2 / (M : ℝ) ≤ ε := by
      rw [div_le_iff₀ hM_pos]
      rw [div_le_iff₀ hε] at hM_ge
      linarith
    exact (hasExternalQuasiCover_gaborBox_grid hL hM1).mono_radius hrad

private lemma exists_internal_cover_gaborBox {L ε : ℝ} (hL : Real.pi ≤ L) (hε : 0 < ε) :
    ∃ s : Finset ℂ, (↑s : Set ℂ) ⊆ gaborBox L ∧ s.card ≤ gaborCoveringBound L ε ∧
      gaborBox L ⊆ ⋃ t ∈ s, ProbabilityTheory.quasiClosedBallOn
        whiteNoiseCanonicalDist (gaborBox L) t ε := by
  classical
  have hL_nn : 0 ≤ L := Real.pi_pos.le.trans hL
  have h0_mem : (0 : ℂ) ∈ gaborBox L := by
    rw [mem_gaborBox]; simp [hL_nn]
  dsimp only [gaborCoveringBound]
  split_ifs with hbig
  · refine ⟨{0}, by simp [h0_mem], le_rfl, fun z hz ↦ ?_⟩
    refine mem_iUnion₂.mpr ⟨0, Finset.mem_singleton_self 0, hz, ?_⟩
    rw [whiteNoiseCanonicalDist_symm]
    exact (whiteNoiseCanonicalDist_le_two_mul_sqrt_pi z 0).trans hbig
  · let M : ℕ := max 1 (Nat.ceil (3 * Real.sqrt (2 * Real.pi ^ 3) * L ^ 2 / ε))
    have hM1 : 1 ≤ M := le_max_left _ _
    have hM_ge : 3 * Real.sqrt (2 * Real.pi ^ 3) * L ^ 2 / ε ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    have hrad : 3 * Real.sqrt (2 * Real.pi ^ 3) * L ^ 2 / (M : ℝ) ≤ ε := by
      rw [div_le_iff₀ hM_pos]
      rw [div_le_iff₀ hε] at hM_ge
      linarith
    let pts : Finset ℂ := (Finset.univ ×ˢ Finset.univ).image
      (fun p : Fin M × Fin M ↦ (gridCoord1D L M p.1 : ℂ) + (gridCoord1D L M p.2 : ℂ) * Complex.I)
    have hcoord : ∀ a : Fin M, |gridCoord1D L M a| ≤ L := fun a ↦ by
      dsimp only [gridCoord1D]
      have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg _
      have haM : (a : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast a.2
      rw [abs_le]
      constructor
      · have : 0 ≤ (2 * (a : ℝ) + 1) * L / (M : ℝ) := by positivity
        linarith
      · have h1 : (2 * (a : ℝ) + 1) * L ≤ 2 * (M : ℝ) * L := by nlinarith
        have h2 : (2 * (a : ℝ) + 1) * L / (M : ℝ) ≤ 2 * L := by
          rw [div_le_iff₀ hM_pos]; linarith
        linarith
    refine ⟨pts, ?_, ?_, fun z hz ↦ ?_⟩
    · intro w hw
      rcases Finset.mem_coe.mp hw |> Finset.mem_image.mp with ⟨⟨i, j⟩, _, rfl⟩
      rw [mem_gaborBox, max_le_iff]
      exact ⟨by simpa using hcoord i, by simpa using hcoord j⟩
    · calc pts.card ≤ (Finset.univ ×ˢ Finset.univ : Finset (Fin M × Fin M)).card :=
            Finset.card_image_le
        _ = M ^ 2 := by simp [sq]
    · obtain ⟨i, hi⟩ :=
        exists_gridCoord1D_near hL_nn hM1 ((le_max_left _ _).trans (mem_gaborBox.mp hz))
      obtain ⟨j, hj⟩ :=
        exists_gridCoord1D_near hL_nn hM1 ((le_max_right _ _).trans (mem_gaborBox.mp hz))
      let w : ℂ := (gridCoord1D L M i : ℂ) + (gridCoord1D L M j : ℂ) * Complex.I
      have hw_pts : w ∈ pts := Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
      have hw_mem : w ∈ gaborBox L := by
        rw [mem_gaborBox, max_le_iff]
        exact ⟨by simpa [w] using hcoord i, by simpa [w] using hcoord j⟩
      have hlip := whiteNoiseCanonicalDist_le_linfty_of_mem_gaborBox hL hz hw_mem
      have hmax : max |z.re - w.re| |z.im - w.im| ≤ L / (M : ℝ) := by
        rw [max_le_iff]
        exact ⟨by simpa [w] using hi, by simpa [w] using hj⟩
      have hdist : whiteNoiseCanonicalDist w z ≤ ε := by
        rw [whiteNoiseCanonicalDist_symm]
        calc whiteNoiseCanonicalDist z w
            ≤ 3 * Real.sqrt (2 * Real.pi ^ 3) * L * max |z.re - w.re| |z.im - w.im| := hlip
          _ ≤ 3 * Real.sqrt (2 * Real.pi ^ 3) * L * (L / (M : ℝ)) :=
              mul_le_mul_of_nonneg_left hmax (by positivity)
          _ = 3 * Real.sqrt (2 * Real.pi ^ 3) * L ^ 2 / (M : ℝ) := by ring
          _ ≤ ε := hrad
      exact mem_iUnion₂.mpr ⟨w, hw_pts, hz, hdist⟩

/-- Internal covering number bound `N(𝔹_L, d, ε) ≤ gaborCoveringBound L ε` for `L ≥ π` and
`ε > 0`. -/
theorem gaborCoveringNumber_gaborBox_le {L ε : ℝ} (hL : Real.pi ≤ L) (hε : 0 < ε) :
    gaborCoveringNumber whiteNoiseCanonicalDist (gaborBox L) ε ≤ gaborCoveringBound L ε :=
  Nat.sInf_le (exists_internal_cover_gaborBox hL hε)

private lemma gaborCoveringNumber_gaborBox_pos {L ε : ℝ} (hL : Real.pi ≤ L) (hε : 0 < ε) :
    1 ≤ gaborCoveringNumber whiteNoiseCanonicalDist (gaborBox L) ε := by
  have hL_nn : 0 ≤ L := Real.pi_pos.le.trans hL
  have h0_mem : (0 : ℂ) ∈ gaborBox L := by
    rw [mem_gaborBox]; simp [hL_nn]
  refine le_csInf ⟨gaborCoveringBound L ε, exists_internal_cover_gaborBox hL hε⟩ ?_
  rintro n ⟨s, _, hs_le, hcov⟩
  obtain ⟨t, ht_mem, _⟩ := mem_iUnion₂.mp (hcov h0_mem)
  exact (Finset.one_le_card.mpr ⟨t, ht_mem⟩).trans hs_le

/-- Above the canonical diameter `2 √π`, `N(𝔹_L, d, ε) = 1` for every `L ≥ π`. -/
theorem gaborCoveringNumber_gaborBox_eq_one {L ε : ℝ} (hL : Real.pi ≤ L)
    (hε : 2 * Real.sqrt Real.pi ≤ ε) :
    gaborCoveringNumber whiteNoiseCanonicalDist (gaborBox L) ε = 1 := by
  have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity) hε
  have hle := gaborCoveringNumber_gaborBox_le hL hε_pos
  have hge := gaborCoveringNumber_gaborBox_pos hL hε_pos
  dsimp only [gaborCoveringBound] at hle
  simp only [hε, ↓reduceIte] at hle
  omega

private lemma gaborCoveringBound_le_of_le_inv_sq {L ε : ℝ} (hL : Real.pi ≤ L)
    (hε0 : 0 < ε) (hε1 : ε ≤ L⁻¹ ^ 2) :
    (gaborCoveringBound L ε : ℝ) ≤ L ^ 10 / ε ^ 2 := by
  have hL_pos : 0 < L := Real.pi_pos.trans_le hL
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hL_gt3 : (3 : ℝ) < L := hpi3.trans_le hL
  have hbig : ¬ 2 * Real.sqrt Real.pi ≤ ε := by
    push Not
    have h1 : ε ≤ 1 / 9 := by
      calc ε ≤ L⁻¹ ^ 2 := hε1
        _ ≤ (1 / 3 : ℝ) ^ 2 := by
            gcongr
            rw [inv_eq_one_div]
            exact one_div_le_one_div_of_le (by norm_num) hL_gt3.le
        _ = 1 / 9 := by norm_num
    have h2 : (1 : ℝ) < Real.sqrt Real.pi := by rw [Real.lt_sqrt zero_le_one]; linarith
    linarith
  dsimp only [gaborCoveringBound]
  simp only [hbig, ↓reduceIte]
  let x : ℝ := 3 * Real.sqrt (2 * Real.pi ^ 3) * L ^ 2 / ε
  have hx_ge : (100 : ℝ) ≤ x := by
    have hL2_inv : L ^ 2 ≤ ε⁻¹ := by
      rw [inv_pow] at hε1
      exact (le_inv_comm₀ hε0 (by positivity)).mp hε1
    have hx_lb : 3 * Real.sqrt (2 * Real.pi ^ 3) * L ^ 4 ≤ x := by
      dsimp only [x]
      rw [div_eq_mul_inv]
      calc 3 * Real.sqrt (2 * Real.pi ^ 3) * L ^ 4
          = 3 * Real.sqrt (2 * Real.pi ^ 3) * L ^ 2 * L ^ 2 := by ring
        _ ≤ 3 * Real.sqrt (2 * Real.pi ^ 3) * L ^ 2 * ε⁻¹ :=
            mul_le_mul_of_nonneg_left hL2_inv (by positivity)
    have hL2 : (9 : ℝ) ≤ L ^ 2 := by nlinarith
    have hL4 : (81 : ℝ) ≤ L ^ 4 := by nlinarith
    have hs : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi ^ 3) :=
      Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg Real.pi])
    nlinarith
  have hM_eq : max 1 (Nat.ceil x) = Nat.ceil x :=
    max_eq_right (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
      have : x ≤ 0 := Nat.ceil_eq_zero.mp h0
      linarith)
  rw [Nat.cast_pow, hM_eq]
  have hceil_le : (Nat.ceil x : ℝ) ≤ (101 / 100 : ℝ) * x := by
    have h1 : (Nat.ceil x : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    linarith
  have hsq : ((Nat.ceil x : ℝ)) ^ 2 ≤ ((101 / 100 : ℝ) * x) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hceil_le 2
  have hx_sq : ((101 / 100 : ℝ) * x) ^ 2 =
      ((101 / 100 : ℝ) ^ 2 * 18 * Real.pi ^ 3) * L ^ 4 / ε ^ 2 := by
    dsimp only [x]
    simp only [div_pow, mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 * Real.pi ^ 3 by positivity)]
    ring
  have hconst_le : (101 / 100 : ℝ) ^ 2 * 18 * Real.pi ^ 3 ≤ L ^ 6 := by
    have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
    have hpi2 : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 := by nlinarith [Real.pi_pos]
    have hpi3_lt : Real.pi ^ 3 < (31.3 : ℝ) := by nlinarith [Real.pi_pos]
    have hL2 : (9 : ℝ) ≤ L ^ 2 := by nlinarith
    have hL4 : (81 : ℝ) ≤ L ^ 4 := by nlinarith
    have hL6 : (729 : ℝ) ≤ L ^ 6 := by nlinarith
    nlinarith
  calc ((Nat.ceil x : ℝ)) ^ 2
      ≤ ((101 / 100 : ℝ) * x) ^ 2 := hsq
    _ = ((101 / 100 : ℝ) ^ 2 * 18 * Real.pi ^ 3) * L ^ 4 / ε ^ 2 := hx_sq
    _ ≤ L ^ 6 * L ^ 4 / ε ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hconst_le (by positivity))
          (sq_nonneg _)
    _ = L ^ 10 / ε ^ 2 := by ring

private lemma gaborCoveringBound_antitone {L ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    gaborCoveringBound L ε₂ ≤ gaborCoveringBound L ε₁ := by
  dsimp only [gaborCoveringBound]
  split_ifs with h1 h2 h3
  · exact le_rfl
  · exact one_le_pow₀ (le_max_left _ _)
  · linarith
  · gcongr

/-- Gordon's Gaussian tail integral bound
`∫ t in Ioi (√(2 * log L)), exp (-t^2) < 1 / (2 * √2 * L^2 * √(log L))` for `L ≥ π`. -/
theorem integral_exp_neg_sq_Ioi_lt {L : ℝ} (hL : Real.pi ≤ L) :
    ∫ t in Ioi (Real.sqrt (2 * Real.log L)), Real.exp (-t ^ 2) <
      1 / (2 * Real.sqrt 2 * L ^ 2 * Real.sqrt (Real.log L)) := by
  have hL_gt1 : (1 : ℝ) < L := by linarith [Real.pi_gt_three]
  have hL_pos : 0 < L := by linarith
  have hlog_pos : 0 < Real.log L := Real.log_pos hL_gt1
  let a : ℝ := Real.sqrt (2 * Real.log L)
  let x : ℝ := 2 * Real.sqrt (Real.log L)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hx_pos : 0 < x := by positivity
  have hax : Real.sqrt 2 * a = x := by
    dsimp only [a, x]
    rw [Real.sqrt_mul zero_le_two, ← mul_assoc, Real.mul_self_sqrt zero_le_two]
  have hsub : ∫ t in Ioi a, Real.exp (-t ^ 2) =
      (Real.sqrt 2)⁻¹ * ∫ u in Ioi x, Real.exp (-u ^ 2 / 2) := by
    have hcomp := integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) a (Real.sqrt_pos.mpr zero_lt_two)
    rw [smul_eq_mul, hax] at hcomp
    have hfun : (fun t : ℝ ↦ Real.exp (-(Real.sqrt 2 * t) ^ 2 / 2)) =
        fun t : ℝ ↦ Real.exp (-t ^ 2) := by
      ext t
      congr 1
      rw [mul_pow, Real.sq_sqrt zero_le_two]
      ring
    rwa [hfun] at hcomp
  have hmills := ProbabilityTheory.mul_millsRatio_lt_one x
  rw [ProbabilityTheory.millsRatio_eq_exp_mul_integral] at hmills
  have hx_sq : x ^ 2 / 2 = 2 * Real.log L := by
    dsimp only [x]
    rw [mul_pow, Real.sq_sqrt hlog_pos.le]
    ring
  have hexp_x : Real.exp (x ^ 2 / 2) = L ^ 2 := by
    rw [hx_sq, show 2 * Real.log L = (2 : ℕ) * Real.log L by norm_num,
      Real.exp_nat_mul, Real.exp_log hL_pos]
  have hint_u : ∫ u in Ioi x, Real.exp (-u ^ 2 / 2) < 1 / (x * L ^ 2) := by
    rw [hexp_x, ← mul_assoc, mul_comm x (L ^ 2), mul_assoc] at hmills
    rw [lt_div_iff₀ (by positivity)]
    linarith
  rw [hsub]
  calc (Real.sqrt 2)⁻¹ * ∫ u in Ioi x, Real.exp (-u ^ 2 / 2)
      < (Real.sqrt 2)⁻¹ * (1 / (x * L ^ 2)) :=
        mul_lt_mul_of_pos_left hint_u (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two))
    _ = 1 / (2 * Real.sqrt 2 * L ^ 2 * Real.sqrt (Real.log L)) := by
        dsimp only [x]
        field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr hlog_pos).ne',
          hL_pos.ne']

private lemma integral_sqrt_neg_log_Ioc {L : ℝ} (hL : Real.pi ≤ L) :
    IntegrableOn (fun ε : ℝ ↦ Real.sqrt (Real.log (1 / ε))) (Ioc 0 (L⁻¹ ^ 2)) ∧
      ∫ ε in Ioc 0 (L⁻¹ ^ 2), Real.sqrt (Real.log (1 / ε)) ≤
        Real.sqrt 2 * (Real.sqrt (Real.log L) / L ^ 2) +
          1 / (2 * Real.sqrt 2 * L ^ 2 * Real.sqrt (Real.log L)) := by
  have hL_gt1 : (1 : ℝ) < L := by linarith [Real.pi_gt_three]
  have hL_pos : 0 < L := by linarith
  have hlog_pos : 0 < Real.log L := Real.log_pos hL_gt1
  let a : ℝ := Real.sqrt (2 * Real.log L)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hderiv : ∀ t ∈ Ici a, HasDerivAt (fun s : ℝ ↦ -s * Real.exp (-s ^ 2))
      ((2 * t ^ 2 - 1) * Real.exp (-t ^ 2)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id t).neg
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2))
        (Real.exp (-t ^ 2) * (-2 * t)) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ -s ^ 2) (-2 * t) t := by
        convert (hasDerivAt_pow 2 t).neg using 1
        ring
      exact hp.exp
    convert h1.mul h2 using 1
    ring
  have htend_top : Tendsto (fun s : ℝ ↦ -s * Real.exp (-s ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ s * Real.exp (-s)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 |>.congr fun s ↦ by simp
    have h2 : Tendsto (fun s : ℝ ↦ -(s * Real.exp (-s ^ 2))) atTop (𝓝 (-0)) := by
      refine Tendsto.neg (squeeze_zero_norm' (a := fun s : ℝ ↦ s * Real.exp (-s)) ?_ h1)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
      nlinarith
    simpa using h2
  have ha_ge1 : 1 ≤ a := Real.one_le_sqrt.mpr (by
    have : 1 ≤ Real.log L := by
      rw [Real.le_log_iff_exp_le hL_pos]
      linarith [Real.exp_one_lt_three, Real.pi_gt_three]
    linarith)
  have hint_ibp : IntegrableOn (fun t : ℝ ↦ (2 * t ^ 2 - 1) * Real.exp (-t ^ 2)) (Ioi a) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv (fun t ht ↦ by
      have ht_ge1 : 1 ≤ t := ha_ge1.trans (mem_Ioi.mp ht).le
      have : 0 ≤ 2 * t ^ 2 - 1 := by nlinarith
      positivity) htend_top
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_ibp htend_top
  rw [zero_sub, neg_mul, neg_neg] at hftc
  have hint_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2)) (Ioi a) := by
    refine hint_ibp.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_ge1 : 1 ≤ t := ha_ge1.trans (mem_Ioi.mp ht).le
    have ht_sq1 : 1 ≤ t ^ 2 := by nlinarith
    have h1 : 1 ≤ 2 * t ^ 2 - 1 := by linarith
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-t ^ 2) = 1 * Real.exp (-t ^ 2) := (one_mul _).symm
      _ ≤ (2 * t ^ 2 - 1) * Real.exp (-t ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have hint_2t2 : IntegrableOn (fun t : ℝ ↦ 2 * t ^ 2 * Real.exp (-t ^ 2)) (Ioi a) := by
    have hsum := hint_ibp.add hint_exp
    refine hsum.congr_fun (fun t _ ↦ by dsimp; ring) measurableSet_Ioi
  have h2t2_eq : ∫ t in Ioi a, 2 * t ^ 2 * Real.exp (-t ^ 2) =
      a * Real.exp (-a ^ 2) + ∫ t in Ioi a, Real.exp (-t ^ 2) := by
    have hsplit : (fun t : ℝ ↦ 2 * t ^ 2 * Real.exp (-t ^ 2)) =
        fun t : ℝ ↦ (2 * t ^ 2 - 1) * Real.exp (-t ^ 2) + Real.exp (-t ^ 2) :=
      funext fun t ↦ by ring
    rw [hsplit, integral_add hint_ibp hint_exp, hftc]
  have ha_term : a * Real.exp (-a ^ 2) = Real.sqrt 2 * (Real.sqrt (Real.log L) / L ^ 2) := by
    dsimp only [a]
    rw [Real.sq_sqrt (by positivity), Real.sqrt_mul zero_le_two, Real.exp_neg,
      show 2 * Real.log L = (2 : ℕ) * Real.log L by norm_num, Real.exp_nat_mul, Real.exp_log hL_pos]
    ring
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2)
  have hφ_inj : InjOn φ (Ioi a) := fun t₁ ht₁ t₂ ht₂ h12 ↦ by
    have h1 : -t₁ ^ 2 = -t₂ ^ 2 := Real.exp_injective h12
    have h2 : t₁ ^ 2 = t₂ ^ 2 := by linarith
    exact (sq_eq_sq₀ (ha_pos.trans (mem_Ioi.mp ht₁)).le
      (ha_pos.trans (mem_Ioi.mp ht₂)).le).mp h2
  have hφ_deriv : ∀ t ∈ Ioi a, HasDerivWithinAt φ (-2 * t * Real.exp (-t ^ 2)) (Ioi a) t :=
    fun t _ ↦ by
      have hp : HasDerivAt (fun s : ℝ ↦ -s ^ 2) (-2 * t) t := by
        convert (hasDerivAt_pow 2 t).neg using 1
        ring
      exact (hp.exp.congr_deriv (by ring)).hasDerivWithinAt
  have ha2 : a ^ 2 = 2 * Real.log L := Real.sq_sqrt (by positivity)
  have hexp_a : Real.exp (-a ^ 2) = L⁻¹ ^ 2 := by
    rw [ha2, Real.exp_neg, show 2 * Real.log L = (2 : ℕ) * Real.log L by norm_num,
      Real.exp_nat_mul, Real.exp_log hL_pos, inv_pow]
  have hφ_image : φ '' Ioi a = Ioo 0 (L⁻¹ ^ 2) := by
    ext ε
    simp only [mem_image, mem_Ioi, φ, mem_Ioo]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨Real.exp_pos _, ?_⟩
      have hsq : a ^ 2 < t ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_pos ha_pos, abs_of_pos (ha_pos.trans ht)]; exact ht)
      rw [← hexp_a, Real.exp_lt_exp]
      linarith
    · rintro ⟨hε0, hεL⟩
      let t : ℝ := Real.sqrt (Real.log (1 / ε))
      have hε_le1 : ε ≤ 1 := by
        have : L⁻¹ ^ 2 ≤ 1 := by
          have : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL_gt1.le
          nlinarith [inv_nonneg.mpr hL_pos.le]
        linarith
      have hlog1_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (one_le_one_div hε0 hε_le1)
      have ht_sq : t ^ 2 = Real.log (1 / ε) := Real.sq_sqrt hlog1_nn
      have hφt : Real.exp (-t ^ 2) = ε := by
        rw [ht_sq, one_div, Real.log_inv, neg_neg, Real.exp_log hε0]
      have ha_lt_t : a < t := by
        have hinv_lt : L ^ 2 < 1 / ε := by
          rw [inv_pow] at hεL
          rw [one_div]
          exact (lt_inv_comm₀ hε0 (by positivity)).mp hεL
        have hlog_lt : a ^ 2 < t ^ 2 := by
          rw [ha2, ht_sq, show 2 * Real.log L = (2 : ℕ) * Real.log L by norm_num, ← Real.log_pow]
          exact Real.log_lt_log (by positivity) hinv_lt
        exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hlog_lt
      exact ⟨t, ha_lt_t, hφt⟩
  have hintegrand_match : ∀ t ∈ Ioi a,
      |-2 * t * Real.exp (-t ^ 2)| • Real.sqrt (Real.log (1 / φ t)) =
        2 * t ^ 2 * Real.exp (-t ^ 2) := by
    intro t ht
    have ht_pos : 0 < t := ha_pos.trans (mem_Ioi.mp ht)
    have hsqrt : Real.sqrt (Real.log (1 / φ t)) = t := by
      dsimp only [φ]
      rw [one_div, Real.exp_neg, inv_inv, Real.log_exp, Real.sqrt_sq ht_pos.le]
    have habs : |-2 * t * Real.exp (-t ^ 2)| = 2 * t * Real.exp (-t ^ 2) := by
      rw [show -2 * t * Real.exp (-t ^ 2) = -(2 * t * Real.exp (-t ^ 2)) by ring,
        abs_neg, abs_of_pos (by positivity)]
    rw [smul_eq_mul, hsqrt, habs]
    ring
  have hint_Ioc : IntegrableOn (fun ε : ℝ ↦ Real.sqrt (Real.log (1 / ε))) (Ioc 0 (L⁻¹ ^ 2)) := by
    rw [integrableOn_congr_set_ae Ioo_ae_eq_Ioc.symm, ← hφ_image,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj]
    exact hint_2t2.congr_fun (fun t ht ↦ (hintegrand_match t ht).symm) measurableSet_Ioi
  have hcov : ∫ ε in Ioc 0 (L⁻¹ ^ 2), Real.sqrt (Real.log (1 / ε)) =
      ∫ t in Ioi a, 2 * t ^ 2 * Real.exp (-t ^ 2) := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm, ← hφ_image,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj]
    exact setIntegral_congr_fun measurableSet_Ioi hintegrand_match
  refine ⟨hint_Ioc, ?_⟩
  rw [hcov, h2t2_eq, ha_term]
  exact add_le_add_right (integral_exp_neg_sq_Ioi_lt hL).le _

/-- Metric entropy integrand `ε ↦ √(log (gaborCoveringBound L ε))` on `(0, 2√π]`. -/
def gaborEntropyIntegrand (L ε : ℝ) : ℝ :=
  Real.sqrt (Real.log (gaborCoveringBound L ε : ℝ))

/-- Unfolding lemma for `gaborEntropyIntegrand`. -/
theorem gaborEntropyIntegrand_def (L ε : ℝ) :
    gaborEntropyIntegrand L ε = Real.sqrt (Real.log (gaborCoveringBound L ε : ℝ)) :=
  rfl

/-- `gaborEntropyIntegrand L ε` is nonnegative everywhere. -/
theorem gaborEntropyIntegrand_nonneg (L ε : ℝ) : 0 ≤ gaborEntropyIntegrand L ε :=
  Real.sqrt_nonneg _

/-- `gaborEntropyIntegrand L ε = 0` for `2 * √π ≤ ε`. -/
theorem gaborEntropyIntegrand_eq_zero_of_ge {L ε : ℝ} (hε : 2 * Real.sqrt Real.pi ≤ ε) :
    gaborEntropyIntegrand L ε = 0 := by
  simp [gaborEntropyIntegrand, gaborCoveringBound, hε]

/-- Integrability of `gaborEntropyIntegrand L` on `(0, 2√π]` for `L ≥ π`. -/
theorem integrableOn_gaborEntropyIntegrand {L : ℝ} (hL : Real.pi ≤ L) :
    IntegrableOn (gaborEntropyIntegrand L) (Ioc 0 (2 * Real.sqrt Real.pi)) := by
  have hL_pos : 0 < L := Real.pi_pos.trans_le hL
  have hinv_le : L⁻¹ ^ 2 ≤ 2 * Real.sqrt Real.pi := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h1 : L⁻¹ ^ 2 ≤ 1 / 9 := by
      have : L⁻¹ ≤ 1 / 3 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      nlinarith [inv_nonneg.mpr hL_pos.le]
    have h2 : (1 : ℝ) < Real.sqrt Real.pi := by rw [Real.lt_sqrt zero_le_one]; linarith
    linarith
  have hmeas_int : Measurable (gaborEntropyIntegrand L) := by
    refine Real.continuous_sqrt.measurable.comp (Real.measurable_log.comp ?_)
    have hceil_meas :
        Measurable (fun ε : ℝ ↦ Nat.ceil (3 * Real.sqrt (2 * Real.pi ^ 3) * L ^ 2 / ε)) :=
      (Monotone.measurable fun _ _ hab ↦ Nat.ceil_mono hab).comp
        (measurable_const.div measurable_id)
    have hnat : Measurable (gaborCoveringBound L) := by
      refine Measurable.ite measurableSet_Ici measurable_const ?_
      exact (Measurable.max measurable_const hceil_meas).pow_const 2
    exact measurable_from_top.comp hnat
  have hsplit : Ioc 0 (2 * Real.sqrt Real.pi) =
      Ioc 0 (L⁻¹ ^ 2) ∪ Ioc (L⁻¹ ^ 2) (2 * Real.sqrt Real.pi) :=
    (Ioc_union_Ioc_eq_Ioc (by positivity) hinv_le).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hdom := (integral_sqrt_neg_log_Ioc hL).1.const_mul (Real.sqrt 7)
    refine hdom.mono' hmeas_int.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ε ⟨hε0, hε1⟩
    rw [Real.norm_of_nonneg (gaborEntropyIntegrand_nonneg L ε), gaborEntropyIntegrand]
    have hcov_le : (gaborCoveringBound L ε : ℝ) ≤ L ^ 10 / ε ^ 2 :=
      gaborCoveringBound_le_of_le_inv_sq hL hε0 hε1
    have hcov_pos : (0 : ℝ) < gaborCoveringBound L ε := by
      dsimp only [gaborCoveringBound]
      split_ifs
      · norm_num
      · exact Nat.cast_pos.mpr (pow_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) 2)
    have hL10_le : L ^ 10 / ε ^ 2 ≤ (1 / ε) ^ 7 := by
      have hL2_le : L ^ 2 ≤ 1 / ε := by
        rw [le_div_iff₀ hε0]
        have h1 : ε * L ^ 2 ≤ L⁻¹ ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_right hε1 (sq_nonneg _)
        rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hL_pos.ne')] at h1
        linarith
      have hL10 : L ^ 10 ≤ (1 / ε) ^ 5 := by
        calc L ^ 10 = (L ^ 2) ^ 5 := by ring
          _ ≤ (1 / ε) ^ 5 := pow_le_pow_left₀ (sq_nonneg _) hL2_le 5
      calc L ^ 10 / ε ^ 2 = L ^ 10 * (1 / ε) ^ 2 := by ring
        _ ≤ (1 / ε) ^ 5 * (1 / ε) ^ 2 := mul_le_mul_of_nonneg_right hL10 (by positivity)
        _ = (1 / ε) ^ 7 := by ring
    have hlog_le : Real.log (gaborCoveringBound L ε : ℝ) ≤ 7 * Real.log (1 / ε) := by
      calc Real.log (gaborCoveringBound L ε : ℝ) ≤ Real.log ((1 / ε) ^ 7) :=
            Real.log_le_log hcov_pos (hcov_le.trans hL10_le)
        _ = 7 * Real.log (1 / ε) := by rw [Real.log_pow]; norm_num
    calc Real.sqrt (Real.log (gaborCoveringBound L ε : ℝ))
        ≤ Real.sqrt (7 * Real.log (1 / ε)) := Real.sqrt_le_sqrt hlog_le
      _ = Real.sqrt 7 * Real.sqrt (Real.log (1 / ε)) := Real.sqrt_mul (by norm_num) _
  · refine (integrableOn_const (C := gaborEntropyIntegrand L (L⁻¹ ^ 2))
        (hs := measure_Ioc_lt_top.ne)).mono' hmeas_int.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ε ⟨hε0, _⟩
    rw [Real.norm_of_nonneg (gaborEntropyIntegrand_nonneg L ε)]
    dsimp only [gaborEntropyIntegrand]
    refine Real.sqrt_le_sqrt (Real.log_le_log ?_ ?_)
    · dsimp only [gaborCoveringBound]
      split_ifs
      · norm_num
      · exact Nat.cast_pos.mpr (pow_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) 2)
    · exact Nat.cast_le.mpr (gaborCoveringBound_antitone (by positivity) hε0.le)

/-- **Metric entropy integral bound on `gaborBox L`**:
`∫_{0}^{2√π} √(log (gaborCoveringBound L ε)) dε < 14 √(log L)` for all `L ≥ π`. -/
theorem dudleyIntegral_gaborBox_lt_fourteen_mul_sqrt_log {L : ℝ} (hL : Real.pi ≤ L) :
    ∫ ε in Ioc 0 (2 * Real.sqrt Real.pi), gaborEntropyIntegrand L ε <
      14 * Real.sqrt (Real.log L) := by
  have hL_gt1 : (1 : ℝ) < L := by linarith [Real.pi_gt_three]
  have hL_pos : 0 < L := by linarith
  have hlog_pos : 0 < Real.log L := Real.log_pos hL_gt1
  have hlog_ge1 : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL_pos]
    linarith [Real.exp_one_lt_three, Real.pi_gt_three]
  have hsqrt_log_ge1 : 1 ≤ Real.sqrt (Real.log L) := Real.one_le_sqrt.mpr hlog_ge1
  have hinv_pos : 0 < L⁻¹ ^ 2 := by positivity
  have hinv_le : L⁻¹ ^ 2 ≤ 2 * Real.sqrt Real.pi := by
    have h1 : L⁻¹ ^ 2 ≤ 1 / 9 := by
      have : L⁻¹ ≤ 1 / 3 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
      nlinarith [inv_nonneg.mpr hL_pos.le]
    have h2 : (1 : ℝ) < Real.sqrt Real.pi := by
      rw [Real.lt_sqrt zero_le_one]; linarith [Real.pi_gt_three]
    linarith
  have hint_all := integrableOn_gaborEntropyIntegrand hL
  have hint_lo : IntegrableOn (gaborEntropyIntegrand L) (Ioc 0 (L⁻¹ ^ 2)) :=
    hint_all.mono_set (Ioc_subset_Ioc_right hinv_le)
  have hint_hi : IntegrableOn (gaborEntropyIntegrand L) (Ioc (L⁻¹ ^ 2) (2 * Real.sqrt Real.pi)) :=
    hint_all.mono_set (Ioc_subset_Ioc_left hinv_pos.le)
  have hsplit : ∫ ε in Ioc 0 (2 * Real.sqrt Real.pi), gaborEntropyIntegrand L ε =
      (∫ ε in Ioc 0 (L⁻¹ ^ 2), gaborEntropyIntegrand L ε) +
        ∫ ε in Ioc (L⁻¹ ^ 2) (2 * Real.sqrt Real.pi), gaborEntropyIntegrand L ε := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint_lo hint_hi,
      Ioc_union_Ioc_eq_Ioc hinv_pos.le hinv_le]
  have hlo_bound : ∫ ε in Ioc 0 (L⁻¹ ^ 2), gaborEntropyIntegrand L ε ≤
      Real.sqrt 7 * (Real.sqrt 2 * (Real.sqrt (Real.log L) / L ^ 2) +
        1 / (2 * Real.sqrt 2 * L ^ 2 * Real.sqrt (Real.log L))) := by
    obtain ⟨hint_s, hs_le⟩ := integral_sqrt_neg_log_Ioc hL
    have hle : ∫ ε in Ioc 0 (L⁻¹ ^ 2), gaborEntropyIntegrand L ε ≤
        ∫ ε in Ioc 0 (L⁻¹ ^ 2), Real.sqrt 7 * Real.sqrt (Real.log (1 / ε)) := by
      refine setIntegral_mono_on hint_lo (hint_s.const_mul (Real.sqrt 7)) measurableSet_Ioc
        fun ε ⟨hε0, hε1⟩ ↦ ?_
      dsimp only [gaborEntropyIntegrand]
      have hcov_pos : (0 : ℝ) < gaborCoveringBound L ε := by
        dsimp only [gaborCoveringBound]
        split_ifs
        · norm_num
        · exact Nat.cast_pos.mpr (pow_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) 2)
      have hL10_le : L ^ 10 / ε ^ 2 ≤ (1 / ε) ^ 7 := by
        have hL2_le : L ^ 2 ≤ 1 / ε := by
          rw [le_div_iff₀ hε0]
          have h1 : ε * L ^ 2 ≤ L⁻¹ ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_right hε1 (sq_nonneg _)
          rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hL_pos.ne')] at h1
          linarith
        have hL10 : L ^ 10 ≤ (1 / ε) ^ 5 := by
          calc L ^ 10 = (L ^ 2) ^ 5 := by ring
            _ ≤ (1 / ε) ^ 5 := pow_le_pow_left₀ (sq_nonneg _) hL2_le 5
        calc L ^ 10 / ε ^ 2 = L ^ 10 * (1 / ε) ^ 2 := by ring
          _ ≤ (1 / ε) ^ 5 * (1 / ε) ^ 2 := mul_le_mul_of_nonneg_right hL10 (by positivity)
          _ = (1 / ε) ^ 7 := by ring
      have hlog_le : Real.log (gaborCoveringBound L ε : ℝ) ≤ 7 * Real.log (1 / ε) := by
        calc Real.log (gaborCoveringBound L ε : ℝ) ≤ Real.log ((1 / ε) ^ 7) :=
              Real.log_le_log hcov_pos
                ((gaborCoveringBound_le_of_le_inv_sq hL hε0 hε1).trans hL10_le)
          _ = 7 * Real.log (1 / ε) := by rw [Real.log_pow]; norm_num
      calc Real.sqrt (Real.log (gaborCoveringBound L ε : ℝ))
          ≤ Real.sqrt (7 * Real.log (1 / ε)) := Real.sqrt_le_sqrt hlog_le
        _ = Real.sqrt 7 * Real.sqrt (Real.log (1 / ε)) := Real.sqrt_mul (by norm_num) _
    rw [integral_const_mul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left hs_le (Real.sqrt_nonneg _))
  have hhi_bound : ∫ ε in Ioc (L⁻¹ ^ 2) (2 * Real.sqrt Real.pi), gaborEntropyIntegrand L ε ≤
      2 * Real.sqrt (14 * Real.pi) * Real.sqrt (Real.log L) := by
    have hbd_pt : ∀ ε ∈ Ioc (L⁻¹ ^ 2) (2 * Real.sqrt Real.pi),
        gaborEntropyIntegrand L ε ≤ Real.sqrt (14 * Real.log L) := by
      intro ε ⟨hε_lo, _⟩
      dsimp only [gaborEntropyIntegrand]
      have hcov_pos : (0 : ℝ) < gaborCoveringBound L ε := by
        dsimp only [gaborCoveringBound]
        split_ifs
        · norm_num
        · exact Nat.cast_pos.mpr (pow_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) 2)
      have hcov_le_14 : (gaborCoveringBound L ε : ℝ) ≤ L ^ 14 := by
        calc (gaborCoveringBound L ε : ℝ) ≤ (gaborCoveringBound L (L⁻¹ ^ 2) : ℝ) :=
              Nat.cast_le.mpr (gaborCoveringBound_antitone hinv_pos hε_lo.le)
          _ ≤ L ^ 10 / (L⁻¹ ^ 2) ^ 2 := gaborCoveringBound_le_of_le_inv_sq hL hinv_pos le_rfl
          _ = L ^ 14 := by rw [inv_pow, inv_pow, div_inv_eq_mul]; ring
      refine Real.sqrt_le_sqrt ?_
      calc Real.log (gaborCoveringBound L ε : ℝ) ≤ Real.log (L ^ 14) :=
            Real.log_le_log hcov_pos hcov_le_14
        _ = 14 * Real.log L := by rw [Real.log_pow]; norm_num
    have hconst := setIntegral_mono_on hint_hi
      (integrableOn_const (C := Real.sqrt (14 * Real.log L))
        (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hbd_pt
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hinv_le, smul_eq_mul] at hconst
    have hmul : (2 * Real.sqrt Real.pi - L⁻¹ ^ 2) * Real.sqrt (14 * Real.log L) ≤
        2 * Real.sqrt Real.pi * Real.sqrt (14 * Real.log L) :=
      mul_le_mul_of_nonneg_right (by linarith [hinv_pos]) (Real.sqrt_nonneg _)
    calc ∫ ε in Ioc (L⁻¹ ^ 2) (2 * Real.sqrt Real.pi), gaborEntropyIntegrand L ε
        ≤ 2 * Real.sqrt Real.pi * Real.sqrt (14 * Real.log L) := hconst.trans hmul
      _ = 2 * Real.sqrt (14 * Real.pi) * Real.sqrt (Real.log L) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 14), ← mul_assoc,
            mul_right_comm (2 : ℝ) (Real.sqrt Real.pi) (Real.sqrt 14),
            mul_assoc (2 : ℝ) (Real.sqrt 14) (Real.sqrt Real.pi),
            ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 14) Real.pi]
  have hlo_num : Real.sqrt 7 * (Real.sqrt 2 * (Real.sqrt (Real.log L) / L ^ 2) +
      1 / (2 * Real.sqrt 2 * L ^ 2 * Real.sqrt (Real.log L))) ≤
      (6 / 10 : ℝ) * Real.sqrt (Real.log L) := by
    have hL2 : (9 : ℝ) ≤ L ^ 2 := by nlinarith [Real.pi_gt_three]
    have hs7 : Real.sqrt 7 < (2.7 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hs2_lt : Real.sqrt 2 < (1.42 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hs2_gt : (1.4 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h1 : Real.sqrt (Real.log L) / L ^ 2 ≤ Real.sqrt (Real.log L) / 9 :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num) hL2
    have h2 : 1 / (2 * Real.sqrt 2 * L ^ 2 * Real.sqrt (Real.log L)) ≤
        Real.sqrt (Real.log L) / (2 * 1.4 * 9) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hsq : 1 ≤ Real.sqrt (Real.log L) * Real.sqrt (Real.log L) := by nlinarith
      have hden : (2 * 1.4 * 9 : ℝ) ≤ 2 * Real.sqrt 2 * L ^ 2 := by nlinarith
      nlinarith
    have h3 : Real.sqrt 2 * (Real.sqrt (Real.log L) / L ^ 2) +
        1 / (2 * Real.sqrt 2 * L ^ 2 * Real.sqrt (Real.log L)) ≤
        (1.42 / 9 + 1 / (2 * 1.4 * 9)) * Real.sqrt (Real.log L) := by
      have ha : Real.sqrt 2 * (Real.sqrt (Real.log L) / L ^ 2) ≤
          1.42 * (Real.sqrt (Real.log L) / 9) :=
        mul_le_mul hs2_lt.le h1 (by positivity) (by norm_num)
      have ha' : 1.42 * (Real.sqrt (Real.log L) / 9) = (1.42 / 9) * Real.sqrt (Real.log L) := by
        ring
      have hb' : Real.sqrt (Real.log L) / (2 * 1.4 * 9) =
          (1 / (2 * 1.4 * 9)) * Real.sqrt (Real.log L) := by
        ring
      linarith
    have h4 : Real.sqrt 7 * ((1.42 / 9 + 1 / (2 * 1.4 * 9)) * Real.sqrt (Real.log L)) ≤
        2.7 * (1.42 / 9 + 1 / (2 * 1.4 * 9)) * Real.sqrt (Real.log L) := by
      nlinarith [Real.sqrt_nonneg (Real.log L)]
    calc Real.sqrt 7 * (Real.sqrt 2 * (Real.sqrt (Real.log L) / L ^ 2) +
          1 / (2 * Real.sqrt 2 * L ^ 2 * Real.sqrt (Real.log L)))
        ≤ Real.sqrt 7 * ((1.42 / 9 + 1 / (2 * 1.4 * 9)) * Real.sqrt (Real.log L)) :=
          mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
      _ ≤ 2.7 * (1.42 / 9 + 1 / (2 * 1.4 * 9)) * Real.sqrt (Real.log L) := h4
      _ ≤ (6 / 10 : ℝ) * Real.sqrt (Real.log L) := by
          nlinarith [Real.sqrt_nonneg (Real.log L)]
  have hhi_num : 2 * Real.sqrt (14 * Real.pi) * Real.sqrt (Real.log L) <
      (133 / 10 : ℝ) * Real.sqrt (Real.log L) := by
    have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
    have hs14pi : 2 * Real.sqrt (14 * Real.pi) < (133 / 10 : ℝ) := by
      have hsq : (2 * Real.sqrt (14 * Real.pi)) ^ 2 < (133 / 10 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith
      exact (abs_lt_of_sq_lt_sq' hsq (by norm_num)).2
    exact mul_lt_mul_of_pos_right hs14pi (Real.sqrt_pos.mpr hlog_pos)
  linarith [hsplit, hlo_bound, hhi_bound, hlo_num, hhi_num]

private lemma gaborCoveringNumber_gaborBox_antitoneOn {L : ℝ} (hL : Real.pi ≤ L) :
    AntitoneOn (fun ε : ℝ ↦ gaborCoveringNumber whiteNoiseCanonicalDist (gaborBox L) ε)
      (Ioi 0) := by
  intro ε₁ hε₁ ε₂ _ hle
  refine csInf_le_csInf ⟨0, fun _ _ ↦ Nat.zero_le _⟩ ?_ ?_
  · exact ⟨gaborCoveringBound L ε₁, exists_internal_cover_gaborBox hL (mem_Ioi.mp hε₁)⟩
  · rintro n ⟨s, hs_sub, hs_le, hcov⟩
    refine ⟨s, hs_sub, hs_le, hcov.trans (iUnion₂_mono fun t _ z hz ↦ ?_)⟩
    exact ⟨hz.1, hz.2.trans hle⟩

/-- Improper Dudley entropy integral bound over `(0, ∞)` for the internal covering number
$N(\mathbb{B}_L, d, \varepsilon)$ whenever $L \ge \pi$. -/
theorem dudleyIntegral_coveringNumber_gaborBox_lt_fourteen_mul_sqrt_log {L : ℝ}
    (hL : Real.pi ≤ L) :
    ∫ ε in Ioi (0 : ℝ),
        Real.sqrt (Real.log
          (gaborCoveringNumber whiteNoiseCanonicalDist (gaborBox L) ε : ℝ)) <
      14 * Real.sqrt (Real.log L) := by
  let f : ℝ → ℝ := fun ε ↦
    Real.sqrt (Real.log (gaborCoveringNumber whiteNoiseCanonicalDist (gaborBox L) ε : ℝ))
  have hf_anti : AntitoneOn f (Ioi 0) := by
    intro ε₁ hε₁ ε₂ hε₂ hle
    refine Real.sqrt_le_sqrt (Real.log_le_log ?_ ?_)
    · exact Nat.cast_pos.mpr
        (lt_of_lt_of_le Nat.zero_lt_one (gaborCoveringNumber_gaborBox_pos hL (mem_Ioi.mp hε₂)))
    · exact Nat.cast_le.mpr (gaborCoveringNumber_gaborBox_antitoneOn hL hε₁ hε₂ hle)
  have hf_le : ∀ ε : ℝ, 0 < ε → f ε ≤ gaborEntropyIntegrand L ε := fun ε hε ↦ by
    dsimp only [f, gaborEntropyIntegrand]
    refine Real.sqrt_le_sqrt (Real.log_le_log ?_ ?_)
    · exact Nat.cast_pos.mpr
        (lt_of_lt_of_le Nat.zero_lt_one (gaborCoveringNumber_gaborBox_pos hL hε))
    · exact Nat.cast_le.mpr (gaborCoveringNumber_gaborBox_le hL hε)
  have hf_meas_lo : AEStronglyMeasurable f (volume.restrict (Ioc 0 (2 * Real.sqrt Real.pi))) := by
    have hcomp_anti : Antitone (fun t : ℝ ↦ f (Real.exp t)) :=
      fun t₁ t₂ ht ↦ hf_anti (Real.exp_pos t₁) (Real.exp_pos t₂) (Real.exp_le_exp.mpr ht)
    have hmeas_g : Measurable (fun ε : ℝ ↦ f (Real.exp (Real.log ε))) :=
      hcomp_anti.measurable.comp Real.measurable_log
    refine hmeas_g.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ε ⟨hε0, _⟩
    rw [Real.exp_log hε0]
  have hf_nonneg : ∀ ε : ℝ, 0 ≤ f ε := fun _ ↦ Real.sqrt_nonneg _
  have hf_zero : ∀ ε ∈ Ioi (2 * Real.sqrt Real.pi), f ε = 0 := fun ε hε ↦ by
    dsimp only [f]
    rw [gaborCoveringNumber_gaborBox_eq_one hL (mem_Ioi.mp hε).le]
    simp
  have hint_hi : IntegrableOn f (Ioi (2 * Real.sqrt Real.pi)) :=
    (integrableOn_zero.congr_fun (fun ε hε ↦ (hf_zero ε hε).symm) measurableSet_Ioi)
  have hint_lo : IntegrableOn f (Ioc 0 (2 * Real.sqrt Real.pi)) := by
    refine (integrableOn_gaborEntropyIntegrand hL).mono' hf_meas_lo ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ε ⟨hε0, _⟩
    rw [Real.norm_of_nonneg (hf_nonneg ε)]
    exact hf_le ε hε0
  have hsplit : ∫ ε in Ioi (0 : ℝ), f ε =
      (∫ ε in Ioc 0 (2 * Real.sqrt Real.pi), f ε) +
        ∫ ε in Ioi (2 * Real.sqrt Real.pi), f ε := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint_lo hint_hi,
      Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt Real.pi)]
  have hzero_int : ∫ ε in Ioi (2 * Real.sqrt Real.pi), f ε = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero hf_zero
  have hlo_int : ∫ ε in Ioc 0 (2 * Real.sqrt Real.pi), f ε ≤
      ∫ ε in Ioc 0 (2 * Real.sqrt Real.pi), gaborEntropyIntegrand L ε :=
    setIntegral_mono_on hint_lo (integrableOn_gaborEntropyIntegrand hL) measurableSet_Ioc
      (fun ε hε ↦ hf_le ε hε.1)
  calc ∫ ε in Ioi (0 : ℝ),
          Real.sqrt (Real.log
            (gaborCoveringNumber whiteNoiseCanonicalDist (gaborBox L) ε : ℝ))
      = (∫ ε in Ioc 0 (2 * Real.sqrt Real.pi), f ε) + 0 := by rw [hsplit, hzero_int]
    _ = ∫ ε in Ioc 0 (2 * Real.sqrt Real.pi), f ε := add_zero _
    _ ≤ ∫ ε in Ioc 0 (2 * Real.sqrt Real.pi), gaborEntropyIntegrand L ε := hlo_int
    _ < 14 * Real.sqrt (Real.log L) := dudleyIntegral_gaborBox_lt_fourteen_mul_sqrt_log hL

end Papers.arxiv_2105_02471
