module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John J. F. Fournier, "Fourier majorants
   that match norms", arXiv:2105.11642, https://arxiv.org/abs/2105.11642. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_11642.DualConjugation
public import Papers.arxiv_2105_11642.EuclideanDual

import Mathlib.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Euclidean Fourier Majorants Matching Norms on $\mathbb{R}^n$

This module completes Appendix A of John J. F. Fournier,
*Fourier majorants that match norms* (`arXiv:2105.11642`), building on the dual test cone
$R(c)$ and variational ingredients in `Papers.arxiv_2105_11642.EuclideanDual`:

1. **Theorem A.1 (`main.tex:1617`, proved in `EuclideanFullMajorant`)**:
   for $p = 2j/(2j-1)$ with an integer $j > 1$ and any $f \in L^p(E)$, $f$ has a minimal-norm
   majorant of the form $F = G^j (\overline{G})^{j-1}$ with $G \in L^{2j}(E)$,
   $\widehat{G} \ge 0$ as a tempered distribution,
   $\mathrm{supp} \widehat{G} \subseteq \mathrm{supp} \widehat{f}$,
   $\|G\|_{2j} \le \|f\|_p^{1/(2j-1)}$, $\|F\|_p \le \|f\|_p$, and
   $\mathrm{supp} \widehat{F} \subseteq \overline{j S + (j-1)(-S)}$ where
   $S = \mathrm{supp} \widehat{f}$.
2. **Lemma A.2 (`main.tex:1761`, `lemma_continuous_norm`)**: for
   $1 < p < 2$ and a nontrivial $c \in L^{p'}(E)$, $\check{c}$ admits a partial majorant in
   $L^p(E)$ if and only if $K_p(c) > 0$. In that case, the unique minimal-norm partial majorant
   is $F_0 = K_p(c)^{-p'} h |h|^{p'-2}$, where $h \in \overline{R(c)}$ is the unique element of
   minimal $L^{p'}$ norm, $\|F_0\|_p = 1 / K_p(c)$, and
   $\mathrm{supp} \widehat{h} \subseteq \mathrm{supp} c$.
3. **Remark A.3 (`main.tex:2118`)**:
   rescaling the minimal majorant produces a Euclidean majorant $F_1 = G_1^j (\overline{G_1})^{j-1}$
   with $\|F_1\|_p = \|f\|_p$.

## Main declarations

* `Papers.arxiv_2105_11642.exists_isPartialMajorant_iff_pos`: existence criterion $K_p(c) > 0$
  for partial majorants in $L^p(E)$.
* `Papers.arxiv_2105_11642.lemma_continuous_norm`: Appendix A Lemma A.2 (`main.tex:1761`).
* `Papers.arxiv_2105_11642.lpIntegerMajorantPower`,
  `Papers.arxiv_2105_11642.lpIntegerMajorantPowerLp`,
  `Papers.arxiv_2105_11642.iterateSumSet`: pointwise $G^j \overline{G}^{j-1}$ operator and
  iterated Minkowski sumset.
* `Papers.arxiv_2105_11642.EuclideanDualSetLiteral`,
  `Papers.arxiv_2105_11642.exists_counterexample_euclideanDualSetLiteral`: counterexample
  showing why the a.e. support condition in `EuclideanDualSet` is required for Eq. (A.2)
  (`main.tex:1823-1824`) and support inclusion (`main.tex:1906-1910`).

## Source correspondence

* `main.tex:1617-1915, 2118-2138`: Theorem A.1, Lemma A.2, and Remark A.3.

## Formalization Notes

* `EuclideanDualSet` makes explicit the condition `∀ᵐ ξ, (c : E → ℂ) ξ = 0 → d ξ = 0`
  omitted from the prose definition of $R(c)$ (`main.tex:1673-1683`);
  `exists_counterexample_euclideanDualSetLiteral` proves that omitting it breaks both
  Eq. (A.2) (`main.tex:1823-1824`) and the distributional support inclusion
  (`main.tex:1906-1910`).
-/

public section

noncomputable section

open Distribution Filter MeasureTheory Metric Set Topology SchwartzMap
open scoped ComplexConjugate ENNReal NNReal InnerProductSpace RealInnerProductSpace
  FourierTransform Distributions Pointwise

namespace Papers.arxiv_2105_11642

section LemmaA2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Helper: if `u ∈ closure (EuclideanDualSet p c)`, then `u (-x) = conj (u x)` a.e. -/
lemma ae_neg_eq_conj_of_mem_closure_euclideanDualSet {p : ℝ≥0∞} (hp1 : 1 < p) (hp₂ : p ≤ 2)
    {c : Lp ℂ p.conjExponent (volume : Measure E)}
    {h : Lp ℂ p.conjExponent (volume : Measure E)}
    (hh : h ∈ closure (EuclideanDualSet p c)) :
    ∀ᵐ x : E, (h : E → ℂ) (-x) = starRingEnd ℂ ((h : E → ℂ) x) := by
  have hq_top : p.conjExponent ≠ ∞ := conjExponent_ne_top_of_one_lt hp1
  have h2le : 2 ≤ p.conjExponent := two_le_conjExponent_of_le_two hp1 hp₂
  have hq_zero : p.conjExponent ≠ 0 := (zero_lt_two.trans_le h2le).ne'
  have hw_symm : ∀ w ∈ EuclideanDualSet p c,
      ∀ᵐ x : E, (w : E → ℂ) (-x) = starRingEnd ℂ ((w : E → ℂ) x) := by
    intro w hw
    obtain ⟨d, _, _, _, hw_ae⟩ := hw
    have hw_neg : (fun x : E ↦ (w : E → ℂ) (-x)) =ᵐ[volume]
        fun x : E ↦ 𝓕⁻ (fun ξ : E ↦ (d ξ : ℂ)) (-x) :=
      (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae_eq_comp hw_ae
    filter_upwards [hw_ae, hw_neg] with x hx hneg
    rw [hneg, hx, Real.fourierInv_eq, Real.fourierInv_eq]
    change (∫ ξ : E, (Real.fourierChar ⟪ξ, -x⟫ : ℂ) * (d ξ : ℂ)) =
      starRingEnd ℂ (∫ ξ : E, (Real.fourierChar ⟪ξ, x⟫ : ℂ) * (d ξ : ℂ))
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [map_mul, Complex.conj_ofReal, Real.fourierChar_apply, Real.fourierChar_apply,
      ← Complex.exp_conj]
    congr 2
    simp only [Complex.conj_ofReal, map_mul, inner_neg_right]
    norm_num
  rw [mem_closure_iff_seq_limit] at hh
  obtain ⟨u, hu_mem, hu_tend⟩ := hh
  have h_neg_mem : MemLp (fun x : E ↦ (h : E → ℂ) (-x)) p.conjExponent volume :=
    (Lp.memLp h).comp_measurePreserving (Measure.measurePreserving_neg volume)
  have h_conj_mem : MemLp (fun x : E ↦ starRingEnd ℂ ((h : E → ℂ) x)) p.conjExponent volume := by
    have hm : AEStronglyMeasurable (fun x : E ↦ starRingEnd ℂ ((h : E → ℂ) x)) volume :=
      Complex.conjCLE.continuous.comp_aestronglyMeasurable (Lp.memLp h).aestronglyMeasurable
    rw [MemLp, eLpNorm_congr_norm_ae hm (Lp.memLp h).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ RCLike.norm_conj _)]
    exact (Lp.memLp h).eLpNorm_lt_top
  let h_neg : Lp ℂ p.conjExponent volume := h_neg_mem.toLp _
  let h_conj : Lp ℂ p.conjExponent volume := h_conj_mem.toLp _
  have heq_Lp : h_neg = h_conj := by
    refine eq_of_dist_eq_zero (le_antisymm ?_ dist_nonneg)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu_tend (ε / 2) (half_pos hε)
    have hun_neg_mem : MemLp (fun x : E ↦ (u N : E → ℂ) (-x)) p.conjExponent volume :=
      (Lp.memLp (u N)).comp_measurePreserving (Measure.measurePreserving_neg volume)
    have hun_conj_mem :
        MemLp (fun x : E ↦ starRingEnd ℂ ((u N : E → ℂ) x)) p.conjExponent volume := by
      have hm : AEStronglyMeasurable
          (fun x : E ↦ starRingEnd ℂ ((u N : E → ℂ) x)) volume :=
        Complex.conjCLE.continuous.comp_aestronglyMeasurable
          (Lp.memLp (u N)).aestronglyMeasurable
      rw [MemLp, eLpNorm_congr_norm_ae hm (Lp.memLp (u N)).aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ RCLike.norm_conj _)]
      exact (Lp.memLp (u N)).eLpNorm_lt_top
    let un_neg : Lp ℂ p.conjExponent volume := hun_neg_mem.toLp _
    let un_conj : Lp ℂ p.conjExponent volume := hun_conj_mem.toLp _
    have hdist_neg : dist h_neg h_conj < ε := by
      have hd1 : dist h_neg un_neg = dist h (u N) := by
        have heq_neg : h_neg - un_neg =
            ((Lp.memLp (h - u N)).comp_measurePreserving
              (Measure.measurePreserving_neg volume)).toLp _ := by
          refine Lp.ext ?_
          have h3 := (Measure.measurePreserving_neg (volume : Measure E))
            |>.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_sub h (u N))
          filter_upwards [Lp.coeFn_sub h_neg un_neg, h_neg_mem.coeFn_toLp,
            hun_neg_mem.coeFn_toLp,
            ((Lp.memLp (h - u N)).comp_measurePreserving
              (Measure.measurePreserving_neg volume)).coeFn_toLp, h3] with x hs h1x h2x h4x h3x
          dsimp only [Function.comp_apply] at h3x h4x
          rw [hs, Pi.sub_apply, h1x, h2x, h4x, h3x, Pi.sub_apply]
        rw [dist_eq_norm, heq_neg, dist_eq_norm, Lp.norm_def, Lp.norm_def]
        congr 1
        rw [eLpNorm_congr_ae
          ((Lp.memLp (h - u N)).comp_measurePreserving
            (Measure.measurePreserving_neg volume)).coeFn_toLp]
        exact eLpNorm_comp_measurePreserving
          (Lp.memLp (h - u N)).aestronglyMeasurable (Measure.measurePreserving_neg volume)
      have hd2 : un_neg = un_conj := by
        refine Lp.ext ?_
        filter_upwards [hun_neg_mem.coeFn_toLp, hun_conj_mem.coeFn_toLp,
          hw_symm (u N) (hu_mem N)] with x h1x h2x hsym
        rw [h1x, h2x, hsym]
      have hd3 : dist un_conj h_conj = dist (u N) h := by
        rw [dist_eq_norm, dist_eq_norm, Lp.norm_def, Lp.norm_def]
        congr 1
        refine eLpNorm_congr_norm_ae ?_ ?_ ?_
        · exact (Lp.memLp (un_conj - h_conj)).aestronglyMeasurable
        · exact (Lp.memLp (u N - h)).aestronglyMeasurable
        · filter_upwards [Lp.coeFn_sub un_conj h_conj, hun_conj_mem.coeFn_toLp,
            h_conj_mem.coeFn_toLp, Lp.coeFn_sub (u N) h] with x hs h1x h2x h3x
          rw [hs, Pi.sub_apply, h1x, h2x, h3x, Pi.sub_apply, ← map_sub, RCLike.norm_conj]
      calc dist h_neg h_conj
          ≤ dist h_neg un_neg + dist un_neg h_conj := dist_triangle _ _ _
        _ = dist h (u N) + dist un_neg h_conj := by rw [hd1]
        _ = dist h (u N) + dist (u N) h := by rw [hd2, hd3]
        _ < ε / 2 + ε / 2 := add_lt_add (by simpa [dist_comm] using hN N le_rfl) (hN N le_rfl)
        _ = ε := add_halves ε
    exact le_of_lt (by simpa [add_zero] using hdist_neg)
  have h1 := h_neg_mem.coeFn_toLp
  have h2 := h_conj_mem.coeFn_toLp
  have h3 := Lp.ext_iff.mp heq_Lp
  filter_upwards [h1, h2, h3] with x h1x h2x h3x
  rw [← h1x, ← h2x, h3x]
/-- If `F ∈ L^p(E)` (`1 < p ≤ 2`) satisfies `F(-x) = conj(F(x))` a.e., then `(𝓕_p F)(ξ).im = 0`
almost everywhere on `E`. -/
lemma im_fourierTransformLp_ae_zero_of_neg_eq_conj {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp₂ : p ≤ 2) {F : Lp ℂ p (volume : Measure E)}
    (hsymm : ∀ᵐ x : E, (F : E → ℂ) (-x) = starRingEnd ℂ ((F : E → ℂ) x)) :
    ∀ᵐ ξ : E, ((fourierTransformLp E p hp₂ F : E → ℂ) ξ).im = 0 := by
  have hp_ne_top : p ≠ ∞ := (hp₂.trans_lt ENNReal.ofNat_lt_top).ne
  have h1le_q : (1 : ℝ≥0∞) ≤ p.conjExponent :=
    one_le_two.trans (two_le_conjExponent_of_le_two hp1 hp₂)
  have hconj : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent hp.out
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (fun x ↦ Complex.imCLM.integrableAtFilter_comp
      ((Lp.memLp (fourierTransformLp E p hp₂ F)).locallyIntegrable h1le_q x))
    fun g hg_diff hg_supp ↦ ?_
  let ψ₀ : 𝓓^{⊤}((⊤ : TopologicalSpace.Opens E), ℂ) :=
    { toFun := fun ξ ↦ (g ξ : ℂ)
      contDiff' := Complex.ofRealCLM.contDiff.comp hg_diff
      hasCompactSupport' := hg_supp.comp_left Complex.ofReal_zero
      tsupport_subset' := Set.subset_univ _ }
  let ψ : 𝓢(E, ℂ) := ψ₀.hasCompactSupport.toSchwartzMap ψ₀.contDiff
  have hpair_eq : ∫ x : E, (fourierTransformLp E p hp₂ F : E → ℂ) x * ψ x =
      ∫ x : E, (F : E → ℂ) x * (𝓕 ψ) x := by
    have htd := fourierTransformLp_toTemperedDistribution_eq hp₂ F
    have h1 := congrArg (fun T : 𝓢'(E, ℂ) ↦ T ψ) htd
    rw [Lp.toTemperedDistribution_apply, TemperedDistribution.fourier_apply,
      Lp.toTemperedDistribution_apply] at h1
    simp only [smul_eq_mul] at h1
    simpa [mul_comm] using h1
  have hψ_symm : ∀ x : E, (𝓕 ψ) (-x) = starRingEnd ℂ ((𝓕 ψ) x) := by
    intro x
    change 𝓕 (ψ : E → ℂ) (-x) = starRingEnd ℂ (𝓕 (ψ : E → ℂ) x)
    rw [Real.fourier_eq, Real.fourier_eq, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    change (Real.fourierChar (-⟪ξ, -x⟫) : ℂ) * (g ξ : ℂ) =
      starRingEnd ℂ ((Real.fourierChar (-⟪ξ, x⟫) : ℂ) * (g ξ : ℂ))
    rw [map_mul, Complex.conj_ofReal, Real.fourierChar_apply, Real.fourierChar_apply,
      ← Complex.exp_conj]
    congr 2
    simp only [Complex.conj_ofReal, map_mul, inner_neg_right]
    norm_num
  have hint_im : (∫ x : E, (F : E → ℂ) x * (𝓕 ψ) x).im = 0 := by
    have hconj_int : starRingEnd ℂ (∫ x : E, (F : E → ℂ) x * (𝓕 ψ) x) =
        ∫ x : E, (F : E → ℂ) x * (𝓕 ψ) x := by
      calc starRingEnd ℂ (∫ x : E, (F : E → ℂ) x * (𝓕 ψ) x)
          = ∫ x : E, starRingEnd ℂ ((F : E → ℂ) x * (𝓕 ψ) x) := integral_conj.symm
        _ = ∫ x : E, (F : E → ℂ) (-x) * (𝓕 ψ) (-x) := by
              refine integral_congr_ae ?_
              filter_upwards [hsymm] with x hx
              rw [map_mul, hx, hψ_symm x]
        _ = ∫ x : E, (F : E → ℂ) x * (𝓕 ψ) x :=
              integral_neg_eq_self (μ := volume) (fun x : E ↦ (F : E → ℂ) x * (𝓕 ψ) x)
    exact Complex.conj_eq_iff_im.mp hconj_int
  have hre_comm := Complex.imCLM.integral_comp_comm
    ((Lp.memLp (fourierTransformLp E p hp₂ F)).integrable_mul (ψ.memLp p volume))
  have h0 : ∫ ξ : E, ((fourierTransformLp E p hp₂ F : E → ℂ) ξ).im * g ξ = 0 := by
    have h1 : (∫ x : E, (fourierTransformLp E p hp₂ F : E → ℂ) x * ψ x).im = 0 := by
      rw [hpair_eq, hint_im]
    change Complex.imCLM (∫ ξ : E, ((fourierTransformLp E p hp₂ F : E → ℂ) * (ψ : E → ℂ)) ξ) = 0
      at h1
    rw [← hre_comm] at h1
    refine Eq.trans ?_ h1
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    have hψξ : ψ ξ = (g ξ : ℂ) := rfl
    change ((fourierTransformLp E p hp₂ F : E → ℂ) ξ).im * g ξ =
      ((fourierTransformLp E p hp₂ F : E → ℂ) ξ * (ψ ξ : ℂ)).im
    rw [hψξ, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  simpa [smul_eq_mul, mul_comm] using h0

private lemma isPartialMajorant_minimizer_dualConjugate {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp₂ : p < 2) {c : Lp ℂ p.conjExponent (volume : Measure E)}
    (hK_pos : 0 < euclideanDualInf p c) {h : Lp ℂ p.conjExponent (volume : Measure E)}
    (hh_cl : h ∈ closure (EuclideanDualSet p c))
    (hh_min : ∀ w ∈ closure (EuclideanDualSet p c), ‖h‖ ≤ ‖w‖)
    (hh_norm : ‖h‖ = euclideanDualInf p c) :
    IsPartialMajorant hp₂.le c
      ((((euclideanDualInf p c)⁻¹ ^ p.conjExponent.toReal : ℝ) : ℂ) •
        lpDualConjugateLp hp1 hp₂.le h) := by
  have h2le : 2 ≤ p.conjExponent := two_le_conjExponent_of_le_two hp1 hp₂.le
  have hq_top : p.conjExponent ≠ ∞ := conjExponent_ne_top_of_one_lt hp1
  have hq_ge2 : 2 ≤ p.conjExponent.toReal := ENNReal.toReal_mono hq_top h2le
  have hq_pos : 0 < p.conjExponent.toReal := zero_lt_two.trans_le hq_ge2
  set K : ℝ := euclideanDualInf p c
  set q : ℝ := p.conjExponent.toReal
  let k : Lp ℂ p volume := lpDualConjugateLp hp1 hp₂.le h
  let F₀ : Lp ℂ p volume := ((K⁻¹ ^ q : ℝ) : ℂ) • k
  have hsymm_h := ae_neg_eq_conj_of_mem_closure_euclideanDualSet hp1 hp₂.le hh_cl
  have hsymm_F₀ : ∀ᵐ x : E, (F₀ : E → ℂ) (-x) = starRingEnd ℂ ((F₀ : E → ℂ) x) := by
    have hcoe_k := coeFn_lpDualConjugateLp hp1 hp₂.le h
    have hcoe_k_neg := (Measure.measurePreserving_neg (volume : Measure E))
      |>.quasiMeasurePreserving.ae_eq_comp hcoe_k
    have hcoe_F := Lp.coeFn_smul ((K⁻¹ ^ q : ℝ) : ℂ) k
    have hcoe_F_neg := (Measure.measurePreserving_neg (volume : Measure E))
      |>.quasiMeasurePreserving.ae_eq_comp hcoe_F
    filter_upwards [hsymm_h, hcoe_k, hcoe_k_neg, hcoe_F, hcoe_F_neg] with x hx hk hkn hF hFn
    dsimp only [Function.comp_apply] at hkn hFn
    rw [hFn, Pi.smul_apply, hkn, hx, hF, Pi.smul_apply, hk]
    simp only [smul_eq_mul, map_mul, Complex.conj_ofReal]
    congr 1
    by_cases hz0 : (h : E → ℂ) x = 0
    · have hz0' : starRingEnd ℂ ((h : E → ℂ) x) = 0 := by simp [hz0]
      simp [lpDualConjugate_def, hz0]
    · have hz0' : starRingEnd ℂ ((h : E → ℂ) x) ≠ 0 := by simp [hz0]
      simp only [lpDualConjugate_def, hz0, hz0', ↓reduceIte, RCLike.norm_conj, map_mul,
        Complex.conj_ofReal]
  have him_zero := im_fourierTransformLp_ae_zero_of_neg_eq_conj hp1 hp₂.le hsymm_F₀
  have hvar_dual : ∀ {d : E → ℝ} (hd : IsNonnegBoundedCompactFun d),
      (∀ᵐ ξ : E, (c : E → ℂ) ξ = 0 → d ξ = 0) →
      (∫ ξ : E, ‖(c : E → ℂ) ξ‖ * d ξ = 1) →
      1 ≤ ∫ ξ : E, ((fourierTransformLp E p hp₂.le F₀ : E → ℂ) ξ).re * d ξ := by
    intro d hd hd_supp hd_int
    let w : Lp ℂ p.conjExponent volume := (hd.memLp_fourierInv h2le).toLp _
    have hw_ae : (w : E → ℂ) =ᵐ[volume] 𝓕⁻ (fun ξ : E ↦ (d ξ : ℂ)) :=
      (hd.memLp_fourierInv h2le).coeFn_toLp
    have hw : w ∈ EuclideanDualSet p c := ⟨d, hd, hd_supp, hd_int, hw_ae⟩
    have hray : ∀ t : ℝ, 0 ≤ t →
        ((1 + t)⁻¹ : ℝ) • (h + t • w) ∈ closure (EuclideanDualSet p c) := by
      intro t ht
      rw [mem_closure_iff_seq_limit] at hh_cl ⊢
      obtain ⟨u, hu_mem, hu_tend⟩ := hh_cl
      refine ⟨fun n : ℕ ↦ ((1 + t)⁻¹ : ℝ) • (u n + t • w), ?_, ?_⟩
      · intro n
        have hconv := (convex_euclideanDualSet p c) (hu_mem n) hw
          (by positivity : 0 ≤ (1 + t)⁻¹) (by positivity : 0 ≤ t * (1 + t)⁻¹)
          (by field_simp [show 1 + t ≠ 0 by linarith])
        convert hconv using 1
        module
      · have hcont : Continuous (fun z : Lp ℂ p.conjExponent volume ↦
            ((1 + t)⁻¹ : ℝ) • (z + t • w)) :=
          (continuous_const_smul _).comp (continuous_id.add continuous_const)
        exact hcont.continuousAt.tendsto.comp hu_tend
    have hle_ray : ∀ t : ℝ, 0 ≤ t →
        K ^ q * (1 + t) ^ q ≤ ‖h + t • w‖ ^ q := by
      intro t ht
      have h1t_pos : 0 < 1 + t := by linarith
      have hk_le := hh_min _ (hray t ht)
      rw [hh_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1t_pos.le)] at hk_le
      have hk_le' : K * (1 + t) ≤ ‖h + t • w‖ := by
        have hmul := mul_le_mul_of_nonneg_left hk_le h1t_pos.le
        rwa [mul_inv_cancel_left₀ h1t_pos.ne', mul_comm] at hmul
      calc K ^ q * (1 + t) ^ q = (K * (1 + t)) ^ q :=
            (Real.mul_rpow hK_pos.le h1t_pos.le).symm
        _ ≤ ‖h + t • w‖ ^ q :=
            Real.rpow_le_rpow (by positivity) hk_le' hq_pos.le
    have hderiv_lhs : HasDerivAt (fun t : ℝ ↦ K ^ q * (1 + t) ^ q) (q * K ^ q) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
      have h2 := h1.rpow_const (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0)) (p := q)
      have h3 := h2.const_mul (K ^ q)
      convert h3 using 1; simp; ring
    have hderiv_rhs := hasDerivAt_lpNorm_rpow hp1 hp₂ h w
    have hslope_le : q * K ^ q ≤
        q * (∫ x : E, starRingEnd ℂ ((k : E → ℂ) x) * (w : E → ℂ) x).re := by
      refine le_of_tendsto_of_tendsto
        (hderiv_lhs.tendsto_slope_zero.mono_left
          (nhdsWithin_mono 0 fun x (hx : x ∈ Set.Ioi 0) ↦ hx.ne'))
        (hderiv_rhs.tendsto_slope_zero.mono_left
          (nhdsWithin_mono 0 fun x (hx : x ∈ Set.Ioi 0) ↦ hx.ne'))
        (eventually_nhdsWithin_of_forall fun t (ht : t ∈ Set.Ioi 0) ↦ ?_)
      have ht' : 0 < t := ht
      simp only [zero_add, add_zero, zero_smul, Real.one_rpow, mul_one, hh_norm, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hle_ray t ht'.le) (K ^ q))
        (inv_nonneg.mpr ht'.le)
    have hk_re : K ^ q ≤
        (∫ ξ : E, (fourierTransformLp E p hp₂.le k : E → ℂ) ξ * (d ξ : ℂ)).re := by
      have h1 := le_of_mul_le_mul_left hslope_le hq_pos
      rw [parseval_fourierTransformLp hp1 hp₂.le hd hw_ae k]
      have hconj_int : starRingEnd ℂ (∫ x : E, (k : E → ℂ) x * starRingEnd ℂ ((w : E → ℂ) x)) =
          ∫ x : E, starRingEnd ℂ ((k : E → ℂ) x) * (w : E → ℂ) x := by
        rw [← integral_conj]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp [map_mul]
      have heq_re : (∫ x : E, (k : E → ℂ) x * starRingEnd ℂ ((w : E → ℂ) x)).re =
          (∫ x : E, starRingEnd ℂ ((k : E → ℂ) x) * (w : E → ℂ) x).re := by
        rw [← hconj_int, Complex.conj_re]
      linarith
    have hscale : (fourierTransformLp E p hp₂.le F₀ : E → ℂ) =ᵐ[volume]
        fun ξ : E ↦ ((K⁻¹ ^ q : ℝ) : ℂ) * (fourierTransformLp E p hp₂.le k : E → ℂ) ξ := by
      change (fourierTransformLp E p hp₂.le ((K⁻¹ ^ q : ℝ) • k) : E → ℂ) =ᵐ[volume] _
      rw [ContinuousLinearMap.map_smul_of_tower]
      filter_upwards [Lp.coeFn_smul (K⁻¹ ^ q : ℝ) (fourierTransformLp E p hp₂.le k)]
        with ξ hξ
      rw [hξ, Pi.smul_apply, Complex.real_smul]
    have hint_scale : (∫ ξ : E, (fourierTransformLp E p hp₂.le F₀ : E → ℂ) ξ * (d ξ : ℂ)).re =
        K⁻¹ ^ q * (∫ ξ : E, (fourierTransformLp E p hp₂.le k : E → ℂ) ξ * (d ξ : ℂ)).re := by
      have hint_eq' : ∫ ξ : E, (fourierTransformLp E p hp₂.le F₀ : E → ℂ) ξ * (d ξ : ℂ) =
          ((K⁻¹ ^ q : ℝ) : ℂ) *
            ∫ ξ : E, (fourierTransformLp E p hp₂.le k : E → ℂ) ξ * (d ξ : ℂ) := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hscale] with ξ hξ
        rw [hξ, mul_assoc]
      rw [hint_eq', Complex.re_ofReal_mul]
    have h1_le_re : 1 ≤ (∫ ξ : E, (fourierTransformLp E p hp₂.le F₀ : E → ℂ) ξ * (d ξ : ℂ)).re := by
      rw [hint_scale]
      have hinv_mul : K⁻¹ ^ q * K ^ q = 1 := by
        rw [← Real.mul_rpow (inv_nonneg.mpr hK_pos.le) hK_pos.le,
          inv_mul_cancel₀ hK_pos.ne', Real.one_rpow]
      calc 1 = K⁻¹ ^ q * K ^ q := hinv_mul.symm
        _ ≤ K⁻¹ ^ q * (∫ ξ : E, (fourierTransformLp E p hp₂.le k : E → ℂ) ξ * (d ξ : ℂ)).re :=
            mul_le_mul_of_nonneg_left hk_re (Real.rpow_nonneg (inv_nonneg.mpr hK_pos.le) _)
    have : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent hp.out
    have hre_comm := Complex.reCLM.integral_comp_comm
      ((Lp.memLp (fourierTransformLp E p hp₂.le F₀)).integrable_mul
        (hd.memLp_ofReal (q := p)))
    dsimp only [Pi.mul_apply] at hre_comm
    change 1 ≤ Complex.reCLM
      (∫ ξ : E, (fourierTransformLp E p hp₂.le F₀ : E → ℂ) ξ * (d ξ : ℂ)) at h1_le_re
    rw [← hre_comm] at h1_le_re
    refine h1_le_re.trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    change ((fourierTransformLp E p hp₂.le F₀ : E → ℂ) ξ * (d ξ : ℂ)).re =
      ((fourierTransformLp E p hp₂.le F₀ : E → ℂ) ξ).re * d ξ
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hdom_ae : ∀ᵐ ξ : E, (c : E → ℂ) ξ ≠ 0 →
      ‖(c : E → ℂ) ξ‖ ≤ ((fourierTransformLp E p hp₂.le F₀ : E → ℂ) ξ).re := by
    rw [ae_iff]
    by_contra hnull
    push Not at hnull
    obtain ⟨c₀, hc₀_meas, hc₀_ae⟩ := (Lp.memLp c).aestronglyMeasurable
    obtain ⟨g₀, hg₀_meas, hg₀_ae⟩ :=
      (Lp.memLp (fourierTransformLp E p hp₂.le F₀)).aestronglyMeasurable
    have hex : ∃ (N m₁ m₂ : ℕ),
        0 < volume (Metric.closedBall (0 : E) (N + 1 : ℝ) ∩
          {ξ : E | 1 / (m₁ + 1 : ℝ) ≤ ‖c₀ ξ‖ ∧
            (g₀ ξ).re + 1 / (m₂ + 1 : ℝ) ≤ ‖c₀ ξ‖}) := by
      by_contra! hall
      have hsub : {ξ : E | (c : E → ℂ) ξ ≠ 0 ∧
          ((fourierTransformLp E p hp₂.le F₀ : E → ℂ) ξ).re < ‖(c : E → ℂ) ξ‖} ⊆
          ({ξ : E | (c : E → ℂ) ξ ≠ c₀ ξ} ∪
            {ξ : E | (fourierTransformLp E p hp₂.le F₀ : E → ℂ) ξ ≠ g₀ ξ}) ∪
          ⋃ (N : ℕ) (m₁ : ℕ) (m₂ : ℕ),
            Metric.closedBall (0 : E) (N + 1 : ℝ) ∩
              {ξ : E | 1 / (m₁ + 1 : ℝ) ≤ ‖c₀ ξ‖ ∧
                (g₀ ξ).re + 1 / (m₂ + 1 : ℝ) ≤ ‖c₀ ξ‖} := by
        intro ξ hξ
        by_cases hc_eq : (c : E → ℂ) ξ = c₀ ξ
        · by_cases hg_eq : (fourierTransformLp E p hp₂.le F₀ : E → ℂ) ξ = g₀ ξ
          · right
            obtain ⟨N, hN⟩ := exists_nat_ge ‖ξ‖
            obtain ⟨m₁, hm₁⟩ := exists_nat_gt (‖c₀ ξ‖⁻¹)
            have hc₀_pos : 0 < ‖c₀ ξ‖ := norm_pos_iff.mpr (hc_eq ▸ hξ.1)
            have hgap_pos : 0 < ‖c₀ ξ‖ - (g₀ ξ).re := by
              rw [← hc_eq, ← hg_eq]; linarith [hξ.2]
            obtain ⟨m₂, hm₂⟩ := exists_nat_gt ((‖c₀ ξ‖ - (g₀ ξ).re)⁻¹)
            refine Set.mem_iUnion.mpr ⟨N, Set.mem_iUnion.mpr
              ⟨m₁, Set.mem_iUnion.mpr ⟨m₂, ?_, ?_, ?_⟩⟩⟩
            · rw [Metric.mem_closedBall, dist_zero_right]; linarith
            · simp only [one_div]
              rw [inv_le_comm₀ (Nat.cast_add_one_pos m₁) hc₀_pos]
              linarith
            · simp only [one_div]
              have hinv2 : ((m₂ : ℝ) + 1)⁻¹ ≤ ‖c₀ ξ‖ - (g₀ ξ).re := by
                rw [inv_le_comm₀ (Nat.cast_add_one_pos m₂) hgap_pos]
                linarith
              linarith
          · left; right; exact hg_eq
        · left; left; exact hc_eq
      have hzero : volume {ξ : E | (c : E → ℂ) ξ ≠ 0 ∧
          ((fourierTransformLp E p hp₂.le F₀ : E → ℂ) ξ).re < ‖(c : E → ℂ) ξ‖} = 0 := by
        refine measure_mono_null hsub (measure_union_null (measure_union_null ?_ ?_) ?_)
        · exact ae_iff.mp hc₀_ae
        · exact ae_iff.mp hg₀_ae
        · exact measure_iUnion_null fun N ↦ measure_iUnion_null fun m₁ ↦
            measure_iUnion_null fun m₂ ↦ le_antisymm (hall N m₁ m₂) (by positivity)
      exact absurd hzero hnull
    obtain ⟨N, m₁, m₂, hA_pos⟩ := hex
    let A : Set E := Metric.closedBall (0 : E) (N + 1 : ℝ) ∩
      {ξ : E | 1 / (m₁ + 1 : ℝ) ≤ ‖c₀ ξ‖ ∧ (g₀ ξ).re + 1 / (m₂ + 1 : ℝ) ≤ ‖c₀ ξ‖}
    have hA_meas : MeasurableSet A :=
      measurableSet_closedBall.inter
        ((measurableSet_le measurable_const hc₀_meas.norm.measurable).inter
          (measurableSet_le ((Complex.measurable_re.comp hg₀_meas.measurable).add measurable_const)
            hc₀_meas.norm.measurable))
    have hA_fin : volume A < ∞ :=
      lt_of_le_of_lt (measure_mono Set.inter_subset_left)
        (ProperSpace.isCompact_closedBall (0 : E) (N + 1 : ℝ)).measure_lt_top
    let d₀ : E → ℝ := A.indicator (1 : E → ℝ)
    have hd₀ : IsNonnegBoundedCompactFun d₀ := by
      refine ⟨measurable_const.indicator hA_meas,
        fun ξ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ξ,
        ⟨1, fun ξ ↦ by by_cases hξ : ξ ∈ A <;> simp [d₀, hξ]⟩, ?_⟩
      refine (Metric.isBounded_closedBall (x := (0 : E)) (r := (N + 1 : ℝ))).subset ?_
      intro ξ hξ
      by_contra hnot
      exact hξ (Set.indicator_of_notMem (fun hA : ξ ∈ A ↦ hnot hA.1) _)
    set I : ℝ := ∫ ξ : E, ‖(c : E → ℂ) ξ‖ * d₀ ξ
    have hI_pos : 0 < I := by
      have hint_ind : Integrable
          (A.indicator (fun _ : E ↦ (1 / (m₁ + 1 : ℝ)))) volume :=
        (integrableOn_const hA_fin.ne).integrable_indicator hA_meas
      have hint_c : Integrable (fun ξ : E ↦ ‖(c : E → ℂ) ξ‖ * d₀ ξ) volume := by
        have h := (Lp.memLp c).integrable_mul (hd₀.memLp_ofReal (q := p))
        refine h.norm.congr (Eventually.of_forall fun ξ ↦ ?_)
        simp only [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd₀.2.1 _)]
      have hle_int : ∫ ξ : E, A.indicator (fun _ : E ↦ (1 / (m₁ + 1 : ℝ))) ξ ≤ I := by
        refine integral_mono_ae hint_ind hint_c ?_
        filter_upwards [hc₀_ae] with ξ hξ
        by_cases hξA : ξ ∈ A
        · simp only [d₀, Set.indicator_of_mem hξA, Pi.one_apply, mul_one, hξ]
          exact hξA.2.1
        · simp [d₀, hξA]
      rw [integral_indicator hA_meas, setIntegral_const, smul_eq_mul] at hle_int
      have hpos1 : 0 < volume.real A * (1 / (m₁ + 1 : ℝ)) :=
        mul_pos (ENNReal.toReal_pos hA_pos.ne' hA_fin.ne) (by positivity)
      linarith
    let d : E → ℝ := fun ξ ↦ I⁻¹ * d₀ ξ
    have hd : IsNonnegBoundedCompactFun d := by
      rcases hd₀ with ⟨hm0, hnn0, ⟨M0, hle0⟩, hsupp0⟩
      refine ⟨hm0.const_mul _, fun ξ ↦ mul_nonneg (inv_nonneg.mpr hI_pos.le) (hnn0 ξ),
        ⟨I⁻¹ * max M0 0, fun ξ ↦ mul_le_mul_of_nonneg_left
          ((hle0 ξ).trans (le_max_left _ _)) (inv_nonneg.mpr hI_pos.le)⟩, ?_⟩
      refine hsupp0.subset fun ξ hξ ↦ ?_
      intro h0
      exact hξ (by simp [d, h0])
    have hd_supp : ∀ᵐ ξ : E, (c : E → ℂ) ξ = 0 → d ξ = 0 := by
      filter_upwards [hc₀_ae] with ξ hξ hc0
      by_cases hξA : ξ ∈ A
      · exfalso
        have hpos : 0 < ‖c₀ ξ‖ := lt_of_lt_of_le (by positivity) hξA.2.1
        rw [← hξ, hc0, norm_zero] at hpos
        exact lt_irrefl 0 hpos
      · simp [d, d₀, hξA]
    have hd_int : ∫ ξ : E, ‖(c : E → ℂ) ξ‖ * d ξ = 1 := by
      have heq : (fun ξ : E ↦ ‖(c : E → ℂ) ξ‖ * d ξ) =
          fun ξ : E ↦ I⁻¹ * (‖(c : E → ℂ) ξ‖ * d₀ ξ) := by
        ext ξ; dsimp [d]; ring
      rw [heq, integral_const_mul, inv_mul_cancel₀ hI_pos.ne']
    have h1_le := hvar_dual hd hd_supp hd_int
    have hint_F : Integrable
        (fun ξ : E ↦ ((fourierTransformLp E p hp₂.le F₀ : E → ℂ) ξ).re * d ξ) volume := by
      have h := (Lp.memLp (fourierTransformLp E p hp₂.le F₀)).integrable_mul
        (hd.memLp_ofReal (q := p))
      have hre := Complex.reCLM.integrable_comp h
      refine hre.congr (Eventually.of_forall fun ξ ↦ ?_)
      change ((fourierTransformLp E p hp₂.le F₀ : E → ℂ) ξ * (d ξ : ℂ)).re =
        ((fourierTransformLp E p hp₂.le F₀ : E → ℂ) ξ).re * d ξ
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hint_c : Integrable (fun ξ : E ↦ ‖(c : E → ℂ) ξ‖ * d ξ) volume := by
      have h := (Lp.memLp c).integrable_mul (hd.memLp_ofReal (q := p))
      refine h.norm.congr (Eventually.of_forall fun ξ ↦ ?_)
      simp only [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd.2.1 _)]
    have hint_rhs : Integrable
        (fun ξ : E ↦ ‖(c : E → ℂ) ξ‖ * d ξ -
          A.indicator (fun _ : E ↦ I⁻¹ * (1 / (m₂ + 1 : ℝ))) ξ) volume :=
      hint_c.sub ((integrableOn_const hA_fin.ne).integrable_indicator hA_meas)
    have hlt_one : ∫ ξ : E, ((fourierTransformLp E p hp₂.le F₀ : E → ℂ) ξ).re * d ξ < 1 := by
      have hmono := integral_mono_ae hint_F hint_rhs ?_
      · rw [integral_sub hint_c ((integrableOn_const hA_fin.ne).integrable_indicator hA_meas),
          hd_int, integral_indicator hA_meas, setIntegral_const, smul_eq_mul] at hmono
        have hpos2 : 0 < volume.real A * (I⁻¹ * (1 / (m₂ + 1 : ℝ))) :=
          mul_pos (ENNReal.toReal_pos hA_pos.ne' hA_fin.ne)
            (mul_pos (inv_pos.mpr hI_pos) (by positivity))
        linarith
      · filter_upwards [hc₀_ae, hg₀_ae] with ξ hξc hξg
        by_cases hξA : ξ ∈ A
        · simp only [d, d₀, Set.indicator_of_mem hξA, Pi.one_apply, mul_one, hξc, hξg]
          have hgap := hξA.2.2
          have hinv_nn : 0 ≤ I⁻¹ := inv_nonneg.mpr hI_pos.le
          nlinarith
        · simp [d, d₀, hξA]
    linarith
  filter_upwards [him_zero, hdom_ae] with ξ him hdom hc0
  exact ⟨him, hdom hc0⟩

/-- **Appendix A, Lemma A.2 (`main.tex:1761-1787`, existence criterion)**:
for `1 < p < 2` and `c ∈ L^{p'}(E)` with `‖c‖ ≠ 0`, `č` admits a partial majorant in `L^p(E)`
if and only if `0 < euclideanDualInf p c`. -/
theorem exists_isPartialMajorant_iff_pos {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp1 : 1 < p) (hp₂ : p < 2)
    {c : Lp ℂ p.conjExponent (volume : Measure E)} (hc : ‖c‖ ≠ 0) :
    (∃ F : Lp ℂ p (volume : Measure E), IsPartialMajorant hp₂.le c F) ↔
      0 < euclideanDualInf p c := by
  constructor
  · rintro ⟨F, hF⟩
    obtain ⟨w₀, hw₀⟩ := euclideanDualSet_nonempty hp1 hp₂.le hc
    have h1 := one_le_norm_mul_of_isPartialMajorant hp1 hp₂.le hF hw₀
    have hF_pos : 0 < ‖F‖ := by
      by_contra! hle0
      have hF0 : ‖F‖ = 0 := le_antisymm hle0 (norm_nonneg F)
      rw [hF0, zero_mul] at h1
      linarith
    have hle_inf : 1 / ‖F‖ ≤ euclideanDualInf p c := by
      refine le_csInf ((euclideanDualSet_nonempty hp1 hp₂.le hc).image _) ?_
      rintro _ ⟨w, hw, rfl⟩
      rw [div_le_iff₀ hF_pos, mul_comm]
      exact one_le_norm_mul_of_isPartialMajorant hp1 hp₂.le hF hw
    exact lt_of_lt_of_le (one_div_pos.mpr hF_pos) hle_inf
  · intro hK_pos
    obtain ⟨h, ⟨hh_cl, hh_min, hh_norm⟩, _⟩ :=
      existsUnique_norm_minimizer_closure_euclideanDualSet hp1 hp₂ hc
    exact ⟨_, isPartialMajorant_minimizer_dualConjugate hp1 hp₂ hK_pos hh_cl hh_min hh_norm⟩

/-- **Appendix A, Lemma A.2**:
for `1 < p < 2` and `c ∈ L^{p'}(E)` with `‖c‖ ≠ 0` and `0 < K_p(c)`, there exists a unique
minimal-norm partial majorant `F₀ ∈ L^p(E)` of `č`, given by
`F₀ = K_p(c)^{-p'} h |h|^{p'-2}` where `h ∈ \overline{R(c)}` is the unique element of minimal
`L^{p'}` norm, satisfying `‖F₀‖_p = 1 / K_p(c)` and `dsupport (𝓕 h) ⊆ dsupport c`. -/
theorem lemma_continuous_norm {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp1 : 1 < p) (hp₂ : p < 2)
    {c : Lp ℂ p.conjExponent (volume : Measure E)} (hc : ‖c‖ ≠ 0)
    (hK_pos : 0 < euclideanDualInf p c) :
    ∃ (h : Lp ℂ p.conjExponent (volume : Measure E))
      (F₀ : Lp ℂ p (volume : Measure E)),
      h ∈ closure (EuclideanDualSet p c) ∧
      (∀ w ∈ closure (EuclideanDualSet p c), ‖h‖ ≤ ‖w‖) ∧
      ‖h‖ = euclideanDualInf p c ∧
      F₀ = (((euclideanDualInf p c)⁻¹ ^ p.conjExponent.toReal : ℝ) : ℂ) •
        lpDualConjugateLp hp1 hp₂.le h ∧
      IsPartialMajorant hp₂.le c F₀ ∧
      (∀ F : Lp ℂ p (volume : Measure E), IsPartialMajorant hp₂.le c F → ‖F₀‖ ≤ ‖F‖) ∧
      (∀ F : Lp ℂ p (volume : Measure E), IsPartialMajorant hp₂.le c F →
        ‖F‖ = ‖F₀‖ → F = F₀) ∧
      ‖F₀‖ = 1 / euclideanDualInf p c ∧
      Distribution.dsupport (𝓕 (Lp.toTemperedDistribution h) : 𝓢'(E, ℂ)) ⊆
        Distribution.dsupport (Lp.toTemperedDistribution c : 𝓢'(E, ℂ)) := by
  have h2le : 2 ≤ p.conjExponent := two_le_conjExponent_of_le_two hp1 hp₂.le
  have hq_top : p.conjExponent ≠ ∞ := conjExponent_ne_top_of_one_lt hp1
  have hp_top : p ≠ ∞ := (hp₂.trans ENNReal.ofNat_lt_top).ne
  have hq_ge2 : 2 ≤ p.conjExponent.toReal := ENNReal.toReal_mono hq_top h2le
  have hq_pos : 0 < p.conjExponent.toReal := zero_lt_two.trans_le hq_ge2
  obtain ⟨h, ⟨hh_cl, hh_min, hh_norm⟩, _⟩ :=
    existsUnique_norm_minimizer_closure_euclideanDualSet hp1 hp₂ hc
  set K : ℝ := euclideanDualInf p c
  set q : ℝ := p.conjExponent.toReal
  let F₀ : Lp ℂ p volume := ((K⁻¹ ^ q : ℝ) : ℂ) • lpDualConjugateLp hp1 hp₂.le h
  have hF₀_norm : ‖F₀‖ = 1 / K := by
    change ‖(K⁻¹ ^ q : ℝ) • lpDualConjugateLp hp1 hp₂.le h‖ = 1 / K
    rw [norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg (inv_nonneg.mpr hK_pos.le) _),
      norm_lpDualConjugateLp hp1 hp₂.le h, hh_norm,
      Real.inv_rpow hK_pos.le, ← Real.rpow_neg hK_pos.le,
      ← Real.rpow_add hK_pos, show -q + (q - 1) = -1 by ring, Real.rpow_neg_one, one_div]
  have hF₀_min : ∀ F : Lp ℂ p volume, IsPartialMajorant hp₂.le c F → ‖F₀‖ ≤ ‖F‖ := by
    intro F hF
    rw [hF₀_norm]
    have hF_pos : 0 < ‖F‖ := by
      by_contra! hle0
      have hF0 : ‖F‖ = 0 := le_antisymm hle0 (norm_nonneg F)
      obtain ⟨w₀, hw₀⟩ := euclideanDualSet_nonempty hp1 hp₂.le hc
      have h1 := one_le_norm_mul_of_isPartialMajorant hp1 hp₂.le hF hw₀
      rw [hF0, zero_mul] at h1
      linarith
    have hinf_ge : 1 / ‖F‖ ≤ K := by
      refine le_csInf
        ((euclideanDualSet_nonempty hp1 hp₂.le hc).image
          (fun w : Lp ℂ p.conjExponent volume ↦ ‖w‖)) ?_
      rintro _ ⟨w, hw, rfl⟩
      rw [div_le_iff₀ hF_pos, mul_comm]
      exact one_le_norm_mul_of_isPartialMajorant hp1 hp₂.le hF hw
    exact (div_le_comm₀ hF_pos hK_pos).mp hinf_ge
  have hF₀_maj : IsPartialMajorant hp₂.le c F₀ :=
    isPartialMajorant_minimizer_dualConjugate hp1 hp₂ hK_pos hh_cl hh_min hh_norm
  have hF₀_uniq : ∀ F : Lp ℂ p volume, IsPartialMajorant hp₂.le c F → ‖F‖ = ‖F₀‖ → F = F₀ := by
    intro F hF hF_norm
    by_contra hne
    let : UniformConvexSpace (Lp ℂ p (volume : Measure E)) := Lp.uniformConvexSpace hp1 hp_top
    have hmid_maj : IsPartialMajorant hp₂.le c ((1 / 2 : ℝ) • F + (1 / 2 : ℝ) • F₀) := by
      have hlin : fourierTransformLp E p hp₂.le ((1 / 2 : ℝ) • F + (1 / 2 : ℝ) • F₀) =
          (1 / 2 : ℝ) • fourierTransformLp E p hp₂.le F +
            (1 / 2 : ℝ) • fourierTransformLp E p hp₂.le F₀ := by
        rw [map_add, ContinuousLinearMap.map_smul_of_tower,
          ContinuousLinearMap.map_smul_of_tower]
      have hae := Lp.coeFn_add ((1 / 2 : ℝ) • fourierTransformLp E p hp₂.le F)
        ((1 / 2 : ℝ) • fourierTransformLp E p hp₂.le F₀)
      have hs1 := Lp.coeFn_smul (1 / 2 : ℝ) (fourierTransformLp E p hp₂.le F)
      have hs2 := Lp.coeFn_smul (1 / 2 : ℝ) (fourierTransformLp E p hp₂.le F₀)
      filter_upwards [hF, hF₀_maj, hae, hs1, hs2] with ξ h1 h2 hadd hsm1 hsm2 hc0
      rw [hlin, hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply,
        Complex.real_smul, Complex.real_smul]
      have him : (((1 / 2 : ℝ) : ℂ) * (fourierTransformLp E p hp₂.le F : E → ℂ) ξ +
          ((1 / 2 : ℝ) : ℂ) * (fourierTransformLp E p hp₂.le F₀ : E → ℂ) ξ).im = 0 := by
        simp [(h1 hc0).1, (h2 hc0).1]
      have hre : ‖(c : E → ℂ) ξ‖ ≤
          (((1 / 2 : ℝ) : ℂ) * (fourierTransformLp E p hp₂.le F : E → ℂ) ξ +
            ((1 / 2 : ℝ) : ℂ) * (fourierTransformLp E p hp₂.le F₀ : E → ℂ) ξ).re := by
        simp only [Complex.add_re, Complex.re_ofReal_mul]
        linarith [(h1 hc0).2, (h2 hc0).2]
      exact ⟨him, hre⟩
    have hmid_ge : 1 / K ≤ ‖(1 / 2 : ℝ) • F + (1 / 2 : ℝ) • F₀‖ := hF₀_norm ▸ hF₀_min _ hmid_maj
    have hinv_pos : 0 < 1 / K := one_div_pos.mpr hK_pos
    have hdiff_pos : 0 < ‖K • F - K • F₀‖ := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hK_pos.le]
      exact mul_pos hK_pos (norm_sub_pos_iff.mpr hne)
    obtain ⟨δ, hδ_pos, huc⟩ := UniformConvexSpace.uniform_convex
      (E := Lp ℂ p (volume : Measure E)) hdiff_pos
    have hsum_le := huc
      (by
        rw [norm_smul, Real.norm_of_nonneg hK_pos.le, hF_norm, hF₀_norm,
          mul_one_div_cancel hK_pos.ne'])
      (by
        rw [norm_smul, Real.norm_of_nonneg hK_pos.le, hF₀_norm,
          mul_one_div_cancel hK_pos.ne'])
      le_rfl
    have hmid_eq : (1 / 2 : ℝ) • (K • F + K • F₀) = K • ((1 / 2 : ℝ) • F + (1 / 2 : ℝ) • F₀) := by
      module
    have hmid_lt : ‖(1 / 2 : ℝ) • (K • F + K • F₀)‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith
    rw [hmid_eq, norm_smul, Real.norm_of_nonneg hK_pos.le] at hmid_lt
    have : 1 ≤ K * ‖(1 / 2 : ℝ) • F + (1 / 2 : ℝ) • F₀‖ := by
      rw [one_div] at hmid_ge
      calc 1 = K * K⁻¹ := (mul_inv_cancel₀ hK_pos.ne').symm
        _ ≤ K * ‖(1 / 2 : ℝ) • F + (1 / 2 : ℝ) • F₀‖ := mul_le_mul_of_nonneg_left hmid_ge hK_pos.le
    linarith
  exact ⟨h, F₀, hh_cl, hh_min, hh_norm, rfl, hF₀_maj, hF₀_min, hF₀_uniq, hF₀_norm,
    dsupport_fourier_subset_of_mem_closure_euclideanDualSet hp1 hp₂.le hh_cl⟩

end LemmaA2

section TheoremA1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For `j ≥ 2`, the special exponent `p = 2j / (2j - 1)` is strictly less than `2`. -/
lemma specialExponent_lt_two {j : ℕ} (hj : 2 ≤ j) : specialExponent j < 2 := by
  rw [specialExponent_def]
  rw [ENNReal.div_lt_iff (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
    (Or.inl (ENNReal.natCast_ne_top _))]
  exact_mod_cast (show 2 * j < 2 * (2 * j - 1) by omega)

/-- For `j ≥ 2`, `specialExponent j ≤ 2`. -/
lemma specialExponent_le_two {j : ℕ} (hj : 2 ≤ j) : specialExponent j ≤ 2 :=
  (specialExponent_lt_two hj).le

/-- Pointwise integer majorant power `z ↦ z^j (conj z)^{j-1}` (Appendix A). -/
def lpIntegerMajorantPower (j : ℕ) (z : ℂ) : ℂ :=
  z ^ j * (starRingEnd ℂ z) ^ (j - 1)

theorem lpIntegerMajorantPower_apply (j : ℕ) (z : ℂ) :
    lpIntegerMajorantPower j z = z ^ j * (starRingEnd ℂ z) ^ (j - 1) := by rfl

lemma lpIntegerMajorantPower_eq_primalOfDualPointwise {j : ℕ} (hj : 1 ≤ j) (z : ℂ) :
    lpIntegerMajorantPower j z = primalOfDualPointwise j z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [lpIntegerMajorantPower_apply, primalOfDualPointwise_def, Nat.succ_sub_one,
    pow_succ, mul_right_comm, ← mul_pow,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, ← pow_mul,
    ← Complex.ofReal_pow]

lemma lpIntegerMajorantPower_eq_lpDualConjugate {j : ℕ} (hj : 1 ≤ j) (z : ℂ) :
    lpIntegerMajorantPower j z = lpDualConjugate (2 * (j : ℝ)) z := by
  rw [lpIntegerMajorantPower_eq_primalOfDualPointwise hj, primalOfDualPointwise_def,
    lpDualConjugate_def]
  by_cases hz : z = 0
  · subst hz; simp
  · simp only [hz, ↓reduceIte]
    congr 2
    rw [← Real.rpow_natCast]
    congr 1
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hj, Nat.cast_one]
    ring

lemma lpIntegerMajorantPower_smul {j : ℕ} (hj : 1 ≤ j) (r : ℝ) (z : ℂ) :
    lpIntegerMajorantPower j ((r : ℂ) * z) =
      ((r ^ (2 * j - 1) : ℝ) : ℂ) * lpIntegerMajorantPower j z := by
  simp only [lpIntegerMajorantPower_apply, map_mul, Complex.conj_ofReal, mul_pow]
  have hexp : 2 * j - 1 = j + (j - 1) := by omega
  rw [hexp, pow_add, Complex.ofReal_mul]
  push_cast
  ring

lemma norm_lpIntegerMajorantPower {j : ℕ} (hj : 1 ≤ j) (z : ℂ) :
    ‖lpIntegerMajorantPower j z‖ = ‖z‖ ^ (2 * j - 1) := by
  rw [lpIntegerMajorantPower_eq_primalOfDualPointwise hj, norm_primalOfDualPointwise hj]

private lemma norm_pow_sub_pow_le_max (k : ℕ) (z w : ℂ) :
    ‖z ^ k - w ^ k‖ ≤ (k : ℝ) * (max ‖z‖ ‖w‖) ^ (k - 1) * ‖z - w‖ := by
  set M : ℝ := max ‖z‖ ‖w‖
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg z) (le_max_left _ _)
  have hzM : ‖z‖ ≤ M := le_max_left _ _
  have hwM : ‖w‖ ≤ M := le_max_right _ _
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : z ^ (k + 1) - w ^ (k + 1) = (z - w) * z ^ k + w * (z ^ k - w ^ k) := by
      rw [pow_succ', pow_succ]; ring
    calc ‖z ^ (k + 1) - w ^ (k + 1)‖
        ≤ ‖(z - w) * z ^ k‖ + ‖w * (z ^ k - w ^ k)‖ := by rw [hsplit]; exact norm_add_le _ _
      _ = ‖z‖ ^ k * ‖z - w‖ + ‖w‖ * ‖z ^ k - w ^ k‖ := by
            rw [norm_mul, norm_pow, mul_comm ‖z - w‖, norm_mul]
      _ ≤ M ^ k * ‖z - w‖ + M * ((k : ℝ) * M ^ (k - 1) * ‖z - w‖) := by
            gcongr
      _ = ((k : ℝ) + 1) * M ^ k * ‖z - w‖ := by
            rcases eq_or_ne k 0 with rfl | hk0
            · simp
            · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
              have hMp : M * M ^ (k - 1) = M ^ k := by
                rw [← pow_succ', Nat.sub_add_cancel hk1]
              calc M ^ k * ‖z - w‖ + M * ((k : ℝ) * M ^ (k - 1) * ‖z - w‖)
                  = M ^ k * ‖z - w‖ + (k : ℝ) * (M * M ^ (k - 1)) * ‖z - w‖ := by ring
                _ = ((k : ℝ) + 1) * M ^ k * ‖z - w‖ := by rw [hMp]; ring
      _ = (((k + 1 : ℕ) : ℝ)) * M ^ (k + 1 - 1) * ‖z - w‖ := by
            simp [Nat.cast_add, Nat.cast_one]

private lemma max_pow_le_add_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    (max a b) ^ m ≤ a ^ m + b ^ m := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab]
    exact le_add_of_nonneg_left (pow_nonneg ha m)
  · rw [max_eq_left hba]
    exact le_add_of_nonneg_right (pow_nonneg hb m)

lemma norm_lpIntegerMajorantPower_sub_le {j : ℕ} (hj : 2 ≤ j) (z w : ℂ) :
    ‖lpIntegerMajorantPower j z - lpIntegerMajorantPower j w‖ ≤
      (2 * (j : ℝ) - 1) * (‖z‖ ^ (2 * j - 2) + ‖w‖ ^ (2 * j - 2)) * ‖z - w‖ := by
  set M : ℝ := max ‖z‖ ‖w‖
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg z) (le_max_left _ _)
  have hzM : ‖z‖ ≤ M := le_max_left _ _
  have hwM : ‖w‖ ≤ M := le_max_right _ _
  have hsplit : lpIntegerMajorantPower j z - lpIntegerMajorantPower j w =
      (z ^ j - w ^ j) * (starRingEnd ℂ z) ^ (j - 1) +
        w ^ j * ((starRingEnd ℂ z) ^ (j - 1) - (starRingEnd ℂ w) ^ (j - 1)) := by
    simp only [lpIntegerMajorantPower_apply]; ring
  have h1 := norm_pow_sub_pow_le_max j z w
  have h2 := norm_pow_sub_pow_le_max (j - 1) (starRingEnd ℂ z) (starRingEnd ℂ w)
  simp only [RCLike.norm_conj, ← map_sub] at h2
  have hexp1 : (j - 1) + (j - 1) = 2 * j - 2 := by omega
  have hexp2 : j + (j - 2) = 2 * j - 2 := by omega
  have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
  calc ‖lpIntegerMajorantPower j z - lpIntegerMajorantPower j w‖
      ≤ ‖z ^ j - w ^ j‖ * ‖z‖ ^ (j - 1) +
          ‖w‖ ^ j * ‖(starRingEnd ℂ z) ^ (j - 1) - (starRingEnd ℂ w) ^ (j - 1)‖ := by
            rw [hsplit]
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_mul, norm_pow, RCLike.norm_conj]
            · rw [norm_mul, norm_pow]
    _ ≤ ((j : ℝ) * M ^ (j - 1) * ‖z - w‖) * M ^ (j - 1) +
          M ^ j * (((j - 1 : ℕ) : ℝ) * M ^ (j - 1 - 1) * ‖z - w‖) := by
            gcongr
    _ = ((j : ℝ) * M ^ ((j - 1) + (j - 1)) +
          ((j - 1 : ℕ) : ℝ) * M ^ (j + (j - 2))) * ‖z - w‖ := by
            rw [show j - 1 - 1 = j - 2 by omega, pow_add M (j - 1) (j - 1),
              pow_add M j (j - 2)]
            ring
    _ = (2 * (j : ℝ) - 1) * M ^ (2 * j - 2) * ‖z - w‖ := by
            rw [hexp1, hexp2, hcast]; ring
    _ ≤ (2 * (j : ℝ) - 1) * (‖z‖ ^ (2 * j - 2) + ‖w‖ ^ (2 * j - 2)) * ‖z - w‖ := by
            have hMpow := max_pow_le_add_pow (norm_nonneg z) (norm_nonneg w) (2 * j - 2)
            have hj_pos : 0 ≤ 2 * (j : ℝ) - 1 := by
              have : (2 : ℝ) ≤ j := Nat.cast_le.mpr hj; linarith
            gcongr

lemma memLp_lpIntegerMajorantPower {j : ℕ} (hj : 2 ≤ j)
    (G : Lp ℂ (dualEvenExponent j) (volume : Measure E)) :
    MemLp (fun x : E ↦ lpIntegerMajorantPower j ((G : E → ℂ) x))
      (specialExponent j) (volume : Measure E) := by
  have hj1 : 1 ≤ j := by omega
  have hmeas : AEStronglyMeasurable
      (fun x : E ↦ lpIntegerMajorantPower j ((G : E → ℂ) x)) volume := by
    have hg := (Lp.memLp G).aestronglyMeasurable
    exact ((continuous_pow j).mul
      ((continuous_pow (j - 1)).comp Complex.conjCLE.continuous)).comp_aestronglyMeasurable hg
  have hp_ne_zero : specialExponent j ≠ 0 := specialExponent_ne_zero hj1
  have hp_ne_top : specialExponent j ≠ ∞ := specialExponent_ne_top hj1
  have hp_real : (specialExponent j).toReal = (2 * (j : ℝ)) / (2 * (j : ℝ) - 1) :=
    specialExponent_toReal hj1
  have hq_ne_zero : dualEvenExponent j ≠ 0 := dualEvenExponent_ne_zero hj1
  have hq_ne_top : dualEvenExponent j ≠ ∞ := dualEvenExponent_ne_top j
  have hq_real : (dualEvenExponent j).toReal = 2 * (j : ℝ) := by
    rw [dualEvenExponent_def, ENNReal.toReal_natCast]; push_cast; ring
  have hlt := (Lp.memLp G).eLpNorm_lt_top
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq_ne_zero hq_ne_top
    (Lp.memLp G).aestronglyMeasurable] at hlt
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_ne_zero hp_ne_top hmeas]
  have hpt : ∀ x : E, ‖lpIntegerMajorantPower j ((G : E → ℂ) x)‖ₑ ^ (specialExponent j).toReal =
      ‖(G : E → ℂ) x‖ₑ ^ (dualEvenExponent j).toReal := by
    intro x
    rw [← ofReal_norm, ← ofReal_norm, norm_lpIntegerMajorantPower hj1,
      ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (norm_nonneg _) _) ENNReal.toReal_nonneg,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ENNReal.toReal_nonneg]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), hp_real, hq_real]
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * j), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hj_pos : (0 : ℝ) < 2 * (j : ℝ) - 1 := by
      have : (2 : ℝ) ≤ j := Nat.cast_le.mpr hj; linarith
    field_simp [hj_pos.ne']
  simp_rw [hpt]
  exact hlt

/-- The `L^p(E)` operator `G ↦ G^j (conj G)^{j-1}` mapping `L^{2j}(E)` to
`L^{2j/(2j-1)}(E)` (Appendix A). -/
def lpIntegerMajorantPowerLp {j : ℕ} (hj : 2 ≤ j)
    (G : Lp ℂ (dualEvenExponent j) (volume : Measure E)) :
    Lp ℂ (specialExponent j) (volume : Measure E) :=
  (memLp_lpIntegerMajorantPower hj G).toLp _

lemma coeFn_lpIntegerMajorantPowerLp {j : ℕ} (hj : 2 ≤ j)
    (G : Lp ℂ (dualEvenExponent j) (volume : Measure E)) :
    (lpIntegerMajorantPowerLp hj G : E → ℂ) =ᵐ[volume]
      fun x : E ↦ lpIntegerMajorantPower j ((G : E → ℂ) x) :=
  (memLp_lpIntegerMajorantPower hj G).coeFn_toLp

@[simp]
lemma lpIntegerMajorantPowerLp_zero {j : ℕ} (hj : 2 ≤ j) :
    lpIntegerMajorantPowerLp hj (0 : Lp ℂ (dualEvenExponent j) (volume : Measure E)) = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lpIntegerMajorantPowerLp hj (0 : Lp ℂ (dualEvenExponent j) volume),
    Lp.coeFn_zero ℂ (dualEvenExponent j) (volume : Measure E),
    Lp.coeFn_zero ℂ (specialExponent j) (volume : Measure E)] with x hx h0G h0F
  rw [hx, h0G, Pi.zero_apply, lpIntegerMajorantPower_apply, zero_pow (by omega : j ≠ 0),
    zero_mul, h0F, Pi.zero_apply]

lemma lpIntegerMajorantPowerLp_smul {j : ℕ} (hj : 2 ≤ j) (r : ℝ)
    (G : Lp ℂ (dualEvenExponent j) (volume : Measure E)) :
    lpIntegerMajorantPowerLp hj ((r : ℂ) • G) =
      ((r ^ (2 * j - 1) : ℝ) : ℂ) • lpIntegerMajorantPowerLp hj G := by
  have hj1 : 1 ≤ j := by omega
  refine Lp.ext ?_
  filter_upwards [coeFn_lpIntegerMajorantPowerLp hj ((r : ℂ) • G),
    coeFn_lpIntegerMajorantPowerLp hj G,
    Lp.coeFn_smul ((r : ℂ)) G,
    Lp.coeFn_smul (((r ^ (2 * j - 1) : ℝ) : ℂ)) (lpIntegerMajorantPowerLp hj G)]
    with x hx1 hx2 hsmG hsmF
  rw [hx1, hsmG, Pi.smul_apply, smul_eq_mul, lpIntegerMajorantPower_smul hj1,
    hsmF, Pi.smul_apply, smul_eq_mul, hx2]

lemma norm_lpIntegerMajorantPowerLp {j : ℕ} (hj : 2 ≤ j)
    (G : Lp ℂ (dualEvenExponent j) (volume : Measure E)) :
    ‖lpIntegerMajorantPowerLp hj G‖ = ‖G‖ ^ (2 * j - 1) := by
  have hj1 : 1 ≤ j := by omega
  have hp1 : 1 < specialExponent j := one_lt_specialExponent hj
  have hp2 : specialExponent j ≤ 2 := specialExponent_le_two hj
  have : Fact (1 ≤ specialExponent j) := ⟨hp1.le⟩
  have hconj_eq : (specialExponent j).conjExponent = dualEvenExponent j :=
    conjExponent_specialExponent hj1
  have hG_mem : MemLp (G : E → ℂ) (specialExponent j).conjExponent (volume : Measure E) := by
    rw [MemLp, hconj_eq]
    exact Lp.memLp G
  let G' : Lp ℂ (specialExponent j).conjExponent (volume : Measure E) := hG_mem.toLp _
  have hG'_ae : (G' : E → ℂ) =ᵐ[volume] (G : E → ℂ) := hG_mem.coeFn_toLp
  have hG'_norm : ‖G'‖ = ‖G‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hG'_ae, hconj_eq]
  have hq_real : (specialExponent j).conjExponent.toReal = 2 * (j : ℝ) := by
    rw [hconj_eq, dualEvenExponent_def, ENNReal.toReal_natCast]; push_cast; ring
  have heq : lpIntegerMajorantPowerLp hj G = lpDualConjugateLp hp1 hp2 G' := by
    refine Lp.ext ?_
    filter_upwards [coeFn_lpIntegerMajorantPowerLp hj G,
      coeFn_lpDualConjugateLp hp1 hp2 G', hG'_ae] with x hx1 hx2 hxG
    rw [hx1, hx2, hxG, lpIntegerMajorantPower_eq_lpDualConjugate hj1, hq_real]
  rw [heq, norm_lpDualConjugateLp hp1 hp2 G', hG'_norm, hq_real, ← Real.rpow_natCast]
  congr 1
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * j), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Algebraic Minkowski sum of `j` copies of `S` and `j - 1` copies of `-S`
(Appendix A). -/
def iterateSumSet (j : ℕ) (S : Set E) : Set E :=
  Nat.rec {(0 : E)} (fun _ acc ↦ acc + S) j +
    Nat.rec {(0 : E)} (fun _ acc ↦ acc + (-S)) (j - 1)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem iterateSumSet_def (j : ℕ) (S : Set E) :
    iterateSumSet j S =
      Nat.rec {(0 : E)} (fun _ acc ↦ acc + S) j +
        Nat.rec {(0 : E)} (fun _ acc ↦ acc + (-S)) (j - 1) := by rfl

/-- If `f ∈ L^p(E)` (`1 ≤ p ≤ 2`) has `‖f‖ ≠ 0`, then `‖𝓕_p f‖ ≠ 0`. -/
lemma fourierTransformLp_ne_zero_of_ne_zero {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp₂ : p ≤ 2)
    {f : Lp ℂ p (volume : Measure E)} (hf : ‖f‖ ≠ 0) :
    ‖fourierTransformLp E p hp₂ f‖ ≠ 0 := by
  intro hzero
  have hc0 : fourierTransformLp E p hp₂ f = 0 := norm_eq_zero.mp hzero
  have htd := fourierTransformLp_toTemperedDistribution_eq hp₂ f
  rw [hc0] at htd
  have h0_td : (Lp.toTemperedDistribution f : 𝓢'(E, ℂ)) = 0 := by
    have hinv := congrArg (fun T : 𝓢'(E, ℂ) ↦ (𝓕⁻ T : 𝓢'(E, ℂ))) htd
    simpa using hinv.symm
  have hae0 : (f : E → ℂ) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((Lp.memLp f).locallyIntegrable hp.out) fun g hg_diff hg_supp ↦ ?_
    let ψ₀ : 𝓓^{⊤}((⊤ : TopologicalSpace.Opens E), ℂ) :=
      { toFun := fun x ↦ (g x : ℂ)
        contDiff' := Complex.ofRealCLM.contDiff.comp hg_diff
        hasCompactSupport' := hg_supp.comp_left Complex.ofReal_zero
        tsupport_subset' := Set.subset_univ _ }
    let ψ : 𝓢(E, ℂ) := ψ₀.hasCompactSupport.toSchwartzMap ψ₀.contDiff
    have h1 := congrArg (fun T : 𝓢'(E, ℂ) ↦ T ψ) h0_td
    rw [Lp.toTemperedDistribution_apply, zero_apply] at h1
    exact h1
  have hf0 : f = 0 := Lp.ext (hae0.trans (Lp.coeFn_zero ℂ p volume).symm)
  exact hf (by simp [hf0])

end TheoremA1

section DualSetCounterexample

/-- Literal prose test set `R_lit(c)` from `main.tex:1673-1683` without the implicit condition
that `d = 0` almost everywhere on `{c = 0}`. -/
@[expose] def EuclideanDualSetLiteral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (p : ℝ≥0∞) (c : Lp ℂ p.conjExponent (volume : Measure E)) :
    Set (Lp ℂ p.conjExponent (volume : Measure E)) :=
  {w : Lp ℂ p.conjExponent (volume : Measure E) |
    ∃ d : E → ℝ, IsNonnegBoundedCompactFun d ∧
      (∫ ξ : E, ‖(c : E → ℂ) ξ‖ * d ξ = 1) ∧
      (w : E → ℂ) =ᵐ[volume] 𝓕⁻ (fun ξ : E ↦ (d ξ : ℂ))}

/-- **Counterexample to literal `R(c)` without the a.e.-support condition (`main.tex:1673-1683`,
`1823-1824`, `1906-1910`)**: for `E = ℝ` and `p = 4/3` (`j = 2`), there exist `c ∈ L^4(ℝ)` with
`‖c‖ ≠ 0`, a partial majorant `F ∈ L^{4/3}(ℝ)` of `č`, and `w ∈ R_lit(c)` (with Fourier transform
`d`) such that Eq. (A.2) fails (`∫ ξ, (𝓕_p F ξ).re * d ξ < 1`) and
`¬ (Distribution.dsupport (𝓕 (Lp.toTemperedDistribution w)) ⊆
  Distribution.dsupport (Lp.toTemperedDistribution c))`. -/
theorem exists_counterexample_euclideanDualSetLiteral :
    ∃ (c : Lp ℂ (specialExponent 2).conjExponent (volume : Measure ℝ))
      (F : Lp ℂ (specialExponent 2) (volume : Measure ℝ))
      (w : Lp ℂ (specialExponent 2).conjExponent (volume : Measure ℝ))
      (d : ℝ → ℝ),
      ‖c‖ ≠ 0 ∧
      (by
        have : Fact (1 ≤ specialExponent 2) :=
          ⟨(one_lt_specialExponent (by decide : 2 ≤ 2)).le⟩
        exact IsPartialMajorant (specialExponent_le_two (by decide : 2 ≤ 2)) c F) ∧
      IsNonnegBoundedCompactFun d ∧
      (∫ ξ : ℝ, ‖(c : ℝ → ℂ) ξ‖ * d ξ = 1) ∧
      (w : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ (fun ξ : ℝ ↦ (d ξ : ℂ)) ∧
      (∫ ξ : ℝ, ((by
        have : Fact (1 ≤ specialExponent 2) :=
          ⟨(one_lt_specialExponent (by decide : 2 ≤ 2)).le⟩
        exact ⇑(fourierTransformLp ℝ (specialExponent 2)
          (specialExponent_le_two (by decide : 2 ≤ 2)) F) : ℝ → ℂ) ξ).re * d ξ < 1) ∧
      ¬ (Distribution.dsupport (𝓕 (Lp.toTemperedDistribution w) : 𝓢'(ℝ, ℂ)) ⊆
        Distribution.dsupport (Lp.toTemperedDistribution c : 𝓢'(ℝ, ℂ))) := by
  have hj2 : 2 ≤ 2 := le_rfl
  have hp1 : (1 : ℝ≥0∞) < specialExponent 2 := one_lt_specialExponent (by decide : 2 ≤ 2)
  have hp2 : specialExponent 2 ≤ 2 := specialExponent_le_two hj2
  have : Fact (1 ≤ specialExponent 2) := ⟨hp1.le⟩
  have : Fact (1 ≤ (specialExponent 2).conjExponent) :=
    ⟨one_le_two.trans (two_le_conjExponent_of_le_two hp1 hp2)⟩
  let b₁ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let b₂ : ContDiffBump (3 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let φ₁ : ℝ → ℝ := fun x ↦ b₁ x
  let φ₂ : ℝ → ℝ := fun x ↦ b₂ x
  have hdisj : ∀ x : ℝ, φ₁ x * φ₂ x = 0 := by
    intro x
    by_cases hx₁ : φ₁ x = 0
    · simp [hx₁]
    · have hball₁ : x ∈ ball (0 : ℝ) 1 := by rwa [← b₁.support_eq]
      have hx_lt : |x| < 1 := by simpa [Real.dist_eq] using hball₁
      have hnot₂ : x ∉ ball (3 : ℝ) 1 := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        intro ⟨h1, _⟩
        have := (abs_lt.mp hx_lt).2
        linarith
      have hx₂ : φ₂ x = 0 := by
        by_contra hne
        exact hnot₂ (b₂.support_eq ▸ hne)
      simp [hx₂]
  have hφ₁_int_sq : Integrable (fun x : ℝ ↦ φ₁ x * φ₁ x) volume :=
    (b₁.continuous.mul b₁.continuous).integrable_of_hasCompactSupport
      (b₁.hasCompactSupport.mul_right)
  have hφ₂_int_sq : Integrable (fun x : ℝ ↦ φ₂ x * φ₂ x) volume :=
    (b₂.continuous.mul b₂.continuous).integrable_of_hasCompactSupport
      (b₂.hasCompactSupport.mul_right)
  let I₁ : ℝ := ∫ x : ℝ, φ₁ x * φ₁ x
  let I₂ : ℝ := ∫ x : ℝ, φ₂ x * φ₂ x
  have hI₁_pos : 0 < I₁ := by
    have hpos_pt : 0 < φ₁ 0 * φ₁ 0 := by
      have h0 : (0 : ℝ) ∈ closedBall (0 : ℝ) (1 / 2) := by simp
      have hb : φ₁ 0 = 1 := b₁.one_of_mem_closedBall h0
      rw [hb]; norm_num
    exact (b₁.continuous.mul b₁.continuous).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      b₁.hasCompactSupport.mul_right (fun x ↦ mul_nonneg (b₁.nonneg' x) (b₁.nonneg' x))
      hpos_pt.ne'
  have hI₂_pos : 0 < I₂ := by
    have hpos_pt : 0 < φ₂ 3 * φ₂ 3 := by
      have h3 : (3 : ℝ) ∈ closedBall (3 : ℝ) (1 / 2) := by simp
      have hb : φ₂ 3 = 1 := b₂.one_of_mem_closedBall h3
      rw [hb]; norm_num
    exact (b₂.continuous.mul b₂.continuous).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      b₂.hasCompactSupport.mul_right (fun x ↦ mul_nonneg (b₂.nonneg' x) (b₂.nonneg' x))
      hpos_pt.ne'
  let cS : 𝓢(ℝ, ℂ) :=
    (b₁.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp b₁.contDiff)
  let d : ℝ → ℝ := fun x ↦ I₁⁻¹ * φ₁ x + I₂⁻¹ * φ₂ x
  have hd_cs : HasCompactSupport d :=
    (b₁.hasCompactSupport.comp_left (mul_zero I₁⁻¹)).add
      (b₂.hasCompactSupport.comp_left (mul_zero I₂⁻¹))
  have hd_cd : ContDiff ℝ (⊤ : ℕ∞) d :=
    (b₁.contDiff.const_smul I₁⁻¹).add (b₂.contDiff.const_smul I₂⁻¹)
  let wHatS : 𝓢(ℝ, ℂ) :=
    (hd_cs.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hd_cd)
  let fHatFun : ℝ → ℝ := fun x ↦ φ₁ x - 2 * φ₂ x
  have hfHat_cs : HasCompactSupport fHatFun :=
    b₁.hasCompactSupport.sub (b₂.hasCompactSupport.comp_left (mul_zero 2))
  have hfHat_cd : ContDiff ℝ (⊤ : ℕ∞) fHatFun :=
    b₁.contDiff.sub (contDiff_const.mul b₂.contDiff)
  let fHatS : 𝓢(ℝ, ℂ) :=
    (hfHat_cs.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hfHat_cd)
  let c : Lp ℂ (specialExponent 2).conjExponent (volume : Measure ℝ) :=
    cS.toLp (specialExponent 2).conjExponent volume
  let F : Lp ℂ (specialExponent 2) (volume : Measure ℝ) :=
    (𝓕⁻ fHatS).toLp (specialExponent 2) volume
  let w : Lp ℂ (specialExponent 2).conjExponent (volume : Measure ℝ) :=
    (𝓕⁻ wHatS).toLp (specialExponent 2).conjExponent volume
  refine ⟨c, F, w, d, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hc0
    have hnorm0 : ‖c‖ = 0 := hc0
    have hcz : c = 0 := norm_eq_zero.mp hnorm0
    have hcae : (cS : ℝ → ℂ) =ᵐ[volume] 0 := by
      filter_upwards [cS.coeFn_toLp (specialExponent 2).conjExponent volume,
        Lp.coeFn_zero ℂ (specialExponent 2).conjExponent volume,
        Lp.ext_iff.mp hcz] with x h1 h2 h3
      rw [← h1, h3, h2]
    have hnull : volume {x : ℝ | (cS x : ℂ) ≠ 0} = 0 := ae_iff.mp hcae
    have hsub_supp : ball (0 : ℝ) (1 / 2) ⊆ {x : ℝ | (cS x : ℂ) ≠ 0} := by
      intro x hx
      have hx_cb : x ∈ closedBall (0 : ℝ) (1 / 2) := ball_subset_closedBall hx
      have hb1x : φ₁ x = 1 := b₁.one_of_mem_closedBall hx_cb
      change ((φ₁ x : ℝ) : ℂ) ≠ 0
      rw [hb1x]
      norm_num
    have hvol_pos : (0 : ℝ≥0∞) < volume (ball (0 : ℝ) (1 / 2)) :=
      Metric.measure_ball_pos volume (0 : ℝ) (by norm_num)
    exact hvol_pos.ne' (le_antisymm ((measure_mono hsub_supp).trans hnull.le) bot_le)
  · have hFour_F : (fourierTransformLp ℝ (specialExponent 2) hp2 F : ℝ → ℂ) =ᵐ[volume]
        (fHatS : ℝ → ℂ) := by
      have h1 := fourierTransformLp_toLp_schwartz hp2 (𝓕⁻ fHatS)
      have h2 : 𝓕 (𝓕⁻ fHatS) = fHatS := FourierInvPair.fourier_fourierInv_eq fHatS
      rw [h1, h2]
      exact fHatS.coeFn_toLp _ _
    filter_upwards [hFour_F, cS.coeFn_toLp (specialExponent 2).conjExponent volume] with ξ hFξ hcξ
    intro hne
    rw [hcξ] at hne ⊢
    change ((φ₁ ξ : ℝ) : ℂ) ≠ 0 at hne
    have hφ₁_ne : φ₁ ξ ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have hφ₂_0 : φ₂ ξ = 0 := by
      have := hdisj ξ
      exact (mul_eq_zero.mp this).resolve_left hφ₁_ne
    rw [hFξ]
    change (((φ₁ ξ - 2 * φ₂ ξ : ℝ) : ℂ)).im = 0 ∧
      ‖((φ₁ ξ : ℝ) : ℂ)‖ ≤ (((φ₁ ξ - 2 * φ₂ ξ : ℝ) : ℂ)).re
    rw [hφ₂_0, mul_zero, sub_zero, Complex.ofReal_im, Complex.ofReal_re, Complex.norm_real,
      Real.norm_of_nonneg (b₁.nonneg' ξ)]
    exact ⟨rfl, le_rfl⟩
  · refine ⟨hd_cd.continuous.measurable, fun ξ ↦ ?_, ?_, ?_⟩
    · exact add_nonneg (mul_nonneg (inv_nonneg.mpr hI₁_pos.le) (b₁.nonneg' ξ))
        (mul_nonneg (inv_nonneg.mpr hI₂_pos.le) (b₂.nonneg' ξ))
    · refine ⟨I₁⁻¹ * 1 + I₂⁻¹ * 1, fun ξ ↦ ?_⟩
      exact add_le_add
        (mul_le_mul_of_nonneg_left (b₁.le_one) (inv_nonneg.mpr hI₁_pos.le))
        (mul_le_mul_of_nonneg_left (b₂.le_one) (inv_nonneg.mpr hI₂_pos.le))
    · exact hd_cs.isCompact.isBounded.subset (subset_tsupport d)
  · have hae : (fun ξ : ℝ ↦ ‖(c : ℝ → ℂ) ξ‖ * d ξ) =ᵐ[volume]
        fun ξ : ℝ ↦ I₁⁻¹ * (φ₁ ξ * φ₁ ξ) := by
      filter_upwards [cS.coeFn_toLp (specialExponent 2).conjExponent volume] with ξ hcξ
      rw [hcξ]
      change ‖((φ₁ ξ : ℝ) : ℂ)‖ * (I₁⁻¹ * φ₁ ξ + I₂⁻¹ * φ₂ ξ) = I₁⁻¹ * (φ₁ ξ * φ₁ ξ)
      rw [Complex.norm_real, Real.norm_of_nonneg (b₁.nonneg' ξ), mul_add,
        mul_left_comm (φ₁ ξ) I₂⁻¹ (φ₂ ξ), hdisj ξ, mul_zero, add_zero]
      ring
    rw [integral_congr_ae hae, integral_const_mul, inv_mul_cancel₀ hI₁_pos.ne']
  · filter_upwards [(𝓕⁻ wHatS).coeFn_toLp (specialExponent 2).conjExponent volume] with x hx
    rw [hx, SchwartzMap.fourierInv_coe]
    rfl
  · have hFour_F : (fourierTransformLp ℝ (specialExponent 2) hp2 F : ℝ → ℂ) =ᵐ[volume]
        (fHatS : ℝ → ℂ) := by
      have h1 := fourierTransformLp_toLp_schwartz hp2 (𝓕⁻ fHatS)
      rw [FourierInvPair.fourier_fourierInv_eq] at h1
      rw [h1]
      exact fHatS.coeFn_toLp _ _
    have hae : (fun ξ : ℝ ↦ ((fourierTransformLp ℝ (specialExponent 2) hp2 F :
        ℝ → ℂ) ξ).re * d ξ) =ᵐ[volume]
        fun ξ : ℝ ↦ I₁⁻¹ * (φ₁ ξ * φ₁ ξ) - 2 * I₂⁻¹ * (φ₂ ξ * φ₂ ξ) := by
      filter_upwards [hFour_F] with ξ hξ
      rw [hξ]
      change ((φ₁ ξ - 2 * φ₂ ξ : ℝ) : ℂ).re * (I₁⁻¹ * φ₁ ξ + I₂⁻¹ * φ₂ ξ) =
        I₁⁻¹ * (φ₁ ξ * φ₁ ξ) - 2 * I₂⁻¹ * (φ₂ ξ * φ₂ ξ)
      rw [Complex.ofReal_re]
      have h0 := hdisj ξ
      have h0' : φ₂ ξ * φ₁ ξ = 0 := by rw [mul_comm]; exact h0
      calc (φ₁ ξ - 2 * φ₂ ξ) * (I₁⁻¹ * φ₁ ξ + I₂⁻¹ * φ₂ ξ)
          = I₁⁻¹ * (φ₁ ξ * φ₁ ξ) + I₂⁻¹ * (φ₁ ξ * φ₂ ξ) -
              2 * I₁⁻¹ * (φ₂ ξ * φ₁ ξ) - 2 * I₂⁻¹ * (φ₂ ξ * φ₂ ξ) := by ring
        _ = I₁⁻¹ * (φ₁ ξ * φ₁ ξ) - 2 * I₂⁻¹ * (φ₂ ξ * φ₂ ξ) := by
            rw [h0, h0', mul_zero, mul_zero, add_zero, sub_zero]
    rw [integral_congr_ae hae, integral_sub (hφ₁_int_sq.const_mul _)
        (hφ₂_int_sq.const_mul _), integral_const_mul, integral_const_mul,
      inv_mul_cancel₀ hI₁_pos.ne', mul_assoc, inv_mul_cancel₀ hI₂_pos.ne', mul_one]
    norm_num
  · intro hsub
    have hnot_c : (3 : ℝ) ∉ Distribution.dsupport (Lp.toTemperedDistribution c : 𝓢'(ℝ, ℂ)) := by
      rw [notMem_dsupport_iff]
      refine ⟨Set.Ioi (1 : ℝ), ?_, isOpen_Ioi, by norm_num⟩
      intro ψ hψ
      rw [Lp.toTemperedDistribution_apply]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [cS.coeFn_toLp (specialExponent 2).conjExponent volume] with ξ hcξ
      rw [hcξ]
      by_cases hξ1 : (1 : ℝ) < ξ
      · have hnot1 : ξ ∉ ball (0 : ℝ) 1 := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
          intro ⟨_, h2⟩; linarith
        have hφ₁0 : φ₁ ξ = 0 := by
          by_contra hne
          exact hnot1 (b₁.support_eq ▸ hne)
        change ψ ξ • ((φ₁ ξ : ℝ) : ℂ) = 0
        rw [hφ₁0, Complex.ofReal_zero, smul_zero]
      · have hψ0 : ψ ξ = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hξ1 (hψ hm)
        change ψ ξ • ((φ₁ ξ : ℝ) : ℂ) = 0
        rw [hψ0, zero_smul]
    have hmem_w : (3 : ℝ) ∈ Distribution.dsupport
        (𝓕 (Lp.toTemperedDistribution w) : 𝓢'(ℝ, ℂ)) := by
      by_contra hnot_w
      rw [notMem_dsupport_iff] at hnot_w
      obtain ⟨V, hVw, hV_open, h3V⟩ := hnot_w
      obtain ⟨r, hr_pos, hrV⟩ := Metric.isOpen_iff.mp hV_open 3 h3V
      let r' : ℝ := min r (1 / 2) / 2
      have hmin_pos : 0 < min r (1 / 2) := lt_min hr_pos (by norm_num)
      have hr'_pos : 0 < r' := half_pos hmin_pos
      have hr'_lt : r' < r := by
        have hle := min_le_left r (1 / 2)
        dsimp only [r']
        linarith
      let b₃ : ContDiffBump (3 : ℝ) := ⟨r' / 2, r', half_pos hr'_pos, by linarith⟩
      let ψ : 𝓢(ℝ, ℂ) := (b₃.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp b₃.contDiff)
      have hψ_tsupp : tsupport (ψ : ℝ → ℂ) ⊆ V := by
        have h1 : Function.support (ψ : ℝ → ℂ) ⊆ closedBall (3 : ℝ) r' := by
          intro x hx
          have hx' : b₃ x ≠ 0 := by
            intro h0
            apply hx
            change ((b₃ x : ℝ) : ℂ) = 0
            rw [h0, Complex.ofReal_zero]
          exact ball_subset_closedBall (b₃.support_eq ▸ hx')
        exact (closure_minimal h1 isClosed_closedBall).trans
          ((closedBall_subset_ball hr'_lt).trans hrV)
      have hVw0 : (𝓕 (Lp.toTemperedDistribution w) : 𝓢'(ℝ, ℂ)) ψ = 0 := hVw ψ hψ_tsupp
      have hw_ae : (w : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ (fun ξ : ℝ ↦ (d ξ : ℂ)) := by
        filter_upwards [(𝓕⁻ wHatS).coeFn_toLp (specialExponent 2).conjExponent volume] with x hx
        rw [hx, SchwartzMap.fourierInv_coe]
        rfl
      have hpair : (𝓕 (Lp.toTemperedDistribution w) : 𝓢'(ℝ, ℂ)) ψ =
          ∫ ξ : ℝ, ψ ξ * (d ξ : ℂ) := by
        rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
        have hw_int : ∫ x : ℝ, (𝓕 ψ) x • (w : ℝ → ℂ) x =
            ∫ x : ℝ, (𝓕 ψ) x • 𝓕⁻ (fun ξ : ℝ ↦ (d ξ : ℂ)) x :=
          integral_congr_ae (hw_ae.mono fun y hy ↦ by dsimp only; rw [hy])
        rw [hw_int, SchwartzMap.fourier_coe]
        have hneg_fourier : ∀ y : ℝ,
            𝓕⁻ (fun ξ : ℝ ↦ (d ξ : ℂ)) y = 𝓕 (fun ξ : ℝ ↦ (d ξ : ℂ)) (-y) := by
          intro y
          rw [Real.fourierInv_eq, Real.fourier_eq]
          refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
          simp
        simp_rw [smul_eq_mul, hneg_fourier]
        have hchg := integral_neg_eq_self (μ := volume)
          (fun y : ℝ ↦ (𝓕 (ψ : ℝ → ℂ)) (-y) * 𝓕 (fun ξ : ℝ ↦ (d ξ : ℂ)) y)
        simp_rw [neg_neg] at hchg
        rw [hchg]
        have hL : Continuous fun p : ℝ × ℝ ↦ (innerₗ ℝ) p.1 p.2 := by
          simp only [innerₗ_apply_apply]; fun_prop
        have hd_int : Integrable (fun ξ : ℝ ↦ (d ξ : ℂ)) volume :=
          (Complex.continuous_ofReal.comp hd_cd.continuous).integrable_of_hasCompactSupport
            (hd_cs.comp_left Complex.ofReal_zero)
        have hfub := VectorFourier.integral_fourierIntegral_smul_eq_flip
          Real.continuous_fourierChar hL
          ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable
            ((𝓕 ψ).integrable (μ := volume)))
          hd_int
        rw [flip_innerₗ] at hfub
        have hfour_inv : VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ)
            (⇑(𝓕 ψ : 𝓢(ℝ, ℂ)) ∘ Neg.neg) = (ψ : ℝ → ℂ) := by
          ext ξ
          have h1 : VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ)
              (⇑(𝓕 ψ : 𝓢(ℝ, ℂ)) ∘ Neg.neg) ξ = (𝓕⁻ (𝓕 (ψ : ℝ → ℂ))) ξ := by
            rw [Real.fourierInv_eq, SchwartzMap.fourier_coe]
            change ∫ y : ℝ, Real.fourierChar (-⟪y, ξ⟫) • 𝓕 (ψ : ℝ → ℂ) (-y) =
              ∫ y : ℝ, Real.fourierChar ⟪y, ξ⟫ • 𝓕 (ψ : ℝ → ℂ) y
            have hchg2 := integral_neg_eq_self (μ := volume)
              (fun y : ℝ ↦ Real.fourierChar ⟪y, ξ⟫ • 𝓕 (ψ : ℝ → ℂ) y)
            rw [← hchg2]
            refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
            simp
          rw [h1, ψ.continuous.fourierInv_fourier_eq
            (ψ.integrable (μ := volume)) ((𝓕 ψ).integrable (μ := volume))]
        rw [hfour_inv] at hfub
        simp_rw [Function.comp_apply, SchwartzMap.fourier_coe,
          smul_eq_mul, mul_comm _ (d _ : ℂ), mul_comm (d _ : ℂ) (ψ _)] at hfub
        exact hfub.symm
      have hb3d_cont : Continuous (fun ξ : ℝ ↦ b₃ ξ * d ξ) := b₃.continuous.mul hd_cd.continuous
      have hb3d_supp : HasCompactSupport (fun ξ : ℝ ↦ b₃ ξ * d ξ) :=
        b₃.hasCompactSupport.mul_right
      have hreal_int : (∫ ξ : ℝ, ψ ξ * (d ξ : ℂ)) = ((∫ ξ : ℝ, b₃ ξ * d ξ : ℝ) : ℂ) := by
        have hcoe : (fun ξ : ℝ ↦ ψ ξ * (d ξ : ℂ)) =
            fun ξ : ℝ ↦ ((b₃ ξ * d ξ : ℝ) : ℂ) := by
          funext ξ
          change ((b₃ ξ : ℝ) : ℂ) * (d ξ : ℂ) = ((b₃ ξ * d ξ : ℝ) : ℂ)
          rw [Complex.ofReal_mul]
        rw [hcoe]
        exact Complex.ofRealCLM.integral_comp_comm
          (hb3d_cont.integrable_of_hasCompactSupport hb3d_supp)
      have hpos_int : 0 < ∫ ξ : ℝ, b₃ ξ * d ξ := by
        have hb3d_nonneg : ∀ ξ : ℝ, 0 ≤ b₃ ξ * d ξ := fun ξ ↦
          mul_nonneg (b₃.nonneg' ξ) (add_nonneg (mul_nonneg (inv_nonneg.mpr hI₁_pos.le)
            (b₁.nonneg' ξ)) (mul_nonneg (inv_nonneg.mpr hI₂_pos.le) (b₂.nonneg' ξ)))
        have hpos3 : 0 < b₃ 3 * d 3 := by
          have hb3_3 : b₃ 3 = 1 := b₃.one_of_mem_closedBall (mem_closedBall_self b₃.rIn_pos.le)
          have hb2_3 : φ₂ 3 = 1 := b₂.one_of_mem_closedBall (mem_closedBall_self b₂.rIn_pos.le)
          have hd3_pos : 0 < d 3 := by
            dsimp only [d]
            have h1nn : 0 ≤ I₁⁻¹ * φ₁ 3 :=
              mul_nonneg (inv_nonneg.mpr hI₁_pos.le) (b₁.nonneg' 3)
            have h2pos : 0 < I₂⁻¹ * φ₂ 3 := by
              rw [hb2_3, mul_one]
              exact inv_pos.mpr hI₂_pos
            linarith
          rw [hb3_3, one_mul]
          exact hd3_pos
        exact hb3d_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero
          hb3d_supp hb3d_nonneg hpos3.ne'
      rw [hpair, hreal_int, Complex.ofReal_eq_zero] at hVw0
      exact hpos_int.ne' hVw0
    exact hnot_c (hsub hmem_w)

end DualSetCounterexample

end Papers.arxiv_2105_11642
