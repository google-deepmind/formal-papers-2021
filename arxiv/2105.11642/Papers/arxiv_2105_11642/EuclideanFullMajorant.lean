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

public import Papers.arxiv_2105_11642.EuclideanMajorant

import PaperLib.Analysis.Distribution.TemperedSupport
import Papers.arxiv_2105_11642.EuclideanConvolution
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Convolution

/-!
# Norm-Matching Fourier Majorants on $\mathbb{R}^n$

This module proves the main Euclidean results in Appendix A of
John J. F. Fournier, *Fourier majorants that match norms* (`arXiv:2105.11642`):

1. **Theorem A.1 (`main.tex:1617`, `theorem_euclidean_majorant`)**: for $p = 2j/(2j-1)$ with
   an integer $j > 1$ and any $f \in L^p(E)$, $f$ has a minimal-norm Fourier majorant of the
   form $F = G^j (\overline{G})^{j-1}$ with $G \in L^{2j}(E)$, $\widehat{G} \ge 0$ as a tempered
   distribution, $\mathrm{supp} \widehat{G} \subseteq \mathrm{supp} \widehat{f}$,
   $\|G\|_{2j} \le \|f\|_p^{1/(2j-1)}$, $\|F\|_p \le \|f\|_p$, and
   $\mathrm{supp} \widehat{F} \subseteq \overline{j S + (j-1)(-S)}$ where
   $S = \mathrm{supp} \widehat{f}$.
2. **Remark A.3 (`main.tex:2118`, `exists_same_norm_euclidean_majorant`)**:
   rescaling the minimal majorant yields a Fourier majorant $F_1 = G_1^j (\overline{G_1})^{j-1}$
   with $\|F_1\|_p = \|f\|_p$.

## Main declarations

* `Papers.arxiv_2105_11642.theorem_euclidean_majorant`: Appendix A Theorem A.1 (`main.tex:1617`).
* `Papers.arxiv_2105_11642.exists_same_norm_euclidean_majorant`: Appendix A Remark A.3
  (`main.tex:2118`).

## Source correspondence

* `main.tex:1617, 2118`: Theorem A.1 and Remark A.3.

## Formalization Notes

None.
-/

public section

noncomputable section

open Distribution Filter MeasureTheory Metric Set Topology SchwartzMap
open scoped ComplexConjugate ENNReal NNReal InnerProductSpace RealInnerProductSpace
  FourierTransform Distributions Pointwise Convolution

namespace Papers.arxiv_2105_11642

section FullMajorantAndSupport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For `u ∈ EuclideanDualSet (specialExponent j) c` (`j ≥ 2`), the Fourier transform of
`lpIntegerMajorantPowerLp hj v` (`v =ᵐ u`) is a nonnegative bounded compactly supported
function `D` supported inside `iterateSumSet j (dsupport (𝓕 f))`
(Appendix A, proof of Theorem A.1, `main.tex:1617`). -/
private lemma fourierTransformLp_lpIntegerMajorantPowerLp_of_mem_euclideanDualSet
    {j : ℕ} (hj : 2 ≤ j)
    [Fact (1 ≤ specialExponent j)]
    (f : Lp ℂ (specialExponent j) (volume : Measure E))
    {u : Lp ℂ (specialExponent j).conjExponent (volume : Measure E)}
    (hu : u ∈ EuclideanDualSet (specialExponent j)
      (fourierTransformLp E (specialExponent j) (specialExponent_le_two hj) f))
    (v : Lp ℂ (dualEvenExponent j) (volume : Measure E))
    (hv : (v : E → ℂ) =ᵐ[volume] (u : E → ℂ)) :
    ∃ D : E → ℝ, IsNonnegBoundedCompactFun D ∧
      (fourierTransformLp E (specialExponent j) (specialExponent_le_two hj)
        (lpIntegerMajorantPowerLp hj v) : E → ℂ) =ᵐ[volume] (fun ξ : E ↦ (D ξ : ℂ)) ∧
      Function.support D ⊆
        iterateSumSet j (Distribution.dsupport (𝓕 (Lp.toTemperedDistribution f) : 𝓢'(E, ℂ))) := by
  have hj1 : 1 ≤ j := by omega
  have hp1 : 1 < specialExponent j := one_lt_specialExponent hj
  have hp2 : specialExponent j ≤ 2 := specialExponent_le_two hj
  have hconj : (specialExponent j).HolderConjugate (specialExponent j).conjExponent :=
    ENNReal.HolderConjugate.conjExponent hp1.le
  have hp_ne_top : specialExponent j ≠ ∞ := (hp2.trans_lt ENNReal.ofNat_lt_top).ne
  have hq_ne_top : (specialExponent j).conjExponent ≠ ∞ := conjExponent_ne_top_of_one_lt hp1
  obtain ⟨d, hd, hd_supp, _, hu_ae⟩ := hu
  set c : Lp ℂ (specialExponent j).conjExponent (volume : Measure E) :=
    fourierTransformLp E (specialExponent j) hp2 f
  set S : Set E := Distribution.dsupport (𝓕 (Lp.toTemperedDistribution f) : 𝓢'(E, ℂ))
  have hS_eq : S = Distribution.dsupport (Lp.toTemperedDistribution c : 𝓢'(E, ℂ)) := by
    dsimp [S, c]
    rw [fourierTransformLp_toTemperedDistribution_eq hp2 f]
  have hS_closed : IsClosed S := Distribution.isClosed_dsupport
  let d' : E → ℝ := S.indicator d
  have hd'_meas : Measurable d' := hd.1.indicator hS_closed.measurableSet
  have hd'_nn : ∀ ξ : E, 0 ≤ d' ξ := fun ξ ↦ Set.indicator_nonneg (fun _ _ ↦ hd.2.1 _) ξ
  obtain ⟨M_d, hM_d⟩ := hd.2.2.1
  have hd'_bdd : ∀ ξ : E, d' ξ ≤ max M_d 0 := fun ξ ↦ by
    dsimp only [d']
    by_cases hξ : ξ ∈ S
    · rw [Set.indicator_of_mem hξ]; exact (hM_d ξ).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hξ]; exact le_max_right _ _
  have hd'_supp_sub : Function.support d' ⊆ S := by
    intro ξ hξ
    rw [Function.mem_support] at hξ
    by_contra hnot
    exact hξ (Set.indicator_of_notMem hnot d)
  have hd'_supp_bound : Bornology.IsBounded (Function.support d') := by
    refine hd.2.2.2.subset fun ξ hξ ↦ ?_
    rw [Function.mem_support] at hξ ⊢
    by_contra hd0
    apply hξ
    dsimp only [d']
    by_cases hmem : ξ ∈ S
    · rw [Set.indicator_of_mem hmem]; exact hd0
    · exact Set.indicator_of_notMem hmem d
  have hd'_comp : IsNonnegBoundedCompactFun d' :=
    ⟨hd'_meas, hd'_nn, ⟨max M_d 0, hd'_bdd⟩, hd'_supp_bound⟩
  have hd'_ae : d =ᵐ[volume] d' := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub_compl : {ξ : E | d ξ ≠ d' ξ} ⊆ Sᶜ := by
      intro ξ hξ hmem
      apply hξ
      dsimp only [d']
      rw [Set.indicator_of_mem hmem]
    have hS_compl_open : IsOpen Sᶜ := hS_closed.isOpen_compl
    obtain ⟨B, hB_count, _, hB_basis⟩ := TopologicalSpace.exists_countable_basis E
    let B₀ : Set (Set E) := {U ∈ B | U ⊆ Sᶜ}
    have hB₀_count : B₀.Countable := hB_count.mono fun _ h ↦ h.1
    have hS_compl_union : Sᶜ = ⋃ U ∈ B₀, U := by
      ext ξ
      simp only [Set.mem_iUnion, exists_prop, B₀, Set.mem_ofPred]
      constructor
      · intro hξ
        obtain ⟨U, hUB, hξU, hUS⟩ := hB_basis.mem_nhds_iff.mp (hS_compl_open.mem_nhds hξ)
        exact ⟨U, ⟨hUB, hUS⟩, hξU⟩
      · rintro ⟨U, ⟨_, hUS⟩, hξU⟩
        exact hUS hξU
    have hnull_U : ∀ U ∈ B₀, volume ({ξ : E | d ξ ≠ d' ξ} ∩ U) = 0 := by
      intro U hU
      have hU_open : IsOpen U := hB_basis.isOpen hU.1
      have hU_disj : Disjoint U S := Set.disjoint_left.mpr fun ξ hξU hξS ↦ hU.2 hξU hξS
      have hc_van : Distribution.IsVanishingOn (Lp.toTemperedDistribution c : 𝓢'(E, ℂ)) U := by
        intro ψ hψ
        refine TemperedDistribution.isVanishingOn_compl_dsupport
          (Lp.toTemperedDistribution c : 𝓢'(E, ℂ)) ψ (hψ.trans ?_)
        rw [← hS_eq]
        exact hU_disj.subset_compl_right
      have hc_ae_U : ∀ᵐ ξ : E, ξ ∈ U → (c : E → ℂ) ξ = 0 := by
        have h2le : 2 ≤ (specialExponent j).conjExponent := two_le_conjExponent_of_le_two hp1 hp2
        refine hU_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero
          (((Lp.memLp c).locallyIntegrable (one_le_two.trans h2le)).locallyIntegrableOn (s := U))
          fun g hg_diff hg_supp hg_U ↦ ?_
        let ψ₀ : 𝓓^{⊤}((⊤ : TopologicalSpace.Opens E), ℂ) :=
          { toFun := fun ξ ↦ (g ξ : ℂ)
            contDiff' := Complex.ofRealCLM.contDiff.comp hg_diff
            hasCompactSupport' := hg_supp.comp_left Complex.ofReal_zero
            tsupport_subset' := Set.subset_univ _ }
        let ψ : 𝓢(E, ℂ) := ψ₀.hasCompactSupport.toSchwartzMap ψ₀.contDiff
        have hψ_supp : tsupport ψ ⊆ U :=
          (tsupport_comp_subset (g := Complex.ofRealCLM) Complex.ofReal_zero g).trans hg_U
        have h0 := hc_van ψ hψ_supp
        rw [Lp.toTemperedDistribution_apply] at h0
        have hψ_eq : ∀ ξ : E, ψ ξ = (g ξ : ℂ) := fun _ ↦ rfl
        simp_rw [hψ_eq, smul_eq_mul] at h0
        exact h0
      exact measure_mono_null
        (fun ξ ⟨hξd, hξU⟩ ↦ by
          by_cases hc0 : (c : E → ℂ) ξ = 0
          · left
            intro h
            apply hξd
            dsimp only [d']
            rw [Set.indicator_of_notMem (hU.2 hξU), h hc0]
          · right
            intro h
            exact hc0 (h hξU))
        (measure_union_null (ae_iff.mp hd_supp) (ae_iff.mp hc_ae_U))
    have h_inter : {ξ : E | d ξ ≠ d' ξ} = ⋃ U ∈ B₀, ({ξ : E | d ξ ≠ d' ξ} ∩ U) := by
      rw [← Set.inter_iUnion₂, ← hS_compl_union, Set.inter_eq_left.mpr hsub_compl]
    rw [h_inter]
    exact (measure_biUnion_null_iff hB₀_count).mpr hnull_U
  let d_tilde : E → ℝ := fun η : E ↦ d' (-η)
  have hd_tilde_comp : IsNonnegBoundedCompactFun d_tilde := isNonnegBoundedCompactFun_neg hd'_comp
  let D : E → ℝ :=
    (realConvPow j d') ⋆[ContinuousLinearMap.mul ℝ ℝ] (realConvPow (j - 1) d_tilde)
  have hD_comp : IsNonnegBoundedCompactFun D :=
    isNonnegBoundedCompactFun_convolution
      (isNonnegBoundedCompactFun_realConvPow hj1 hd'_comp)
      (isNonnegBoundedCompactFun_realConvPow (by omega : 1 ≤ j - 1) hd_tilde_comp)
  have hD_supp : Function.support D ⊆ iterateSumSet j S := by
    refine (support_convolution_real_subset _ _).trans ?_
    rw [iterateSumSet_def]
    refine Set.add_subset_add ?_ ?_
    · refine (support_realConvPow_subset hj1 d').trans ?_
      have hrec : ∀ m : ℕ,
          Nat.rec (motive := fun _ ↦ Set E) {0} (fun _ acc ↦ acc + Function.support d') m ⊆
          Nat.rec (motive := fun _ ↦ Set E) {0} (fun _ acc ↦ acc + S) m := by
        intro m
        induction m with
        | zero => exact Set.Subset.rfl
        | succ k ih => exact Set.add_subset_add ih hd'_supp_sub
      exact hrec j
    · refine (support_realConvPow_subset (by omega : 1 ≤ j - 1) d_tilde).trans ?_
      have hsub2 : Function.support d_tilde ⊆ -S := by
        intro η hη
        rw [Set.mem_neg]
        exact hd'_supp_sub hη
      have hrec : ∀ m : ℕ,
          Nat.rec (motive := fun _ ↦ Set E) {0} (fun _ acc ↦ acc + Function.support d_tilde) m ⊆
          Nat.rec (motive := fun _ ↦ Set E) {0} (fun _ acc ↦ acc + -S) m := by
        intro m
        induction m with
        | zero => exact Set.Subset.rfl
        | succ k ih => exact Set.add_subset_add ih hsub2
      exact hrec (j - 1)
  have hFn_ae : (lpIntegerMajorantPowerLp hj v : E → ℂ) =ᵐ[volume]
      𝓕⁻ (fun ξ : E ↦ (D ξ : ℂ)) := by
    let d_orig_tilde : E → ℝ := fun η : E ↦ d (-η)
    have hd_orig_tilde_comp : IsNonnegBoundedCompactFun d_orig_tilde :=
      isNonnegBoundedCompactFun_neg hd
    have hD_eq_orig : ∀ x : E, D x =
        ((realConvPow j d) ⋆[ContinuousLinearMap.mul ℝ ℝ]
          (realConvPow (j - 1) d_orig_tilde)) x := by
      intro x
      have hd_neg_ae : d_tilde =ᵐ[volume] d_orig_tilde :=
        (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae_eq_comp
          hd'_ae.symm
      refine convolution_congr_ae_real
        (Eventually.of_forall fun y ↦ realConvPow_congr_ae hj hd'_ae.symm y)
        ?_ x
      rcases eq_or_ne (j - 1) 1 with h1 | hne1
      · rw [h1, realConvPow_one, realConvPow_one]; exact hd_neg_ae
      · exact Eventually.of_forall fun y ↦ realConvPow_congr_ae (by omega) hd_neg_ae y
    let dc : E → ℂ := fun ξ : E ↦ (d ξ : ℂ)
    let dtc : E → ℂ := fun ξ : E ↦ (d_orig_tilde ξ : ℂ)
    have hdc_int : Integrable dc (volume : Measure E) :=
      IsNonnegBoundedCompactFun.integrable_ofReal hd
    have hdtc_int : Integrable dtc (volume : Measure E) :=
      IsNonnegBoundedCompactFun.integrable_ofReal hd_orig_tilde_comp
    have hM_dc : ∀ ξ : E, ‖dc ξ‖ ≤ M_d := fun ξ ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (hd.2.1 ξ)]; exact hM_d ξ
    have hM_dtc : ∀ ξ : E, ‖dtc ξ‖ ≤ M_d := fun ξ ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (hd.2.1 (-ξ))]; exact hM_d (-ξ)
    obtain ⟨hj_int, _⟩ := integrable_and_bdd_complexConvPow hj1 hdc_int hM_dc
    obtain ⟨hj1_int, _⟩ :=
      integrable_and_bdd_complexConvPow (by omega : 1 ≤ j - 1) hdtc_int hM_dtc
    have hc1 : complexConvPow j dc = fun y : E ↦ (realConvPow j d y : ℂ) :=
      funext fun y ↦ ofReal_realConvPow hj1 d y
    have hc2 : complexConvPow (j - 1) dtc = fun y : E ↦ (realConvPow (j - 1) d_orig_tilde y : ℂ) :=
      funext fun y ↦ ofReal_realConvPow (by omega : 1 ≤ j - 1) d_orig_tilde y
    have hc3 : ((fun y : E ↦ (realConvPow j d y : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        (fun y : E ↦ (realConvPow (j - 1) d_orig_tilde y : ℂ))) = fun y : E ↦ (D y : ℂ) :=
      funext fun y ↦ by rw [ofReal_convolution y, hD_eq_orig y]
    filter_upwards [coeFn_lpIntegerMajorantPowerLp hj v, hv, hu_ae] with x hF hvx hux
    rw [hF, hvx, hux, lpIntegerMajorantPower_apply, starRingEnd_fourierInv_ofReal,
      ← fourierInv_complexConvPow hj1 hdc_int hM_dc x,
      ← fourierInv_complexConvPow (by omega : 1 ≤ j - 1) hdtc_int hM_dtc x,
      ← Real.fourierInv_mul_convolution_eq hj_int hj1_int x, hc1, hc2, hc3]
  refine ⟨D, hD_comp, ?_, hD_supp⟩
  set Fn : Lp ℂ (specialExponent j) (volume : Measure E) := lpIntegerMajorantPowerLp hj v
  have htd_eq := fourierTransformLp_toTemperedDistribution_eq hp2 Fn
  have hpair : ∀ ψ : 𝓢(E, ℂ),
      (𝓕 (Lp.toTemperedDistribution Fn) : 𝓢'(E, ℂ)) ψ = ∫ ξ : E, ψ ξ * (D ξ : ℂ) := by
    intro ψ
    rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
    have hFn_int : ∫ x : E, (𝓕 ψ) x • (Fn : E → ℂ) x =
        ∫ x : E, (𝓕 ψ) x • 𝓕⁻ (fun ξ : E ↦ (D ξ : ℂ)) x :=
      integral_congr_ae (hFn_ae.mono fun y hy ↦ by dsimp only; rw [hy])
    rw [hFn_int, SchwartzMap.fourier_coe]
    have hneg_fourier : ∀ y : E,
        𝓕⁻ (fun ξ : E ↦ (D ξ : ℂ)) y = 𝓕 (fun ξ : E ↦ (D ξ : ℂ)) (-y) := fun y ↦
      Real.fourierInv_eq_fourier_neg _ y
    simp_rw [smul_eq_mul, hneg_fourier]
    have hchg := integral_neg_eq_self (μ := volume)
      (fun y : E ↦ (𝓕 (ψ : E → ℂ)) (-y) * 𝓕 (fun ξ : E ↦ (D ξ : ℂ)) y)
    simp_rw [neg_neg] at hchg
    rw [hchg]
    have hL : Continuous fun p : E × E ↦ (innerₗ E) p.1 p.2 := by
      simp only [innerₗ_apply_apply]; fun_prop
    have hfub := VectorFourier.integral_fourierIntegral_smul_eq_flip
      Real.continuous_fourierChar hL
      ((Measure.measurePreserving_neg (volume : Measure E)).integrable_comp_of_integrable
        ((𝓕 ψ).integrable (μ := volume)))
      (IsNonnegBoundedCompactFun.integrable_ofReal hD_comp)
    rw [flip_innerₗ] at hfub
    have hfour_inv : VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ E)
        (⇑(𝓕 ψ : 𝓢(E, ℂ)) ∘ Neg.neg) = (ψ : E → ℂ) := by
      ext ξ
      have h1 : VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ E)
          (⇑(𝓕 ψ : 𝓢(E, ℂ)) ∘ Neg.neg) ξ = (𝓕⁻ (𝓕 (ψ : E → ℂ))) ξ := by
        rw [Real.fourierInv_eq, SchwartzMap.fourier_coe]
        change ∫ y : E, Real.fourierChar (-⟪y, ξ⟫) • 𝓕 (ψ : E → ℂ) (-y) =
          ∫ y : E, Real.fourierChar ⟪y, ξ⟫ • 𝓕 (ψ : E → ℂ) y
        have hchg2 := integral_neg_eq_self (μ := volume)
          (fun y : E ↦ Real.fourierChar ⟪y, ξ⟫ • 𝓕 (ψ : E → ℂ) y)
        rw [← hchg2]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        simp [inner_neg_left]
      rw [h1, ψ.continuous.fourierInv_fourier_eq
        (ψ.integrable (μ := volume)) ((𝓕 ψ).integrable (μ := volume))]
    rw [hfour_inv] at hfub
    simp_rw [Function.comp_apply, SchwartzMap.fourier_coe,
      smul_eq_mul, mul_comm _ (D _ : ℂ), mul_comm (D _ : ℂ) (ψ _)] at hfub
    exact hfub.symm
  have h2le : 2 ≤ (specialExponent j).conjExponent := two_le_conjExponent_of_le_two hp1 hp2
  have hdiff_loc : LocallyIntegrable
      (fun ξ : E ↦ (fourierTransformLp E (specialExponent j) hp2 Fn : E → ℂ) ξ - (D ξ : ℂ))
      (volume : Measure E) :=
    ((Lp.memLp _).locallyIntegrable (one_le_two.trans h2le)).sub
      ((IsNonnegBoundedCompactFun.integrable_ofReal hD_comp).locallyIntegrable)
  have hae_diff : (fun ξ : E ↦ (fourierTransformLp E (specialExponent j) hp2 Fn : E → ℂ) ξ -
      (D ξ : ℂ)) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc fun g hg_diff hg_supp ↦ ?_
    let ψ₀ : 𝓓^{⊤}((⊤ : TopologicalSpace.Opens E), ℂ) :=
      { toFun := fun ξ ↦ (g ξ : ℂ)
        contDiff' := Complex.ofRealCLM.contDiff.comp hg_diff
        hasCompactSupport' := hg_supp.comp_left Complex.ofReal_zero
        tsupport_subset' := Set.subset_univ _ }
    let ψ : 𝓢(E, ℂ) := ψ₀.hasCompactSupport.toSchwartzMap ψ₀.contDiff
    have h0 := congrArg (fun T : 𝓢'(E, ℂ) ↦ T ψ) htd_eq
    rw [Lp.toTemperedDistribution_apply, hpair ψ] at h0
    have hψ_coe : (ψ : E → ℂ) = fun ξ : E ↦ (g ξ : ℂ) := rfl
    rw [hψ_coe] at h0
    simp_rw [smul_eq_mul] at h0
    simp_rw [Complex.real_smul, mul_sub]
    have hg_memLp_p : MemLp (fun ξ : E ↦ (g ξ : ℂ)) (specialExponent j) volume :=
      (Complex.continuous_ofReal.comp hg_diff.continuous).memLp_of_hasCompactSupport
        (hg_supp.comp_left Complex.ofReal_zero)
    rw [integral_sub
      (show Integrable (fun ξ : E ↦
          (g ξ : ℂ) * (fourierTransformLp E (specialExponent j) hp2 Fn : E → ℂ) ξ) volume from
        hg_memLp_p.integrable_mul (Lp.memLp (fourierTransformLp E (specialExponent j) hp2 Fn)))
      (show Integrable (fun ξ : E ↦ (g ξ : ℂ) * (D ξ : ℂ)) volume from
        hg_memLp_p.integrable_mul
          (IsNonnegBoundedCompactFun.memLp_ofReal hD_comp
            (q := (specialExponent j).conjExponent)))]
    exact sub_eq_zero.mpr h0
  filter_upwards [hae_diff] with ξ hξ
  exact sub_eq_zero.mp hξ

/-- Given `h ∈ closure (EuclideanDualSet p c)`, `r > 0`, and `F = lpIntegerMajorantPowerLp hj G`
(`G = r • h`), if `F` is a partial majorant of `c = 𝓕_p f`, then `F` is a full Euclidean
majorant of `f`, `𝓕 G` is a nonnegative tempered distribution, and
`dsupport (𝓕 F) ⊆ closure (iterateSumSet j (dsupport (𝓕 f)))`. -/
private lemma isEuclideanMajorant_and_dsupport_of_mem_closure {j : ℕ} (hj : 2 ≤ j)
    [Fact (1 ≤ specialExponent j)] [Fact (1 ≤ dualEvenExponent j)]
    (f : Lp ℂ (specialExponent j) (volume : Measure E))
    {h : Lp ℂ (specialExponent j).conjExponent (volume : Measure E)}
    (hh_cl : h ∈ closure (EuclideanDualSet (specialExponent j)
      (fourierTransformLp E (specialExponent j) (specialExponent_le_two hj) f)))
    {r : ℝ} (hr : 0 < r)
    (h_2j : Lp ℂ (dualEvenExponent j) (volume : Measure E))
    (hh_2j_ae : (h_2j : E → ℂ) =ᵐ[volume] (h : E → ℂ))
    (hpart : IsPartialMajorant (specialExponent_le_two hj)
      (fourierTransformLp E (specialExponent j) (specialExponent_le_two hj) f)
      (lpIntegerMajorantPowerLp hj ((r : ℂ) • h_2j))) :
    IsEuclideanMajorant (specialExponent_le_two hj) f
        (lpIntegerMajorantPowerLp hj ((r : ℂ) • h_2j)) ∧
      IsNonnegTemperedDist
        (𝓕 (Lp.toTemperedDistribution ((r : ℂ) • h_2j)) : 𝓢'(E, ℂ)) ∧
      Distribution.dsupport
          (𝓕 (Lp.toTemperedDistribution
            (lpIntegerMajorantPowerLp hj ((r : ℂ) • h_2j))) : 𝓢'(E, ℂ)) ⊆
        closure (iterateSumSet j
          (Distribution.dsupport (𝓕 (Lp.toTemperedDistribution f) : 𝓢'(E, ℂ)))) := by
  have hj1 : 1 ≤ j := by omega
  have hp1 : 1 < specialExponent j := one_lt_specialExponent hj
  have hp2 : specialExponent j ≤ 2 := specialExponent_le_two hj
  have hconj : (specialExponent j).HolderConjugate (specialExponent j).conjExponent :=
    ENNReal.HolderConjugate.conjExponent hp1.le
  have hp_ne_top : specialExponent j ≠ ∞ := (hp2.trans_lt ENNReal.ofNat_lt_top).ne
  have hq_ne_top : (specialExponent j).conjExponent ≠ ∞ := conjExponent_ne_top_of_one_lt hp1
  have hconj_eq : (specialExponent j).conjExponent = dualEvenExponent j :=
    conjExponent_specialExponent hj1
  set c : Lp ℂ (specialExponent j).conjExponent (volume : Measure E) :=
    fourierTransformLp E (specialExponent j) hp2 f
  set S : Set E := Distribution.dsupport (𝓕 (Lp.toTemperedDistribution f) : 𝓢'(E, ℂ))
  set G : Lp ℂ (dualEvenExponent j) (volume : Measure E) := (r : ℂ) • h_2j
  set F : Lp ℂ (specialExponent j) (volume : Measure E) := lpIntegerMajorantPowerLp hj G
  rw [mem_closure_iff_seq_limit] at hh_cl
  obtain ⟨u, hu_mem, hu_tend⟩ := hh_cl
  let v : ℕ → Lp ℂ (dualEvenExponent j) (volume : Measure E) := fun n ↦
    (by rw [MemLp, ← hconj_eq]; exact Lp.memLp (u n) :
      MemLp (u n : E → ℂ) (dualEvenExponent j) volume).toLp _
  have hv_ae : ∀ n : ℕ, (v n : E → ℂ) =ᵐ[volume] (u n : E → ℂ) := fun n ↦
    (by rw [MemLp, ← hconj_eq]; exact Lp.memLp (u n) :
      MemLp (u n : E → ℂ) (dualEvenExponent j) volume).coeFn_toLp
  have hv_tend : Tendsto v atTop (𝓝 h_2j) := by
    rw [Metric.tendsto_atTop] at hu_tend ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu_tend ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist_eq : dist (v n) h_2j = dist (u n) h := by
      rw [dist_eq_norm, dist_eq_norm, Lp.norm_def, Lp.norm_def]
      congr 1
      have h1 : eLpNorm ((v n - h_2j : Lp ℂ (dualEvenExponent j) volume) : E → ℂ)
          (dualEvenExponent j) volume =
          eLpNorm (fun x : E ↦ (u n : E → ℂ) x - (h : E → ℂ) x) (dualEvenExponent j) volume := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (v n) h_2j, hv_ae n, hh_2j_ae] with x hx1 hx2 hx3
        rw [hx1, Pi.sub_apply, hx2, hx3]
      have h2 : eLpNorm ((u n - h : Lp ℂ (specialExponent j).conjExponent volume) : E → ℂ)
          (specialExponent j).conjExponent volume =
          eLpNorm (fun x : E ↦ (u n : E → ℂ) x - (h : E → ℂ) x)
            (specialExponent j).conjExponent volume := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (u n) h] with x hx1
        rw [hx1, Pi.sub_apply]
      rw [h1, h2]
      exact congrArg (fun p : ℝ≥0∞ ↦ eLpNorm (fun x : E ↦ (u n : E → ℂ) x - (h : E → ℂ) x)
        p volume) hconj_eq.symm
    rw [hdist_eq]
    exact hN n hn
  let Fn_unscaled : ℕ → Lp ℂ (specialExponent j) (volume : Measure E) :=
    fun n ↦ lpIntegerMajorantPowerLp hj (v n)
  have hFn_unscaled_tend : Tendsto Fn_unscaled atTop (𝓝 (lpIntegerMajorantPowerLp hj h_2j)) :=
    tendsto_lpIntegerMajorantPowerLp hj hv_tend
  have hF_scale : F = ((r ^ (2 * j - 1) : ℝ) : ℂ) • lpIntegerMajorantPowerLp hj h_2j :=
    lpIntegerMajorantPowerLp_smul hj r h_2j
  let Fn : ℕ → Lp ℂ (specialExponent j) (volume : Measure E) :=
    fun n ↦ ((r ^ (2 * j - 1) : ℝ) : ℂ) • Fn_unscaled n
  have hFn_tend : Tendsto Fn atTop (𝓝 F) := by
    rw [hF_scale]
    exact (continuous_const_smul _).continuousAt.tendsto.comp hFn_unscaled_tend
  have hD_seq : ∀ n : ℕ, ∃ D_n : E → ℝ, IsNonnegBoundedCompactFun D_n ∧
      (fourierTransformLp E (specialExponent j) hp2 (Fn n) : E → ℂ) =ᵐ[volume]
        (fun ξ : E ↦ (D_n ξ : ℂ)) ∧
      Function.support D_n ⊆ iterateSumSet j S := by
    intro n
    obtain ⟨D₀, hD₀_comp, hD₀_ae, hD₀_supp⟩ :=
      fourierTransformLp_lpIntegerMajorantPowerLp_of_mem_euclideanDualSet
        hj f (hu_mem n) (v n) (hv_ae n)
    have hrpow_pos : 0 < r ^ (2 * j - 1) := pow_pos hr _
    refine ⟨fun ξ : E ↦ r ^ (2 * j - 1) * D₀ ξ, ?_, ?_, ?_⟩
    · refine ⟨hD₀_comp.1.const_mul _, fun ξ ↦ mul_nonneg hrpow_pos.le (hD₀_comp.2.1 ξ), ?_, ?_⟩
      · obtain ⟨M₀, hM₀⟩ := hD₀_comp.2.2.1
        exact ⟨r ^ (2 * j - 1) * M₀, fun ξ ↦ mul_le_mul_of_nonneg_left (hM₀ ξ) hrpow_pos.le⟩
      · refine hD₀_comp.2.2.2.subset fun ξ hξ ↦ ?_
        rw [Function.mem_support] at hξ ⊢
        exact right_ne_zero_of_mul hξ
    · dsimp only [Fn]
      rw [map_smul]
      filter_upwards [Lp.coeFn_smul (((r ^ (2 * j - 1) : ℝ) : ℂ))
          (fourierTransformLp E (specialExponent j) hp2 (Fn_unscaled n)), hD₀_ae] with ξ hsm h0
      rw [hsm, Pi.smul_apply, smul_eq_mul, h0, Complex.ofReal_mul]
    · refine Set.Subset.trans (fun ξ hξ ↦ ?_) hD₀_supp
      rw [Function.mem_support] at hξ ⊢
      exact right_ne_zero_of_mul hξ
  choose D_n hD_n_comp hD_n_ae hD_n_supp using hD_seq
  have hfour_tend : Tendsto (fun n : ℕ ↦ fourierTransformLp E (specialExponent j) hp2 (Fn n))
      atTop (𝓝 (fourierTransformLp E (specialExponent j) hp2 F)) :=
    (fourierTransformLp E (specialExponent j) hp2).continuous.continuousAt.tendsto.comp hFn_tend
  have hfour_nonneg_ae : ∀ᵐ ξ : E,
      ((fourierTransformLp E (specialExponent j) hp2 F : E → ℂ) ξ).im = 0 ∧
        0 ≤ ((fourierTransformLp E (specialExponent j) hp2 F : E → ℂ) ξ).re := by
    have h_eLp_tend : Tendsto
        (fun n : ℕ ↦ eLpNorm
          ((fourierTransformLp E (specialExponent j) hp2 (Fn n) : E → ℂ) -
            (fourierTransformLp E (specialExponent j) hp2 F : E → ℂ))
          (specialExponent j).conjExponent volume)
        atTop (𝓝 0) := by
      have hdist_tend : Tendsto
          (fun n : ℕ ↦ ‖fourierTransformLp E (specialExponent j) hp2 (Fn n) -
            fourierTransformLp E (specialExponent j) hp2 F‖)
          atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hfour_tend
      have heq_fn : (fun n : ℕ ↦ eLpNorm
          ((fourierTransformLp E (specialExponent j) hp2 (Fn n) : E → ℂ) -
            (fourierTransformLp E (specialExponent j) hp2 F : E → ℂ))
          (specialExponent j).conjExponent volume) =
          fun n : ℕ ↦ ENNReal.ofReal
            ‖fourierTransformLp E (specialExponent j) hp2 (Fn n) -
              fourierTransformLp E (specialExponent j) hp2 F‖ := by
        ext n
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
        exact eLpNorm_congr_ae (Lp.coeFn_sub _ _).symm
      rw [heq_fn, ← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hdist_tend
    have hq_ne_zero : (specialExponent j).conjExponent ≠ 0 := by
      rw [hconj_eq, dualEvenExponent_def]
      exact Nat.cast_ne_zero.mpr (by omega)
    obtain ⟨φ_sub, _, hφ_ae⟩ :=
      (tendstoInMeasure_of_tendsto_eLpNorm hq_ne_zero h_eLp_tend).exists_seq_tendsto_ae
    have hall_ae : ∀ᵐ ξ : E, ∀ k : ℕ,
        (fourierTransformLp E (specialExponent j) hp2 (Fn (φ_sub k)) : E → ℂ) ξ =
          (D_n (φ_sub k) ξ : ℂ) :=
      ae_all_iff.mpr fun k ↦ hD_n_ae (φ_sub k)
    filter_upwards [hφ_ae, hall_ae] with ξ hξ_tend hξ_eq
    have hpt_tend : Tendsto (fun k : ℕ ↦ ((D_n (φ_sub k) ξ : ℝ) : ℂ)) atTop
        (𝓝 ((fourierTransformLp E (specialExponent j) hp2 F : E → ℂ) ξ)) :=
      hξ_tend.congr fun k ↦ hξ_eq k
    have him_tend : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop
        (𝓝 ((fourierTransformLp E (specialExponent j) hp2 F : E → ℂ) ξ).im) :=
      (Complex.continuous_im.continuousAt.tendsto.comp hpt_tend).congr fun _ ↦ Complex.ofReal_im _
    have hre_tend : Tendsto (fun k : ℕ ↦ D_n (φ_sub k) ξ) atTop
        (𝓝 ((fourierTransformLp E (specialExponent j) hp2 F : E → ℂ) ξ).re) :=
      (Complex.continuous_re.continuousAt.tendsto.comp hpt_tend).congr fun _ ↦ Complex.ofReal_re _
    refine ⟨tendsto_nhds_unique him_tend tendsto_const_nhds, ?_⟩
    exact ge_of_tendsto' hre_tend fun k ↦ (hD_n_comp (φ_sub k)).2.1 ξ
  have hfull_maj : IsEuclideanMajorant hp2 f F := by
    filter_upwards [hpart, hfour_nonneg_ae] with ξ hp_ξ hnn_ξ
    by_cases hc0 : (c : E → ℂ) ξ = 0
    · refine ⟨hnn_ξ.1, ?_⟩
      dsimp only [c] at hc0
      rw [hc0, norm_zero]
      exact hnn_ξ.2
    · exact hp_ξ hc0
  have hG_nonneg : IsNonnegTemperedDist (𝓕 (Lp.toTemperedDistribution G) : 𝓢'(E, ℂ)) := by
    intro φ hφ_nn
    have htend_G : Tendsto
        (fun n : ℕ ↦ (𝓕 (Lp.toTemperedDistribution ((r : ℂ) • u n)) : 𝓢'(E, ℂ)) φ)
        atTop (𝓝 ((𝓕 (Lp.toTemperedDistribution G) : 𝓢'(E, ℂ)) φ)) := by
      have hG_eq_h : (Lp.toTemperedDistribution G : 𝓢'(E, ℂ)) =
          (r : ℂ) • (Lp.toTemperedDistribution h : 𝓢'(E, ℂ)) := by
        ext ψ
        rw [Lp.toTemperedDistribution_apply, smul_apply,
          Lp.toTemperedDistribution_apply, ← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul (r : ℂ) h_2j, hh_2j_ae] with y hsm hy
        dsimp only [G]
        rw [hsm, Pi.smul_apply, hy, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        ring
      rw [hG_eq_h, TemperedDistribution.fourier_apply, smul_apply,
        ← TemperedDistribution.fourier_apply, Metric.tendsto_atTop]
      intro ε hε
      set C : ℝ := r * ‖(𝓕 φ).toLp (specialExponent j) volume‖
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu_tend (ε / (C + 1)) (by positivity)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm, TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
        TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply, smul_eq_mul]
      have hsub_eq :
          (∫ y : E, (𝓕 φ) y •
            ((r : ℂ) • u n : Lp ℂ (specialExponent j).conjExponent volume) y) -
          (r : ℂ) * ∫ y : E, (𝓕 φ) y • (h : E → ℂ) y =
          (r : ℂ) * ∫ y : E, (𝓕 φ) y *
            ((u n - h : Lp ℂ (specialExponent j).conjExponent volume) : E → ℂ) y := by
        rw [← integral_const_mul, ← integral_sub
          (((𝓕 φ).memLp (specialExponent j) volume).integrable_mul (Lp.memLp _))
          ((((𝓕 φ).memLp (specialExponent j) volume).integrable_mul (Lp.memLp h)).const_mul _),
          ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul (r : ℂ) (u n), Lp.coeFn_sub (u n) h] with y hsm hsub
        rw [hsm, Pi.smul_apply, hsub, Pi.sub_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        ring
      rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      have hle := norm_integral_mul_le_norm_mul_norm hconj hp_ne_top hq_ne_top
        ((𝓕 φ).memLp (specialExponent j) volume) (Lp.memLp (u n - h))
      rw [← Lp.norm_toLp ((𝓕 φ : 𝓢(E, ℂ)) : E → ℂ) ((𝓕 φ).memLp (specialExponent j) volume),
        ← Lp.norm_def] at hle
      have hdist_lt : ‖u n - h‖ < ε / (C + 1) := by simpa [dist_eq_norm] using hN n hn
      calc r * ‖∫ y : E, (𝓕 φ) y *
              ((u n - h : Lp ℂ (specialExponent j).conjExponent volume) : E → ℂ) y‖
          ≤ r * (‖(𝓕 φ).toLp (specialExponent j) volume‖ * ‖u n - h‖) :=
              mul_le_mul_of_nonneg_left hle hr.le
        _ = C * ‖u n - h‖ := by dsimp [C]; ring
        _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hdist_lt.le (by positivity)
        _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_right (lt_add_one C) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    have hseq_nn : ∀ n : ℕ,
        ((𝓕 (Lp.toTemperedDistribution ((r : ℂ) • u n)) : 𝓢'(E, ℂ)) φ).im = 0 ∧
          0 ≤ ((𝓕 (Lp.toTemperedDistribution ((r : ℂ) • u n)) : 𝓢'(E, ℂ)) φ).re := by
      intro n
      obtain ⟨d₀, hd₀, _, _, hu₀_ae⟩ := hu_mem n
      have hpair_u : (𝓕 (Lp.toTemperedDistribution ((r : ℂ) • u n)) : 𝓢'(E, ℂ)) φ =
          ((r * ∫ ξ : E, (φ ξ).re * d₀ ξ : ℝ) : ℂ) := by
        rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
        have hu_int : ∫ x : E, (𝓕 φ) x •
            ((r : ℂ) • u n : Lp ℂ (specialExponent j).conjExponent volume) x =
            (r : ℂ) * ∫ x : E, (𝓕 φ) x • 𝓕⁻ (fun ξ : E ↦ (d₀ ξ : ℂ)) x := by
          rw [← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul (r : ℂ) (u n), hu₀_ae] with y hsm hy
          rw [hsm, Pi.smul_apply, hy, smul_eq_mul, smul_eq_mul, smul_eq_mul]
          ring
        rw [hu_int, SchwartzMap.fourier_coe]
        have hneg_fourier : ∀ y : E,
            𝓕⁻ (fun ξ : E ↦ (d₀ ξ : ℂ)) y = 𝓕 (fun ξ : E ↦ (d₀ ξ : ℂ)) (-y) := fun y ↦
          Real.fourierInv_eq_fourier_neg _ y
        simp_rw [smul_eq_mul, hneg_fourier]
        have hchg := integral_neg_eq_self (μ := volume)
          (fun y : E ↦ (𝓕 (φ : E → ℂ)) (-y) * 𝓕 (fun ξ : E ↦ (d₀ ξ : ℂ)) y)
        simp_rw [neg_neg] at hchg
        rw [hchg]
        have hL : Continuous fun p : E × E ↦ (innerₗ E) p.1 p.2 := by
          simp only [innerₗ_apply_apply]; fun_prop
        have hfub := VectorFourier.integral_fourierIntegral_smul_eq_flip
          Real.continuous_fourierChar hL
          ((Measure.measurePreserving_neg (volume : Measure E)).integrable_comp_of_integrable
            ((𝓕 φ).integrable (μ := volume)))
          (IsNonnegBoundedCompactFun.integrable_ofReal hd₀)
        rw [flip_innerₗ] at hfub
        have hfour_inv : VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ E)
            (⇑(𝓕 φ : 𝓢(E, ℂ)) ∘ Neg.neg) = (φ : E → ℂ) := by
          ext ξ
          have h1 : VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ E)
              (⇑(𝓕 φ : 𝓢(E, ℂ)) ∘ Neg.neg) ξ = (𝓕⁻ (𝓕 (φ : E → ℂ))) ξ := by
            rw [Real.fourierInv_eq, SchwartzMap.fourier_coe]
            change ∫ y : E, Real.fourierChar (-⟪y, ξ⟫) • 𝓕 (φ : E → ℂ) (-y) =
              ∫ y : E, Real.fourierChar ⟪y, ξ⟫ • 𝓕 (φ : E → ℂ) y
            have hchg2 := integral_neg_eq_self (μ := volume)
              (fun y : E ↦ Real.fourierChar ⟪y, ξ⟫ • 𝓕 (φ : E → ℂ) y)
            rw [← hchg2]
            refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
            simp [inner_neg_left]
          rw [h1, φ.continuous.fourierInv_fourier_eq
            (φ.integrable (μ := volume)) ((𝓕 φ).integrable (μ := volume))]
        rw [hfour_inv] at hfub
        simp_rw [Function.comp_apply, SchwartzMap.fourier_coe, smul_eq_mul] at hfub
        have hint_real : ∫ ξ : E, (d₀ ξ : ℂ) * φ ξ =
            ((∫ ξ : E, (φ ξ).re * d₀ ξ : ℝ) : ℂ) := by
          change ∫ ξ : E, (d₀ ξ : ℂ) * φ ξ = RCLike.ofReal (∫ ξ : E, (φ ξ).re * d₀ ξ)
          rw [← integral_ofReal]
          refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
          apply Complex.ext
          · change ((d₀ ξ : ℂ) * φ ξ).re = (φ ξ).re * d₀ ξ
            rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, (hφ_nn ξ).1,
              mul_zero, sub_zero, mul_comm]
          · change ((d₀ ξ : ℂ) * φ ξ).im = 0
            rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, (hφ_nn ξ).1,
              mul_zero, zero_mul, add_zero]
        have hfub' : ∫ x : E, 𝓕 (φ : E → ℂ) (-x) * 𝓕 (fun ξ : E ↦ (d₀ ξ : ℂ)) x =
            ∫ ξ : E, (d₀ ξ : ℂ) * φ ξ := by
          have h1 : ∫ x : E, 𝓕 (φ : E → ℂ) (-x) * 𝓕 (fun ξ : E ↦ (d₀ ξ : ℂ)) x =
              ∫ ξ : E, φ ξ * (d₀ ξ : ℂ) := hfub.symm
          rw [h1]
          exact integral_congr_ae (Eventually.of_forall fun ξ ↦ mul_comm _ _)
        rw [hfub', hint_real, Complex.ofReal_mul]
      rw [hpair_u, Complex.ofReal_im, Complex.ofReal_re]
      refine ⟨rfl, mul_nonneg hr.le (integral_nonneg fun ξ ↦ ?_)⟩
      exact mul_nonneg (hφ_nn ξ).2 (hd₀.2.1 ξ)
    refine ⟨?_, ?_⟩
    · have him_tend := (Complex.continuous_im.continuousAt.tendsto.comp htend_G).congr
        fun n ↦ (hseq_nn n).1
      exact (tendsto_const_nhds_iff.mp him_tend).symm
    · have hre_tend := Complex.continuous_re.continuousAt.tendsto.comp htend_G
      exact ge_of_tendsto' hre_tend fun n ↦ (hseq_nn n).2
  have hF_supp : Distribution.dsupport
      (𝓕 (Lp.toTemperedDistribution F) : 𝓢'(E, ℂ)) ⊆ closure (iterateSumSet j S) := by
    refine compl_subset_compl.1 fun x hx ↦ ?_
    rw [mem_compl_iff] at hx ⊢
    rw [notMem_dsupport_iff]
    refine ⟨(closure (iterateSumSet j S))ᶜ, ?_, isClosed_closure.isOpen_compl, hx⟩
    intro φ hφ_supp
    have htend_F : Tendsto (fun n : ℕ ↦ (𝓕 (Lp.toTemperedDistribution (Fn n)) : 𝓢'(E, ℂ)) φ)
        atTop (𝓝 ((𝓕 (Lp.toTemperedDistribution F) : 𝓢'(E, ℂ)) φ)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      set C : ℝ := ‖(𝓕 φ).toLp (specialExponent j).conjExponent volume‖
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hFn_tend (ε / (C + 1)) (by positivity)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm, TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
        TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
        ← integral_sub
          (((𝓕 φ).memLp (specialExponent j).conjExponent volume).integrable_mul (Lp.memLp (Fn n)))
          (((𝓕 φ).memLp (specialExponent j).conjExponent volume).integrable_mul (Lp.memLp F))]
      have hsub_ae : ∀ᵐ y : E,
          (𝓕 φ) y • (Fn n : E → ℂ) y - (𝓕 φ) y • (F : E → ℂ) y =
            (𝓕 φ) y * ((Fn n - F : Lp ℂ (specialExponent j) volume) : E → ℂ) y := by
        filter_upwards [Lp.coeFn_sub (Fn n) F] with y hy
        rw [hy, Pi.sub_apply, smul_eq_mul, smul_eq_mul, mul_sub]
      rw [integral_congr_ae hsub_ae]
      have hle := norm_integral_mul_le_norm_mul_norm hconj.symm hq_ne_top hp_ne_top
        ((𝓕 φ).memLp (specialExponent j).conjExponent volume) (Lp.memLp (Fn n - F))
      rw [← Lp.norm_toLp ((𝓕 φ : 𝓢(E, ℂ)) : E → ℂ)
          ((𝓕 φ).memLp (specialExponent j).conjExponent volume), ← Lp.norm_def] at hle
      have hdist_lt : ‖Fn n - F‖ < ε / (C + 1) := by simpa [dist_eq_norm] using hN n hn
      calc ‖∫ y : E, (𝓕 φ) y * ((Fn n - F : Lp ℂ (specialExponent j) volume) : E → ℂ) y‖
          ≤ C * ‖Fn n - F‖ := hle
        _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hdist_lt.le (norm_nonneg _)
        _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_right (lt_add_one C) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    have hzero_seq : ∀ n : ℕ, (𝓕 (Lp.toTemperedDistribution (Fn n)) : 𝓢'(E, ℂ)) φ = 0 := by
      intro n
      rw [← fourierTransformLp_toTemperedDistribution_eq hp2 (Fn n),
        Lp.toTemperedDistribution_apply]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hD_n_ae n] with ξ hξ
      rw [hξ, smul_eq_mul]
      by_cases hξ_cl : ξ ∈ closure (iterateSumSet j S)
      · have hφ0 : φ ξ = 0 :=
          image_eq_zero_of_notMem_tsupport fun hmem ↦ hφ_supp hmem hξ_cl
        simp [hφ0]
      · have hD0 : D_n n ξ = 0 := Function.notMem_support.mp fun hmem ↦
          hξ_cl (subset_closure (hD_n_supp n hmem))
        simp [hD0]
    simp_rw [hzero_seq] at htend_F
    exact (tendsto_const_nhds_iff.mp htend_F).symm
  exact ⟨hfull_maj, hG_nonneg, hF_supp⟩

end FullMajorantAndSupport

section MainTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Appendix A, Theorem A.1**:
for `p = 2j / (2j - 1)` with an integer `j ≥ 2` and any `f ∈ L^p(E)`, `f` admits a
minimal-norm Fourier majorant `F = G^j (\overline{G})^{j-1}` with `G ∈ L^{2j}(E)`,
`𝓕 G ≥ 0` as a tempered distribution, `dsupport (𝓕 G) ⊆ dsupport (𝓕 f)`,
`‖G‖_{2j} \le ‖f‖_p^{1/(2j-1)}`, `‖F‖_p \le ‖f‖_p`, and
`dsupport (𝓕 F) ⊆ closure (j S + (j - 1)(-S))` where `S = dsupport (𝓕 f)`. -/
theorem theorem_euclidean_majorant {j : ℕ} (hj : 2 ≤ j)
    [Fact (1 ≤ specialExponent j)] [Fact (1 ≤ dualEvenExponent j)]
    (f : Lp ℂ (specialExponent j) (volume : Measure E)) :
    ∃ (G : Lp ℂ (dualEvenExponent j) (volume : Measure E))
      (F : Lp ℂ (specialExponent j) (volume : Measure E)),
      F = lpIntegerMajorantPowerLp hj G ∧
      IsEuclideanMajorant (specialExponent_le_two hj) f F ∧
      IsNonnegTemperedDist (𝓕 (Lp.toTemperedDistribution G) : 𝓢'(E, ℂ)) ∧
      Distribution.dsupport (𝓕 (Lp.toTemperedDistribution G) : 𝓢'(E, ℂ)) ⊆
        Distribution.dsupport (𝓕 (Lp.toTemperedDistribution f) : 𝓢'(E, ℂ)) ∧
      (∀ F' : Lp ℂ (specialExponent j) (volume : Measure E),
        IsEuclideanMajorant (specialExponent_le_two hj) f F' → ‖F‖ ≤ ‖F'‖) ∧
      (∀ F' : Lp ℂ (specialExponent j) (volume : Measure E),
        IsEuclideanMajorant (specialExponent_le_two hj) f F' → ‖F'‖ = ‖F‖ → F' = F) ∧
      ‖G‖ ≤ ‖f‖ ^ (1 / (2 * (j : ℝ) - 1)) ∧
      ‖F‖ ≤ ‖f‖ ∧
      Distribution.dsupport (𝓕 (Lp.toTemperedDistribution F) : 𝓢'(E, ℂ)) ⊆
        closure (iterateSumSet j
          (Distribution.dsupport (𝓕 (Lp.toTemperedDistribution f) : 𝓢'(E, ℂ)))) := by
  have hj1 : 1 ≤ j := by omega
  have hp1 : 1 < specialExponent j := one_lt_specialExponent hj
  have hp2 : specialExponent j < 2 := specialExponent_lt_two hj
  have hp2_le : specialExponent j ≤ 2 := hp2.le
  have hconj_eq : (specialExponent j).conjExponent = dualEvenExponent j :=
    conjExponent_specialExponent hj1
  have hj_real_ge2 : (2 : ℝ) ≤ j := Nat.cast_le.mpr hj
  have h2j1_pos : (0 : ℝ) < 2 * (j : ℝ) - 1 := by linarith
  by_cases hf0 : ‖f‖ = 0
  · have hf_eq0 : f = 0 := norm_eq_zero.mp hf0
    refine ⟨0, 0, (lpIntegerMajorantPowerLp_zero hj).symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · subst hf_eq0
      filter_upwards [Lp.coeFn_zero ℂ (specialExponent j).conjExponent (volume : Measure E)]
        with ξ _
      simp
    · intro φ _
      rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_zero, zero_apply]
      simp
    · intro ξ hξ
      exfalso
      rw [Distribution.mem_dsupport_iff] at hξ
      exact hξ ∅ (fun ψ _ ↦ by
        rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_zero, zero_apply])
        isClosed_empty
    · intro F' _
      simp
    · intro F' _ hF'0
      rw [norm_zero] at hF'0
      exact norm_eq_zero.mp hF'0
    · rw [norm_zero, hf0, Real.zero_rpow (one_div_pos.mpr h2j1_pos).ne']
    · rw [norm_zero, hf0]
    · intro ξ hξ
      exfalso
      rw [Distribution.mem_dsupport_iff] at hξ
      exact hξ ∅ (fun ψ _ ↦ by
        rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_zero, zero_apply])
        isClosed_empty
  · set c : Lp ℂ (specialExponent j).conjExponent (volume : Measure E) :=
      fourierTransformLp E (specialExponent j) hp2_le f
    have hc_ne : ‖c‖ ≠ 0 := fourierTransformLp_ne_zero_of_ne_zero hp2_le hf0
    have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
    have hK_ge : 1 / ‖f‖ ≤ euclideanDualInf (specialExponent j) c :=
      one_div_norm_le_euclideanDualInf hj f hf0
    have hK_pos : 0 < euclideanDualInf (specialExponent j) c :=
      lt_of_lt_of_le (one_div_pos.mpr hf_pos) hK_ge
    obtain ⟨h, F₀, hh_cl, _, hh_norm, hF₀_eq, hF₀_part, hF₀_min_part, hF₀_uniq_part,
      hF₀_norm, hh_supp⟩ := lemma_continuous_norm hp1 hp2 hc_ne hK_pos
    set K : ℝ := euclideanDualInf (specialExponent j) c
    set q : ℝ := (specialExponent j).conjExponent.toReal
    have hq_eq : q = 2 * (j : ℝ) := by
      dsimp [q]; rw [hconj_eq, dualEvenExponent_def, ENNReal.toReal_natCast]; push_cast; ring
    have hh_2j_mem : MemLp (h : E → ℂ) (dualEvenExponent j) (volume : Measure E) := by
      rw [MemLp, ← hconj_eq]; exact Lp.memLp h
    let h_2j : Lp ℂ (dualEvenExponent j) (volume : Measure E) := hh_2j_mem.toLp _
    have hh_2j_ae : (h_2j : E → ℂ) =ᵐ[volume] (h : E → ℂ) := hh_2j_mem.coeFn_toLp
    set r : ℝ := (K⁻¹) ^ ((2 * (j : ℝ)) / (2 * (j : ℝ) - 1))
    have hr_pos : 0 < r := Real.rpow_pos_of_pos (inv_pos.mpr hK_pos) _
    let G : Lp ℂ (dualEvenExponent j) (volume : Measure E) := (r : ℂ) • h_2j
    have hF₀_eq_pow : F₀ = lpIntegerMajorantPowerLp hj G := by
      have hpow_G : lpIntegerMajorantPowerLp hj G =
          ((r ^ (2 * j - 1) : ℝ) : ℂ) • lpIntegerMajorantPowerLp hj h_2j :=
        lpIntegerMajorantPowerLp_smul hj r h_2j
      have hr_pow : r ^ (2 * j - 1) = K⁻¹ ^ q := by
        have h2j1_cast : ((2 * j - 1 : ℕ) : ℝ) = 2 * (j : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * j), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        rw [← Real.rpow_natCast, h2j1_cast, ← Real.rpow_mul (inv_nonneg.mpr hK_pos.le),
          div_mul_cancel₀ _ h2j1_pos.ne', hq_eq]
      have hconj_pow : lpIntegerMajorantPowerLp hj h_2j = lpDualConjugateLp hp1 hp2_le h := by
        refine Lp.ext ?_
        filter_upwards [coeFn_lpIntegerMajorantPowerLp hj h_2j,
          coeFn_lpDualConjugateLp hp1 hp2_le h, hh_2j_ae] with x hx1 hx2 hx3
        rw [hx1, hx2, hx3, lpIntegerMajorantPower_eq_lpDualConjugate hj1]
        change lpDualConjugate (2 * (j : ℝ)) ((h : E → ℂ) x) = lpDualConjugate q ((h : E → ℂ) x)
        rw [hq_eq]
      rw [hF₀_eq, hpow_G, hr_pow, hconj_pow]
    have hpart_G : IsPartialMajorant hp2_le c (lpIntegerMajorantPowerLp hj G) :=
      hF₀_eq_pow ▸ hF₀_part
    obtain ⟨hfull_maj, hG_nonneg, hF_supp⟩ :=
      isEuclideanMajorant_and_dsupport_of_mem_closure hj f hh_cl hr_pos h_2j hh_2j_ae hpart_G
    have hF₀_le_f : ‖F₀‖ ≤ ‖f‖ := by
      rw [hF₀_norm]
      exact (div_le_comm₀ hf_pos hK_pos).mp hK_ge
    have hG_norm : ‖G‖ = ‖F₀‖ ^ (1 / (2 * (j : ℝ) - 1)) := by
      have h2j1_cast : ((2 * j - 1 : ℕ) : ℝ) = 2 * (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * j), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have h1 := norm_lpIntegerMajorantPowerLp hj G
      rw [← hF₀_eq_pow, ← Real.rpow_natCast, h2j1_cast] at h1
      calc ‖G‖ = (‖G‖ ^ (2 * (j : ℝ) - 1)) ^ (1 / (2 * (j : ℝ) - 1)) := by
              rw [← Real.rpow_mul (norm_nonneg G), mul_one_div_cancel h2j1_pos.ne', Real.rpow_one]
        _ = ‖F₀‖ ^ (1 / (2 * (j : ℝ) - 1)) := by rw [← h1]
    refine ⟨G, F₀, hF₀_eq_pow, hF₀_eq_pow ▸ hfull_maj, hG_nonneg, ?_, ?_, ?_, ?_, hF₀_le_f,
      hF₀_eq_pow ▸ hF_supp⟩
    · have hG_supp_eq :
          Distribution.dsupport (𝓕 (Lp.toTemperedDistribution G) : 𝓢'(E, ℂ)) =
            Distribution.dsupport (𝓕 (Lp.toTemperedDistribution h) : 𝓢'(E, ℂ)) := by
        refine compl_injective ?_
        ext ξ
        simp only [mem_compl_iff, Distribution.notMem_dsupport_iff]
        constructor
        · rintro ⟨U, hUG, hU_open, hξU⟩
          refine ⟨U, fun ψ hψ ↦ ?_, hU_open, hξU⟩
          have h0 := hUG ψ hψ
          rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at h0 ⊢
          have hint_eq : ∫ x : E, (𝓕 ψ) x • (G : E → ℂ) x =
              (r : ℂ) * ∫ x : E, (𝓕 ψ) x • (h : E → ℂ) x := by
            rw [← integral_const_mul]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_smul (r : ℂ) h_2j, hh_2j_ae] with x hsm hx
            dsimp only [G]
            rw [hsm, Pi.smul_apply, hx, smul_eq_mul, smul_eq_mul, smul_eq_mul]
            ring
          rw [hint_eq, mul_eq_zero] at h0
          exact h0.resolve_left (Complex.ofReal_ne_zero.mpr hr_pos.ne')
        · rintro ⟨U, hUh, hU_open, hξU⟩
          refine ⟨U, fun ψ hψ ↦ ?_, hU_open, hξU⟩
          have h0 := hUh ψ hψ
          rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at h0 ⊢
          have hint_eq : ∫ x : E, (𝓕 ψ) x • (G : E → ℂ) x =
              (r : ℂ) * ∫ x : E, (𝓕 ψ) x • (h : E → ℂ) x := by
            rw [← integral_const_mul]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_smul (r : ℂ) h_2j, hh_2j_ae] with x hsm hx
            dsimp only [G]
            rw [hsm, Pi.smul_apply, hx, smul_eq_mul, smul_eq_mul, smul_eq_mul]
            ring
          rw [hint_eq, h0, mul_zero]
      rw [hG_supp_eq]
      refine hh_supp.trans ?_
      dsimp only [c]
      rw [fourierTransformLp_toTemperedDistribution_eq hp2_le f]
    · intro F' hF'
      exact hF₀_min_part F' hF'.isPartialMajorant
    · intro F' hF' hF'_norm
      exact hF₀_uniq_part F' hF'.isPartialMajorant hF'_norm
    · rw [hG_norm]
      exact Real.rpow_le_rpow (norm_nonneg F₀) hF₀_le_f (by positivity)

/-- **Appendix A, Remark A.3**:
suitably rescaling the minimal majorant `G` from Theorem A.1 yields a Fourier majorant
`F₁ = G₁^j (\overline{G₁})^{j-1}` with `‖F₁‖_p = ‖f‖_p`. -/
theorem exists_same_norm_euclidean_majorant {j : ℕ} (hj : 2 ≤ j)
    [Fact (1 ≤ specialExponent j)] [Fact (1 ≤ dualEvenExponent j)]
    (f : Lp ℂ (specialExponent j) (volume : Measure E)) :
    ∃ (G₁ : Lp ℂ (dualEvenExponent j) (volume : Measure E))
      (F₁ : Lp ℂ (specialExponent j) (volume : Measure E)),
      F₁ = lpIntegerMajorantPowerLp hj G₁ ∧
      IsEuclideanMajorant (specialExponent_le_two hj) f F₁ ∧
      IsNonnegTemperedDist (𝓕 (Lp.toTemperedDistribution G₁) : 𝓢'(E, ℂ)) ∧
      Distribution.dsupport (𝓕 (Lp.toTemperedDistribution G₁) : 𝓢'(E, ℂ)) ⊆
        Distribution.dsupport (𝓕 (Lp.toTemperedDistribution f) : 𝓢'(E, ℂ)) ∧
      ‖F₁‖ = ‖f‖ ∧
      Distribution.dsupport (𝓕 (Lp.toTemperedDistribution F₁) : 𝓢'(E, ℂ)) ⊆
        closure (iterateSumSet j
          (Distribution.dsupport (𝓕 (Lp.toTemperedDistribution f) : 𝓢'(E, ℂ)))) := by
  have hj1 : 1 ≤ j := by omega
  have hp1 : 1 < specialExponent j := one_lt_specialExponent hj
  have hp2_le : specialExponent j ≤ 2 := specialExponent_le_two hj
  have hj_real_ge2 : (2 : ℝ) ≤ j := Nat.cast_le.mpr hj
  have h2j1_pos : (0 : ℝ) < 2 * (j : ℝ) - 1 := by linarith
  obtain ⟨G, F, hF_eq, hF_maj, hG_nonneg, hG_supp, _, _, _, hF_le_f, hF_supp⟩ :=
    theorem_euclidean_majorant hj f
  by_cases hf0 : ‖f‖ = 0
  · refine ⟨G, F, hF_eq, hF_maj, hG_nonneg, hG_supp, ?_, hF_supp⟩
    rw [hf0] at hF_le_f ⊢
    exact le_antisymm hF_le_f (norm_nonneg F)
  · have hc_ne : ‖fourierTransformLp E (specialExponent j) hp2_le f‖ ≠ 0 :=
      fourierTransformLp_ne_zero_of_ne_zero hp2_le hf0
    have hF_pos : 0 < ‖F‖ := by
      by_contra! hle0
      have hF0 : ‖F‖ = 0 := le_antisymm hle0 (norm_nonneg F)
      obtain ⟨w₀, hw₀⟩ := euclideanDualSet_nonempty hp1 hp2_le hc_ne
      have h1 := one_le_norm_mul_of_isPartialMajorant hp1 hp2_le hF_maj.isPartialMajorant hw₀
      rw [hF0, zero_mul] at h1
      linarith
    set α : ℝ := ‖f‖ / ‖F‖
    have hα_ge1 : 1 ≤ α := (one_le_div hF_pos).mpr hF_le_f
    have hα_pos : 0 < α := zero_lt_one.trans_le hα_ge1
    set s : ℝ := α ^ (1 / (2 * (j : ℝ) - 1))
    have hs_pos : 0 < s := Real.rpow_pos_of_pos hα_pos _
    let G₁ : Lp ℂ (dualEvenExponent j) (volume : Measure E) := (s : ℂ) • G
    let F₁ : Lp ℂ (specialExponent j) (volume : Measure E) := lpIntegerMajorantPowerLp hj G₁
    have hs_pow : s ^ (2 * j - 1) = α := by
      have h2j1_cast : ((2 * j - 1 : ℕ) : ℝ) = 2 * (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * j), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [← Real.rpow_natCast, h2j1_cast, ← Real.rpow_mul hα_pos.le,
        one_div_mul_cancel h2j1_pos.ne', Real.rpow_one]
    have hF₁_eq : F₁ = ((α : ℝ) : ℂ) • F := by
      dsimp only [F₁, G₁]
      rw [lpIntegerMajorantPowerLp_smul hj s G, hs_pow, ← hF_eq]
    have hF₁_maj : IsEuclideanMajorant hp2_le f F₁ := by
      filter_upwards [hF_maj, Lp.coeFn_smul (α : ℂ)
        (fourierTransformLp E (specialExponent j) hp2_le F)] with ξ hξ hsm
      rw [hF₁_eq, map_smul, hsm, Pi.smul_apply, smul_eq_mul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hξ.1, mul_zero,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      refine ⟨rfl, ?_⟩
      calc ‖(fourierTransformLp E (specialExponent j) hp2_le f : E → ℂ) ξ‖
          ≤ ((fourierTransformLp E (specialExponent j) hp2_le F : E → ℂ) ξ).re := hξ.2
        _ = 1 * ((fourierTransformLp E (specialExponent j) hp2_le F : E → ℂ) ξ).re :=
            (one_mul _).symm
        _ ≤ α * ((fourierTransformLp E (specialExponent j) hp2_le F : E → ℂ) ξ).re :=
            mul_le_mul_of_nonneg_right hα_ge1 ((norm_nonneg _).trans hξ.2)
    have hF₁_norm : ‖F₁‖ = ‖f‖ := by
      rw [hF₁_eq]
      change ‖α • F‖ = ‖f‖
      rw [norm_smul, Real.norm_of_nonneg hα_pos.le]
      exact div_mul_cancel₀ ‖f‖ hF_pos.ne'
    have hG₁_nonneg : IsNonnegTemperedDist (𝓕 (Lp.toTemperedDistribution G₁) : 𝓢'(E, ℂ)) := by
      intro φ hφ_nn
      have hG₁_eq : (Lp.toTemperedDistribution G₁ : 𝓢'(E, ℂ)) =
          (s : ℂ) • (Lp.toTemperedDistribution G : 𝓢'(E, ℂ)) := by
        ext ψ
        rw [Lp.toTemperedDistribution_apply, smul_apply,
          Lp.toTemperedDistribution_apply, ← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul (s : ℂ) G] with x hx
        dsimp only [G₁]
        rw [hx, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        ring
      rw [hG₁_eq, TemperedDistribution.fourier_apply, smul_apply,
        ← TemperedDistribution.fourier_apply, smul_eq_mul, Complex.mul_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_mul, sub_zero,
        (hG_nonneg φ hφ_nn).1, mul_zero]
      exact ⟨rfl, mul_nonneg hs_pos.le (hG_nonneg φ hφ_nn).2⟩
    have hG₁_supp : Distribution.dsupport (𝓕 (Lp.toTemperedDistribution G₁) : 𝓢'(E, ℂ)) ⊆
        Distribution.dsupport (𝓕 (Lp.toTemperedDistribution f) : 𝓢'(E, ℂ)) := by
      refine Set.Subset.trans (compl_subset_compl.1 fun ξ hξ ↦ ?_) hG_supp
      rw [mem_compl_iff, Distribution.notMem_dsupport_iff] at hξ ⊢
      obtain ⟨U, hUG, hU_open, hξU⟩ := hξ
      refine ⟨U, fun ψ hψ ↦ ?_, hU_open, hξU⟩
      have h0 := hUG ψ hψ
      rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at h0 ⊢
      have hint_eq : ∫ x : E, (𝓕 ψ) x • (G₁ : E → ℂ) x =
          (s : ℂ) * ∫ x : E, (𝓕 ψ) x • (G : E → ℂ) x := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul (s : ℂ) G] with x hx
        dsimp only [G₁]
        rw [hx, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        ring
      rw [hint_eq, h0, mul_zero]
    have hF₁_supp : Distribution.dsupport (𝓕 (Lp.toTemperedDistribution F₁) : 𝓢'(E, ℂ)) ⊆
        closure (iterateSumSet j
          (Distribution.dsupport (𝓕 (Lp.toTemperedDistribution f) : 𝓢'(E, ℂ)))) := by
      refine Set.Subset.trans (compl_subset_compl.1 fun ξ hξ ↦ ?_) hF_supp
      rw [mem_compl_iff, Distribution.notMem_dsupport_iff] at hξ ⊢
      obtain ⟨U, hUF, hU_open, hξU⟩ := hξ
      refine ⟨U, fun ψ hψ ↦ ?_, hU_open, hξU⟩
      have h0 := hUF ψ hψ
      rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at h0 ⊢
      have hint_eq : ∫ x : E, (𝓕 ψ) x • (F₁ : E → ℂ) x =
          (α : ℂ) * ∫ x : E, (𝓕 ψ) x • (F : E → ℂ) x := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        rw [hF₁_eq]
        filter_upwards [Lp.coeFn_smul (α : ℂ) F] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        ring
      rw [hint_eq, h0, mul_zero]
    exact ⟨G₁, F₁, rfl, hF₁_maj, hG₁_nonneg, hG₁_supp, hF₁_norm, hF₁_supp⟩

end MainTheorems

end Papers.arxiv_2105_11642
