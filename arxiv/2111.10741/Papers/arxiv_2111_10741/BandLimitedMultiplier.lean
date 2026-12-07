module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salman Ashraf, Qaiser Jahan, "Dilation
   Operators in Besov Spaces over Local Fields", arXiv:2111.10741,
   https://arxiv.org/abs/2111.10741. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10741.SobolevAndBesovEmbedding

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Support

/-!
# Band-Limited $L^r$ Fourier Multiplier Inequality (`Theorem 2.1`)

This module defines the frequency-truncated Fourier multiplier operator $T_{m,N}$ on a
nonarchimedean local field $K$, proves its distributional identification with
$\mathcal{F}^{-1}(M \mathcal{F}f)$ for $M \in S(K)$ and $f \in L_r^\Omega(K)$, and proves
Zhou--Su's band-limited $L^r$ Fourier multiplier inequality (`Theorem 2.1`,
`main.tex` lines 545--551) for all $0 < r \le \infty$ and
$s > \frac{1}{\min(r, 1)} - \frac{1}{2}$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_10741.multiplierKernel`: frequency-truncated multiplier kernel
  $\kappa_N(x) = q^N \int_{x + \mathfrak{P}^N} \widehat{M}(-y)\,dy$.
* `Papers.arxiv_2111_10741.fourierMultiplierFn`: frequency-truncated Fourier multiplier
  operator $(T_{m,N} f)(x) = \int_K f(t)\,\kappa_N(x - t)\,dt$.
* `Papers.arxiv_2111_10741.fourierMultiplierFn_represents_invFourierDist_mulDist`:
  distributional identification with $\mathcal{F}^{-1}(M \mathcal{F}f)$.
* `Papers.arxiv_2111_10741.bandLimited_fourierMultiplier_bound`: Zhou--Su band-limited $L^r$
  Fourier multiplier bound (`Theorem 2.1`).

## Source correspondence

* `main.tex` (`arXiv:2111.10741`):
  - `Section 2.4` (`Theorem 2.1`, lines 545--551):
    `bandLimited_fourierMultiplier_bound`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2111_10741

/-! ### Band-Limited Fourier Multipliers (`Theorem 2.1`, Zhou--Su 1992) -/

section BandLimitedMultiplier

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- Frequency-truncated multiplier kernel
$\kappa_N(x) = q^N \int_{x + \mathfrak{P}^N} \widehat{M}(-y)\,dy$ (`Section 2.4`). -/
noncomputable def multiplierKernel (N : ℕ) (mHat : K → ℂ) (x : K) : ℂ :=
  ((residueCard K ^ N : ℝ) : ℂ) *
    ∫ y in (x +ᵥ TauCeti.valuationBall K (N : ℤ)), mHat (-y) ∂(TauCeti.localAddHaar K)

theorem multiplierKernel_def (N : ℕ) (mHat : K → ℂ) (x : K) :
    multiplierKernel N mHat x =
      ((residueCard K ^ N : ℝ) : ℂ) *
        ∫ y in (x +ᵥ TauCeti.valuationBall K (N : ℤ)), mHat (-y) ∂(TauCeti.localAddHaar K) := by
  rw [multiplierKernel]

/-- Frequency-truncated Fourier multiplier operator
$(T_{m,N} f)(x) = \int_K f(t)\,\kappa_N(x - t)\,dt$ (`Section 2.4`). -/
noncomputable def fourierMultiplierFn (N : ℕ) (mHat f : K → ℂ) (x : K) : ℂ :=
  ∫ t, f t * multiplierKernel N mHat (x - t) ∂(TauCeti.localAddHaar K)

theorem fourierMultiplierFn_def (N : ℕ) (mHat f : K → ℂ) (x : K) :
    fourierMultiplierFn N mHat f x =
      ∫ t, f t * multiplierKernel N mHat (x - t) ∂(TauCeti.localAddHaar K) := by
  rw [fourierMultiplierFn]

private noncomputable def cosetAvg (N : ℕ) (f : K → ℂ) (x : K) : ℂ :=
  ((residueCard K ^ N : ℝ) : ℂ) *
    ∫ t in (x +ᵥ TauCeti.valuationBall K (N : ℤ)), f t ∂(TauCeti.localAddHaar K)

omit [MeasurableSpace K] [BorelSpace K] in
private lemma vadd_valuationBall_eq_of_sub_mem {n : ℤ} {x x' : K}
    (hxx' : x - x' ∈ TauCeti.valuationBall K n) :
    x +ᵥ TauCeti.valuationBall K n = x' +ᵥ TauCeti.valuationBall K n := by
  ext y; simp only [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · rw [show -x' + y = (-x' + x) + (-x + y) by abel]
    exact TauCeti.add_mem_valuationBall (by simpa [sub_eq_add_neg, add_comm] using hxx') hy
  · rw [show -x + y = (-(x - x')) + (-x' + y) by abel]
    exact TauCeti.add_mem_valuationBall (TauCeti.neg_mem_valuationBall hxx') hy

private lemma cosetAvg_eq_of_sub_mem (N : ℕ) (f : K → ℂ) {x x' : K}
    (hxx' : x - x' ∈ TauCeti.valuationBall K (N : ℤ)) :
    cosetAvg N f x = cosetAvg N f x' := by
  dsimp only [cosetAvg]; rw [vadd_valuationBall_eq_of_sub_mem hxx']

private lemma isLocallyConstant_cosetAvg (N : ℕ) (f : K → ℂ) :
    IsLocallyConstant (cosetAvg N f) := by
  rw [IsLocallyConstant.iff_eventually_eq]; intro x₀
  filter_upwards [((isOpen_valuationBall (N : ℤ)).vadd x₀).mem_nhds
    ⟨0, TauCeti.zero_mem_valuationBall _, by simp⟩] with x ⟨u, hu, hxu⟩
  dsimp only at hxu; rw [vadd_eq_add] at hxu
  refine cosetAvg_eq_of_sub_mem N f ?_; rw [← hxu]; simpa using hu

private lemma multiplierKernel_eq_of_sub_mem (N : ℕ) (mHat : K → ℂ) {x x' : K}
    (hxx' : x - x' ∈ TauCeti.valuationBall K (N : ℤ)) :
    multiplierKernel N mHat x = multiplierKernel N mHat x' :=
  cosetAvg_eq_of_sub_mem N (fun y ↦ mHat (-y)) hxx'

private lemma integral_mul_cosetIndicator_eq_invFourierTest (fc : FundamentalChar K) (N : ℕ)
    (ψ : TestSpace K) (x : K) :
    ((residueCard K ^ N : ℝ) : ℂ) *
        ∫ y in (x +ᵥ TauCeti.valuationBall K (N : ℤ)), invFourierTest fc ψ.1 y
          ∂(TauCeti.localAddHaar K) =
      invFourierTest fc
        (fun ξ ↦ (TauCeti.valuationBall K (-(N : ℤ))).indicator 1 ξ * ψ.1 ξ) x := by
  let μ := TauCeti.localAddHaar K
  let C : Set K := x +ᵥ TauCeti.valuationBall K (N : ℤ)
  have hC_meas : MeasurableSet C := ((isOpen_valuationBall (N : ℤ)).vadd x).measurableSet
  let g : K → ℂ := C.indicator (fun _ ↦ ((residueCard K ^ N : ℝ) : ℂ))
  have hg_mem : g ∈ TestSpace K := TauCeti.localSchwartz_indicator_isCompact_isOpen
    ((isCompact_valuationBall (K := K) (N : ℤ)).vadd x)
    ((isOpen_valuationBall (K := K) (N : ℤ)).vadd x) ((residueCard K ^ N : ℝ) : ℂ)
  have hlhs : ((residueCard K ^ N : ℝ) : ℂ) * ∫ y in C, invFourierTest fc ψ.1 y ∂μ =
      ∫ y, invFourierTest fc ψ.1 y * g y ∂μ := by
    rw [← integral_indicator hC_meas, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [g]; by_cases hy : y ∈ C <;> simp [hy]; ring
  have hift_g (ξ : K) : invFourierTest fc g ξ =
      fc.χ (x * ξ) * (TauCeti.valuationBall K (-(N : ℤ))).indicator 1 ξ := by
    rw [invFourierTest_def]; dsimp only [g]
    have hmul_ind (a : K) : C.indicator (fun _ ↦ ((residueCard K ^ N : ℝ) : ℂ)) a * fc.χ (ξ * a) =
        C.indicator (fun y ↦ ((residueCard K ^ N : ℝ) : ℂ) * fc.χ (ξ * y)) a := by
      by_cases ha : a ∈ C <;> simp [ha]
    simp_rw [hmul_ind]; rw [integral_indicator hC_meas, integral_const_mul]
    have hshift : ∫ y in C, fc.χ (ξ * y) ∂μ =
        fc.χ (ξ * x) * ∫ u in TauCeti.valuationBall K (N : ℤ), fc.χ (ξ * u) ∂μ := by
      rw [← integral_indicator hC_meas,
        ← integral_indicator (isOpen_valuationBall (N : ℤ)).measurableSet, ← integral_const_mul]
      have heq := integral_add_right_eq_self (μ := μ)
        ((TauCeti.valuationBall K (N : ℤ)).indicator fun u ↦ fc.χ (ξ * (x + u))) (-x)
      have hind_eq : (fun y ↦ (TauCeti.valuationBall K (N : ℤ)).indicator
          (fun u ↦ fc.χ (ξ * (x + u))) (y + -x)) = C.indicator (fun y ↦ fc.χ (ξ * y)) := by
        ext y; by_cases hy : y ∈ C
        · rcases hy with ⟨u, hu, rfl⟩
          rw [Set.indicator_of_mem (by simpa using hu),
            Set.indicator_of_mem (⟨u, hu, rfl⟩ : x +ᵥ u ∈ C)]
          congr 1; abel_nf
        · rw [Set.indicator_of_notMem fun h ↦ hy ⟨y + -x, h, by simp⟩, Set.indicator_of_notMem hy]
      rw [← hind_eq, heq]
      exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
        by_cases hu : u ∈ TauCeti.valuationBall K (N : ℤ) <;>
          simp [hu, mul_add, AddChar.map_add_eq_mul])
    have hftb := congrFun (invFourierTest_indicator_valuationBall fc (N : ℤ)) ξ
    rw [invFourierTest_def, Pi.smul_apply, smul_eq_mul] at hftb
    simp_rw [show ∀ u, (TauCeti.valuationBall K (N : ℤ)).indicator 1 u * fc.χ (ξ * u) =
      (TauCeti.valuationBall K (N : ℤ)).indicator (fun y ↦ fc.χ (ξ * y)) u from
      fun u ↦ by by_cases hu : u ∈ TauCeti.valuationBall K (N : ℤ) <;> simp [hu]] at hftb
    rw [integral_indicator (isOpen_valuationBall (N : ℤ)).measurableSet] at hftb
    have hftb' : (∫ u in TauCeti.valuationBall K (N : ℤ), fc.χ (ξ * u) ∂μ) =
        ((residueCard K ^ (-(N : ℤ)) : ℝ) : ℂ) *
          (TauCeti.valuationBall K (-(N : ℤ))).indicator 1 ξ := by simpa [μ] using hftb
    rw [hshift, hftb', mul_comm ξ x]
    calc ((residueCard K ^ N : ℝ) : ℂ) * (fc.χ (x * ξ) *
          (((residueCard K ^ (-(N : ℤ)) : ℝ) : ℂ) *
            (TauCeti.valuationBall K (-(N : ℤ))).indicator 1 ξ))
      _ = (((residueCard K ^ N * residueCard K ^ (-(N : ℤ)) : ℝ) : ℂ)) *
            (fc.χ (x * ξ) * (TauCeti.valuationBall K (-(N : ℤ))).indicator 1 ξ) := by
          push_cast; ring
      _ = fc.χ (x * ξ) * (TauCeti.valuationBall K (-(N : ℤ))).indicator 1 ξ := by
          rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero N (residueCard_pos K).ne'),
            Complex.ofReal_one, one_mul]
  rw [hlhs, invFourierTest_adjoint fc ψ.2 hg_mem, invFourierTest_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by dsimp only; rw [hift_g ξ]; ring)

private lemma fourierTest_neg_eq_invFourierTest (fc : FundamentalChar K) (f : K → ℂ) (y : K) :
    fourierTest fc f (-y) = invFourierTest fc f y := by
  rw [fourierTest_def, invFourierTest_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by
    dsimp only; rw [show star (fc.χ ((-y) * ξ)) = fc.χ (y * ξ) by
      rw [← fc.isSmoothUnitary.apply_neg]; congr 1; ring])

private lemma cosetAvg_testSpace_eq_fourierTest (fc : FundamentalChar K) (N : ℕ)
    (φ : TestSpace K) (x : K) :
    cosetAvg N φ.1 x =
      fourierTest fc
        (fun ξ ↦ (TauCeti.valuationBall K (-(N : ℤ))).indicator 1 ξ *
          invFourierTest fc φ.1 ξ) x := by
  have hcoset : cosetAvg N φ.1 x = invFourierTest fc
      (fun ξ ↦ (TauCeti.valuationBall K (-(N : ℤ))).indicator 1 ξ * fourierTest fc φ.1 ξ) x := by
    simpa [cosetAvg, coe_fourierTestElem, invFourierTest_fourierTest fc φ.2] using
      integral_mul_cosetIndicator_eq_invFourierTest fc N (fourierTestElem fc φ) x
  rw [hcoset, invFourierTest_def, fourierTest_def, ← integral_neg_eq_self]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_); dsimp only
  have hind : (TauCeti.valuationBall K (-(N : ℤ))).indicator (1 : K → ℂ) (-ξ) =
      (TauCeti.valuationBall K (-(N : ℤ))).indicator 1 ξ := by
    by_cases hξ : ξ ∈ TauCeti.valuationBall K (-(N : ℤ))
    · rw [Set.indicator_of_mem (TauCeti.neg_mem_valuationBall hξ), Set.indicator_of_mem hξ]; rfl
    · rw [Set.indicator_of_notMem fun hn ↦ hξ (by simpa using TauCeti.neg_mem_valuationBall hn),
        Set.indicator_of_notMem hξ]
  have hχ_neg : fc.χ (x * (-ξ)) = star (fc.χ (x * ξ)) := by
    rw [← fc.isSmoothUnitary.apply_neg]; congr 1; ring
  rw [hind, fourierTest_neg_eq_invFourierTest, hχ_neg]

private lemma multiplierKernel_fourierTest_eq_invFourierTest (fc : FundamentalChar K) (N : ℕ)
    (ψ : TestSpace K) (x : K) :
    multiplierKernel N (fourierTest fc ψ.1) x =
      invFourierTest fc
        (fun ξ ↦ (TauCeti.valuationBall K (-(N : ℤ))).indicator 1 ξ * ψ.1 ξ) x := by
  dsimp only [multiplierKernel]; simp_rw [fourierTest_neg_eq_invFourierTest]
  exact integral_mul_cosetIndicator_eq_invFourierTest fc N ψ x

private lemma integrable_uncurry_of_hasCompactSupport {f φ : K → ℂ} {g : K → K → ℂ}
    (hf : LocallyIntegrable f (TauCeti.localAddHaar K))
    (hg_cont : Continuous (Function.uncurry g))
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    {Cg : ℝ} (hCg0 : 0 ≤ Cg) (hCg : ∀ x t, ‖g x t‖ ≤ Cg)
    {D : Set K} (hD_comp : IsCompact D)
    (hD_supp : ∀ x t, x ∈ tsupport φ → t ∉ D → f t * g x t = 0) :
    Integrable (Function.uncurry fun x t : K ↦ (f t * g x t) * φ x)
      ((TauCeti.localAddHaar K).prod (TauCeti.localAddHaar K)) := by
  let μ := TauCeti.localAddHaar K
  obtain ⟨Cφ, hCφ⟩ := hφ_supp.exists_bound_of_continuousOn hφ_cont.continuousOn
  have haes : AEStronglyMeasurable
      (Function.uncurry fun x t : K ↦ (f t * g x t) * φ x) (μ.prod μ) :=
    ((hf.aestronglyMeasurable.comp_snd.mul hg_cont.aestronglyMeasurable).mul
      (hφ_cont.comp continuous_fst).aestronglyMeasurable)
  have hdom : Integrable (fun p : K × K ↦
      (tsupport φ).indicator (fun _ ↦ max Cφ 0 * Cg) p.1 *
        D.indicator (fun t ↦ ‖f t‖) p.2) (μ.prod μ) :=
    (integrableOn_const hφ_supp.measure_ne_top).integrable_indicator
      hφ_supp.isClosed.measurableSet |>.mul_prod
      (MeasureTheory.IntegrableOn.integrable_indicator (hf.integrableOn_isCompact hD_comp).norm
        hD_comp.isClosed.measurableSet)
  refine hdom.mono' haes (Filter.Eventually.of_forall fun p ↦ ?_); dsimp only [Function.uncurry]
  by_cases hp1 : p.1 ∈ tsupport φ
  · by_cases hp2 : p.2 ∈ D
    · rw [Set.indicator_of_mem hp1, Set.indicator_of_mem hp2, norm_mul, norm_mul]
      calc ‖f p.2‖ * ‖g p.1 p.2‖ * ‖φ p.1‖
        _ ≤ ‖f p.2‖ * Cg * max Cφ 0 := mul_le_mul
            (mul_le_mul_of_nonneg_left (hCg p.1 p.2) (norm_nonneg _))
            ((hCφ _ hp1).trans (le_max_left _ _)) (norm_nonneg _) (mul_nonneg (norm_nonneg _) hCg0)
        _ = (max Cφ 0 * Cg) * ‖f p.2‖ := by ring
    · simp [hD_supp p.1 p.2 hp1 hp2, hp2]
  · simp [image_eq_zero_of_notMem_tsupport hp1, hp1]

private lemma integrable_uncurry_conv_testSpace {f g φ : K → ℂ}
    (hf : LocallyIntegrable f (TauCeti.localAddHaar K))
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    Integrable (Function.uncurry fun x t : K ↦ (f t * g (x - t)) * φ x)
      ((TauCeti.localAddHaar K).prod (TauCeti.localAddHaar K)) := by
  obtain ⟨Cg, hCg⟩ := hg_supp.exists_bound_of_continuousOn hg_cont.continuousOn
  have hD_comp : IsCompact (tsupport φ - tsupport g) := by
    rw [show tsupport φ - tsupport g =
      (fun p : K × K ↦ p.1 - p.2) '' (tsupport φ ×ˢ tsupport g) from by ext x; simp [Set.mem_sub]]
    exact (hφ_supp.isCompact.prod hg_supp.isCompact).image (continuous_fst.sub continuous_snd)
  refine integrable_uncurry_of_hasCompactSupport hf (hg_cont.comp (continuous_fst.sub
    continuous_snd))
    hφ_cont hφ_supp (le_max_right Cg 0) (fun x t ↦ ?_) hD_comp fun x t hx ht ↦ ?_
  · by_cases hd : x - t ∈ tsupport g
    · exact (hCg _ hd).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hd, norm_zero]; exact le_max_right _ _
  · rw [image_eq_zero_of_notMem_tsupport fun hd ↦ ht ⟨x, hx, x - t, hd, by abel_nf⟩, mul_zero]

private lemma integrable_uncurry_testSpace_mul_char (fc : FundamentalChar K) (t : K)
    {η φ : K → ℂ} (hη_cont : Continuous η) (hη_supp : HasCompactSupport η)
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    Integrable (Function.uncurry fun x ξ : K ↦ (η ξ * fc.χ ((x - t) * ξ)) * φ x)
      ((TauCeti.localAddHaar K).prod (TauCeti.localAddHaar K)) :=
  integrable_uncurry_of_hasCompactSupport hη_cont.locallyIntegrable
    (fc.isSmoothUnitary.1.comp ((continuous_fst.sub continuous_const).mul continuous_snd))
    hφ_cont hφ_supp zero_le_one (fun x ξ ↦ by rw [fc.isSmoothUnitary.2.1]) hη_supp
    fun x ξ _ hξ ↦ by rw [image_eq_zero_of_notMem_tsupport hξ, zero_mul]

private lemma integral_mul_fourierTest_indicator_valuationBall_eq (fc : FundamentalChar K)
    {N : ℕ} {Ω : Set K} (hΩ : Ω ⊆ TauCeti.valuationBall K (-(N : ℤ)))
    {f : K → ℂ} (hf : LocallyIntegrable f (TauCeti.localAddHaar K))
    (hsupp : ∀ φ : TestSpace K, Disjoint (tsupport φ.1) Ω →
      ofLocallyIntegrable f hf (fourierTestElem fc φ) = 0) (γ : TestSpace K) :
    (∫ t, f t * fourierTest fc
      (fun ξ ↦ (TauCeti.valuationBall K (-(N : ℤ))).indicator 1 ξ * γ.1 ξ) t
      ∂(TauCeti.localAddHaar K)) =
      ∫ t, f t * fourierTest fc γ.1 t ∂(TauCeti.localAddHaar K) := by
  let μ := TauCeti.localAddHaar K
  let B : Set K := TauCeti.valuationBall K (-(N : ℤ))
  let BElem : TestSpace K :=
    ⟨B.indicator 1, TauCeti.localSchwartz_indicator_isCompact_isOpen
      (isCompact_valuationBall (-(N : ℤ))) (isOpen_valuationBall (-(N : ℤ))) (1 : ℂ)⟩
  let γ_in : TestSpace K :=
    mulLocallyConstantTest (TauCeti.mem_localSchwartz_iff.mp BElem.2).1 γ
  let ψ : TestSpace K := γ - γ_in
  have hdisj : Disjoint (tsupport ψ.1) Ω := Set.disjoint_left.mpr fun ξ hξ_supp hξ_Ω ↦ by
    refine (notMem_tsupport_iff_eventuallyEq.mpr
      (Filter.mem_of_superset (((isOpen_valuationBall (-(N : ℤ))).vadd ξ).mem_nhds
        ⟨0, TauCeti.zero_mem_valuationBall _, by simp⟩) ?_)) hξ_supp
    rintro y ⟨u, hu, hyu⟩; dsimp only at hyu; rw [vadd_eq_add] at hyu
    have hyB : y ∈ B := by
      rw [← hyu]; exact TauCeti.add_mem_valuationBall (hΩ hξ_Ω) hu
    simp only [Set.mem_ofPred_eq, ψ, Submodule.coe_sub, Pi.sub_apply, γ_in,
      mulLocallyConstantTest_apply, BElem, Set.indicator_of_mem hyB, Pi.one_apply,
      one_mul, sub_self, Pi.zero_apply]
  have hzero := hsupp ψ hdisj
  rw [ofLocallyIntegrable_apply] at hzero
  have hft_eq : (fourierTestElem fc ψ).1 = fourierTest fc γ.1 - fourierTest fc γ_in.1 := by
    ext t; rw [coe_fourierTestElem, fourierTest_def, Pi.sub_apply, fourierTest_def,
      fourierTest_def]
    have h1 := TauCeti.mem_localSchwartz_iff.mp γ.2
    have h2 := TauCeti.mem_localSchwartz_iff.mp γ_in.2
    have hc : Continuous (fun ξ : K ↦ star (fc.χ (t * ξ))) :=
      continuous_star.comp (fc.isSmoothUnitary.1.comp (continuous_const.mul continuous_id))
    have hcongr : (∫ x, ψ.1 x * star (fc.χ (t * x)) ∂μ) =
        ∫ ξ, (γ.1 ξ * star (fc.χ (t * ξ)) - γ_in.1 ξ * star (fc.χ (t * ξ))) ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_); dsimp only
      rw [show ψ.1 ξ = γ.1 ξ - γ_in.1 ξ by rfl, sub_mul]
    rw [hcongr]
    exact integral_sub ((h1.1.continuous.mul hc).integrable_of_hasCompactSupport h1.2.mul_right)
      ((h2.1.continuous.mul hc).integrable_of_hasCompactSupport h2.2.mul_right)
  rw [hft_eq] at hzero
  have hi (g : TestSpace K) : Integrable (fun t ↦ f t * fourierTest fc g.1 t) μ := by
    have hm := TauCeti.mem_localSchwartz_iff.mp (fourierTest_mem fc g.2)
    simpa [smul_eq_mul, mul_comm] using
      hf.integrable_smul_left_of_hasCompactSupport hm.1.continuous hm.2
  have hdiff_eq : (∫ t, f t * (fourierTest fc γ.1 - fourierTest fc γ_in.1) t ∂μ) =
      (∫ t, f t * fourierTest fc γ.1 t ∂μ) - (∫ t, f t * fourierTest fc γ_in.1 t ∂μ) := by
    simp only [Pi.sub_apply, mul_sub]; exact integral_sub (hi γ) (hi γ_in)
  rw [hdiff_eq, sub_eq_zero] at hzero; exact hzero.symm

/-- Distributional representation (`Section 2.4`): for $\psi \in S(K)$ and $u = \Lambda_f \in
L_r^\Omega(K)$ with $\Omega \subseteq \mathfrak{P}^{-N}$, the truncated multiplier convolution
$f * \kappa_N$ represents $\mathcal{F}^{-1}(\psi \cdot \mathcal{F}u)$ in $S'(K)$. -/
theorem fourierMultiplierFn_represents_invFourierDist_mulDist (fc : FundamentalChar K)
    {N : ℕ} {Ω : Set K} (hΩ : Ω ⊆ TauCeti.valuationBall K (-(N : ℤ)))
    (ψ : TestSpace K) {f : K → ℂ} (hf : LocallyIntegrable f (TauCeti.localAddHaar K))
    (hsupp : ∀ φ : TestSpace K, Disjoint (tsupport φ.1) Ω →
      ofLocallyIntegrable f hf (fourierTestElem fc φ) = 0)
    (hfm : LocallyIntegrable (fourierMultiplierFn N (fourierTest fc ψ.1) f)
      (TauCeti.localAddHaar K)) :
    ofLocallyIntegrable (fourierMultiplierFn N (fourierTest fc ψ.1) f) hfm =
      invFourierDist fc
        (mulDist (TauCeti.mem_localSchwartz_iff.mp ψ.2).1
          (fourierDist fc (ofLocallyIntegrable f hf))) := by
  ext φ; let μ := TauCeti.localAddHaar K
  let B : Set K := TauCeti.valuationBall K (-(N : ℤ))
  let η : K → ℂ := fun ξ ↦ B.indicator 1 ξ * ψ.1 ξ
  have hη_mem : η ∈ TestSpace K := (mulLocallyConstantTest (TauCeti.mem_localSchwartz_iff.mp
    (TauCeti.localSchwartz_indicator_isCompact_isOpen (isCompact_valuationBall (-(N : ℤ)))
      (isOpen_valuationBall (-(N : ℤ))) (1 : ℂ))).1 ψ).2
  rw [ofLocallyIntegrable_apply, invFourierDist_apply, mulDist_apply, fourierDist_apply,
    ofLocallyIntegrable_apply]
  dsimp only [fourierMultiplierFn]
  simp_rw [multiplierKernel_fourierTest_eq_invFourierTest fc N ψ, ← integral_mul_const]
  have hφ_m := TauCeti.mem_localSchwartz_iff.mp φ.2
  have hκ_m := TauCeti.mem_localSchwartz_iff.mp (invFourierTest_mem fc hη_mem)
  rw [MeasureTheory.integral_integral_swap
    (integrable_uncurry_conv_testSpace hf hκ_m.1.continuous hκ_m.2 hφ_m.1.continuous hφ_m.2)]
  let γ : TestSpace K := mulLocallyConstantTest
    (TauCeti.mem_localSchwartz_iff.mp ψ.2).1 (invFourierTestElem fc φ)
  have hinner (t : K) : (∫ x, (f t * invFourierTest fc η (x - t)) * φ.1 x ∂μ) =
      f t * fourierTest fc (fun ξ ↦ B.indicator 1 ξ * γ.1 ξ) t := by
    simp_rw [mul_assoc (f t)]; rw [integral_const_mul]; congr 1
    have hη_m := TauCeti.mem_localSchwartz_iff.mp hη_mem
    simp_rw [invFourierTest_def, ← integral_mul_const]
    rw [MeasureTheory.integral_integral_swap
      (integrable_uncurry_testSpace_mul_char fc t hη_m.1.continuous hη_m.2
        hφ_m.1.continuous hφ_m.2), fourierTest_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    have hfac (x : K) : (η ξ * fc.χ ((x - t) * ξ)) * φ.1 x =
        (η ξ * star (fc.χ (t * ξ))) * (φ.1 x * fc.χ (ξ * x)) := by
      have hch : fc.χ ((x - t) * ξ) = fc.χ (ξ * x) * star (fc.χ (t * ξ)) := by
        rw [← fc.isSmoothUnitary.apply_neg, ← AddChar.map_add_eq_mul]; congr 1; ring
      rw [hch]; ring
    simp_rw [hfac, integral_const_mul]
    change (η ξ * star (fc.χ (t * ξ))) * invFourierTest fc φ.1 ξ =
      (B.indicator 1 ξ * γ.1 ξ) * star (fc.χ (t * ξ))
    dsimp only [η, γ, mulLocallyConstantTest_apply, coe_invFourierTestElem]; ring
  rw [show (fun t ↦ ∫ x, (f t * invFourierTest fc η (x - t)) * φ.1 x ∂μ) =
    fun t ↦ f t * fourierTest fc (fun ξ ↦ B.indicator 1 ξ * γ.1 ξ) t from funext hinner]
  exact integral_mul_fourierTest_indicator_valuationBall_eq fc hΩ hf hsupp γ

private lemma cosetAvg_ae_eq (fc : FundamentalChar K) {N : ℕ} {Ω : Set K}
    (hΩ : Ω ⊆ TauCeti.valuationBall K (-(N : ℤ)))
    {f : K → ℂ} (hf : LocallyIntegrable f (TauCeti.localAddHaar K))
    (hsupp : ∀ φ : TestSpace K, Disjoint (tsupport φ.1) Ω →
      ofLocallyIntegrable f hf (fourierTestElem fc φ) = 0) :
    cosetAvg N f =ᵐ[TauCeti.localAddHaar K] f := by
  let μ := TauCeti.localAddHaar K
  refine ofLocallyIntegrable_ae_eq (isLocallyConstant_cosetAvg N f).continuous.locallyIntegrable
    hf ?_
  ext φ; rw [ofLocallyIntegrable_apply, ofLocallyIntegrable_apply]
  let g : K → ℂ := (TauCeti.valuationBall K (N : ℤ)).indicator
    (fun _ ↦ ((residueCard K ^ N : ℝ) : ℂ))
  have hg_test := TauCeti.mem_localSchwartz_iff.mp
    (TauCeti.localSchwartz_indicator_isCompact_isOpen
      (isCompact_valuationBall (K := K) (N : ℤ)) (isOpen_valuationBall (K := K) (N : ℤ))
      ((residueCard K ^ N : ℝ) : ℂ))
  have hφ_m := TauCeti.mem_localSchwartz_iff.mp φ.2
  have hmem_iff (x t : K) :
      t ∈ x +ᵥ TauCeti.valuationBall K (N : ℤ) ↔ x - t ∈ TauCeti.valuationBall K (N : ℤ) := by
    simp only [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, show -x + t = -(x - t) by abel]
    exact ⟨fun h ↦ by simpa using TauCeti.neg_mem_valuationBall h, TauCeti.neg_mem_valuationBall⟩
  have hcoset_conv (x : K) : cosetAvg N f x = ∫ t, f t * g (x - t) ∂μ := by
    dsimp only [cosetAvg, g]
    rw [← integral_indicator ((isOpen_valuationBall (N : ℤ)).vadd x).measurableSet,
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_); dsimp only
    by_cases ht : t ∈ x +ᵥ TauCeti.valuationBall K (N : ℤ)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ((hmem_iff x t).mp ht)]; ring
    · simp [ht, mt (hmem_iff x t).mpr ht]
  simp_rw [hcoset_conv, ← integral_mul_const]
  rw [MeasureTheory.integral_integral_swap
    (integrable_uncurry_conv_testSpace hf hg_test.1.continuous hg_test.2
      hφ_m.1.continuous hφ_m.2)]
  have hinner (t : K) : (∫ x, (f t * g (x - t)) * φ.1 x ∂μ) = f t * cosetAvg N φ.1 t := by
    simp_rw [mul_assoc (f t)]; rw [integral_const_mul]; congr 1
    dsimp only [cosetAvg, g]
    rw [← integral_indicator ((isOpen_valuationBall (N : ℤ)).vadd t).measurableSet,
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
    by_cases hx : x ∈ t +ᵥ TauCeti.valuationBall K (N : ℤ)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (by
        simpa [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (by
        simpa [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using hx),
        zero_mul, mul_zero]
  rw [show (fun t ↦ ∫ x, (f t * g (x - t)) * φ.1 x ∂μ) =
    fun t ↦ f t * cosetAvg N φ.1 t from funext hinner]
  simp_rw [cosetAvg_testSpace_eq_fourierTest fc N φ, ← coe_invFourierTestElem]
  rw [integral_mul_fourierTest_indicator_valuationBall_eq fc hΩ hf hsupp (invFourierTestElem fc φ)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
    dsimp only [coe_invFourierTestElem]; rw [fourierTest_invFourierTest fc φ.2])

omit [MeasurableSpace K] [BorelSpace K] in
private lemma japaneseBracket_le_of_mem_vadd_valuationBall {N : ℕ} {z y : K}
    (hy : y ∈ z +ᵥ TauCeti.valuationBall K (N : ℤ)) :
    japaneseBracket K z ≤ japaneseBracket K (-y) := by
  rcases hy with ⟨u, hu, rfl⟩
  have hu1 : localAbs K u ≤ 1 := by
    have hle := TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le.mp
      (hu.elim Or.inl fun h ↦ Or.inr ((WithZero.exp_le_exp.mpr (Nat.cast_nonneg N)).trans h))
    rw [neg_zero, zpow_zero] at hle; rw [localAbs_def]; exact_mod_cast hle
  rw [japaneseBracket_def, japaneseBracket_def]
  refine max_le (le_max_left 1 _) ?_
  calc localAbs K z
    _ ≤ max (localAbs K (-(z +ᵥ u))) (localAbs K u) := by
        have h1 := localAbs_add_le_max K (z +ᵥ u) (-u)
        rwa [show (z +ᵥ u) + -u = z by rw [vadd_eq_add]; abel, localAbs_neg,
          ← localAbs_neg K (z +ᵥ u)] at h1
    _ ≤ max 1 (localAbs K (-(z +ᵥ u))) :=
        max_le (le_max_right 1 _) (hu1.trans (le_max_left 1 _))

private lemma localAddHaar_vadd_valuationBall (x : K) (n : ℤ) :
    TauCeti.localAddHaar K (x +ᵥ TauCeti.valuationBall K n) =
      ENNReal.ofReal (residueCard K ^ ((-n : ℤ) : ℝ)) := by
  rw [measure_vadd, TauCeti.localAddHaar_valuationBall, residueCard_def,
    ← ENNReal.ofReal_rpow_of_pos (Nat.cast_pos.mpr Nat.card_pos), ENNReal.ofReal_natCast,
    ENNReal.rpow_intCast]

private lemma tsum_japaneseBracket_cosetReps_le {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (N : ℕ) {γ : ℝ} (hγ : 1 < γ) :
    (∑' k : ℕ, ENNReal.ofReal (japaneseBracket K (cosetReps ϖ hϖ (N : ℤ) k) ^ (-γ))) ≤
      ENNReal.ofReal (residueCard K ^ (N : ℝ) * ∑' m : ℕ, (residueCard K ^ (1 - γ)) ^ m) := by
  let z := cosetReps ϖ hϖ (N : ℤ)
  let r : ℝ := residueCard K ^ (-γ); let r1 : ℝ := residueCard K ^ (1 - γ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (residueCard_pos K) _
  have hr1_pos : 0 < r1 := Real.rpow_pos_of_pos (residueCard_pos K) _
  have hr1_lt : r1 < 1 := Real.rpow_lt_one_of_one_lt_of_neg (one_lt_residueCard K) (by linarith)
  have hshell (k : ℕ) : ∃ m : ℕ,
      z k ∈ TauCeti.valuationBall K (-(m : ℤ)) ∧ japaneseBracket K (z k) ^ (-γ) = r ^ m := by
    by_cases h0 : z k ∈ TauCeti.valuationBall K 0
    · refine ⟨0, by simpa using h0, ?_⟩
      have hjb1 : japaneseBracket K (z k) = 1 := by
        rw [japaneseBracket_def, max_eq_left]
        have hle := TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le.mp h0
        rw [neg_zero, zpow_zero] at hle; rw [localAbs_def]; exact_mod_cast hle
      simp [hjb1]
    · have hz0 : z k ≠ 0 := fun h ↦ h0 (h ▸ TauCeti.zero_mem_valuationBall 0)
      let n : ℤ := (TauCeti.normalizedValuation K (Units.mk0 (z k) hz0)).toAdd
      have habs_eq : TauCeti.normalizedAbsoluteValue K (z k) = (Nat.card 𝓀[K] : ℚ≥0) ^ (-n) := by
        simpa [n] using TauCeti.normalizedAbsoluteValue_coe (Units.mk0 (z k) hz0)
      have hq1 : (1 : ℚ≥0) < (Nat.card 𝓀[K] : ℚ≥0) := by
        exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
      have hn_neg : n < 0 := by
        by_contra hnn; push Not at hnn
        exact h0 (TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le.mpr
          (by rw [habs_eq, neg_zero, zpow_zero]; exact zpow_le_one_of_nonpos₀ hq1.le (by omega)))
      let m : ℕ := (-n).toNat
      have hm_eq : (m : ℤ) = -n := Int.toNat_of_nonneg (by omega)
      refine ⟨m, ?_, ?_⟩
      · rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le, habs_eq, neg_neg, hm_eq]
      · have hloc : localAbs K (z k) = residueCard K ^ (m : ℝ) := by
          rw [localAbs_def, residueCard_def, habs_eq, ← hm_eq, zpow_natCast, Real.rpow_natCast]
          exact_mod_cast rfl
        have hjb : japaneseBracket K (z k) = residueCard K ^ (m : ℝ) := by
          rw [japaneseBracket_def, hloc]
          exact max_eq_right (Real.one_le_rpow (one_lt_residueCard K).le (Nat.cast_nonneg m))
        rw [hjb, ← Real.rpow_mul (residueCard_pos K).le, ← Real.rpow_natCast,
          ← Real.rpow_mul (residueCard_pos K).le, mul_comm]
  choose m_of hm_ball hm_val using hshell
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  calc ∑ k ∈ F, ENNReal.ofReal (japaneseBracket K (z k) ^ (-γ))
    _ = ∑ m ∈ F.image m_of, ∑ k ∈ F with m_of k = m, ENNReal.ofReal (r ^ m) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := m_of) (t := F.image m_of)
          (fun k hk ↦ Finset.mem_image_of_mem m_of hk)]
        exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k hk ↦ by
          rw [hm_val k, (Finset.mem_filter.mp hk).2]
    _ ≤ ∑ m ∈ F.image m_of, ENNReal.ofReal (residueCard K ^ (N : ℝ) * r1 ^ m) := by
        refine Finset.sum_le_sum fun m _ ↦ ?_; rw [Finset.sum_const, nsmul_eq_mul]
        have hfin := finite_mem_cosetReps_vadd_valuationBall ϖ hϖ (-(m : ℤ)) (N : ℤ) 0
        have hsub : (F.filter fun k ↦ m_of k = m) ⊆ hfin.toFinset := fun k hk ↦ by
          rw [Finset.mem_filter] at hk
          rw [hfin.mem_toFinset, Set.mem_ofPred_eq, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
            add_zero]
          exact TauCeti.neg_mem_valuationBall (hk.2 ▸ hm_ball k)
        have hnc := ncard_mem_cosetReps_vadd_valuationBall_le ϖ hϖ (-(m : ℤ)) (N : ℤ) 0
        rw [← hfin.coe_toFinset, Set.ncard_coe_finset,
          show ((N : ℤ) - -(m : ℤ)).toNat = N + m by omega,
          max_eq_right (Nat.one_le_pow _ _ Nat.card_pos)] at hnc
        have hcard : ((F.filter fun k ↦ m_of k = m).card : ℝ) ≤
            residueCard K ^ (N : ℝ) * residueCard K ^ (m : ℝ) := by
          have hle_r : ((F.filter fun k ↦ m_of k = m).card : ℝ) ≤ residueCard K ^ (N + m) := by
            rw [residueCard_def]; exact_mod_cast (Finset.card_le_card hsub).trans hnc
          rwa [pow_add, ← Real.rpow_natCast, ← Real.rpow_natCast] at hle_r
        calc ((F.filter fun k ↦ m_of k = m).card : ℝ≥0∞) * ENNReal.ofReal (r ^ m)
          _ = ENNReal.ofReal (((F.filter fun k ↦ m_of k = m).card : ℝ) * r ^ m) := by
              rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          _ ≤ ENNReal.ofReal ((residueCard K ^ (N : ℝ) * residueCard K ^ (m : ℝ)) * r ^ m) :=
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (pow_nonneg hr_pos.le m))
          _ = ENNReal.ofReal (residueCard K ^ (N : ℝ) * r1 ^ m) := by
              congr 1; dsimp only [r, r1]; rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_natCast,
                ← Real.rpow_mul (residueCard_pos K).le, ← Real.rpow_mul (residueCard_pos K).le,
                ← Real.rpow_add (residueCard_pos K)]; congr 2; ring
    _ ≤ ∑' m : ℕ, ENNReal.ofReal (residueCard K ^ (N : ℝ) * r1 ^ m) := sum_le_tsum _
    _ = ENNReal.ofReal (residueCard K ^ (N : ℝ) * ∑' m : ℕ, r1 ^ m) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg
          (Real.rpow_nonneg (residueCard_pos K).le _) (pow_nonneg hr1_pos.le m))
          ((summable_geometric_of_lt_one hr1_pos.le hr1_lt).mul_left _), tsum_mul_left]

private lemma multiplierKernel_coset_lLp_le {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (N : ℕ) {p s : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hs : 1 / p - 1 / 2 < s) {mHat : K → ℂ}
    (hmHat : LocallyIntegrable mHat (TauCeti.localAddHaar K)) :
    MeasureTheory.eLpNorm (fun k : ℕ ↦ ‖multiplierKernel N mHat (cosetReps ϖ hϖ (N : ℤ) k)‖ₑ)
        (ENNReal.ofReal p) Measure.count ≤
      ENNReal.ofReal (residueCard K ^ ((N : ℝ) / 2) *
        (residueCard K ^ (N : ℝ) *
          ∑' m : ℕ, (residueCard K ^ (1 - (2 * s * p) / (2 - p))) ^ m) ^ ((2 - p) / (2 * p))) *
        sobolevH2ENorm s mHat := by
  let μ := TauCeti.localAddHaar K; let z := cosetReps ϖ hϖ (N : ℤ)
  let B : Set K := TauCeti.valuationBall K (N : ℤ)
  have hp2 : 0 < 2 - p := by linarith
  have hs_pos : 0 < s := by
    have : 1 / 2 < 1 / p := one_div_lt_one_div_of_lt hp0 (lt_of_le_of_lt hp1 (by norm_num));
      linarith
  let g : K → ℂ := fun w ↦ ((japaneseBracket K w ^ s : ℝ) : ℂ) * mHat w
  have hg_aemeas : AEStronglyMeasurable g μ := by
    have hjb : Measurable (japaneseBracket K) := by
      rw [show japaneseBracket K = fun w ↦ max 1 (localAbs K w) from funext (japaneseBracket_def K)]
      exact measurable_const.max continuous_localAbs.measurable
    exact (Complex.continuous_ofReal.measurable.comp
      (hjb.pow_const s)).aestronglyMeasurable.mul hmHat.aestronglyMeasurable
  let S : ℕ → Set K := fun k ↦ -(z k +ᵥ B)
  have hS_meas (k : ℕ) : MeasurableSet (S k) :=
    ((isOpen_valuationBall (N : ℤ)).vadd (z k)).measurableSet.neg
  have hS_disj : Pairwise fun k l ↦ Disjoint (S k) (S l) := fun k l hkl ↦
    Set.disjoint_left.mpr fun w hwk hwl ↦
      Set.disjoint_left.mp (cosetReps_pairwiseDisjoint ϖ hϖ (N : ℤ) hkl)
        (Set.mem_neg.mp hwk) (Set.mem_neg.mp hwl)
  let I : ℕ → ℝ≥0∞ := fun k ↦ ∫⁻ w in S k, ‖g w‖ₑ ^ (2 : ℝ) ∂μ
  have hI_sum : ∑' k : ℕ, I k ≤ sobolevH2ENorm s mHat ^ (2 : ℝ) := by
    rw [← MeasureTheory.lintegral_iUnion hS_meas hS_disj]
    calc ∫⁻ w in ⋃ k, S k, ‖g w‖ₑ ^ (2 : ℝ) ∂μ
      _ ≤ ∫⁻ w, ‖g w‖ₑ ^ (2 : ℝ) ∂μ := MeasureTheory.setLIntegral_le_lintegral _ _
      _ = sobolevH2ENorm s mHat ^ (2 : ℝ) := by
          rw [sobolevH2ENorm_def, MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal
            (by norm_num) (by norm_num) hg_aemeas]
          simp only [ENNReal.toReal_ofNat, one_div]
          rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  have ha_le (k : ℕ) : ‖multiplierKernel N mHat (z k)‖ₑ ≤
      ENNReal.ofReal (residueCard K ^ ((N : ℝ) / 2) * japaneseBracket K (z k) ^ (-s)) *
        I k ^ (1 / 2 : ℝ) := by
    rw [multiplierKernel_def, eNorm_mul]
    have hqN : ‖((residueCard K ^ N : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (residueCard K ^ (N : ℝ)) := by
      rw [← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg (residueCard_pos K).le N), Real.rpow_natCast]
    have hpt (y : K) (hy : y ∈ z k +ᵥ B) :
        ‖mHat (-y)‖ₑ ≤ ENNReal.ofReal (japaneseBracket K (z k) ^ (-s)) * ‖g (-y)‖ₑ := by
      have hjb := Real.rpow_le_rpow (japaneseBracket_pos K (z k)).le
        (japaneseBracket_le_of_mem_vadd_valuationBall hy) hs_pos.le
      rw [← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (japaneseBracket_pos K (z k)).le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [g]; rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_pos K (-y)).le s),
        Real.rpow_neg (japaneseBracket_pos K (z k)).le]
      calc ‖mHat (-y)‖
        _ = (japaneseBracket K (z k) ^ s)⁻¹ * (japaneseBracket K (z k) ^ s * ‖mHat (-y)‖) := by
            rw [← mul_assoc, inv_mul_cancel₀
              (Real.rpow_pos_of_pos (japaneseBracket_pos K (z k)) _).ne', one_mul]
        _ ≤ (japaneseBracket K (z k) ^ s)⁻¹ * (japaneseBracket K (-y) ^ s * ‖mHat (-y)‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hjb (norm_nonneg _))
              (inv_nonneg.mpr (Real.rpow_nonneg (japaneseBracket_pos K (z k)).le _))
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict (z k +ᵥ B))
      Real.HolderConjugate.two_two (f := fun _ : K ↦ (1 : ℝ≥0∞)) (g := fun y ↦ ‖g (-y)‖ₑ)
      aemeasurable_const (hg_aemeas.comp_quasiMeasurePreserving
        (Measure.measurePreserving_neg μ).quasiMeasurePreserving).eNorm.restrict
    have hvol : (∫⁻ _ in z k +ᵥ B, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (residueCard K ^ (-(N : ℝ) / 2)) := by
      rw [lintegral_const, Measure.restrict_apply_univ, ENNReal.one_rpow, one_mul]
      dsimp only [B, μ]; rw [localAddHaar_vadd_valuationBall, Int.cast_neg, Int.cast_natCast,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (residueCard_pos K) _),
        ← Real.rpow_mul (residueCard_pos K).le, show -(N : ℝ) * (1 / 2 : ℝ) = -(N : ℝ) / 2 by ring]
    have hneg_int : (∫⁻ y in z k +ᵥ B, ‖g (-y)‖ₑ ^ (2 : ℝ) ∂μ) = I k := by
      rw [← lintegral_indicator ((isOpen_valuationBall (N : ℤ)).vadd (z k)).measurableSet]
      dsimp only [I]; rw [← lintegral_indicator (hS_meas k), ← lintegral_neg_eq_self]
      refine lintegral_congr fun y ↦ ?_
      change (z k +ᵥ B).indicator (fun w ↦ ‖g (-w)‖ₑ ^ (2 : ℝ)) (-y) =
        (S k).indicator (fun w ↦ ‖g w‖ₑ ^ (2 : ℝ)) y
      by_cases hy : y ∈ S k
      · rw [Set.indicator_of_mem (Set.mem_neg.mp hy), Set.indicator_of_mem hy, neg_neg]
      · rw [Set.indicator_of_notMem (fun h ↦ hy (Set.mem_neg.mpr h)), Set.indicator_of_notMem hy]
    calc ‖((residueCard K ^ N : ℝ) : ℂ)‖ₑ * ‖∫ y in z k +ᵥ B, mHat (-y) ∂μ‖ₑ
      _ ≤ ENNReal.ofReal (residueCard K ^ (N : ℝ)) * ∫⁻ y in z k +ᵥ B, ‖mHat (-y)‖ₑ ∂μ := by
          rw [hqN]; exact mul_le_mul_right (MeasureTheory.eNorm_integral_le_lintegral_eNorm _) _
      _ ≤ ENNReal.ofReal (residueCard K ^ (N : ℝ) * japaneseBracket K (z k) ^ (-s)) *
            ∫⁻ y in z k +ᵥ B, ‖g (-y)‖ₑ ∂μ := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg (residueCard_pos K).le _), mul_assoc]
          refine mul_le_mul_right ?_ _
          rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact MeasureTheory.setLIntegral_mono'
            ((isOpen_valuationBall (N : ℤ)).vadd (z k)).measurableSet hpt
      _ ≤ ENNReal.ofReal (residueCard K ^ ((N : ℝ) / 2) * japaneseBracket K (z k) ^ (-s)) *
            I k ^ (1 / 2 : ℝ) := by
          have h1 : (∫⁻ y in z k +ᵥ B, ‖g (-y)‖ₑ ∂μ) =
              ∫⁻ y in z k +ᵥ B, ((fun _ : K ↦ (1 : ℝ≥0∞)) * fun w ↦ ‖g (-w)‖ₑ) y ∂μ := by simp
          rw [h1]
          have hcs' : (∫⁻ a in z k +ᵥ B, ((fun _ : K ↦ (1 : ℝ≥0∞)) * fun y ↦ ‖g (-y)‖ₑ) a ∂μ) ≤
              ENNReal.ofReal (residueCard K ^ (-(N : ℝ) / 2)) * I k ^ (1 / 2 : ℝ) := by
            have hcs2 := hcs; have hvol2 := hvol; simp only [one_div] at hcs2 hvol2 ⊢
            exact hcs2.trans_eq (by rw [hvol2, hneg_int])
          refine (mul_le_mul_right hcs' _).trans_eq ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg
            (Real.rpow_nonneg (residueCard_pos K).le _) (Real.rpow_nonneg
              (japaneseBracket_pos K (z k)).le _)), mul_right_comm, ← Real.rpow_add
              (residueCard_pos K), show (N : ℝ) + -(N : ℝ) / 2 = (N : ℝ) / 2 by ring]
  let q₁ : ℝ := 2 / (2 - p); let q₂ : ℝ := 2 / p; let γ : ℝ := (2 * s * p) / (2 - p)
  have hconj : q₁.HolderConjugate q₂ := Real.holderConjugate_iff.mpr
    ⟨by dsimp only [q₁]; rw [one_lt_div (by linarith)]; linarith,
     by dsimp only [q₁, q₂]; field_simp; ring⟩
  have hγ : 1 < γ := by
    dsimp only [γ]; rw [one_lt_div (by linarith)]
    have := mul_lt_mul_of_pos_right hs hp0; rw [sub_mul, one_div_mul_cancel hp0.ne'] at this
    linarith
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq Measure.count hconj
    (f := fun k : ℕ ↦ ENNReal.ofReal (japaneseBracket K (z k) ^ (-s * p)))
    (g := fun k : ℕ ↦ I k ^ (p / 2)) Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  simp only [lintegral_count] at hholder
  rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top Measurable.of_discrete.aestronglyMeasurable, lintegral_count]
  simp only [eNorm_eq_self, ENNReal.toReal_ofReal hp0.le]
  have hterm_le (k : ℕ) : ‖multiplierKernel N mHat (z k)‖ₑ ^ p ≤
      ENNReal.ofReal (residueCard K ^ ((N : ℝ) / 2 * p)) *
        (ENNReal.ofReal (japaneseBracket K (z k) ^ (-s * p)) * I k ^ (p / 2)) := by
    refine (ENNReal.rpow_le_rpow (ha_le k) hp0.le).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg (residueCard_pos K).le _)
        (Real.rpow_nonneg (japaneseBracket_pos K (z k)).le _)) hp0.le,
      Real.mul_rpow (Real.rpow_nonneg (residueCard_pos K).le _)
        (Real.rpow_nonneg (japaneseBracket_pos K (z k)).le _),
      ← Real.rpow_mul (residueCard_pos K).le, ← Real.rpow_mul (japaneseBracket_pos K (z k)).le,
      ENNReal.ofReal_mul (Real.rpow_nonneg (residueCard_pos K).le _), ← ENNReal.rpow_mul, mul_assoc]
    congr 2; ring_nf
  have hsum_le : (∑' k : ℕ, ‖multiplierKernel N mHat (z k)‖ₑ ^ p) ≤
      ENNReal.ofReal (residueCard K ^ ((N : ℝ) / 2 * p)) *
        ((∑' k : ℕ, ENNReal.ofReal (japaneseBracket K (z k) ^ (-γ))) ^ ((2 - p) / 2) *
          (∑' k : ℕ, I k) ^ (p / 2)) := by
    refine (tsum_le_tsum hterm_le).trans_eq ENNReal.tsum_mul_left |>.trans
      (mul_le_mul_right (hholder.trans_eq ?_) _)
    rw [show 1 / q₁ = (2 - p) / 2 by dsimp only [q₁]; field_simp,
      show 1 / q₂ = p / 2 by dsimp only [q₂]; field_simp]
    congr 1
    · congr 1; refine tsum_congr fun k ↦ ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (japaneseBracket_pos K (z k)).le _)
        (div_nonneg (by norm_num) hp2.le), ← Real.rpow_mul (japaneseBracket_pos K (z k)).le,
        show -s * p * q₁ = -γ by dsimp only [q₁, γ]; ring]
    · congr 1; refine tsum_congr fun k ↦ ?_
      rw [← ENNReal.rpow_mul, show p / 2 * q₂ = 1 by dsimp only [q₂]; field_simp, ENNReal.rpow_one]
  refine (ENNReal.rpow_le_rpow (hsum_le.trans (mul_le_mul_right (mul_le_mul'
    (ENNReal.rpow_le_rpow (tsum_japaneseBracket_cosetReps_le hϖ N hγ)
      (div_nonneg hp2.le (by norm_num)))
    (ENNReal.rpow_le_rpow hI_sum (by positivity))) _)) (by positivity)).trans_eq ?_
  have hS_nonneg : 0 ≤ residueCard K ^ (N : ℝ) * ∑' m : ℕ, (residueCard K ^ (1 - γ)) ^ m :=
    mul_nonneg (Real.rpow_nonneg (residueCard_pos K).le _)
      (tsum_nonneg fun m ↦ pow_nonneg (Real.rpow_nonneg (residueCard_pos K).le _) m)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.mul_rpow_of_nonneg _ _ (by
    positivity),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (residueCard_pos K).le _) (by positivity),
    ← Real.rpow_mul (residueCard_pos K).le,
    show (N : ℝ) / 2 * p * (1 / p) = (N : ℝ) / 2 by field_simp,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (2 - p) / 2 * (1 / p) = (2 - p) / (2 * p) by ring,
    ENNReal.ofReal_rpow_of_nonneg hS_nonneg (div_nonneg hp2.le (by positivity)),
    show (2 : ℝ) * (p / 2 * (1 / p)) = 1 by field_simp, ENNReal.rpow_one,
    ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (residueCard_pos K).le _)]

private lemma eLpNorm_cosetReps_cosetAvg_eq {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (N : ℕ) (r : ℝ≥0∞) (hr : 0 < r)
    {f : K → ℂ} (hf_ae : cosetAvg N f =ᵐ[TauCeti.localAddHaar K] f) :
    MeasureTheory.eLpNorm (fun j : ℕ ↦ ‖cosetAvg N f (cosetReps ϖ hϖ (N : ℤ) j)‖ₑ) r
        Measure.count =
      ENNReal.ofReal (residueCard K ^ ((N : ℝ) * invParam r)) *
        MeasureTheory.eLpNorm f r (TauCeti.localAddHaar K) := by
  let μ := TauCeti.localAddHaar K; let z := cosetReps ϖ hϖ (N : ℤ)
  let C : ℕ → Set K := fun j ↦ z j +ᵥ TauCeti.valuationBall K (N : ℤ)
  have hC_meas (j : ℕ) : MeasurableSet (C j) :=
    ((isOpen_valuationBall (N : ℤ)).vadd (z j)).measurableSet
  have hC_vol (j : ℕ) : μ (C j) = ENNReal.ofReal (residueCard K ^ (-(N : ℝ))) := by
    dsimp only [C, μ]; rw [localAddHaar_vadd_valuationBall, Int.cast_neg, Int.cast_natCast]
  have hC_ne (j : ℕ) : μ (C j) ≠ 0 := by
    rw [hC_vol]; exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (residueCard_pos K) _)).ne'
  have hconst (j : ℕ) {x : K} (hx : x ∈ C j) : cosetAvg N f x = cosetAvg N f (z j) :=
    cosetAvg_eq_of_sub_mem N f
      (by simpa [C, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using hx)
  have haes_ca : AEStronglyMeasurable (cosetAvg N f) μ :=
    (isLocallyConstant_cosetAvg N f).continuous.aestronglyMeasurable
  rw [← MeasureTheory.eLpNorm_congr_ae hf_ae]
  by_cases hr_top : r = ⊤
  · subst hr_top
    rw [invParam_top, mul_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
      MeasureTheory.eLpNorm_exponent_top Measurable.of_discrete.aestronglyMeasurable,
      MeasureTheory.eLpNormEssSup_count]
    simp only [eNorm_eq_self]
    refine le_antisymm (iSup_le fun j ↦ ?_) ?_
    · have hrestr : ‖cosetAvg N f (z j)‖ₑ =
          MeasureTheory.eLpNorm (cosetAvg N f) ⊤ (μ.restrict (C j)) := by
        have h1 : MeasureTheory.eLpNorm (fun _ : K ↦ cosetAvg N f (z j)) ⊤ (μ.restrict (C j)) =
            ‖cosetAvg N f (z j)‖ₑ := by
          rw [MeasureTheory.eLpNorm_const _ (by simp) (by simp [hC_ne j]),
            ENNReal.toReal_top, div_zero, ENNReal.rpow_zero, mul_one]
        rw [← h1]
        exact MeasureTheory.eLpNorm_congr_ae
          ((ae_restrict_mem (hC_meas j)).mono fun x hx ↦ (hconst j hx).symm)
      rw [hrestr]; exact MeasureTheory.eLpNorm_restrict_le _ _ _ _
    · rw [MeasureTheory.eLpNorm_exponent_top haes_ca, MeasureTheory.eLpNormEssSup_eq_essSup_eNorm]
      refine essSup_le_of_ae_le _ (Filter.Eventually.of_forall fun x ↦ ?_)
      rcases mem_iUnion.mp (by rw [cosetReps_iUnion_eq]; trivial : x ∈ ⋃ j : ℕ, C j) with ⟨j, hj⟩
      dsimp only; rw [hconst j hj]; exact le_iSup (fun i : ℕ ↦ ‖cosetAvg N f (z i)‖ₑ) j
  · let ρ : ℝ := r.toReal
    have hρ_pos : 0 < ρ := ENNReal.toReal_pos hr.ne' hr_top
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hr.ne' hr_top
          Measurable.of_discrete.aestronglyMeasurable,
      MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hr.ne' hr_top haes_ca,
      lintegral_count, ← MeasureTheory.setLIntegral_univ, ← cosetReps_iUnion_eq ϖ hϖ (N : ℤ),
      MeasureTheory.lintegral_iUnion hC_meas (cosetReps_pairwiseDisjoint ϖ hϖ (N : ℤ))]
    have hpiece (j : ℕ) : (∫⁻ x in C j, ‖cosetAvg N f x‖ₑ ^ ρ ∂μ) =
        ‖cosetAvg N f (z j)‖ₑ ^ ρ * ENNReal.ofReal (residueCard K ^ (-(N : ℝ))) := by
      rw [MeasureTheory.setLIntegral_congr_fun (hC_meas j) (fun x hx ↦ by rw [hconst j hx]),
        lintegral_const, Measure.restrict_apply_univ, hC_vol]
    simp_rw [eNorm_eq_self]
    rw [show (∑' j : ℕ, ∫⁻ x in C j, ‖cosetAvg N f x‖ₑ ^ ρ ∂μ) =
        ∑' j : ℕ, ‖cosetAvg N f (z j)‖ₑ ^ ρ * ENNReal.ofReal (residueCard K ^ (-(N : ℝ))) from
      tsum_congr hpiece, ENNReal.tsum_mul_right, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (residueCard_pos K) _),
      ← Real.rpow_mul (residueCard_pos K).le, mul_comm _ (ENNReal.ofReal _), ← mul_assoc,
      show ENNReal.ofReal (residueCard K ^ ((N : ℝ) * invParam r)) *
        ENNReal.ofReal (residueCard K ^ (-(N : ℝ) * (1 / ρ))) = 1 by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (residueCard_pos K).le _),
          ← Real.rpow_add (residueCard_pos K), show (N : ℝ) * invParam r + -(N : ℝ) * (1 / ρ) = 0
            by dsimp only [ρ]; rw [invParam_def, ENNReal.toReal_inv]; ring,
          Real.rpow_zero, ENNReal.ofReal_one], one_mul]

omit [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K] in
private lemma tsum_rpow_le_of_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (u : ℕ → ℝ≥0∞) :
    (∑' m : ℕ, u m) ^ p ≤ ∑' m : ℕ, u m ^ p := by
  rw [← ENNReal.rpow_le_rpow_iff (inv_pos.mpr hp0), ← ENNReal.rpow_mul,
    mul_inv_cancel₀ hp0.ne', ENNReal.rpow_one, tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  rw [← ENNReal.rpow_le_rpow_iff hp0, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
  have hfin : (∑ m ∈ F, u m) ^ p ≤ ∑ m ∈ F, u m ^ p := by
    classical
    induction F using Finset.induction_on with
    | empty => simp [hp0]
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      exact (ENNReal.rpow_add_le_add_rpow _ _ hp0.le hp1).trans (add_le_add_right ih _)
  exact hfin.trans (sum_le_tsum F)

omit [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K] in
private lemma discrete_conv_eLpNorm_le {r : ℝ≥0∞} (hr : 0 < r) (a b : ℕ → ℝ≥0∞)
    (π σ : ℕ → ℕ ≃ ℕ) (hswap : ∀ k j : ℕ, (π k).symm (σ j k) = j)
    (hcol_eq : ∀ m : ℕ, (fun k : ℕ ↦ (π k).symm m) = σ m) :
    MeasureTheory.eLpNorm (fun k : ℕ ↦ ∑' j : ℕ, a (π k j) * b j) r Measure.count ≤
      MeasureTheory.eLpNorm a (min r 1) Measure.count * MeasureTheory.eLpNorm b r Measure.count
        := by
  let p₀ : ℝ≥0∞ := min r 1; let p : ℝ := p₀.toReal
  have hp0 : 0 < p :=
    ENNReal.toReal_pos (lt_min hr zero_lt_one).ne' (ne_top_of_le_ne_top ENNReal.one_ne_top
      (min_le_right r 1))
  have hp1 : p ≤ 1 := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right r 1))
      ENNReal.one_ne_top).mpr (min_le_right r 1)
  by_cases hr1 : 1 ≤ r
  · rw [min_eq_right hr1]
    have ha_l1 : ∑' m : ℕ, a m = MeasureTheory.eLpNorm a 1 Measure.count := by
      rw [MeasureTheory.eLpNorm_one_eq_lintegral_eNorm Measurable.of_discrete.aestronglyMeasurable,
        lintegral_count]; simp only [eNorm_eq_self]
    have hswap_fn : (fun k : ℕ ↦ ∑' j : ℕ, a (π k j) * b j) =
        fun k : ℕ ↦ MeasureTheory.eLpNorm (fun m : ℕ ↦ a m * b ((π k).symm m)) 1 Measure.count := by
      ext k; rw [MeasureTheory.eLpNorm_one_eq_lintegral_eNorm
        Measurable.of_discrete.aestronglyMeasurable, lintegral_count]
      simp only [eNorm_eq_self]
      calc ∑' j : ℕ, a (π k j) * b j
        _ = ∑' j : ℕ, a (π k j) * b ((π k).symm (π k j)) :=
            tsum_congr fun j ↦ by rw [Equiv.symm_apply_apply]
        _ = ∑' m : ℕ, a m * b ((π k).symm m) :=
            (π k).tsum_eq (fun m ↦ a m * b ((π k).symm m))
    rw [hswap_fn]
    refine (eLpNorm_eLpNorm_count_le zero_lt_one hr1 (fun k m : ℕ ↦ a m * b ((π k).symm
      m))).trans ?_
    have hcol (m : ℕ) : MeasureTheory.eLpNorm (fun k : ℕ ↦ a m * b ((π k).symm m)) r Measure.count =
        a m * MeasureTheory.eLpNorm b r Measure.count := by
      have hbij : Function.Bijective (fun k : ℕ ↦ (π k).symm m) := by
        rw [hcol_eq m]; exact (σ m).bijective
      by_cases hr_top : r = ⊤
      · subst hr_top
        rw [MeasureTheory.eLpNorm_exponent_top Measurable.of_discrete.aestronglyMeasurable,
          MeasureTheory.eLpNorm_exponent_top Measurable.of_discrete.aestronglyMeasurable,
          MeasureTheory.eLpNormEssSup_count, MeasureTheory.eLpNormEssSup_count]
        simp only [eNorm_eq_self, ENNReal.mul_iSup]
        exact hbij.surjective.iSup_congr (fun k ↦ (π k).symm m) (fun _ ↦ rfl)
      · rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hr.ne' hr_top
            Measurable.of_discrete.aestronglyMeasurable,
          MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hr.ne' hr_top
            Measurable.of_discrete.aestronglyMeasurable, lintegral_count, lintegral_count]
        simp only [eNorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg,
          ENNReal.tsum_mul_left]
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel (ENNReal.toReal_pos hr.ne' hr_top).ne', ENNReal.rpow_one]
        congr 2; exact (Equiv.ofBijective _ hbij).tsum_eq (fun i ↦ b i ^ r.toReal)
    simp_rw [hcol, MeasureTheory.eLpNorm_one_eq_lintegral_eNorm
      Measurable.of_discrete.aestronglyMeasurable, lintegral_count, eNorm_eq_self,
      ENNReal.tsum_mul_right, ha_l1]; exact le_rfl
  · push Not at hr1
    have hr_top : r ≠ ⊤ := (lt_trans hr1 ENNReal.one_lt_top).ne
    have hp_eq_r : min r 1 = r := min_eq_left hr1.le
    rw [hp_eq_r, MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hr.ne' hr_top
        Measurable.of_discrete.aestronglyMeasurable,
      MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hr.ne' hr_top
        Measurable.of_discrete.aestronglyMeasurable,
      MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hr.ne' hr_top
        Measurable.of_discrete.aestronglyMeasurable, lintegral_count, lintegral_count,
          lintegral_count]
    simp only [eNorm_eq_self]
    have hr_toReal : r.toReal = p := by dsimp only [p, p₀]; rw [hp_eq_r]
    rw [hr_toReal, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    calc ∑' k : ℕ, (∑' j : ℕ, a (π k j) * b j) ^ p
      _ ≤ ∑' k : ℕ, ∑' j : ℕ, (a (π k j) * b j) ^ p :=
          tsum_le_tsum fun k ↦ tsum_rpow_le_of_le_one hp0 hp1 _
      _ = ∑' j : ℕ, (b j) ^ p * ∑' k : ℕ, (a (σ j k)) ^ p := by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]; rw [tsum_comm]
          refine tsum_congr fun j ↦ ?_
          simp_rw [mul_comm _ ((b j) ^ p), ENNReal.tsum_mul_left]
          congr 1; refine tsum_congr fun k ↦ ?_
          have hpkj : π k j = σ j k := by
            conv_lhs => rw [← hswap k j]
            exact Equiv.apply_symm_apply (π k) (σ j k)
          rw [hpkj]
      _ = (∑' m : ℕ, a m ^ p) * (∑' j : ℕ, b j ^ p) := by
          simp_rw [(σ _).tsum_eq (fun m ↦ a m ^ p), ENNReal.tsum_mul_right, mul_comm]

/-- **Theorem 2.1 (Zhou--Su 1992, `main.tex` lines 545--551)**: for every
compact $\Omega \subseteq K$, $0 < r \le \infty$, and $s > \frac{1}{\min(r, 1)} - \frac{1}{2}$,
there exist $N \in \mathbb{N}$ ($\Omega \subseteq \mathfrak{P}^{-N}$) and $c > 0$ such that
$\|T_{m,N} f\|_{L^r(K)} \le c\,\|M \mid H^s_2(K)\|\,\|f\|_{L^r(K)}$ for every
$u = \Lambda_f \in L_r^\Omega(K)$ and $M \in H^s_2(K)$. -/
theorem bandLimited_fourierMultiplier_bound (fc : FundamentalChar K)
    {Ω : Set K} (hΩ : IsCompact Ω) {r : ℝ≥0∞} (hr : 0 < r)
    {s : ℝ} (hs : multiplierThreshold r < s) :
    ∃ (N : ℕ) (c : ℝ),
      Ω ⊆ TauCeti.valuationBall K (-(N : ℤ)) ∧
      0 < c ∧
      ∀ {u M : DistributionSpace K} {f : K → ℂ}
        {hf : LocallyIntegrable f (TauCeti.localAddHaar K)}
        {mHat : K → ℂ} {hmHat : LocallyIntegrable mHat (TauCeti.localAddHaar K)},
        BandLimitedLr fc Ω r u →
        u = ofLocallyIntegrable f hf →
        MemSobolevH2 fc s M →
        fourierDist fc M = ofLocallyIntegrable mHat hmHat →
        MeasureTheory.eLpNorm (fourierMultiplierFn N mHat f) r (TauCeti.localAddHaar K) ≤
          ENNReal.ofReal c * sobolevH2ENorm s mHat *
            MeasureTheory.eLpNorm f r (TauCeti.localAddHaar K) := by
  obtain ⟨N, hN⟩ := exists_valuationBall_superset_of_isCompact hΩ
  obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1)
  let p₀ : ℝ≥0∞ := min r 1
  have hp₀_pos : 0 < p₀ := lt_min hr zero_lt_one
  have hp₀_le1 : p₀ ≤ 1 := min_le_right r 1
  let p : ℝ := p₀.toReal
  have hp0 : 0 < p :=
    ENNReal.toReal_pos hp₀_pos.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top hp₀_le1)
  have hp1 : p ≤ 1 := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hp₀_le1)
      ENNReal.one_ne_top).mpr hp₀_le1
  have hs_p : 1 / p - 1 / 2 < s := by
    rw [multiplierThreshold_def, invParam_def, ENNReal.toReal_inv, ← one_div] at hs; exact hs
  let γ : ℝ := (2 * s * p) / (2 - p)
  have hγ : 1 < γ := by
    dsimp only [γ]; rw [one_lt_div (by linarith)]
    have := mul_lt_mul_of_pos_right hs_p hp0; rw [sub_mul, one_div_mul_cancel hp0.ne'] at this
    linarith
  let S_geom : ℝ := ∑' m : ℕ, (residueCard K ^ (1 - γ)) ^ m
  have hS_pos : 0 < S_geom := by
    have hr1_pos : 0 < residueCard K ^ (1 - γ) := Real.rpow_pos_of_pos (residueCard_pos K) _
    have hr1_lt : residueCard K ^ (1 - γ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (one_lt_residueCard K) (by linarith)
    rw [show S_geom = (1 - residueCard K ^ (1 - γ))⁻¹ from
      tsum_geometric_of_lt_one hr1_pos.le hr1_lt]
    exact inv_pos.mpr (sub_pos.mpr hr1_lt)
  let c : ℝ := residueCard K ^ ((N : ℝ) * (1 / p - 1)) * residueCard K ^ ((N : ℝ) / 2) *
    (residueCard K ^ (N : ℝ) * S_geom) ^ ((2 - p) / (2 * p))
  have hc_pos : 0 < c := mul_pos (mul_pos (Real.rpow_pos_of_pos (residueCard_pos K) _)
    (Real.rpow_pos_of_pos (residueCard_pos K) _))
    (Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos (residueCard_pos K) _) hS_pos) _)
  refine ⟨N, c, hN, hc_pos, ?_⟩
  intro u M f hf mHat hmHat hu hu_eq hM hM_eq
  let μ := TauCeti.localAddHaar K
  rcases hu with ⟨f₀, hf₀, hu_eq₀, hf₀_lt, hsupp₀⟩
  have hf_ae_f₀ : f =ᵐ[μ] f₀ := ofLocallyIntegrable_ae_eq hf hf₀ (hu_eq.symm.trans hu_eq₀)
  have hsupp_f : ∀ φ : TestSpace K, Disjoint (tsupport φ.1) Ω →
      ofLocallyIntegrable f hf (fourierTestElem fc φ) = 0 := fun φ hφ ↦ by
    rw [← hu_eq]; exact hsupp₀ φ hφ
  by_cases hf_zero : MeasureTheory.eLpNorm f r μ = 0
  · have hf0 : f =ᵐ[μ] 0 := (MeasureTheory.eLpNorm_eq_zero_iff hr.ne').mp hf_zero
    have hfm0 : fourierMultiplierFn N mHat f = 0 := by
      ext x; rw [fourierMultiplierFn_def, Pi.zero_apply]
      refine integral_eq_zero_of_ae (hf0.mono fun t ht ↦ ?_)
      simp [ht]
    rw [hfm0, hf_zero, mul_zero, MeasureTheory.eLpNorm_zero]
  · by_cases hM_top : sobolevH2ENorm s mHat = ⊤
    · rw [hM_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne', ENNReal.top_mul hf_zero]
      exact le_top
    · have hM_lt : sobolevH2ENorm s mHat < ⊤ := lt_top_iff_ne_top.mpr hM_top
      have hf_lt : MeasureTheory.eLpNorm f r μ < ⊤ := by
        rwa [MeasureTheory.eLpNorm_congr_ae hf_ae_f₀]
      have hf_coset_ae : cosetAvg N f =ᵐ[μ] f := cosetAvg_ae_eq fc hN hf hsupp_f
      let z := cosetReps ϖ hϖ (N : ℤ)
      let B : Set K := TauCeti.valuationBall K (N : ℤ)
      let C : ℕ → Set K := fun k ↦ z k +ᵥ B
      have hC_meas (k : ℕ) : MeasurableSet (C k) :=
        ((isOpen_valuationBall (N : ℤ)).vadd (z k)).measurableSet
      have hex_idx (y : K) : ∃ m : ℕ, y ∈ C m := by
        have hy : y ∈ ⋃ m : ℕ, C m := by rw [cosetReps_iUnion_eq]; trivial
        exact mem_iUnion.mp hy
      choose idx hidx using hex_idx
      have hidx_unique {y : K} {m : ℕ} (hym : y ∈ C m) : idx y = m := by
        by_contra hne
        exact Set.disjoint_left.mp (cosetReps_pairwiseDisjoint ϖ hϖ (N : ℤ) hne) (hidx y) hym
      let a : ℕ → ℝ≥0∞ := fun m ↦ ‖multiplierKernel N mHat (z m)‖ₑ
      let b : ℕ → ℝ≥0∞ := fun j ↦ ‖cosetAvg N f (z j)‖ₑ
      let π (k : ℕ) : ℕ ≃ ℕ :=
        { toFun := fun j ↦ idx (z k - z j)
          invFun := fun m ↦ idx (z k - z m)
          left_inv := fun j ↦ hidx_unique (by
            have hm := hidx (z k - z j)
            simp only [C, B, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hm ⊢
            have heq : -z j + (z k - z (idx (z k - z j))) = -z (idx (z k - z j)) + (z k - z j) := by
              abel
            rwa [heq])
          right_inv := fun m ↦ hidx_unique (by
            have hj := hidx (z k - z m)
            simp only [C, B, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hj ⊢
            have heq : -z m + (z k - z (idx (z k - z m))) = -z (idx (z k - z m)) + (z k - z m) := by
              abel
            rwa [heq]) }
      let σ (j : ℕ) : ℕ ≃ ℕ :=
        { toFun := fun k ↦ idx (z k - z j)
          invFun := fun m ↦ idx (z m + z j)
          left_inv := fun k ↦ hidx_unique (by
            have hm := hidx (z k - z j)
            simp only [C, B, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hm ⊢
            convert TauCeti.neg_mem_valuationBall hm using 1; abel)
          right_inv := fun m ↦ hidx_unique (by
            have hk := hidx (z m + z j)
            simp only [C, B, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hk ⊢
            convert TauCeti.neg_mem_valuationBall hk using 1; abel) }
      have ha_lp : MeasureTheory.eLpNorm a (ENNReal.ofReal p) Measure.count ≤
          ENNReal.ofReal (residueCard K ^ ((N : ℝ) / 2) *
            (residueCard K ^ (N : ℝ) * S_geom) ^ ((2 - p) / (2 * p))) *
            sobolevH2ENorm s mHat :=
        multiplierKernel_coset_lLp_le hϖ N hp0 hp1 hs_p hmHat
      have ha_lp_lt : MeasureTheory.eLpNorm a (ENNReal.ofReal p) Measure.count < ⊤ :=
        lt_of_le_of_lt ha_lp (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM_lt)
      have hb_lr : MeasureTheory.eLpNorm b r Measure.count =
          ENNReal.ofReal (residueCard K ^ ((N : ℝ) * invParam r)) *
            MeasureTheory.eLpNorm f r μ :=
        eLpNorm_cosetReps_cosetAvg_eq hϖ N r hr hf_coset_ae
      have hb_lr_lt : MeasureTheory.eLpNorm b r Measure.count < ⊤ := by
        rw [hb_lr]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_lt
      have hb_bdd (j : ℕ) : b j ≤ MeasureTheory.eLpNorm b r Measure.count := by
        by_cases hr_top : r = ⊤
        · subst hr_top
          rw [MeasureTheory.eLpNorm_exponent_top Measurable.of_discrete.aestronglyMeasurable,
            MeasureTheory.eLpNormEssSup_count]
          simp only [eNorm_eq_self]; exact le_iSup b j
        · rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hr.ne' hr_top
              Measurable.of_discrete.aestronglyMeasurable, lintegral_count]
          simp only [eNorm_eq_self]
          have hρ_pos : 0 < r.toReal := ENNReal.toReal_pos hr.ne' hr_top
          calc b j
            _ = (b j ^ r.toReal) ^ (1 / r.toReal) := by
                rw [← ENNReal.rpow_mul, mul_one_div_cancel hρ_pos.ne', ENNReal.rpow_one]
            _ ≤ (∑' i : ℕ, b i ^ r.toReal) ^ (1 / r.toReal) :=
                ENNReal.rpow_le_rpow (le_tsum (fun i ↦ b i ^ r.toReal) j) (by positivity)
      have ha_l1_le : ∑' m : ℕ, a m ≤ MeasureTheory.eLpNorm a (ENNReal.ofReal p) Measure.count := by
        rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
          ENNReal.ofReal_ne_top Measurable.of_discrete.aestronglyMeasurable, lintegral_count]
        simp only [eNorm_eq_self, ENNReal.toReal_ofReal hp0.le]
        have hsub_add : (∑' m : ℕ, a m) ^ p ≤ ∑' m : ℕ, a m ^ p := by
          rw [← ENNReal.rpow_le_rpow_iff (inv_pos.mpr hp0), ← ENNReal.rpow_mul,
            mul_inv_cancel₀ hp0.ne', ENNReal.rpow_one, tsum_eq_iSup_sum]
          refine iSup_le fun F ↦ ?_
          rw [← ENNReal.rpow_le_rpow_iff hp0, ← ENNReal.rpow_mul,
            inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
          have hfin : (∑ m ∈ F, a m) ^ p ≤ ∑ m ∈ F, a m ^ p := by
            induction F using Finset.induction_on with
            | empty => simp [hp0]
            | insert x s hx ih =>
              rw [Finset.sum_insert hx, Finset.sum_insert hx]
              exact (ENNReal.rpow_add_le_add_rpow _ _ hp0.le hp1).trans (add_le_add_right ih _)
          exact hfin.trans (sum_le_tsum F)
        calc ∑' m : ℕ, a m
          _ = ((∑' m : ℕ, a m) ^ p) ^ (1 / p) := by
              rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
          _ ≤ (∑' m : ℕ, a m ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hsub_add (by positivity)
      have hpointwise (k : ℕ) {x : K} (hx : x ∈ C k) :
          ‖fourierMultiplierFn N mHat f x‖ₑ ≤
            ENNReal.ofReal (residueCard K ^ (-(N : ℝ))) * ∑' j : ℕ, a (π k j) * b j := by
        have hcongr : fourierMultiplierFn N mHat f x =
            ∫ t, cosetAvg N f t * multiplierKernel N mHat (x - t) ∂μ :=
          integral_congr_ae (hf_coset_ae.symm.mono fun t ht ↦ by simp [ht])
        rw [hcongr]
        have hconst_piece (j : ℕ) {t : K} (ht : t ∈ C j) :
            cosetAvg N f t * multiplierKernel N mHat (x - t) =
              cosetAvg N f (z j) * multiplierKernel N mHat (z (π k j)) := by
          have hft : cosetAvg N f t = cosetAvg N f (z j) := by
            refine cosetAvg_eq_of_sub_mem N f ?_
            simpa [C, B, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using ht
          have hsub1 : (x - t) - (z k - z j) ∈ B := by
            have hxk : x - z k ∈ B := by
              simpa [C, B, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using hx
            have ht_j : t - z j ∈ B := by
              simpa [C, B, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using ht
            rw [show (x - t) - (z k - z j) = (x - z k) + -(t - z j) by abel]
            exact TauCeti.add_mem_valuationBall hxk (TauCeti.neg_mem_valuationBall ht_j)
          have hsub2 : (z k - z j) - z (π k j) ∈ B := by
            change (z k - z j) - z (idx (z k - z j)) ∈ B
            simpa [C, B, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using
              hidx (z k - z j)
          rw [hft, multiplierKernel_eq_of_sub_mem N mHat hsub1,
            multiplierKernel_eq_of_sub_mem N mHat hsub2]
        have hpiece_lintegral (j : ℕ) :
            (∫⁻ t in C j, ‖cosetAvg N f t * multiplierKernel N mHat (x - t)‖ₑ ∂μ) =
              ENNReal.ofReal (residueCard K ^ (-(N : ℝ))) * (a (π k j) * b j) := by
          have h1 : (∫⁻ t in C j, ‖cosetAvg N f t * multiplierKernel N mHat (x - t)‖ₑ ∂μ) =
              ∫⁻ _ in C j, ‖cosetAvg N f (z j) * multiplierKernel N mHat (z (π k j))‖ₑ ∂μ :=
            MeasureTheory.setLIntegral_congr_fun (hC_meas j)
              (fun t ht ↦ by rw [hconst_piece j ht])
          rw [h1, lintegral_const, Measure.restrict_apply_univ]
          dsimp only [C, B, μ, a, b]
          rw [localAddHaar_vadd_valuationBall, Int.cast_neg, Int.cast_natCast,
            eNorm_mul, mul_comm, mul_comm (b j)]
        have hint_pieces : HasSum (fun j : ℕ ↦ ∫ t in C j,
            cosetAvg N f t * multiplierKernel N mHat (x - t) ∂μ)
            (∫ t, cosetAvg N f t * multiplierKernel N mHat (x - t) ∂μ) := by
          have hmeas_g : AEStronglyMeasurable
              (fun t ↦ cosetAvg N f t * multiplierKernel N mHat (x - t)) μ := by
            have h1 : IsLocallyConstant (cosetAvg N f) := by
              rw [IsLocallyConstant.iff_eventually_eq]; intro x₀
              filter_upwards [((isOpen_valuationBall (N : ℤ)).vadd x₀).mem_nhds
                ⟨0, TauCeti.zero_mem_valuationBall _, by simp⟩] with w ⟨u, hu, hwu⟩
              dsimp only at hwu; rw [vadd_eq_add] at hwu
              refine cosetAvg_eq_of_sub_mem N f ?_; rw [← hwu]; simpa using hu
            have h2 : IsLocallyConstant (fun t ↦ multiplierKernel N mHat (x - t)) := by
              rw [IsLocallyConstant.iff_eventually_eq]; intro t₀
              filter_upwards [((isOpen_valuationBall (N : ℤ)).vadd t₀).mem_nhds
                ⟨0, TauCeti.zero_mem_valuationBall _, by simp⟩] with w ⟨u, hu, hwu⟩
              dsimp only at hwu; rw [vadd_eq_add] at hwu
              refine multiplierKernel_eq_of_sub_mem N mHat ?_
              rw [show (x - w) - (x - t₀) = -u by rw [← hwu]; abel]
              exact TauCeti.neg_mem_valuationBall hu
            exact (h1.continuous.mul h2.continuous).aestronglyMeasurable
          have hfin_g : HasFiniteIntegral
              (fun t ↦ cosetAvg N f t * multiplierKernel N mHat (x - t)) μ := by
            rw [HasFiniteIntegral, ← MeasureTheory.setLIntegral_univ,
              ← cosetReps_iUnion_eq ϖ hϖ (N : ℤ),
              MeasureTheory.lintegral_iUnion hC_meas (cosetReps_pairwiseDisjoint ϖ hϖ (N : ℤ))]
            simp_rw [hpiece_lintegral, ENNReal.tsum_mul_left]
            refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
            calc ∑' j : ℕ, a (π k j) * b j
              _ ≤ ∑' j : ℕ, a (π k j) * MeasureTheory.eLpNorm b r Measure.count :=
                  tsum_le_tsum fun j ↦ mul_le_mul_right (hb_bdd j) _
              _ = (∑' j : ℕ, a (π k j)) * MeasureTheory.eLpNorm b r Measure.count :=
                  ENNReal.tsum_mul_right
              _ = (∑' m : ℕ, a m) * MeasureTheory.eLpNorm b r Measure.count := by
                  rw [(π k).tsum_eq]
              _ < ⊤ := ENNReal.mul_lt_top (lt_of_le_of_lt ha_l1_le ha_lp_lt) hb_lr_lt
          have hint_g : MeasureTheory.Integrable
              (fun t ↦ cosetAvg N f t * multiplierKernel N mHat (x - t)) μ := ⟨hmeas_g, hfin_g⟩
          have hi := MeasureTheory.hasSum_integral_iUnion hC_meas
            (cosetReps_pairwiseDisjoint ϖ hϖ (N : ℤ)) hint_g.integrableOn
          rwa [cosetReps_iUnion_eq, MeasureTheory.setIntegral_univ] at hi
        rw [← hint_pieces.tsum_eq]
        calc ‖∑' j : ℕ, ∫ t in C j, cosetAvg N f t * multiplierKernel N mHat (x - t) ∂μ‖ₑ
          _ ≤ ∑' j : ℕ, ‖∫ t in C j, cosetAvg N f t * multiplierKernel N mHat (x - t) ∂μ‖ₑ :=
              eNorm_tsum_le_tsum_eNorm
          _ ≤ ∑' j : ℕ, ENNReal.ofReal (residueCard K ^ (-(N : ℝ))) * (a (π k j) * b j) :=
              tsum_le_tsum fun j ↦
                (MeasureTheory.eNorm_integral_le_lintegral_eNorm _).trans_eq (hpiece_lintegral j)
          _ = ENNReal.ofReal (residueCard K ^ (-(N : ℝ))) * ∑' j : ℕ, a (π k j) * b j :=
              ENNReal.tsum_mul_left
      have haes_fm : AEStronglyMeasurable (fourierMultiplierFn N mHat f) μ := by
        have hstep : fourierMultiplierFn N mHat f =
            fun x ↦ fourierMultiplierFn N mHat f (z (idx x)) := by
          ext x; rw [fourierMultiplierFn_def, fourierMultiplierFn_def]
          refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
          have hsub : (x - t) - (z (idx x) - t) ∈ B := by
            have hx := hidx x
            simp only [C, B, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hx ⊢
            rw [show (x - t) - (z (idx x) - t) = -z (idx x) + x by abel]; exact hx
          dsimp only; rw [multiplierKernel_eq_of_sub_mem N mHat hsub]
        have hlc : IsLocallyConstant (fourierMultiplierFn N mHat f) := by
          rw [IsLocallyConstant.iff_eventually_eq]; intro x₀
          filter_upwards [((isOpen_valuationBall (N : ℤ)).vadd x₀).mem_nhds
            ⟨0, TauCeti.zero_mem_valuationBall _, by simp⟩] with x ⟨u, hu, hxu⟩
          dsimp only at hxu; rw [vadd_eq_add] at hxu
          have hsub : x - x₀ ∈ B := by convert hu using 1; rw [← hxu]; abel
          have hidx_eq : idx x = idx x₀ := hidx_unique (by
            have hx₀ := hidx x₀
            simp only [C, B, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hx₀ ⊢
            rw [show -z (idx x₀) + x = (-z (idx x₀) + x₀) + (x - x₀) by abel]
            exact TauCeti.add_mem_valuationBall hx₀ hsub)
          calc fourierMultiplierFn N mHat f x
            _ = fourierMultiplierFn N mHat f (z (idx x)) := congrFun hstep x
            _ = fourierMultiplierFn N mHat f (z (idx x₀)) := by rw [hidx_eq]
            _ = fourierMultiplierFn N mHat f x₀ := (congrFun hstep x₀).symm
        exact hlc.continuous.aestronglyMeasurable
      let conv : ℕ → ℝ≥0∞ := fun k ↦ ∑' j : ℕ, a (π k j) * b j
      have hconv_bound : MeasureTheory.eLpNorm conv r Measure.count ≤
          MeasureTheory.eLpNorm a (ENNReal.ofReal p) Measure.count *
            MeasureTheory.eLpNorm b r Measure.count := by
        by_cases hr1 : 1 ≤ r
        · have hconv_swap (k : ℕ) : conv k = ∑' m : ℕ, a m * b ((π k).symm m) := by
            simpa [conv] using (π k).tsum_eq (fun m ↦ a m * b ((π k).symm m))
          have hswap_fn : conv = fun k : ℕ ↦
              MeasureTheory.eLpNorm (fun m : ℕ ↦ a m * b ((π k).symm m)) 1 Measure.count := by
            ext k
            rw [hconv_swap k, MeasureTheory.eLpNorm_one_eq_lintegral_eNorm
              Measurable.of_discrete.aestronglyMeasurable, lintegral_count]
            simp only [eNorm_eq_self]
          rw [hswap_fn]
          refine (eLpNorm_eLpNorm_count_le zero_lt_one hr1
            (fun k m : ℕ ↦ a m * b ((π k).symm m))).trans ?_
          have hcol (m : ℕ) :
              MeasureTheory.eLpNorm (fun k : ℕ ↦ a m * b ((π k).symm m)) r Measure.count =
                a m * MeasureTheory.eLpNorm b r Measure.count := by
            have hbij : Function.Bijective (fun k : ℕ ↦ (π k).symm m) := by
              have heq : (fun k : ℕ ↦ (π k).symm m) = σ m := by ext k; rfl
              rw [heq]; exact (σ m).bijective
            by_cases hr_top : r = ⊤
            · subst hr_top
              rw [MeasureTheory.eLpNorm_exponent_top Measurable.of_discrete.aestronglyMeasurable,
                MeasureTheory.eLpNorm_exponent_top Measurable.of_discrete.aestronglyMeasurable,
                MeasureTheory.eLpNormEssSup_count, MeasureTheory.eLpNormEssSup_count]
              simp only [eNorm_eq_self, ENNReal.mul_iSup]
              exact hbij.surjective.iSup_congr (fun k ↦ (π k).symm m) (fun _ ↦ rfl)
            · rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hr.ne' hr_top
                  Measurable.of_discrete.aestronglyMeasurable,
                MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hr.ne' hr_top
                  Measurable.of_discrete.aestronglyMeasurable,
                lintegral_count, lintegral_count]
              simp only [eNorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg,
                ENNReal.tsum_mul_left]
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
                mul_one_div_cancel (ENNReal.toReal_pos hr.ne' hr_top).ne', ENNReal.rpow_one]
              congr 2; exact (Equiv.ofBijective _ hbij).tsum_eq (fun i ↦ b i ^ r.toReal)
          simp_rw [hcol, MeasureTheory.eLpNorm_one_eq_lintegral_eNorm
            Measurable.of_discrete.aestronglyMeasurable, lintegral_count, eNorm_eq_self,
            ENNReal.tsum_mul_right]
          exact mul_le_mul_left ha_l1_le _
        · push Not at hr1
          have hr_top : r ≠ ⊤ := (lt_trans hr1 ENNReal.one_lt_top).ne
          have hp_eq_r : ENNReal.ofReal p = r := by
            have hmin : min r 1 = r := min_eq_left hr1.le
            dsimp only [p, p₀]; rw [hmin, ENNReal.ofReal_toReal hr_top]
          rw [hp_eq_r,
            MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hr.ne' hr_top
              Measurable.of_discrete.aestronglyMeasurable,
            MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hr.ne' hr_top
              Measurable.of_discrete.aestronglyMeasurable,
            MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hr.ne' hr_top
              Measurable.of_discrete.aestronglyMeasurable,
            lintegral_count, lintegral_count, lintegral_count]
          simp only [eNorm_eq_self]
          have hr_toReal : r.toReal = p := by
            have hmin : min r 1 = r := min_eq_left hr1.le
            dsimp only [p, p₀]; rw [hmin]
          rw [hr_toReal, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
          refine ENNReal.rpow_le_rpow ?_ (by positivity)
          have hsub_conv (k : ℕ) : (conv k) ^ p ≤ ∑' j : ℕ, (a (π k j)) ^ p * (b j) ^ p := by
            dsimp only [conv]
            rw [← ENNReal.rpow_le_rpow_iff (inv_pos.mpr hp0), ← ENNReal.rpow_mul,
              mul_inv_cancel₀ hp0.ne', ENNReal.rpow_one, tsum_eq_iSup_sum]
            refine iSup_le fun F ↦ ?_
            rw [← ENNReal.rpow_le_rpow_iff hp0, ← ENNReal.rpow_mul,
              inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
            have hfin : (∑ j ∈ F, a (π k j) * b j) ^ p ≤ ∑ j ∈ F, (a (π k j)) ^ p * (b j) ^ p := by
              induction F using Finset.induction_on with
              | empty => simp [hp0]
              | insert x s hx ih =>
                rw [Finset.sum_insert hx, Finset.sum_insert hx]
                exact (ENNReal.rpow_add_le_add_rpow _ _ hp0.le hp1).trans
                  (by rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]; exact add_le_add_right ih _)
            exact hfin.trans (sum_le_tsum F)
          calc ∑' k : ℕ, (conv k) ^ p
            _ ≤ ∑' k : ℕ, ∑' j : ℕ, (a (π k j)) ^ p * (b j) ^ p := tsum_le_tsum hsub_conv
            _ = ∑' j : ℕ, (b j) ^ p * ∑' k : ℕ, (a (σ j k)) ^ p := by
                rw [tsum_comm]
                refine tsum_congr fun j ↦ ?_
                simp_rw [mul_comm _ ((b j) ^ p), ENNReal.tsum_mul_left]; rfl
            _ = (∑' m : ℕ, a m ^ p) * (∑' j : ℕ, b j ^ p) := by
                simp_rw [(σ _).tsum_eq (fun m ↦ a m ^ p), ENNReal.tsum_mul_right, mul_comm]
      have hfm_le : MeasureTheory.eLpNorm (fourierMultiplierFn N mHat f) r μ ≤
          ENNReal.ofReal (residueCard K ^ (-(N : ℝ))) *
            ENNReal.ofReal (residueCard K ^ (-((N : ℝ) * invParam r))) *
            MeasureTheory.eLpNorm conv r Measure.count := by
        by_cases hr_top : r = ⊤
        · subst hr_top
          rw [invParam_top, mul_zero, neg_zero, Real.rpow_zero, ENNReal.ofReal_one, mul_one,
            MeasureTheory.eLpNorm_exponent_top haes_fm,
            MeasureTheory.eLpNorm_exponent_top Measurable.of_discrete.aestronglyMeasurable,
            MeasureTheory.eLpNormEssSup_count, MeasureTheory.eLpNormEssSup_eq_essSup_eNorm]
          simp only [eNorm_eq_self, ENNReal.mul_iSup]
          refine essSup_le_of_ae_le _ (Filter.Eventually.of_forall fun x ↦ ?_)
          rcases mem_iUnion.mp (by rw [cosetReps_iUnion_eq]; trivial : x ∈ ⋃ k, C k) with ⟨k, hk⟩
          exact (hpointwise k hk).trans
            (le_iSup (fun i ↦ ENNReal.ofReal (residueCard K ^ (-(N : ℝ))) * conv i) k)
        · let ρ : ℝ := r.toReal
          have hρ_pos : 0 < ρ := ENNReal.toReal_pos hr.ne' hr_top
          rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hr.ne' hr_top haes_fm,
            MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hr.ne' hr_top
              Measurable.of_discrete.aestronglyMeasurable,
            lintegral_count, ← MeasureTheory.setLIntegral_univ, ← cosetReps_iUnion_eq ϖ hϖ (N : ℤ),
            MeasureTheory.lintegral_iUnion hC_meas (cosetReps_pairwiseDisjoint ϖ hϖ (N : ℤ))]
          have hpiece (k : ℕ) : (∫⁻ x in C k, ‖fourierMultiplierFn N mHat f x‖ₑ ^ ρ ∂μ) ≤
              (ENNReal.ofReal (residueCard K ^ (-(N : ℝ))) * conv k) ^ ρ *
                ENNReal.ofReal (residueCard K ^ (-(N : ℝ))) := by
            calc ∫⁻ x in C k, ‖fourierMultiplierFn N mHat f x‖ₑ ^ ρ ∂μ
              _ ≤ ∫⁻ _ in C k, (ENNReal.ofReal (residueCard K ^ (-(N : ℝ))) * conv k) ^ ρ ∂μ :=
                  MeasureTheory.setLIntegral_mono' (hC_meas k)
                    fun x hx ↦ ENNReal.rpow_le_rpow (hpointwise k hx) hρ_pos.le
              _ = (ENNReal.ofReal (residueCard K ^ (-(N : ℝ))) * conv k) ^ ρ *
                    ENNReal.ofReal (residueCard K ^ (-(N : ℝ))) := by
                  rw [lintegral_const, Measure.restrict_apply_univ]
                  dsimp only [C, B, μ]
                  rw [localAddHaar_vadd_valuationBall, Int.cast_neg, Int.cast_natCast]
          calc (∑' k : ℕ, ∫⁻ x in C k, ‖fourierMultiplierFn N mHat f x‖ₑ ^ ρ ∂μ) ^ (1 / ρ)
            _ ≤ (∑' k : ℕ, (ENNReal.ofReal (residueCard K ^ (-(N : ℝ))) * conv k) ^ ρ *
                  ENNReal.ofReal (residueCard K ^ (-(N : ℝ)))) ^ (1 / ρ) :=
                ENNReal.rpow_le_rpow (tsum_le_tsum hpiece) (by positivity)
            _ = ENNReal.ofReal (residueCard K ^ (-(N : ℝ))) *
                  ENNReal.ofReal (residueCard K ^ (-((N : ℝ) * invParam r))) *
                  (∑' k : ℕ, (conv k) ^ ρ) ^ (1 / ρ) := by
                simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hρ_pos.le]
                simp_rw [mul_right_comm _ ((conv _) ^ ρ)]
                rw [ENNReal.tsum_mul_left,
                  ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                  ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
                  mul_one_div_cancel hρ_pos.ne', ENNReal.rpow_one,
                  ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (residueCard_pos K) _),
                  ← Real.rpow_mul (residueCard_pos K).le]
                congr 2; dsimp only [ρ]; rw [invParam_def, ENNReal.toReal_inv]; congr 2; ring
      have hfactor_le :
          ENNReal.ofReal (residueCard K ^ (-(N : ℝ))) *
            ENNReal.ofReal (residueCard K ^ ((N : ℝ) / 2) *
              (residueCard K ^ (N : ℝ) * S_geom) ^ ((2 - p) / (2 * p))) ≤
            ENNReal.ofReal c := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (residueCard_pos K).le _)]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [c]; rw [mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg
          (Real.rpow_nonneg (residueCard_pos K).le _)
          (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (residueCard_pos K).le _) hS_pos.le) _))
        exact Real.rpow_le_rpow_of_exponent_le (one_lt_residueCard K).le
          (by nlinarith [one_le_one_div hp0 hp1])
      exact calc MeasureTheory.eLpNorm (fourierMultiplierFn N mHat f) r μ
        _ ≤ ENNReal.ofReal (residueCard K ^ (-(N : ℝ))) *
              ENNReal.ofReal (residueCard K ^ (-((N : ℝ) * invParam r))) *
              MeasureTheory.eLpNorm conv r Measure.count := hfm_le
        _ ≤ ENNReal.ofReal (residueCard K ^ (-(N : ℝ))) *
              ENNReal.ofReal (residueCard K ^ (-((N : ℝ) * invParam r))) *
              (MeasureTheory.eLpNorm a (ENNReal.ofReal p) Measure.count *
                MeasureTheory.eLpNorm b r Measure.count) :=
            mul_le_mul_right hconv_bound _
        _ ≤ ENNReal.ofReal (residueCard K ^ (-(N : ℝ))) *
              ENNReal.ofReal (residueCard K ^ (-((N : ℝ) * invParam r))) *
              (ENNReal.ofReal (residueCard K ^ ((N : ℝ) / 2) *
                (residueCard K ^ (N : ℝ) * S_geom) ^ ((2 - p) / (2 * p))) *
                sobolevH2ENorm s mHat *
                (ENNReal.ofReal (residueCard K ^ ((N : ℝ) * invParam r)) *
                  MeasureTheory.eLpNorm f r μ)) :=
            mul_le_mul_right (mul_le_mul' ha_lp (le_of_eq hb_lr)) _
        _ = (ENNReal.ofReal (residueCard K ^ (-((N : ℝ) * invParam r))) *
              ENNReal.ofReal (residueCard K ^ ((N : ℝ) * invParam r))) *
              (ENNReal.ofReal (residueCard K ^ (-(N : ℝ))) *
                ENNReal.ofReal (residueCard K ^ ((N : ℝ) / 2) *
                  (residueCard K ^ (N : ℝ) * S_geom) ^ ((2 - p) / (2 * p)))) *
              sobolevH2ENorm s mHat * MeasureTheory.eLpNorm f r μ := by ring
        _ = ENNReal.ofReal (residueCard K ^ (-(N : ℝ))) *
              ENNReal.ofReal (residueCard K ^ ((N : ℝ) / 2) *
                (residueCard K ^ (N : ℝ) * S_geom) ^ ((2 - p) / (2 * p))) *
              sobolevH2ENorm s mHat * MeasureTheory.eLpNorm f r μ := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (residueCard_pos K).le _),
              ← Real.rpow_add (residueCard_pos K), neg_add_cancel, Real.rpow_zero,
              ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal c * sobolevH2ENorm s mHat * MeasureTheory.eLpNorm f r μ :=
            mul_le_mul_left (mul_le_mul_left hfactor_le _) _

end BandLimitedMultiplier

end Papers.arxiv_2111_10741
