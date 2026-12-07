module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Mateljević, N. Mutavdžić, "The Boundary
   Schwarz lemma for harmonic and pluriharmonic mappings and some generalisations",
   arXiv:2111.02384, https://arxiv.org/abs/2111.02384. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02384.SphericalMeasure
public import TauCeti.Analysis.PDE.PoissonIntegral.Ball
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.InnerProductSpace.Harmonic.Dilation
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.PDE.GreenFunction.BoundaryConcentration
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Poisson Integral Representations for Bounded Harmonic Functions (`arxiv-2111.02384`)

This module proves the weak `L²` compactness extraction on the unit sphere, the Poisson integral
representation of bounded harmonic functions on the unit ball of `ℝⁿ`, the mean-value identity at
the origin against `uniformSphereMeasure`, and the boundary convergence of the extremal Poisson
integral of a closed spherical cap (`SchNM_MM_Malay.tex:694-698` and Section 4) from
M. Mateljević and N. Mutavdžić, *"The Boundary Schwarz lemma for harmonic and pluriharmonic
mappings and some generalisations"* (`arXiv:2111.02384v5`).

All results are proved under standard Lean axioms without additional axioms.

## Main declarations

* `Papers.«arxiv-2111.02384».exists_weak_L2_subseq_on_sphere`: weak `L²(S^{n-1})` sequential
  compactness for uniformly bounded sequences of measurable functions on the unit sphere.
* `Papers.«arxiv-2111.02384».exists_ballPoissonIntegral_eq_of_harmonicOnNhd`: Poisson integral
  representation `u = P[g]` on `ball 0 1` for bounded harmonic functions (`|g| ≤ M`).
* `Papers.«arxiv-2111.02384».ballPoissonIntegral_zero_eq_integral_uniformSphereMeasure`:
  evaluation of `P[g](0)` as the integral of `g` with respect to `uniformSphereMeasure`.
* `Papers.«arxiv-2111.02384».tendsto_ballPoissonIntegral_closedSphericalCap`,
  `Papers.«arxiv-2111.02384».tendsto_ballPoissonIntegral_extremal_closedSphericalCap`: interior
  approach to `1` at the cap pole for `P[χ_S]` and `2 * P[χ_S] - 1`.

## Source correspondence

* `SchNM_MM_Malay.tex:694-698`: Poisson integral representation `u = P[f]` for `u ∈ L^∞(Bⁿ)`
  harmonic.
* `SchNM_MM_Malay.tex:960-981`: spherical cap extremal profile `2 * P[χ_S] - 1` and its boundary
  behavior.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_02384

open Filter InnerProductSpace MeasureTheory Metric Set Real
open scoped ENNReal RealInnerProductSpace Topology

/-! ### 1. Weak `L²` Compactness and Bounded Harmonic Poisson Representation -/

section PoissonRepresentation

private lemma isFiniteMeasure_toSphere {n : ℕ} (hn : 1 ≤ n) :
    IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
  ⟨by rw [toSphere_univ_eq_ofReal_roundSphereVolume hn]; exact ENNReal.ofReal_lt_top⟩

private lemma measure_gt_eq_zero_of_weak_lim {n : ℕ} (hn : 1 ≤ n)
    {g : ℕ → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {φ : ℕ → ℕ} {g_raw : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} {M : ℝ}
    (hg_int : ∀ k, Integrable (g k) (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hg_bd : ∀ k y, g k y ≤ M) (hg_raw_meas : Measurable g_raw)
    (hg_raw_int : Integrable g_raw (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (hlim : ∀ (h : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ),
      MemLp h 2 (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere →
        Tendsto (fun k ↦ ∫ y, h y * g (φ k) y ∂volume.toSphere) atTop
          (𝓝 (∫ y, h y * g_raw y ∂volume.toSphere))) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere {y | M < g_raw y} = 0 := by
  let μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  have : IsFiniteMeasure μ := isFiniteMeasure_toSphere hn
  let s : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := {y | M < g_raw y}
  have hs : MeasurableSet s := measurableSet_lt measurable_const hg_raw_meas
  let h : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := s.indicator (fun _ ↦ 1)
  have hh_mem : MemLp h 2 μ :=
    MemLp.of_bound ((measurable_const.indicator hs).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun y ↦ by by_cases hy : y ∈ s <;> simp [h, hy])
  have hconv := hlim h hh_mem
  have h_eq_k : ∀ k, ∫ y, h y * g (φ k) y ∂μ = ∫ y in s, g (φ k) y ∂μ := fun k ↦ by
    have heq : (fun y ↦ h y * g (φ k) y) = s.indicator (g (φ k)) := by
      ext y; by_cases hy : y ∈ s <;> simp [h, hy]
    rw [heq, integral_indicator hs]
  have h_eq_raw : ∫ y, h y * g_raw y ∂μ = ∫ y in s, g_raw y ∂μ := by
    have heq : (fun y ↦ h y * g_raw y) = s.indicator g_raw := by
      ext y; by_cases hy : y ∈ s <;> simp [h, hy]
    rw [heq, integral_indicator hs]
  have hbound : ∀ k, ∫ y, h y * g (φ k) y ∂μ ≤ ∫ y in s, M ∂μ := fun k ↦ by
    rw [h_eq_k k]
    exact setIntegral_mono_on (hg_int (φ k)).integrableOn integrableOn_const hs
      fun y _ ↦ hg_bd (φ k) y
  have hlim_le : ∫ y in s, g_raw y ∂μ ≤ ∫ y in s, M ∂μ := by
    rw [← h_eq_raw]
    exact le_of_tendsto hconv (Filter.Eventually.of_forall hbound)
  have hsub_le : ∫ y in s, (g_raw y - M) ∂μ ≤ 0 := by
    rw [integral_sub hg_raw_int.integrableOn integrableOn_const]
    linarith
  by_contra hne
  have hpos_meas : 0 < μ s := pos_iff_ne_zero.mpr hne
  have hsupp : Function.support (fun y ↦ g_raw y - M) ∩ s = s :=
    inter_eq_right.mpr fun y hy ↦ sub_ne_zero.mpr (ne_of_gt hy)
  have hnonneg : 0 ≤ᵐ[μ.restrict s] fun y ↦ g_raw y - M := by
    filter_upwards [ae_restrict_mem hs] with y hy
    exact sub_nonneg.mpr (le_of_lt hy)
  have hint_sub : IntegrableOn (fun y ↦ g_raw y - M) s μ :=
    hg_raw_int.integrableOn.sub integrableOn_const
  have hpos_int : 0 < ∫ y in s, (g_raw y - M) ∂μ :=
    (setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint_sub).mpr (by rwa [hsupp])
  linarith

/-- Weak `L²` sequential compactness on the unit sphere `S^{n-1} ⊂ ℝⁿ` (`1 ≤ n`): any sequence of
measurable functions uniformly bounded by `M` admits a subsequence converging weakly in `L²` to a
measurable function bounded everywhere by `M`. -/
theorem exists_weak_L2_subseq_on_sphere {n : ℕ} (hn : 1 ≤ n) {M : ℝ} (hM : 0 ≤ M)
    {g : ℕ → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hg_meas : ∀ k, Measurable (g k)) (hg_bd : ∀ k y, |g k y| ≤ M) :
    ∃ (g₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧ Measurable g₀ ∧ (∀ y, |g₀ y| ≤ M) ∧
        ∀ (h : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ),
          MemLp h 2 volume.toSphere →
            Tendsto (fun k ↦ ∫ y, h y * g (φ k) y ∂volume.toSphere) atTop
              (𝓝 (∫ y, h y * g₀ y ∂volume.toSphere)) := by
  let μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  have : IsFiniteMeasure μ := isFiniteMeasure_toSphere hn
  have hg_memLp : ∀ k, MemLp (g k) 2 μ := fun k ↦
    MemLp.of_bound (hg_meas k).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun y ↦ by simpa only [Real.norm_eq_abs] using hg_bd k y)
  let u : ℕ → Lp ℝ 2 μ := fun k ↦ (hg_memLp k).toLp (g k)
  let R : ℝ := M * (μ.real Set.univ) ^ (1 / (2 : ℝ))
  have hu_ball : ∀ k, u k ∈ closedBall (0 : Lp ℝ 2 μ) R := fun k ↦ by
    rw [mem_closedBall_zero_iff]
    dsimp only [u]
    rw [MeasureTheory.Lp.norm_toLp]
    have hel : eLpNorm (g k) 2 μ ≤ μ Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal M :=
      eLpNorm_le_of_ae_bound (hg_meas k).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ by simpa only [Real.norm_eq_abs] using hg_bd k y)
    have hne_top : μ Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal M ≠ ⊤ :=
      ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ Set.univ))
        ENNReal.ofReal_ne_top
    have hle := ENNReal.toReal_mono hne_top hel
    have hto : (2 : ℝ≥0∞).toReal⁻¹ = 1 / (2 : ℝ) := by norm_num
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hM, hto, mul_comm] at hle
    exact hle
  have hsurj : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ 2 μ)) :=
    MeasureTheory.Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (E := ℝ) (p := 2) (μ := μ)
      (by norm_num) (by norm_num)
  have hcomp : IsCompact (toWeakSpace ℝ (Lp ℝ 2 μ) '' closedBall 0 R) :=
    TauCeti.isCompact_toWeakSpace_closedBall hsurj 0 R
  have hseq : IsSeqCompact (toWeakSpace ℝ (Lp ℝ 2 μ) '' closedBall 0 R) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact hcomp
  obtain ⟨w₀, hw₀, φ, hφ_mono, hφ_tend⟩ := hseq fun k ↦ Set.mem_image_of_mem _ (hu_ball k)
  obtain ⟨f₀, _, rfl⟩ := hw₀
  have hweak := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hφ_tend
  have hlim_f₀ : ∀ (h : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ), MemLp h 2 μ →
      Tendsto (fun k ↦ ∫ y, h y * g (φ k) y ∂μ) atTop (𝓝 (∫ y, h y * f₀ y ∂μ)) := by
    intro h hh
    have hl := hweak (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) (hh.toLp h))
    have h_lhs : ∀ k,
        InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) (hh.toLp h) (u (φ k)) =
          ∫ y, h y * g (φ k) y ∂μ := fun k ↦ by
      rw [InnerProductSpace.toDual_apply_apply, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hh.coeFn_toLp, (hg_memLp (φ k)).coeFn_toLp] with y hyh hyg
      rw [RCLike.inner_apply, RCLike.conj_to_real, hyh, hyg, mul_comm]
    have h_rhs :
        InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) (hh.toLp h) f₀ = ∫ y, h y * f₀ y ∂μ := by
      rw [InnerProductSpace.toDual_apply_apply, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hh.coeFn_toLp] with y hyh
      rw [RCLike.inner_apply, RCLike.conj_to_real, hyh, mul_comm]
    simpa only [h_lhs, h_rhs] using hl
  let g_raw : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    (Lp.aestronglyMeasurable f₀).mk f₀
  have hg_raw_meas : Measurable g_raw :=
    (Lp.aestronglyMeasurable f₀).stronglyMeasurable_mk.measurable
  have hg_raw_ae : f₀ =ᵐ[μ] g_raw := (Lp.aestronglyMeasurable f₀).ae_eq_mk
  have hg_int : ∀ k, Integrable (g k) μ := fun k ↦ (hg_memLp k).integrable one_le_two
  have hg_raw_int : Integrable g_raw μ := ((Lp.memLp f₀).integrable one_le_two).congr hg_raw_ae
  have hlim_raw : ∀ (h : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ), MemLp h 2 μ →
      Tendsto (fun k ↦ ∫ y, h y * g (φ k) y ∂μ) atTop (𝓝 (∫ y, h y * g_raw y ∂μ)) := by
    intro h hh
    have heq : ∫ y, h y * f₀ y ∂μ = ∫ y, h y * g_raw y ∂μ :=
      integral_congr_ae (Filter.EventuallyEq.mul Filter.EventuallyEq.rfl hg_raw_ae)
    simpa only [heq] using hlim_f₀ h hh
  have hs_null : μ {y | M < g_raw y} = 0 :=
    measure_gt_eq_zero_of_weak_lim hn hg_int (fun k y ↦ (abs_le.mp (hg_bd k y)).2)
      hg_raw_meas hg_raw_int hlim_raw
  have ht_null : μ {y | g_raw y < -M} = 0 := by
    have hset : {y | g_raw y < -M} = {y | M < (-g_raw) y} := by
      ext y; simp [lt_neg]
    rw [hset]
    refine measure_gt_eq_zero_of_weak_lim hn (φ := φ) (fun k ↦ (hg_int k).neg)
      (fun k y ↦ neg_le.mpr (abs_le.mp (hg_bd k y)).1) hg_raw_meas.neg hg_raw_int.neg ?_
    intro h hh
    have h_lhs : (fun k ↦ ∫ y, h y * (-g (φ k)) y ∂μ) = fun k ↦ -(∫ y, h y * g (φ k) y ∂μ) := by
      ext k; simp only [Pi.neg_apply, mul_neg, integral_neg]
    have h_rhs : ∫ y, h y * (-g_raw) y ∂μ = -(∫ y, h y * g_raw y ∂μ) := by
      simp only [Pi.neg_apply, mul_neg, integral_neg]
    rw [h_lhs, h_rhs]
    exact (hlim_raw h hh).neg
  let g₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun y ↦ max (-M) (min M (g_raw y))
  have hg₀_meas : Measurable g₀ := measurable_const.max (measurable_const.min hg_raw_meas)
  have hg₀_bd : ∀ y, |g₀ y| ≤ M := fun y ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hg₀_ae : g₀ =ᵐ[μ] g_raw := by
    have hle : ∀ᵐ y ∂μ, g_raw y ≤ M := ae_iff.mpr (by simpa only [not_le] using hs_null)
    have hge : ∀ᵐ y ∂μ, -M ≤ g_raw y := ae_iff.mpr (by simpa only [not_le] using ht_null)
    filter_upwards [hle, hge] with y hy1 hy2
    dsimp only [g₀]
    rw [min_eq_right hy1, max_eq_right hy2]
  refine ⟨g₀, φ, hφ_mono, hg₀_meas, hg₀_bd, fun h hh ↦ ?_⟩
  have heq : ∫ y, h y * g_raw y ∂μ = ∫ y, h y * g₀ y ∂μ :=
    integral_congr_ae (Filter.EventuallyEq.mul Filter.EventuallyEq.rfl hg₀_ae.symm)
  simpa only [heq] using hlim_raw h hh

/-- Poisson integral representation of bounded harmonic functions on the unit ball
(`SchNM_MM_Malay.tex:694-698`): if `u` is harmonic on `ball 0 1 ⊂ ℝⁿ` (`1 ≤ n`) and `|u| ≤ M` on
`ball 0 1`, then there exists a measurable function `g : S^{n-1} → ℝ` with `|g| ≤ M` everywhere
such that `u = TauCeti.ballPoissonIntegral g` on `ball 0 1`. -/
theorem exists_ballPoissonIntegral_eq_of_harmonicOnNhd {n : ℕ} (hn : 1 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : HarmonicOnNhd u (ball 0 1))
    {M : ℝ} (hu_bd : ∀ x ∈ ball 0 1, |u x| ≤ M) :
    ∃ g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
      Measurable g ∧ (∀ y, |g y| ≤ M) ∧ EqOn u (TauCeti.ballPoissonIntegral g) (ball 0 1) := by
  have hM : 0 ≤ M := (abs_nonneg (u 0)).trans (hu_bd 0 (mem_ball_self zero_lt_one))
  let r : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hr_pos : ∀ k, 0 < r k := fun k ↦ by
    dsimp only [r]
    have h2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    linarith
  have hr_lt : ∀ k, r k < 1 := fun k ↦ by
    dsimp only [r]
    have hpos : 0 < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  let g : ℕ → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    fun k y ↦ u (r k • (y : EuclideanSpace ℝ (Fin n)))
  have hsmul_mem : ∀ k, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      r k • x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := fun k x hx ↦ by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hr_pos k).le]
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    nlinarith [hr_pos k, hr_lt k]
  have hg_meas : ∀ k, Measurable (g k) := fun k ↦ by
    have hcont : Continuous (g k) :=
      hu.continuousOn.comp_continuous ((continuous_const_smul (r k)).comp continuous_subtype_val)
        fun y ↦ hsmul_mem k y (sphere_subset_closedBall y.2)
    exact hcont.measurable
  have hg_bd : ∀ k y, |g k y| ≤ M := fun k y ↦
    hu_bd _ (hsmul_mem k y (sphere_subset_closedBall y.2))
  have hu_rep : ∀ k, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      u (r k • x) = TauCeti.ballPoissonIntegral (g k) x := fun k ↦ by
    have hc : ContinuousOn (fun x ↦ u (r k • x)) (closedBall 0 1) :=
      hu.continuousOn.comp (continuous_const_smul (r k)).continuousOn
        fun x hx ↦ hsmul_mem k x hx
    have hsub : ball (0 : EuclideanSpace ℝ (Fin n)) (r k) ⊆ ball 0 1 :=
      ball_subset_ball (hr_lt k).le
    have hharm_r : HarmonicOnNhd u (ball 0 (r k)) := fun x hx ↦ hu x (hsub hx)
    have hpre : (fun y : EuclideanSpace ℝ (Fin n) ↦ r k • y) ⁻¹' ball 0 (r k) = ball 0 1 := by
      ext y
      simp only [mem_preimage, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hr_pos k).le]
      exact mul_lt_iff_lt_one_right (hr_pos k)
    have hharm : HarmonicOnNhd (fun x ↦ u (r k • x)) (ball 0 1) := by
      rw [← hpre]
      exact (TauCeti.harmonicOnNhd_comp_smul_right_iff (r k) (hr_pos k).ne').mpr hharm_r
    exact TauCeti.eqOn_ballPoissonIntegral_of_harmonicOnNhd (by omega) hc hharm
  obtain ⟨g₀, φ, hφ_mono, hg₀_meas, hg₀_bd, hlim⟩ :=
    exists_weak_L2_subseq_on_sphere hn hM hg_meas hg_bd
  refine ⟨g₀, hg₀_meas, hg₀_bd, fun x hx ↦ ?_⟩
  let h : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun y ↦ TauCeti.ballPoissonKernel n x y
  have hh_mem : MemLp h 2 volume.toSphere :=
    (TauCeti.continuous_ballPoissonKernel_on_sphere x).memLp_of_hasCompactSupport
      (.of_compactSpace h)
  have hlim_P :
      Tendsto (fun k ↦ TauCeti.ballPoissonIntegral (g (φ k)) x) atTop
        (𝓝 (TauCeti.ballPoissonIntegral g₀ x)) := by
    simpa only [TauCeti.ballPoissonIntegral_def] using hlim h hh_mem
  have hr_lim : Tendsto r atTop (𝓝 1) := by
    have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun k ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  have hlim_u : Tendsto (fun k ↦ u (r (φ k) • x)) atTop (𝓝 (u x)) := by
    have hcont_at : ContinuousAt u x := hu.continuousOn.continuousAt (isOpen_ball.mem_nhds hx)
    have harg : Tendsto (fun k ↦ r (φ k) • x) atTop (𝓝 x) := by
      simpa only [Function.comp_apply, one_smul] using
        (hr_lim.comp hφ_mono.tendsto_atTop).smul_const x
    exact hcont_at.tendsto.comp harg
  have heq_seq : (fun k ↦ TauCeti.ballPoissonIntegral (g (φ k)) x) = fun k ↦ u (r (φ k) • x) :=
    funext fun k ↦ (hu_rep (φ k) x hx).symm
  rw [heq_seq] at hlim_P
  exact tendsto_nhds_unique hlim_u hlim_P

/-- Evaluation of the Poisson integral at the origin as the uniform sphere probability integral
(`1 ≤ n`). -/
theorem ballPoissonIntegral_zero_eq_integral_uniformSphereMeasure {n : ℕ} (hn : 1 ≤ n)
    (g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    TauCeti.ballPoissonIntegral g 0 =
      ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        g y ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  have hker : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      TauCeti.ballPoissonKernel n 0 (y : EuclideanSpace ℝ (Fin n)) =
        (TauCeti.roundSphereVolume (n - 1))⁻¹ := fun y ↦ by
    rw [ballPoissonKernel_eq_div_roundSphereVolume hn]
    simp [norm_eq_of_mem_sphere y]
  rw [TauCeti.ballPoissonIntegral_def]
  simp_rw [hker]
  rw [integral_const_mul, integral_toSphere_eq_roundSphereVolume_mul_uniformSphereMeasure hn g]
  have hpos : TauCeti.roundSphereVolume (n - 1) ≠ 0 := (TauCeti.roundSphereVolume_pos (n - 1)).ne'
  rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]

end PoissonRepresentation

/-! ### 2. Boundary Convergence for Spherical Cap Extremals -/

section CapBoundary

private lemma closedSphericalCap_compl_subset_dist_ge {n : ℕ} {α : ℝ}
    (hα : α ∈ Ioo 0 Real.pi) {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    (Metric.closedSphericalCap v (Real.cos α))ᶜ ⊆
      {y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        2 * Real.sin (α / 2) ≤ dist (y : EuclideanSpace ℝ (Fin n)) v} := by
  intro y hy
  rw [mem_compl_iff, Metric.mem_closedSphericalCap, not_le] at hy
  rw [mem_ofPred_eq, dist_eq_norm]
  have hy_norm : ‖(y : EuclideanSpace ℝ (Fin n))‖ = 1 := norm_eq_of_mem_sphere y
  have hsq : ‖(y : EuclideanSpace ℝ (Fin n)) - v‖ ^ 2 =
      2 * (1 - inner ℝ (y : EuclideanSpace ℝ (Fin n)) v) := by
    rw [norm_sub_sq_real, hy_norm, hv]
    ring
  have hcos : 1 - Real.cos α = 2 * Real.sin (α / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (α / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h2
    have h1 := Real.sin_sq_add_cos_sq (α / 2)
    linarith
  have hsin_nn : 0 ≤ 2 * Real.sin (α / 2) := by
    have hsin : 0 < Real.sin (α / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2, Real.pi_pos])
    linarith
  have hsq_le : (2 * Real.sin (α / 2)) ^ 2 ≤ ‖(y : EuclideanSpace ℝ (Fin n)) - v‖ ^ 2 := by
    rw [hsq]
    nlinarith [hcos, hy]
  exact (sq_le_sq₀ hsin_nn (norm_nonneg _)).mp hsq_le

/-- As `x` approaches a unit vector `v` from inside `ball 0 1`, the Poisson integral of the
indicator of the closed spherical cap centered at `v` converges to `1` (`2 ≤ n`, `c ∈ (0, 1)`). -/
theorem tendsto_ballPoissonIntegral_closedSphericalCap {n : ℕ} (hn : 2 ≤ n)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    Tendsto
      (TauCeti.ballPoissonIntegral
        ((Metric.closedSphericalCap v (Real.cos (realSphericalCapAngle n c))).indicator
          fun _ ↦ (1 : ℝ)))
      (𝓝[ball 0 1] v) (𝓝 1) := by
  let α := realSphericalCapAngle n c
  let S : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    Metric.closedSphericalCap v (Real.cos α)
  let χ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := S.indicator fun _ ↦ 1
  have hα : α ∈ Ioo 0 Real.pi := realSphericalCapAngle_mem_Ioo hn hc
  let δ : ℝ := 2 * Real.sin (α / 2)
  have hδ : 0 < δ := by
    have hsin : 0 < Real.sin (α / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2, Real.pi_pos])
    linarith
  have : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
    isFiniteMeasure_toSphere (by omega)
  have hS_meas : MeasurableSet S :=
    (Metric.isClosed_closedSphericalCap v (Real.cos α)).measurableSet
  have hχ_int : Integrable χ volume.toSphere := (integrable_const (1 : ℝ)).indicator hS_meas
  let T : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    {y | δ ≤ dist (y : EuclideanSpace ℝ (Fin n)) v}
  have hsub : Sᶜ ⊆ T := closedSphericalCap_compl_subset_dist_ge hα hv
  have h_one_sub : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      1 - TauCeti.ballPoissonIntegral χ x =
        ∫ y in Sᶜ, TauCeti.ballPoissonKernel n x y ∂volume.toSphere := fun x hx ↦ by
    have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    have hsub_c := TauCeti.ballPoissonIntegral_sub_const (by omega : n ≠ 0) hχ_int hx1 1
    have hind : (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          TauCeti.ballPoissonKernel n x y * (χ y - 1)) =
        fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          -(Sᶜ.indicator (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            TauCeti.ballPoissonKernel n x y) y) := by
      ext y
      by_cases hy : y ∈ S <;> simp [χ, hy]
    have h1 : 1 - TauCeti.ballPoissonIntegral χ x = -(TauCeti.ballPoissonIntegral χ x - 1) := by
      ring
    rw [h1, hsub_c, hind, integral_neg, integral_indicator hS_meas.compl, neg_neg]
  have h_le : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      0 ≤ 1 - TauCeti.ballPoissonIntegral χ x ∧
        1 - TauCeti.ballPoissonIntegral χ x ≤
          ∫ y in T, TauCeti.ballPoissonKernel n x y ∂volume.toSphere := fun x hx ↦ by
    have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    rw [h_one_sub x hx]
    refine ⟨setIntegral_nonneg hS_meas.compl fun y _ ↦
        (TauCeti.ballPoissonKernel_pos_on_sphere x hx1 y).le, ?_⟩
    exact setIntegral_mono_set (TauCeti.integrableOn_ballPoissonKernel x T)
      (Filter.Eventually.of_forall fun y ↦ (TauCeti.ballPoissonKernel_pos_on_sphere x hx1 y).le)
      (Filter.Eventually.of_forall hsub)
  have h_away := TauCeti.tendsto_setIntegral_ballPoissonKernel_away (n := n) hv hδ
  have h_zero : Tendsto (fun x ↦ 1 - TauCeti.ballPoissonIntegral χ x) (𝓝[ball 0 1] v) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_away
      (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ (h_le x hx).1)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ (h_le x hx).2)
  have h_eq : TauCeti.ballPoissonIntegral χ = fun x ↦ 1 - (1 - TauCeti.ballPoissonIntegral χ x) :=
    funext fun x ↦ by ring
  rw [show (TauCeti.ballPoissonIntegral
      ((Metric.closedSphericalCap v (Real.cos (realSphericalCapAngle n c))).indicator
        fun _ ↦ (1 : ℝ))) = TauCeti.ballPoissonIntegral χ from rfl, h_eq]
  simpa only [sub_zero] using tendsto_const_nhds.sub h_zero

/-- As `x` approaches the cap pole `v` from inside `ball 0 1`, the extremal harmonic profile
`2 * P[χ_S](x) - 1` converges to `1` (`2 ≤ n`, `c ∈ (0, 1)`). -/
theorem tendsto_ballPoissonIntegral_extremal_closedSphericalCap {n : ℕ} (hn : 2 ≤ n)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    Tendsto
      (fun x ↦ 2 * TauCeti.ballPoissonIntegral
        ((Metric.closedSphericalCap v (Real.cos (realSphericalCapAngle n c))).indicator
          fun _ ↦ (1 : ℝ)) x - 1)
      (𝓝[ball 0 1] v) (𝓝 1) := by
  have h := ((tendsto_ballPoissonIntegral_closedSphericalCap hn hc hv).const_mul 2).sub_const 1
  rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num] at h
  exact h

end CapBoundary

end Papers.arxiv_2111_02384
end
