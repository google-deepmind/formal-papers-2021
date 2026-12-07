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

public import Papers.arxiv_2111_02384.Defs
public import PaperLib.Geometry.Sphere.Cap
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Geometry.Sphere.CapMeasure
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Symmetric
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Spherical Integration, Cap Measure Identities, and Kernel Representations (`arxiv-2111.02384`)

This module formalizes the spherical measure computations, Proposition 4.1, spherical cap angle
identities, extremal Poisson integral representations, and hyperbolic Poisson kernel mass-one
identity from Section 4 of M. Mateljević and N. Mutavdžić, *"The Boundary Schwarz lemma for
harmonic and pluriharmonic mappings and some generalisations"* (`arXiv:2111.02384v5`).

## Main declarations

* `Papers.«arxiv-2111.02384».toSphere_univ_eq_ofReal_roundSphereVolume`,
  `Papers.«arxiv-2111.02384».integral_toSphere_eq_roundSphereVolume_mul_uniformSphereMeasure`,
  `Papers.«arxiv-2111.02384».inv_beta_one_half_half_sub_one_eq_sphereSurfaceConstant`,
  `Papers.«arxiv-2111.02384».ballPoissonKernel_eq_div_roundSphereVolume`: sphere surface-area
  normalizations and kernel formulas.
* `Papers.«arxiv-2111.02384».integral_uniformSphereMeasure_inner`,
  `Papers.«arxiv-2111.02384».integral_toSphere_inner`,
  `Papers.«arxiv-2111.02384».integral_sin_pow_zero_pi`: Proposition 4.1 (`\label{MMThmSphere}`)
  for bounded measurable radial functions on `S^{n-1}` and the normalized sine-power integral.
* `Papers.«arxiv-2111.02384».uniformSphereMeasure_closedSphericalCap_cos_angle`,
  `Papers.«arxiv-2111.02384».uniformSphereMeasure_openSphericalCap_cos_angle`,
  `Papers.«arxiv-2111.02384».integral_sin_pow_zero_capAngle`,
  `Papers.«arxiv-2111.02384».integral_sin_pow_pi_sub_capAngle`,
  `Papers.«arxiv-2111.02384».toSphere_closedSphericalCap_cos_angle`: exact cap measure identities
  for `realSphericalCapAngle n c`.
* `Papers.«arxiv-2111.02384».harmonicExtremalUpper_eq_ballPoissonIntegral`,
  `Papers.«arxiv-2111.02384».harmonicExtremalLower_eq_ballPoissonIntegral`,
  `Papers.«arxiv-2111.02384».hyperbolicExtremalUpper_eq_hyperbolicPoissonIntegral`,
  `Papers.«arxiv-2111.02384».hyperbolicExtremalLower_eq_hyperbolicPoissonIntegral`: Burgeth extremal
  profile representations (`\label{extremal}`, `\label{ext1}`).
* `Papers.«arxiv-2111.02384».integral_ballPoissonKernel_radial`,
  `Papers.«arxiv-2111.02384».integral_hyperbolicPoissonKernel_radial`,
  `Papers.«arxiv-2111.02384».integral_hyperbolicPoissonKernel`,
  and the `hyperbolicPoissonIntegral` operator API (`\label{kernel}`).

## Source correspondence

* `SchNM_MM_Malay.tex:939-954`, `L947-949` (`\label{kernel}`): hyperbolic Poisson kernel mass-one
  identity and operator properties.
* `SchNM_MM_Malay.tex:960-981`, `L969-972` (Proposition 4.1, `\label{MMThmSphere}`),
  `L960-963` (`\label{extremal}`), `L978-980` (`\label{ext1}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2111_02384

open InnerProductSpace MeasureTheory Metric ProbabilityTheory Set Real
open scoped ENNReal RealInnerProductSpace

/-! ### 1. Sphere Volume Normalization Bridges -/

section Normalization

private lemma finrank_euclideanFin (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
  simp

private lemma nontrivial_euclideanFin {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)

/-- For `1 ≤ n`, Mathlib's `volume.toSphere` assigns the unit sphere `S^{n-1} ⊂ ℝⁿ` total
measure `ENNReal.ofReal (TauCeti.roundSphereVolume (n - 1))`. -/
theorem toSphere_univ_eq_ofReal_roundSphereVolume {n : ℕ} (hn : 1 ≤ n) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ =
      ENNReal.ofReal (TauCeti.roundSphereVolume (n - 1)) := by
  rw [TauCeti.toSphere_volume_apply_univ, TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma,
    finrank_euclideanFin, Nat.cast_sub hn, Nat.cast_one]
  congr 2
  · ring
  · ring

/-- For `1 ≤ n`, `volume.toSphere.real Set.univ = TauCeti.roundSphereVolume (n - 1)`. -/
theorem toSphere_real_univ_eq_roundSphereVolume {n : ℕ} (hn : 1 ≤ n) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ =
      TauCeti.roundSphereVolume (n - 1) := by
  rw [Measure.real, toSphere_univ_eq_ofReal_roundSphereVolume hn,
    ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos (n - 1)).le]

private lemma toSphere_eq_ofReal_roundSphereVolume_smul_uniformSphereMeasure {n : ℕ}
    (hn : 1 ≤ n) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ENNReal.ofReal (TauCeti.roundSphereVolume (n - 1)) •
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  have hdef := TauCeti.Probability.uniformSphereMeasure_def (E := EuclideanSpace ℝ (Fin n))
  have huniv : (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ =
      ENNReal.ofReal (TauCeti.roundSphereVolume (n - 1)) :=
    toSphere_univ_eq_ofReal_roundSphereVolume hn
  have hpos : 0 < TauCeti.roundSphereVolume (n - 1) := TauCeti.roundSphereVolume_pos (n - 1)
  rw [hdef, huniv, smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hpos).ne'
    ENNReal.ofReal_ne_top, one_smul]

/-- Surface integral on `S^{n-1}` vs uniform probability integral (`1 ≤ n`). -/
theorem integral_toSphere_eq_roundSphereVolume_mul_uniformSphereMeasure {n : ℕ} (hn : 1 ≤ n)
    (g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, g η ∂volume.toSphere =
      TauCeti.roundSphereVolume (n - 1) *
        ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, g η
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  have hpos : 0 < TauCeti.roundSphereVolume (n - 1) := TauCeti.roundSphereVolume_pos (n - 1)
  conv_lhs => rw [toSphere_eq_ofReal_roundSphereVolume_smul_uniformSphereMeasure hn,
    integral_smul_measure, ENNReal.toReal_ofReal hpos.le, smul_eq_mul]

/-- Integrability on `S^{n-1}` against `volume.toSphere` vs `uniformSphereMeasure` (`1 ≤ n`). -/
theorem integrable_toSphere_iff_uniformSphereMeasure {n : ℕ} (hn : 1 ≤ n)
    {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} :
    Integrable g (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ↔
      Integrable g (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
  have hpos : 0 < TauCeti.roundSphereVolume (n - 1) := TauCeti.roundSphereVolume_pos (n - 1)
  conv_lhs => rw [toSphere_eq_ofReal_roundSphereVolume_smul_uniformSphereMeasure hn]
  exact integrable_smul_measure (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top

/-- For `2 ≤ n`, `(B(1/2, (n - 1)/2))⁻¹ = σ_*(n)`. -/
theorem inv_beta_one_half_half_sub_one_eq_sphereSurfaceConstant {n : ℕ} (hn : 2 ≤ n) :
    (ProbabilityTheory.beta (1 / 2) (((n : ℝ) - 1) / 2))⁻¹ = sphereSurfaceConstant n := by
  have hn' : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have h1 : (0 : ℝ) < 1 / 2 := by norm_num
  have h2 : (0 : ℝ) < ((n : ℝ) - 1) / 2 := by linarith
  have hbeta := ProbabilityTheory.beta_eq_betaIntegralReal (1 / 2) (((n : ℝ) - 1) / 2) h1 h2
  have hGam := Complex.betaIntegral_eq_Gamma_mul_div ((1 / 2 : ℝ) : ℂ)
    ((((n : ℝ) - 1) / 2 : ℝ) : ℂ) (by simp) (by simp; linarith)
  have hsum : ((1 / 2 : ℝ) : ℂ) + (((n : ℝ) - 1) / 2 : ℝ) = (((n : ℝ) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsum, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Real.Gamma_one_half_eq] at hGam
  rw [hbeta, hGam]
  have hre :
      ((↑(√Real.pi) * ↑(Real.Gamma (((n : ℝ) - 1) / 2)) /
        ↑(Real.Gamma ((n : ℝ) / 2)) : ℂ)).re =
        √Real.pi * Real.Gamma (((n : ℝ) - 1) / 2) / Real.Gamma ((n : ℝ) / 2) := by
    norm_cast
  rw [hre, sphereSurfaceConstant_def]
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hG1 : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma (((n : ℝ) - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos h2).ne'
  field_simp [hpi, hG1, hG2]

/-- Expresses `TauCeti.ballPoissonKernel n x y` using `TauCeti.roundSphereVolume (n - 1)` when
`1 ≤ n`. -/
theorem ballPoissonKernel_eq_div_roundSphereVolume {n : ℕ} (hn : 1 ≤ n)
    (x y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.ballPoissonKernel n x y =
      (1 - ‖x‖ ^ 2) / (TauCeti.roundSphereVolume (n - 1) * ‖x - y‖ ^ n) := by
  have hvol : (n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
      TauCeti.roundSphereVolume (n - 1) := by
    have h1 := Measure.toSphere_real_apply_univ
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    rw [toSphere_real_univ_eq_roundSphereVolume hn, finrank_euclideanSpace_fin] at h1
    exact h1.symm
  rw [TauCeti.ballPoissonKernel_def, hvol]

end Normalization

/-! ### 2. Proposition 4.1 (`\label{MMThmSphere}`) -/

section Proposition41

private lemma one_sub_cos_sq_rpow_mul_sin {n : ℕ} (hn : 2 ≤ n) {t : ℝ}
    (ht : t ∈ Ioo 0 Real.pi) :
    (1 - Real.cos t ^ 2) ^ (((n : ℝ) - 3) / 2) * Real.sin t = Real.sin t ^ (n - 2) := by
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hsq : 1 - Real.cos t ^ 2 = Real.sin t ^ 2 := by
    have := Real.sin_sq_add_cos_sq t
    linarith
  rw [hsq, ← Real.rpow_natCast (Real.sin t) 2, ← Real.rpow_mul hsin.le]
  have hmul : ((2 : ℕ) : ℝ) * (((n : ℝ) - 3) / 2) = (n : ℝ) - 3 := by norm_num; ring
  rw [hmul]
  conv_lhs =>
    arg 2
    rw [← Real.rpow_one (Real.sin t)]
  rw [← Real.rpow_add hsin]
  have hexp : (n : ℝ) - 3 + 1 = ((n - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_ofNat]
    ring
  rw [hexp, Real.rpow_natCast]

/-- Normalized Proposition 4.1 (`\label{MMThmSphere}`, `SchNM_MM_Malay.tex:969-972`): for `2 ≤ n`,
a unit vector `v ∈ ℝⁿ`, and any bounded Borel-measurable function `f : ℝ → ℝ` on `(-1, 1)` (in
particular any continuous function on `[-1, 1]` or indicator of a cap),
`∫_{S^{n-1}} f(⟪η, v⟫) dσ₀(η) = σ_*(n) * ∫₀^π f(cos t) sin^{n-2}(t) dt`. -/
theorem integral_uniformSphereMeasure_inner {n : ℕ} (hn : 2 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) {f : ℝ → ℝ} (hf_meas : Measurable f) :
    ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f (inner ℝ (η : EuclideanSpace ℝ (Fin n)) v)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      sphereSurfaceConstant n *
        ∫ t in (0 : ℝ)..Real.pi, f (Real.cos t) * Real.sin t ^ (n - 2) := by
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanFin]; exact hn
  have ha : 0 < ((n : ℝ) - 1) / 2 := by
    have hn' : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hinner_eq :
      (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          f (inner ℝ (η : EuclideanSpace ℝ (Fin n)) v)) =
        f ∘ (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          inner ℝ v (η : EuclideanSpace ℝ (Fin n))) := by ext η; simp [real_inner_comm]
  have hmap := TauCeti.Probability.map_inner_uniformSphereMeasure hd v
  rw [finrank_euclideanFin, hv] at hmap
  have hmap' :
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
          (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            inner ℝ v (η : EuclideanSpace ℝ (Fin n))) =
        (ProbabilityTheory.betaMeasure (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2)).map
          (fun x ↦ -1 + 2 * x) := by simpa only [one_mul] using hmap
  have hproj_meas :
      AEMeasurable (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          inner ℝ v (η : EuclideanSpace ℝ (Fin n)))
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by fun_prop
  rw [hinner_eq]
  have hint_map :
      ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (f ∘ fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            inner ℝ v (η : EuclideanSpace ℝ (Fin n))) η
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
        ∫ z, f z ∂((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
            (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
              inner ℝ v (η : EuclideanSpace ℝ (Fin n)))) :=
    (integral_map hproj_meas hf_meas.aestronglyMeasurable).symm
  rw [hint_map, hmap']
  set w : ℝ → ℝ := fun z ↦ (1 - z ^ 2) ^ (((n : ℝ) - 3) / 2) *
    (ProbabilityTheory.beta (1 / 2) (((n : ℝ) - 1) / 2))⁻¹
  have hw_nonneg : ∀ z ∈ Ioo (-1 : ℝ) 1, 0 ≤ w z := fun z hz ↦
    mul_nonneg (Real.rpow_nonneg (by nlinarith [hz.1, hz.2] : 0 ≤ 1 - z ^ 2) _)
      (inv_pos.mpr (ProbabilityTheory.beta_pos (by norm_num) ha)).le
  have hdens_eq :
      (fun z ↦ ENNReal.ofReal ((1 - z ^ 2) ^ ((((n : ℝ) - 1) / 2) - 1) /
          ProbabilityTheory.beta (1 / 2) (((n : ℝ) - 1) / 2))) =
        fun z ↦ ENNReal.ofReal (w z) := by
    ext z; rw [div_eq_mul_inv, show (((n : ℝ) - 1) / 2) - 1 = ((n : ℝ) - 3) / 2 by ring]
  rw [TauCeti.Probability.betaMeasure_map_centered_eq_withDensity, hdens_eq]
  have hflt : ∀ᵐ z ∂volume, (Ioo (-1 : ℝ) 1).indicator (fun z ↦ ENNReal.ofReal (w z)) z < ∞ :=
    Filter.Eventually.of_forall fun z ↦ by by_cases hz : z ∈ Ioo (-1 : ℝ) 1 <;> simp [hz]
  have hdensity_meas : Measurable ((Ioo (-1 : ℝ) 1).indicator fun z ↦ ENNReal.ofReal (w z)) :=
    (Measurable.ennreal_ofReal (by fun_prop)).indicator measurableSet_Ioo
  rw [integral_withDensity_eq_integral_toReal_smul hdensity_meas hflt]
  have heq :
      (fun z ↦ ((Ioo (-1 : ℝ) 1).indicator (fun z ↦ ENNReal.ofReal (w z)) z).toReal • f z) =
        (Ioo (-1 : ℝ) 1).indicator (fun z ↦ f z * w z) := by
    ext z
    by_cases hz : z ∈ Ioo (-1 : ℝ) 1
    · simp [hz, ENNReal.toReal_ofReal (hw_nonneg z hz), smul_eq_mul, mul_comm]
    · simp [hz]
  rw [heq, integral_indicator measurableSet_Ioo]
  have himage : Real.cos '' Ioo (0 : ℝ) Real.pi = Ioo (-1 : ℝ) 1 := by
    ext z; constructor
    · rintro ⟨t, ht, rfl⟩; exact Real.mapsTo_cos_Ioo ht
    · intro hz; exact ⟨Real.arccos z, ⟨Real.arccos_pos.mpr hz.2, Real.arccos_lt_pi.mpr hz.1⟩,
        Real.cos_arccos hz.1.le hz.2.le⟩
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) Real.pi,
      HasDerivWithinAt Real.cos (-Real.sin t) (Ioo 0 Real.pi) t :=
    fun t _ ↦ (Real.hasDerivAt_cos t).hasDerivWithinAt
  have hinj : InjOn Real.cos (Ioo (0 : ℝ) Real.pi) :=
    Real.strictAntiOn_cos.injOn.mono Ioo_subset_Icc_self
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hderiv hinj (fun z ↦ f z * w z)
  rw [himage] at hcov
  rw [hcov]
  have hconst :
      (ProbabilityTheory.beta (1 / 2) (((n : ℝ) - 1) / 2))⁻¹ = sphereSurfaceConstant n :=
    inv_beta_one_half_half_sub_one_eq_sphereSurfaceConstant hn
  have hintegrand :
      EqOn (fun t ↦ |-Real.sin t| • (f (Real.cos t) * w (Real.cos t)))
        (fun t ↦ sphereSurfaceConstant n * (f (Real.cos t) * Real.sin t ^ (n - 2)))
        (Ioo 0 Real.pi) := by
    intro t ht
    have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
    dsimp only
    have hw_eq : w (Real.cos t) =
        (1 - Real.cos t ^ 2) ^ (((n : ℝ) - 3) / 2) * sphereSurfaceConstant n := by
      dsimp [w]; rw [hconst]
    rw [smul_eq_mul, abs_neg, abs_of_pos hsin, hw_eq]
    calc
      Real.sin t * (f (Real.cos t) *
          ((1 - Real.cos t ^ 2) ^ (((n : ℝ) - 3) / 2) * sphereSurfaceConstant n))
        = sphereSurfaceConstant n * (f (Real.cos t) *
            ((1 - Real.cos t ^ 2) ^ (((n : ℝ) - 3) / 2) * Real.sin t)) := by ring
      _ = sphereSurfaceConstant n * (f (Real.cos t) * Real.sin t ^ (n - 2)) := by
        rw [one_sub_cos_sq_rpow_mul_sin hn ht]
  rw [setIntegral_congr_fun measurableSet_Ioo hintegrand, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]

/-- Surface-measure Proposition 4.1 (`\label{MMThmSphere}`, `SchNM_MM_Malay.tex:969-972`): for
`2 ≤ n`, unit vector `v`, and Borel-measurable `f`,
`∫_{S^{n-1}} f(⟪η, v⟫) dσ(η) = σ_{n-2} * ∫₀^π f(cos t) sin^{n-2}(t) dt`. -/
theorem integral_toSphere_inner {n : ℕ} (hn : 2 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) {f : ℝ → ℝ} (hf_meas : Measurable f) :
    ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f (inner ℝ (η : EuclideanSpace ℝ (Fin n)) v)
        ∂volume.toSphere =
      TauCeti.roundSphereVolume (n - 2) *
        ∫ t in (0 : ℝ)..Real.pi, f (Real.cos t) * Real.sin t ^ (n - 2) := by
  rw [integral_toSphere_eq_roundSphereVolume_mul_uniformSphereMeasure (by omega : 1 ≤ n),
    integral_uniformSphereMeasure_inner hn hv hf_meas,
    sphereSurfaceConstant_eq_roundSphereVolume_div hn]
  have hpos : TauCeti.roundSphereVolume (n - 1) ≠ 0 := (TauCeti.roundSphereVolume_pos (n - 1)).ne'
  field_simp [hpos]

/-- Continuous-on-`[-1, 1]` specialization of Proposition 4.1 (normalized). -/
theorem integral_uniformSphereMeasure_inner_of_continuousOn {n : ℕ} (hn : 2 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f (inner ℝ (η : EuclideanSpace ℝ (Fin n)) v)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      sphereSurfaceConstant n *
        ∫ t in (0 : ℝ)..Real.pi, f (Real.cos t) * Real.sin t ^ (n - 2) := by
  let g : ℝ → ℝ := (Icc (-1 : ℝ) 1).piecewise f (fun _ ↦ 0)
  have hg_meas : Measurable g :=
    hf.measurable_piecewise continuous_zero.continuousOn measurableSet_Icc
  have hg_eq : ∀ z ∈ Icc (-1 : ℝ) 1, g z = f z := fun z hz ↦ Set.piecewise_eq_of_mem _ _ _ hz
  have heq_lhs :
      (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          f (inner ℝ (η : EuclideanSpace ℝ (Fin n)) v)) =
        fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          g (inner ℝ (η : EuclideanSpace ℝ (Fin n)) v) := by
    ext η
    have hnorm : ‖(η : EuclideanSpace ℝ (Fin n))‖ = 1 := norm_eq_of_mem_sphere η
    have habs : |inner ℝ (η : EuclideanSpace ℝ (Fin n)) v| ≤ 1 := by
      have h := abs_real_inner_le_norm (η : EuclideanSpace ℝ (Fin n)) v
      simpa [hnorm, hv] using h
    exact (hg_eq _ (abs_le.mp habs)).symm
  have heq_rhs :
      (fun t : ℝ ↦ f (Real.cos t) * Real.sin t ^ (n - 2)) =
        fun t ↦ g (Real.cos t) * Real.sin t ^ (n - 2) := by
    ext t
    rw [hg_eq _ ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩]
  rw [heq_lhs, heq_rhs]
  exact integral_uniformSphereMeasure_inner hn hv hg_meas

/-- Normalization identity `σ_*(n) * ∫₀^π sin^{n-2}(t) dt = 1` for `2 ≤ n`. -/
@[simp]
theorem integral_sin_pow_zero_pi {n : ℕ} (hn : 2 ≤ n) :
    sphereSurfaceConstant n * ∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (n - 2) = 1 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanFin (by omega)
  obtain ⟨v, hv⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin n)) zero_le_one
  have h := integral_uniformSphereMeasure_inner hn hv (f := fun _ ↦ (1 : ℝ)) measurable_const
  simp only [one_mul, integral_const, smul_eq_mul, mul_one] at h
  have huniv : (TauCeti.Probability.uniformSphereMeasure
      (EuclideanSpace ℝ (Fin n))).real Set.univ = 1 := by
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanFin (by omega)
    rw [Measure.real, measure_univ, ENNReal.toReal_one]
  rw [huniv] at h
  exact h.symm

end Proposition41

/-! ### 3. Spherical Cap Measure and Angle Identities -/

section SphericalCaps

/-- For `2 ≤ n` and `‖v‖ = 1`, any sphere slice `{η ∈ S^{n-1} | ⟪η, v⟫ = t}` has uniform sphere
measure zero. -/
theorem uniformSphereMeasure_inner_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) (t : ℝ) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
      {η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        inner ℝ (η : EuclideanSpace ℝ (Fin n)) v = t} = 0 := by
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanFin]; exact hn
  have hset :
      {η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          inner ℝ (η : EuclideanSpace ℝ (Fin n)) v = t} =
        (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          inner ℝ v (η : EuclideanSpace ℝ (Fin n))) ⁻¹' {t} := by
    ext η; simp [real_inner_comm]
  have hmeas :
      Measurable (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        inner ℝ v (η : EuclideanSpace ℝ (Fin n))) := by
    fun_prop
  rw [hset, ← Measure.map_apply hmeas (measurableSet_singleton t)]
  have hmap := TauCeti.Probability.map_inner_uniformSphereMeasure hd v
  rw [finrank_euclideanFin, hv] at hmap
  have hmap' :
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
          (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            inner ℝ v (η : EuclideanSpace ℝ (Fin n))) =
        (ProbabilityTheory.betaMeasure (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2)).map
          (fun x ↦ -1 + 2 * x) := by
    simpa only [one_mul] using hmap
  rw [hmap', TauCeti.Probability.betaMeasure_map_centered_eq_withDensity,
    withDensity_apply _ (measurableSet_singleton t), Measure.restrict_singleton,
    measure_singleton, zero_smul, lintegral_zero_measure]

/-- For `2 ≤ n`, `‖v‖ = 1`, and `c ∈ (0, 1)`, the closed spherical cap of polar angle
`realSphericalCapAngle n c` has uniform sphere measure `ENNReal.ofReal c`. -/
theorem uniformSphereMeasure_closedSphericalCap_cos_angle {n : ℕ} (hn : 2 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
        (Metric.closedSphericalCap v (Real.cos (realSphericalCapAngle n c))) =
      ENNReal.ofReal c := by
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanFin]; exact hn
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanFin (by omega)
  have ha : 0 < ((n : ℝ) - 1) / 2 := by
    have hn' : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hv_ne : v ≠ 0 := by intro h; simp [h] at hv
  set t := Real.cos (realSphericalCapAngle n c)
  have hcompl :
      (Metric.closedSphericalCap v t)ᶜ =
        {η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          inner ℝ v (η : EuclideanSpace ℝ (Fin n)) < t} := by
    ext η; simp [Metric.mem_closedSphericalCap, real_inner_comm]
  have hcap_meas : MeasurableSet (Metric.closedSphericalCap v t) :=
    (Metric.isClosed_closedSphericalCap v t).measurableSet
  have heq_set :
      {η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          inner ℝ v (η : EuclideanSpace ℝ (Fin n)) < t} =
        {η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
            inner ℝ v (η : EuclideanSpace ℝ (Fin n)) ≤ t} \
          {η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
            inner ℝ (η : EuclideanSpace ℝ (Fin n)) v = t} := by
    ext η; simp only [mem_sdiff, mem_ofPred_eq, real_inner_comm (η : EuclideanSpace ℝ (Fin n)) v]
    exact lt_iff_le_and_ne
  have hle_null :
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
          {η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
            inner ℝ v (η : EuclideanSpace ℝ (Fin n)) < t} =
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
          {η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
            inner ℝ v (η : EuclideanSpace ℝ (Fin n)) ≤ t} := by
    rw [heq_set, measure_sdiff_null (uniformSphereMeasure_inner_eq_zero hn hv t)]
  have hcdf_map := TauCeti.Probability.cdf_map_inner_uniformSphereMeasure hd hv_ne t
  rw [finrank_euclideanFin, hv] at hcdf_map
  have hproj_meas :
      Measurable (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        inner ℝ v (η : EuclideanSpace ℝ (Fin n))) := by fun_prop
  have hcdf_eq :
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
          {η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
            inner ℝ v (η : EuclideanSpace ℝ (Fin n)) ≤ t} =
        1 - c := by
    have hmap_cdf := ProbabilityTheory.cdf_eq_real
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
        (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          inner ℝ v (η : EuclideanSpace ℝ (Fin n)))) t
    have hpre :
        ((fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            inner ℝ v (η : EuclideanSpace ℝ (Fin n))) ⁻¹' Iic t) =
          {η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
            inner ℝ v (η : EuclideanSpace ℝ (Fin n)) ≤ t} := rfl
    have hcdf_real :
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
            {η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
              inner ℝ v (η : EuclideanSpace ℝ (Fin n)) ≤ t} =
          ProbabilityTheory.cdf
            ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
              (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
                inner ℝ v (η : EuclideanSpace ℝ (Fin n)))) t := by
      have hmap_real :
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
              ((fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
                inner ℝ v (η : EuclideanSpace ℝ (Fin n))) ⁻¹' Iic t) =
            ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
              (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
                inner ℝ v (η : EuclideanSpace ℝ (Fin n)))).real (Iic t) := by
        simp only [Measure.real, Measure.map_apply hproj_meas measurableSet_Iic]
      rw [← hpre, hmap_real]; exact hmap_cdf.symm
    rw [hcdf_real, hcdf_map]
    have hcos : t = -1 + 2 * TauCeti.inverseRegularizedIncompleteBeta
        (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2) (1 - c) := cos_realSphericalCapAngle hn hc
    have harg : (t + 1) / (2 * 1) =
        TauCeti.inverseRegularizedIncompleteBeta
          (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2) (1 - c) := by rw [hcos]; ring
    rw [harg, TauCeti.regularizedIncompleteBeta_inverse ha ha
      (by linarith [hc.2]) (by linarith [hc.1])]
  have hcompl_enn :
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
          (Metric.closedSphericalCap v t)ᶜ =
        ENNReal.ofReal (1 - c) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact congrArg ENNReal.ofReal
      (by rw [hcompl, hle_null]; exact hcdf_eq)
  have htot := MeasureTheory.prob_add_prob_compl hcap_meas
    (μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
  rw [hcompl_enn] at htot
  have h1c : ENNReal.ofReal c + ENNReal.ofReal (1 - c) = 1 := by
    rw [← ENNReal.ofReal_add hc.1.le (by linarith [hc.2]), add_sub_cancel, ENNReal.ofReal_one]
  exact WithTop.add_right_cancel ENNReal.coe_ne_top (htot.trans h1c.symm)

/-- `.toReal` version of `uniformSphereMeasure_closedSphericalCap_cos_angle`. -/
theorem uniformSphereMeasure_real_closedSphericalCap_cos_angle {n : ℕ} (hn : 2 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
      (Metric.closedSphericalCap v (Real.cos (realSphericalCapAngle n c))) = c := by
  rw [Measure.real, uniformSphereMeasure_closedSphericalCap_cos_angle hn hv hc,
    ENNReal.toReal_ofReal hc.1.le]

/-- Open spherical cap version of `uniformSphereMeasure_closedSphericalCap_cos_angle`. -/
theorem uniformSphereMeasure_openSphericalCap_cos_angle {n : ℕ} (hn : 2 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
      (Metric.openSphericalCap v (Real.cos (realSphericalCapAngle n c))) = ENNReal.ofReal c := by
  set t := Real.cos (realSphericalCapAngle n c)
  have hdiff :
      Metric.closedSphericalCap v t \
          {η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
            inner ℝ (η : EuclideanSpace ℝ (Fin n)) v = t} =
        Metric.openSphericalCap v t := by
    ext η
    simp [Metric.mem_closedSphericalCap, Metric.mem_openSphericalCap, lt_iff_le_and_ne, eq_comm]
  rw [← hdiff, measure_sdiff_null (uniformSphereMeasure_inner_eq_zero hn hv t)]
  exact uniformSphereMeasure_closedSphericalCap_cos_angle hn hv hc

/-- Surface measure of the closed spherical cap of angle `realSphericalCapAngle n c` is
`ENNReal.ofReal (c * TauCeti.roundSphereVolume (n - 1))`. -/
theorem toSphere_closedSphericalCap_cos_angle {n : ℕ} (hn : 2 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
        (Metric.closedSphericalCap v (Real.cos (realSphericalCapAngle n c))) =
      ENNReal.ofReal (c * TauCeti.roundSphereVolume (n - 1)) := by
  have hpos : 0 < TauCeti.roundSphereVolume (n - 1) := TauCeti.roundSphereVolume_pos (n - 1)
  rw [toSphere_eq_ofReal_roundSphereVolume_smul_uniformSphereMeasure (by omega),
    smul_apply, smul_eq_mul, uniformSphereMeasure_closedSphericalCap_cos_angle hn hv hc,
    ← ENNReal.ofReal_mul hpos.le, mul_comm]

private lemma indicator_Ici_cos_comp_cos_ae {α : ℝ} (hα : α ∈ Icc 0 Real.pi) :
    EqOn (fun t : ℝ ↦ (Ici (Real.cos α)).indicator (fun _ ↦ (1 : ℝ)) (Real.cos t))
      (fun t : ℝ ↦ (Ioc 0 α).indicator (fun _ ↦ (1 : ℝ)) t) (Ioo 0 Real.pi) := by
  intro t ht
  have ht_Icc := Ioo_subset_Icc_self ht
  have hcos_iff : Real.cos α ≤ Real.cos t ↔ t ≤ α :=
    ⟨fun h ↦ (Real.strictAntiOn_cos.le_iff_ge hα ht_Icc).mp h,
     fun h ↦ (Real.strictAntiOn_cos.le_iff_ge hα ht_Icc).mpr h⟩
  by_cases hta : t ≤ α
  · simp [hcos_iff.mpr hta, ht.1, hta]
  · simp [show ¬(Real.cos α ≤ Real.cos t) from fun h ↦ hta (hcos_iff.mp h), hta]

private lemma indicator_Iic_neg_cos_comp_cos_ae {α : ℝ} (hα : α ∈ Icc 0 Real.pi) :
    EqOn (fun t : ℝ ↦ (Iic (-Real.cos α)).indicator (fun _ ↦ (1 : ℝ)) (Real.cos t))
      (fun t : ℝ ↦ (Ico (Real.pi - α) Real.pi).indicator (fun _ ↦ (1 : ℝ)) t)
      (Ioo 0 Real.pi) := by
  intro t ht
  have ht_Icc := Ioo_subset_Icc_self ht
  have hpi_sub : Real.pi - α ∈ Icc 0 Real.pi := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hcos_iff : Real.cos t ≤ -Real.cos α ↔ Real.pi - α ≤ t := by
    rw [← Real.cos_pi_sub α]; exact Real.strictAntiOn_cos.le_iff_ge ht_Icc hpi_sub
  by_cases hta : Real.pi - α ≤ t
  · simp [hcos_iff.mpr hta, hta, ht.2]
  · simp [show ¬(Real.cos t ≤ -Real.cos α) from fun h ↦ hta (hcos_iff.mp h), hta]

private lemma intervalIntegral_indicator_Ioc_eq {α : ℝ} (hα : α ∈ Icc 0 Real.pi) (g : ℝ → ℝ) :
    ∫ t in Ioo 0 Real.pi, (Ioc 0 α).indicator g t = ∫ t in (0 : ℝ)..α, g t := by
  rw [← integral_Ioc_eq_integral_Ioo, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (Ioc_subset_Ioc_right hα.2), ← intervalIntegral.integral_of_le hα.1]

private lemma intervalIntegral_indicator_Ico_eq {α : ℝ} (hα : α ∈ Icc 0 Real.pi) (g : ℝ → ℝ) :
    ∫ t in Ioo 0 Real.pi, (Ico (Real.pi - α) Real.pi).indicator g t =
      ∫ t in (Real.pi - α)..Real.pi, g t := by
  rw [← integral_Ico_eq_integral_Ioo, setIntegral_indicator measurableSet_Ico,
    inter_eq_right.mpr (Ico_subset_Ico_left (by linarith [hα.2])),
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [hα.1])]

/-- Exact cap-angle integral: `σ_*(n) * ∫₀^{α(c)} sin^{n-2}(t) dt = c` (`2 ≤ n`, `c ∈ (0, 1)`). -/
theorem integral_sin_pow_zero_capAngle {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    sphereSurfaceConstant n *
      ∫ t in (0 : ℝ)..realSphericalCapAngle n c, Real.sin t ^ (n - 2) = c := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanFin (by omega)
  obtain ⟨v, hv⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin n)) zero_le_one
  set α := realSphericalCapAngle n c
  have hα : α ∈ Icc 0 Real.pi := realSphericalCapAngle_mem_Icc n c
  have hcap_real := uniformSphereMeasure_real_closedSphericalCap_cos_angle hn hv hc
  have hcap_meas : MeasurableSet (Metric.closedSphericalCap v (Real.cos α)) :=
    (Metric.isClosed_closedSphericalCap v (Real.cos α)).measurableSet
  have hind :
      (Metric.closedSphericalCap v (Real.cos α)).indicator (fun _ ↦ (1 : ℝ)) =
        fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          (Ici (Real.cos α)).indicator (fun _ ↦ (1 : ℝ))
            (inner ℝ (η : EuclideanSpace ℝ (Fin n)) v) := by
    ext η
    by_cases h : η ∈ Metric.closedSphericalCap v (Real.cos α)
    · simp [h, Metric.mem_closedSphericalCap.mp h]
    · simp [h, show inner ℝ (η : EuclideanSpace ℝ (Fin n)) v ∉ Ici (Real.cos α) by
        simpa [Metric.mem_closedSphericalCap] using h]
  have hprop := integral_uniformSphereMeasure_inner hn hv
    (measurable_const.indicator measurableSet_Ici :
      Measurable ((Ici (Real.cos α)).indicator fun _ ↦ (1 : ℝ)))
  rw [← hind] at hprop
  have hlhs :
      ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (Metric.closedSphericalCap v (Real.cos α)).indicator (fun _ ↦ (1 : ℝ)) η
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) = c := by
    change ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (Metric.closedSphericalCap v (Real.cos α)).indicator
          (1 : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) η
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) = c
    rw [integral_indicator_one hcap_meas, hcap_real]
  rw [hlhs] at hprop
  have heq_set :
      EqOn (fun t : ℝ ↦ (Ici (Real.cos α)).indicator (fun _ ↦ (1 : ℝ)) (Real.cos t) *
          Real.sin t ^ (n - 2))
        (fun t : ℝ ↦ (Ioc 0 α).indicator (fun t ↦ Real.sin t ^ (n - 2)) t)
        (Ioo 0 Real.pi) := by
    intro t ht
    have hind' := indicator_Ici_cos_comp_cos_ae hα ht
    by_cases hcos : Real.cos t ∈ Ici (Real.cos α)
    · have ht' : t ∈ Ioc 0 α := by
        by_contra hnot; have : (1 : ℝ) = 0 := by simp [hcos, hnot] at hind'
        norm_num at this
      simp [hcos, ht']
    · have ht' : t ∉ Ioc 0 α := fun hmem ↦ by
        have : (0 : ℝ) = 1 := by simp [hcos, hmem] at hind'
        norm_num at this
      simp [hcos, ht']
  have hint_eq :
      ∫ t in (0 : ℝ)..Real.pi,
          (Ici (Real.cos α)).indicator (fun _ ↦ (1 : ℝ)) (Real.cos t) * Real.sin t ^ (n - 2) =
        ∫ t in (0 : ℝ)..α, Real.sin t ^ (n - 2) := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo heq_set, intervalIntegral_indicator_Ioc_eq hα]
  rw [hint_eq] at hprop; exact hprop.symm

/-- Complementary cap-angle integral:
`σ_*(n) * ∫_{π - α(c)}^π sin^{n-2}(t) dt = c` (`2 ≤ n`, `c ∈ (0, 1)`). -/
theorem integral_sin_pow_pi_sub_capAngle {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    sphereSurfaceConstant n *
      ∫ t in (Real.pi - realSphericalCapAngle n c)..Real.pi, Real.sin t ^ (n - 2) = c := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ ↦ Real.sin t ^ (n - 2)) Real.pi (a := 0) (b := realSphericalCapAngle n c)
  simp only [Real.sin_pi_sub, sub_zero] at hsub; rw [← hsub]
  exact integral_sin_pow_zero_capAngle hn hc

/-- Complementary cap-angle symmetry: `α(1 - c) = π - α(c)` for `2 ≤ n` and `c ∈ (0, 1)`. -/
theorem realSphericalCapAngle_one_sub {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    realSphericalCapAngle n (1 - c) = Real.pi - realSphericalCapAngle n c := by
  have hn' : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have ha : 0 < ((n : ℝ) - 1) / 2 := by linarith
  have h1c : 1 - c ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hc.2], by linarith [hc.1]⟩
  set u := TauCeti.inverseRegularizedIncompleteBeta (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2) (1 - c)
  have hu : u ∈ Ioo 0 1 := TauCeti.inverseRegularizedIncompleteBeta_mem_Ioo ha ha h1c.1 h1c.2
  have hreg : TauCeti.regularizedIncompleteBeta (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2) u =
      1 - c := TauCeti.regularizedIncompleteBeta_inverse ha ha h1c.1 h1c.2
  have hsym_reg : TauCeti.regularizedIncompleteBeta (((n : ℝ) - 1) / 2)
      (((n : ℝ) - 1) / 2) (1 - u) = c := by
    rw [TauCeti.regularizedIncompleteBeta_symm ha ha (1 - u), sub_sub_cancel, hreg]; ring
  have hsym : TauCeti.inverseRegularizedIncompleteBeta
      (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2) c = 1 - u := by
    rw [← hsym_reg]
    exact TauCeti.inverseRegularizedIncompleteBeta_regularizedIncompleteBeta ha ha
      (by linarith [hu.2]) (by linarith [hu.1])
  have hcos : Real.cos (realSphericalCapAngle n (1 - c)) =
      Real.cos (Real.pi - realSphericalCapAngle n c) := by
    rw [Real.cos_pi_sub, cos_realSphericalCapAngle hn hc,
      cos_realSphericalCapAngle hn h1c, sub_sub_cancel, hsym]; ring
  exact Real.strictAntiOn_cos.injOn (realSphericalCapAngle_mem_Icc n (1 - c))
    ⟨by linarith [(realSphericalCapAngle_mem_Icc n c).2],
     by linarith [(realSphericalCapAngle_mem_Icc n c).1]⟩ hcos

/-- Sphere slice nullity with respect to `volume.toSphere` (`2 ≤ n`, `‖v‖ = 1`). -/
theorem toSphere_inner_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) (t : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      {η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        inner ℝ (η : EuclideanSpace ℝ (Fin n)) v = t} = 0 := by
  rw [toSphere_eq_ofReal_roundSphereVolume_smul_uniformSphereMeasure (by omega), smul_apply,
    uniformSphereMeasure_inner_eq_zero hn hv t, smul_zero]

end SphericalCaps

/-! ### 4. Kernel Representations of Extremal Profiles (`\label{extremal}`, `\label{ext1}`) -/

section KernelRepresentations

private lemma norm_sub_sq_radial {n : ℕ} (r : ℝ)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    (η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ‖r • v - (η : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
      1 - 2 * r * inner ℝ (η : EuclideanSpace ℝ (Fin n)) v + r ^ 2 := by
  have hη : ‖(η : EuclideanSpace ℝ (Fin n))‖ = 1 := norm_eq_of_mem_sphere η
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv, one_pow, mul_one,
    hη, one_pow, real_inner_smul_left, real_inner_comm v (η : EuclideanSpace ℝ (Fin n))]
  ring

private lemma radial_denom_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    0 < 1 - 2 * r * Real.cos t + r ^ 2 := by
  have hcos : Real.cos t ≤ 1 := Real.cos_le_one t; nlinarith [sq_nonneg (1 - r)]

private lemma ballPoissonKernel_radial_eq {n : ℕ} (hn : 1 ≤ n) (r : ℝ)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    (η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    TauCeti.ballPoissonKernel n (r • v) (η : EuclideanSpace ℝ (Fin n)) =
      (1 - r ^ 2) /
        (TauCeti.roundSphereVolume (n - 1) *
          (1 - 2 * r * inner ℝ (η : EuclideanSpace ℝ (Fin n)) v + r ^ 2) ^ ((n : ℝ) / 2)) := by
  rw [ballPoissonKernel_eq_div_roundSphereVolume hn, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, hv, one_pow, mul_one]
  have hsq : ‖r • v - (η : EuclideanSpace ℝ (Fin n))‖ ^ n =
      (1 - 2 * r * inner ℝ (η : EuclideanSpace ℝ (Fin n)) v + r ^ 2) ^ ((n : ℝ) / 2) := by
    have hnn : 0 ≤ 1 - 2 * r * inner ℝ (η : EuclideanSpace ℝ (Fin n)) v + r ^ 2 := by
      rw [← norm_sub_sq_radial r hv η]; exact sq_nonneg _
    have hbase : ‖r • v - (η : EuclideanSpace ℝ (Fin n))‖ =
        √(1 - 2 * r * inner ℝ (η : EuclideanSpace ℝ (Fin n)) v + r ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_radial r hv η]
    rw [hbase, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
    congr 1; ring
  rw [hsq]

private lemma hyperbolicPoissonKernel_radial_eq {n : ℕ} (r : ℝ)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    (η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    hyperbolicPoissonKernel n (r • v) (η : EuclideanSpace ℝ (Fin n)) =
      (1 - r ^ 2) ^ (n - 1) /
        (TauCeti.roundSphereVolume (n - 1) *
          (1 - 2 * r * inner ℝ (η : EuclideanSpace ℝ (Fin n)) v + r ^ 2) ^ (n - 1)) := by
  rw [hyperbolicPoissonKernel_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv,
    one_pow, mul_one, pow_mul, norm_sub_sq_radial r hv η]

private lemma measurable_radial_ball_integrand (n : ℕ) (r : ℝ) :
    Measurable (fun z : ℝ ↦ ((1 - 2 * r * z + r ^ 2) ^ ((n : ℝ) / 2))⁻¹) :=
  ((by fun_prop : Measurable (fun z : ℝ ↦ 1 - 2 * r * z + r ^ 2)).pow_const ((n : ℝ) / 2)).inv

private lemma measurable_radial_hyp_integrand (n : ℕ) (r : ℝ) :
    Measurable (fun z : ℝ ↦ ((1 - 2 * r * z + r ^ 2) ^ (n - 1))⁻¹) := by fun_prop

private lemma integral_Ici_cos_indicator_mul_sin_pow {n : ℕ} (hn : 2 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) {α : ℝ} (hα : α ∈ Icc 0 Real.pi)
    {h : ℝ → ℝ} (hh_meas : Measurable h) :
    ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (Metric.closedSphericalCap v (Real.cos α)).indicator
          (fun η' ↦ h (inner ℝ (η' : EuclideanSpace ℝ (Fin n)) v)) η ∂volume.toSphere =
      TauCeti.roundSphereVolume (n - 2) *
        ∫ t in (0 : ℝ)..α, h (Real.cos t) * Real.sin t ^ (n - 2) := by
  let f : ℝ → ℝ := (Ici (Real.cos α)).indicator h
  have hf_meas : Measurable f := hh_meas.indicator measurableSet_Ici
  have hind :
      (Metric.closedSphericalCap v (Real.cos α)).indicator
          (fun η' : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            h (inner ℝ (η' : EuclideanSpace ℝ (Fin n)) v)) =
        fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          f (inner ℝ (η : EuclideanSpace ℝ (Fin n)) v) := by
    ext η
    by_cases hη : η ∈ Metric.closedSphericalCap v (Real.cos α)
    · have hmem : inner ℝ (η : EuclideanSpace ℝ (Fin n)) v ∈ Ici (Real.cos α) :=
        Metric.mem_closedSphericalCap.mp hη
      simp [f, hη, hmem]
    · have hmem : inner ℝ (η : EuclideanSpace ℝ (Fin n)) v ∉ Ici (Real.cos α) := by
        simpa [Metric.mem_closedSphericalCap] using hη
      simp [f, hη, hmem]
  have hprop := integral_toSphere_inner hn hv hf_meas
  have heq_set :
      EqOn (fun t : ℝ ↦ f (Real.cos t) * Real.sin t ^ (n - 2))
        (fun t : ℝ ↦ (Ioc 0 α).indicator (fun t ↦ h (Real.cos t) * Real.sin t ^ (n - 2)) t)
        (Ioo 0 Real.pi) := by
    intro t ht
    have hind' := indicator_Ici_cos_comp_cos_ae hα ht
    by_cases ht' : t ∈ Ioc 0 α
    · have h1 : Real.cos t ∈ Ici (Real.cos α) := by
        by_contra hnot
        have : (0 : ℝ) = 1 := by simp [hnot, ht'] at hind'
        norm_num at this
      simp [f, h1, ht']
    · have h1 : Real.cos t ∉ Ici (Real.cos α) := by
        intro hmem
        have : (1 : ℝ) = 0 := by simp [hmem, ht'] at hind'
        norm_num at this
      simp [f, h1, ht']
  have hint_eq :
      ∫ t in (0 : ℝ)..Real.pi, f (Real.cos t) * Real.sin t ^ (n - 2) =
        ∫ t in (0 : ℝ)..α, h (Real.cos t) * Real.sin t ^ (n - 2) := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo heq_set, intervalIntegral_indicator_Ioc_eq hα]
  rw [hind, hprop, hint_eq]

private lemma integral_Iic_neg_cos_indicator_mul_sin_pow {n : ℕ} (hn : 2 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) {α : ℝ} (hα : α ∈ Icc 0 Real.pi)
    {h : ℝ → ℝ} (hh_meas : Measurable h) :
    ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (Metric.closedSphericalCap (-v) (Real.cos α)).indicator
          (fun η' ↦ h (inner ℝ (η' : EuclideanSpace ℝ (Fin n)) v)) η ∂volume.toSphere =
      TauCeti.roundSphereVolume (n - 2) *
        ∫ t in (Real.pi - α)..Real.pi, h (Real.cos t) * Real.sin t ^ (n - 2) := by
  let f : ℝ → ℝ := (Iic (-Real.cos α)).indicator h
  have hf_meas : Measurable f := hh_meas.indicator measurableSet_Iic
  have hcap_iff : ∀ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      η ∈ Metric.closedSphericalCap (-v) (Real.cos α) ↔
        inner ℝ (η : EuclideanSpace ℝ (Fin n)) v ∈ Iic (-Real.cos α) := by
    intro η
    rw [Metric.mem_closedSphericalCap, inner_neg_right, mem_Iic]
    constructor <;> intro h <;> linarith
  have hind :
      (Metric.closedSphericalCap (-v) (Real.cos α)).indicator
          (fun η' : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            h (inner ℝ (η' : EuclideanSpace ℝ (Fin n)) v)) =
        fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          f (inner ℝ (η : EuclideanSpace ℝ (Fin n)) v) := by
    ext η
    by_cases hη : η ∈ Metric.closedSphericalCap (-v) (Real.cos α)
    · simp [f, hη, (hcap_iff η).mp hη]
    · have hmem : inner ℝ (η : EuclideanSpace ℝ (Fin n)) v ∉ Iic (-Real.cos α) := fun h ↦
        hη ((hcap_iff η).mpr h)
      simp [f, hη, hmem]
  have hprop := integral_toSphere_inner hn hv hf_meas
  have heq_set :
      EqOn (fun t : ℝ ↦ f (Real.cos t) * Real.sin t ^ (n - 2))
        (fun t : ℝ ↦ (Ico (Real.pi - α) Real.pi).indicator
          (fun t ↦ h (Real.cos t) * Real.sin t ^ (n - 2)) t)
        (Ioo 0 Real.pi) := by
    intro t ht
    have hind' := indicator_Iic_neg_cos_comp_cos_ae hα ht
    by_cases ht' : t ∈ Ico (Real.pi - α) Real.pi
    · have h1 : Real.cos t ∈ Iic (-Real.cos α) := by
        by_contra hnot
        have : (0 : ℝ) = 1 := by simp [hnot, ht'] at hind'
        norm_num at this
      simp [f, h1, ht']
    · have h1 : Real.cos t ∉ Iic (-Real.cos α) := by
        intro hmem
        have : (1 : ℝ) = 0 := by simp [hmem, ht'] at hind'
        norm_num at this
      simp [f, h1, ht']
  have hint_eq :
      ∫ t in (0 : ℝ)..Real.pi, f (Real.cos t) * Real.sin t ^ (n - 2) =
        ∫ t in (Real.pi - α)..Real.pi, h (Real.cos t) * Real.sin t ^ (n - 2) := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo heq_set, intervalIntegral_indicator_Ico_eq hα]
  rw [hind, hprop, hint_eq]

/-- Representation of `harmonicExtremalUpper n c r` as `2 P[χ_{S_pos}](r • v) - 1`. -/
theorem harmonicExtremalUpper_eq_ballPoissonIntegral {n : ℕ} (hn : 2 ≤ n)
    {c : ℝ} (_hc : c ∈ Ioo (0 : ℝ) 1) {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    {r : ℝ} (_hr0 : 0 ≤ r) (_hr1 : r < 1) :
    harmonicExtremalUpper n c r =
      2 * TauCeti.ballPoissonIntegral
          ((Metric.closedSphericalCap v (Real.cos (realSphericalCapAngle n c))).indicator
            fun _ ↦ (1 : ℝ)) (r • v) - 1 := by
  set α := realSphericalCapAngle n c
  have hball :
      TauCeti.ballPoissonIntegral
          ((Metric.closedSphericalCap v (Real.cos α)).indicator fun _ ↦ (1 : ℝ)) (r • v) =
        ((1 - r ^ 2) / TauCeti.roundSphereVolume (n - 1)) *
          ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            (Metric.closedSphericalCap v (Real.cos α)).indicator
              (fun η' ↦ ((1 - 2 * r * inner ℝ (η' : EuclideanSpace ℝ (Fin n)) v + r ^ 2) ^
                ((n : ℝ) / 2))⁻¹) η ∂volume.toSphere := by
    rw [TauCeti.ballPoissonIntegral_def, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only; rw [ballPoissonKernel_radial_eq (by omega) r hv η]
    by_cases hη : η ∈ Metric.closedSphericalCap v (Real.cos α)
    · simp [hη]; ring
    · simp [hη]
  rw [hball, integral_Ici_cos_indicator_mul_sin_pow hn hv (realSphericalCapAngle_mem_Icc n c)
    (measurable_radial_ball_integrand n r)]
  have hmul :
      (∫ t in (0 : ℝ)..α,
          ((1 - 2 * r * Real.cos t + r ^ 2) ^ ((n : ℝ) / 2))⁻¹ * Real.sin t ^ (n - 2)) =
        ∫ t in (0 : ℝ)..α,
          Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ ((n : ℝ) / 2) :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [mul_comm, ← div_eq_mul_inv]
  rw [hmul, harmonicExtremalUpper_def, sphereSurfaceConstant_eq_roundSphereVolume_div hn]
  field_simp [(TauCeti.roundSphereVolume_pos (n - 1)).ne']
  simp only [α]

/-- Representation of `harmonicExtremalLower n c r` as `2 P[χ_{S_neg}](r • v) - 1`. -/
theorem harmonicExtremalLower_eq_ballPoissonIntegral {n : ℕ} (hn : 2 ≤ n)
    {c : ℝ} (_hc : c ∈ Ioo (0 : ℝ) 1) {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    {r : ℝ} (_hr0 : 0 ≤ r) (_hr1 : r < 1) :
    harmonicExtremalLower n c r =
      2 * TauCeti.ballPoissonIntegral
          ((Metric.closedSphericalCap (-v) (Real.cos (realSphericalCapAngle n c))).indicator
            fun _ ↦ (1 : ℝ)) (r • v) - 1 := by
  set α := realSphericalCapAngle n c
  have hball :
      TauCeti.ballPoissonIntegral
          ((Metric.closedSphericalCap (-v) (Real.cos α)).indicator fun _ ↦ (1 : ℝ)) (r • v) =
        ((1 - r ^ 2) / TauCeti.roundSphereVolume (n - 1)) *
          ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            (Metric.closedSphericalCap (-v) (Real.cos α)).indicator
              (fun η' ↦ ((1 - 2 * r * inner ℝ (η' : EuclideanSpace ℝ (Fin n)) v + r ^ 2) ^
                ((n : ℝ) / 2))⁻¹) η ∂volume.toSphere := by
    rw [TauCeti.ballPoissonIntegral_def, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only; rw [ballPoissonKernel_radial_eq (by omega) r hv η]
    by_cases hη : η ∈ Metric.closedSphericalCap (-v) (Real.cos α)
    · simp [hη]; ring
    · simp [hη]
  rw [hball, integral_Iic_neg_cos_indicator_mul_sin_pow hn hv (realSphericalCapAngle_mem_Icc n c)
    (measurable_radial_ball_integrand n r)]
  have hmul :
      (∫ t in (Real.pi - α)..Real.pi,
          ((1 - 2 * r * Real.cos t + r ^ 2) ^ ((n : ℝ) / 2))⁻¹ * Real.sin t ^ (n - 2)) =
        ∫ t in (Real.pi - α)..Real.pi,
          Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ ((n : ℝ) / 2) :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [mul_comm, ← div_eq_mul_inv]
  rw [hmul, harmonicExtremalLower_def, sphereSurfaceConstant_eq_roundSphereVolume_div hn]
  field_simp [(TauCeti.roundSphereVolume_pos (n - 1)).ne']
  simp only [α]

/-- Representation of `hyperbolicExtremalUpper n c r` as `2 P_hyp[χ_{S_pos}](r • v) - 1`. -/
theorem hyperbolicExtremalUpper_eq_hyperbolicPoissonIntegral {n : ℕ} (hn : 2 ≤ n)
    {c : ℝ} (_hc : c ∈ Ioo (0 : ℝ) 1) {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    {r : ℝ} (_hr0 : 0 ≤ r) (_hr1 : r < 1) :
    hyperbolicExtremalUpper n c r =
      2 * hyperbolicPoissonIntegral
          ((Metric.closedSphericalCap v (Real.cos (realSphericalCapAngle n c))).indicator
            fun _ ↦ (1 : ℝ)) (r • v) - 1 := by
  set α := realSphericalCapAngle n c
  have hhyp :
      hyperbolicPoissonIntegral
          ((Metric.closedSphericalCap v (Real.cos α)).indicator fun _ ↦ (1 : ℝ)) (r • v) =
        ((1 - r ^ 2) ^ (n - 1) / TauCeti.roundSphereVolume (n - 1)) *
          ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            (Metric.closedSphericalCap v (Real.cos α)).indicator
              (fun η' ↦ ((1 - 2 * r * inner ℝ (η' : EuclideanSpace ℝ (Fin n)) v + r ^ 2) ^
                (n - 1))⁻¹) η ∂volume.toSphere := by
    rw [hyperbolicPoissonIntegral_def, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only; rw [hyperbolicPoissonKernel_radial_eq r hv η]
    by_cases hη : η ∈ Metric.closedSphericalCap v (Real.cos α)
    · simp [hη]; ring
    · simp [hη]
  rw [hhyp, integral_Ici_cos_indicator_mul_sin_pow hn hv (realSphericalCapAngle_mem_Icc n c)
    (measurable_radial_hyp_integrand n r)]
  have hmul :
      (∫ t in (0 : ℝ)..α,
          ((1 - 2 * r * Real.cos t + r ^ 2) ^ (n - 1))⁻¹ * Real.sin t ^ (n - 2)) =
        ∫ t in (0 : ℝ)..α,
          Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ (n - 1) :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [mul_comm, ← div_eq_mul_inv]
  rw [hmul, hyperbolicExtremalUpper_def, sphereSurfaceConstant_eq_roundSphereVolume_div hn]
  field_simp [(TauCeti.roundSphereVolume_pos (n - 1)).ne']
  simp only [α]

/-- Representation of `hyperbolicExtremalLower n c r` as `2 P_hyp[χ_{S_neg}](r • v) - 1`. -/
theorem hyperbolicExtremalLower_eq_hyperbolicPoissonIntegral {n : ℕ} (hn : 2 ≤ n)
    {c : ℝ} (_hc : c ∈ Ioo (0 : ℝ) 1) {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    {r : ℝ} (_hr0 : 0 ≤ r) (_hr1 : r < 1) :
    hyperbolicExtremalLower n c r =
      2 * hyperbolicPoissonIntegral
          ((Metric.closedSphericalCap (-v) (Real.cos (realSphericalCapAngle n c))).indicator
            fun _ ↦ (1 : ℝ)) (r • v) - 1 := by
  set α := realSphericalCapAngle n c
  have hhyp :
      hyperbolicPoissonIntegral
          ((Metric.closedSphericalCap (-v) (Real.cos α)).indicator fun _ ↦ (1 : ℝ)) (r • v) =
        ((1 - r ^ 2) ^ (n - 1) / TauCeti.roundSphereVolume (n - 1)) *
          ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            (Metric.closedSphericalCap (-v) (Real.cos α)).indicator
              (fun η' ↦ ((1 - 2 * r * inner ℝ (η' : EuclideanSpace ℝ (Fin n)) v + r ^ 2) ^
                (n - 1))⁻¹) η ∂volume.toSphere := by
    rw [hyperbolicPoissonIntegral_def, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only; rw [hyperbolicPoissonKernel_radial_eq r hv η]
    by_cases hη : η ∈ Metric.closedSphericalCap (-v) (Real.cos α)
    · simp [hη]; ring
    · simp [hη]
  rw [hhyp, integral_Iic_neg_cos_indicator_mul_sin_pow hn hv (realSphericalCapAngle_mem_Icc n c)
    (measurable_radial_hyp_integrand n r)]
  have hmul :
      (∫ t in (Real.pi - α)..Real.pi,
          ((1 - 2 * r * Real.cos t + r ^ 2) ^ (n - 1))⁻¹ * Real.sin t ^ (n - 2)) =
        ∫ t in (Real.pi - α)..Real.pi,
          Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ (n - 1) :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [mul_comm, ← div_eq_mul_inv]
  rw [hmul, hyperbolicExtremalLower_def, sphereSurfaceConstant_eq_roundSphereVolume_div hn]
  field_simp [(TauCeti.roundSphereVolume_pos (n - 1)).ne']
  simp only [α]

@[simp]
theorem harmonicExtremalUpper_zero {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    harmonicExtremalUpper n c 0 = 2 * c - 1 := by
  rw [harmonicExtremalUpper_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_one,
    mul_zero, zero_mul, add_zero, Real.one_rpow, div_one]
  rw [mul_assoc, integral_sin_pow_zero_capAngle hn hc]

@[simp]
theorem harmonicExtremalLower_zero {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    harmonicExtremalLower n c 0 = 2 * c - 1 := by
  rw [harmonicExtremalLower_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_one,
    mul_zero, zero_mul, add_zero, Real.one_rpow, div_one]
  rw [mul_assoc, integral_sin_pow_pi_sub_capAngle hn hc]

@[simp]
theorem hyperbolicExtremalUpper_zero {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    hyperbolicExtremalUpper n c 0 = 2 * c - 1 := by
  rw [hyperbolicExtremalUpper_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, one_pow,
    mul_one, mul_zero, zero_mul, add_zero, div_one]
  rw [mul_assoc, integral_sin_pow_zero_capAngle hn hc]

@[simp]
theorem hyperbolicExtremalLower_zero {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    hyperbolicExtremalLower n c 0 = 2 * c - 1 := by
  rw [hyperbolicExtremalLower_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, one_pow,
    mul_one, mul_zero, zero_mul, add_zero, div_one]
  rw [mul_assoc, integral_sin_pow_pi_sub_capAngle hn hc]

/-- `‖x‖`-form of `harmonicExtremalUpper_eq_ballPoissonIntegral` (`\label{extremal}`). -/
theorem harmonicExtremalUpper_norm_eq_ballPoissonIntegral {n : ℕ} (hn : 2 ≤ n)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {x : EuclideanSpace ℝ (Fin n)} (hx0 : x ≠ 0)
    (hx1 : ‖x‖ < 1) :
    harmonicExtremalUpper n c ‖x‖ =
      2 * TauCeti.ballPoissonIntegral
          ((Metric.closedSphericalCap (‖x‖⁻¹ • x)
              (Real.cos (realSphericalCapAngle n c))).indicator fun _ ↦ (1 : ℝ)) x - 1 := by
  have hv : ‖‖x‖⁻¹ • x‖ = 1 := by simp [norm_smul, hx0]
  simpa [smul_smul, hx0] using harmonicExtremalUpper_eq_ballPoissonIntegral hn hc hv
    (norm_nonneg x) hx1

/-- `‖x‖`-form of `harmonicExtremalLower_eq_ballPoissonIntegral` (`\label{extremal}`). -/
theorem harmonicExtremalLower_norm_eq_ballPoissonIntegral {n : ℕ} (hn : 2 ≤ n)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {x : EuclideanSpace ℝ (Fin n)} (hx0 : x ≠ 0)
    (hx1 : ‖x‖ < 1) :
    harmonicExtremalLower n c ‖x‖ =
      2 * TauCeti.ballPoissonIntegral
          ((Metric.closedSphericalCap (-(‖x‖⁻¹ • x))
              (Real.cos (realSphericalCapAngle n c))).indicator fun _ ↦ (1 : ℝ)) x - 1 := by
  have hv : ‖‖x‖⁻¹ • x‖ = 1 := by simp [norm_smul, hx0]
  simpa [smul_smul, hx0] using harmonicExtremalLower_eq_ballPoissonIntegral hn hc hv
    (norm_nonneg x) hx1

/-- `‖x‖`-form of `hyperbolicExtremalUpper_eq_hyperbolicPoissonIntegral` (`\label{extremal}`). -/
theorem hyperbolicExtremalUpper_norm_eq_hyperbolicPoissonIntegral {n : ℕ} (hn : 2 ≤ n)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {x : EuclideanSpace ℝ (Fin n)} (hx0 : x ≠ 0)
    (hx1 : ‖x‖ < 1) :
    hyperbolicExtremalUpper n c ‖x‖ =
      2 * hyperbolicPoissonIntegral
          ((Metric.closedSphericalCap (‖x‖⁻¹ • x)
              (Real.cos (realSphericalCapAngle n c))).indicator fun _ ↦ (1 : ℝ)) x - 1 := by
  have hv : ‖‖x‖⁻¹ • x‖ = 1 := by simp [norm_smul, hx0]
  simpa [smul_smul, hx0] using hyperbolicExtremalUpper_eq_hyperbolicPoissonIntegral hn hc hv
    (norm_nonneg x) hx1

/-- `‖x‖`-form of `hyperbolicExtremalLower_eq_hyperbolicPoissonIntegral` (`\label{extremal}`). -/
theorem hyperbolicExtremalLower_norm_eq_hyperbolicPoissonIntegral {n : ℕ} (hn : 2 ≤ n)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {x : EuclideanSpace ℝ (Fin n)} (hx0 : x ≠ 0)
    (hx1 : ‖x‖ < 1) :
    hyperbolicExtremalLower n c ‖x‖ =
      2 * hyperbolicPoissonIntegral
          ((Metric.closedSphericalCap (-(‖x‖⁻¹ • x))
              (Real.cos (realSphericalCapAngle n c))).indicator fun _ ↦ (1 : ℝ)) x - 1 := by
  have hv : ‖‖x‖⁻¹ • x‖ = 1 := by simp [norm_smul, hx0]
  simpa [smul_smul, hx0] using hyperbolicExtremalLower_eq_hyperbolicPoissonIntegral hn hc hv
    (norm_nonneg x) hx1

end KernelRepresentations

/-! ### 5. Mass-1 Identity and Operator API for `hyperbolicPoissonIntegral` (`\label{kernel}`) -/

section HyperbolicMassOne

/-- Radial mass-one identity for the Euclidean Poisson kernel (`2 ≤ n`, `r ∈ [0, 1)`). -/
theorem integral_ballPoissonKernel_radial {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    sphereSurfaceConstant n * (1 - r ^ 2) *
      ∫ t in (0 : ℝ)..Real.pi,
        Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ ((n : ℝ) / 2) = 1 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanFin (by omega)
  obtain ⟨v, hv⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin n)) zero_le_one
  have hnorm : ‖r • v‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0, hv, mul_one]; exact hr1
  have hmass := TauCeti.integral_ballPoissonKernel (n := n) (by omega) hnorm
  have hprop := integral_toSphere_inner hn hv (measurable_radial_ball_integrand n r)
  have hrad :
      (∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          TauCeti.ballPoissonKernel n (r • v) (η : EuclideanSpace ℝ (Fin n)) ∂volume.toSphere) =
        ((1 - r ^ 2) / TauCeti.roundSphereVolume (n - 1)) *
          ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            ((1 - 2 * r * inner ℝ (η : EuclideanSpace ℝ (Fin n)) v + r ^ 2) ^
              ((n : ℝ) / 2))⁻¹ ∂volume.toSphere := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only
    rw [ballPoissonKernel_radial_eq (by omega) r hv η, div_eq_mul_inv, mul_inv,
      div_eq_mul_inv, mul_assoc]
    exact (mul_assoc _ _ _).symm
  rw [hprop] at hrad
  rw [hrad] at hmass
  have hmul :
      (∫ t in (0 : ℝ)..Real.pi,
          ((1 - 2 * r * Real.cos t + r ^ 2) ^ ((n : ℝ) / 2))⁻¹ * Real.sin t ^ (n - 2)) =
        ∫ t in (0 : ℝ)..Real.pi,
          Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ ((n : ℝ) / 2) :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [mul_comm, ← div_eq_mul_inv]
  rw [hmul] at hmass
  rw [sphereSurfaceConstant_eq_roundSphereVolume_div hn]
  calc
    TauCeti.roundSphereVolume (n - 2) / TauCeti.roundSphereVolume (n - 1) * (1 - r ^ 2) *
        ∫ t in (0 : ℝ)..Real.pi,
          Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ ((n : ℝ) / 2)
      = (1 - r ^ 2) / TauCeti.roundSphereVolume (n - 1) *
          (TauCeti.roundSphereVolume (n - 2) *
            ∫ t in (0 : ℝ)..Real.pi,
              Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ ((n : ℝ) / 2)) := by ring
    _ = 1 := hmass

private lemma cos_half_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) Real.pi) :
    0 < Real.cos (t / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩

private lemma one_sub_two_mul_cos_add_sq_eq_half_angle (r t : ℝ) :
    1 - 2 * r * Real.cos t + r ^ 2 =
      (1 - r) ^ 2 * Real.cos (t / 2) ^ 2 + (1 + r) ^ 2 * Real.sin (t / 2) ^ 2 := by
  have hcos : Real.cos t = Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (t / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h2
    rw [h2, ← Real.sin_sq_add_cos_sq (t / 2)]; ring
  have hsq : Real.cos (t / 2) ^ 2 + Real.sin (t / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (t / 2)
  rw [hcos]
  calc
    1 - 2 * r * (Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2) + r ^ 2
      = (1 + r ^ 2) * 1 - 2 * r * (Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2) := by ring
    _ = (1 + r ^ 2) * (Real.cos (t / 2) ^ 2 + Real.sin (t / 2) ^ 2) -
          2 * r * (Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2) := by rw [hsq]
    _ = (1 - r) ^ 2 * Real.cos (t / 2) ^ 2 + (1 + r) ^ 2 * Real.sin (t / 2) ^ 2 := by ring

private lemma radial_hyp_subst_deriv {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) Real.pi) :
    HasDerivWithinAt (fun u : ℝ ↦ 2 * Real.arctan (((1 + r) / (1 - r)) * Real.tan (u / 2)))
      ((1 - r ^ 2) / (1 - 2 * r * Real.cos t + r ^ 2)) (Ioo 0 Real.pi) t := by
  have hcos_half : Real.cos (t / 2) ≠ 0 := (cos_half_pos_of_mem_Ioo ht).ne'
  have ht2 : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const (2⁻¹ : ℝ)
  have htan : HasDerivAt (fun u : ℝ ↦ Real.tan (u / 2))
      ((1 / Real.cos (t / 2) ^ 2) * (1 / 2)) t :=
    HasDerivAt.comp t (Real.hasDerivAt_tan hcos_half) ht2
  have harg : HasDerivAt (fun u : ℝ ↦ ((1 + r) / (1 - r)) * Real.tan (u / 2))
      (((1 + r) / (1 - r)) * ((1 / Real.cos (t / 2) ^ 2) * (1 / 2))) t :=
    htan.const_mul ((1 + r) / (1 - r))
  have harctan : HasDerivAt (fun u : ℝ ↦ 2 * Real.arctan (((1 + r) / (1 - r)) * Real.tan (u / 2)))
      (2 * (1 / (1 + (((1 + r) / (1 - r)) * Real.tan (t / 2)) ^ 2) *
        (((1 + r) / (1 - r)) * ((1 / Real.cos (t / 2) ^ 2) * (1 / 2))))) t :=
    harg.arctan.const_mul 2
  refine harctan.hasDerivWithinAt.congr_deriv ?_
  have hr_ne : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  have hden_pos : 0 < 1 - 2 * r * Real.cos t + r ^ 2 := radial_denom_pos hr0.le hr1 t
  rw [Real.tan_eq_sin_div_cos, one_sub_two_mul_cos_add_sq_eq_half_angle r t]
  have hden2 : (1 - r) ^ 2 * Real.cos (t / 2) ^ 2 + (1 + r) ^ 2 * Real.sin (t / 2) ^ 2 ≠ 0 := by
    rw [← one_sub_two_mul_cos_add_sq_eq_half_angle r t]; exact hden_pos.ne'
  have hden1 : 1 + ((1 + r) / (1 - r) * (Real.sin (t / 2) / Real.cos (t / 2))) ^ 2 ≠ 0 := by
    positivity
  field_simp [hcos_half, hr_ne, hden1, hden2]; ring

private lemma radial_hyp_subst_sin {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) Real.pi) :
    Real.sin (2 * Real.arctan (((1 + r) / (1 - r)) * Real.tan (t / 2))) =
      ((1 - r ^ 2) / (1 - 2 * r * Real.cos t + r ^ 2)) * Real.sin t := by
  set y := ((1 + r) / (1 - r)) * Real.tan (t / 2)
  have hsin := Real.sin_eq_two_mul_tan_half_div_one_add_tan_half_sq (2 * Real.arctan y)
  rw [mul_div_cancel_left₀ _ two_ne_zero, Real.tan_arctan] at hsin
  rw [hsin]
  have hsin_t : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    have h2 := Real.sin_two_mul (t / 2); rw [mul_div_cancel₀ _ two_ne_zero] at h2; exact h2
  have hcos_half : Real.cos (t / 2) ≠ 0 := (cos_half_pos_of_mem_Ioo ht).ne'
  have hr_ne : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  have hden_pos : 0 < 1 - 2 * r * Real.cos t + r ^ 2 := radial_denom_pos hr0.le hr1 t
  rw [hsin_t, one_sub_two_mul_cos_add_sq_eq_half_angle r t]
  have hden2 : (1 - r) ^ 2 * Real.cos (t / 2) ^ 2 + (1 + r) ^ 2 * Real.sin (t / 2) ^ 2 ≠ 0 := by
    rw [← one_sub_two_mul_cos_add_sq_eq_half_angle r t]; exact hden_pos.ne'
  have hden1 : 1 + y ^ 2 ≠ 0 := by positivity
  dsimp [y]; rw [Real.tan_eq_sin_div_cos]
  field_simp [hcos_half, hr_ne, hden1, hden2]; ring

private lemma radial_hyp_subst_image {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (fun t : ℝ ↦ 2 * Real.arctan (((1 + r) / (1 - r)) * Real.tan (t / 2))) '' Ioo 0 Real.pi =
      Ioo 0 Real.pi := by
  have hk_pos : 0 < (1 + r) / (1 - r) := div_pos (by linarith) (by linarith)
  ext w; constructor
  · rintro ⟨t, ht, rfl⟩
    have hy_pos : 0 < ((1 + r) / (1 - r)) * Real.tan (t / 2) := mul_pos hk_pos
      (Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [ht.1]) (by linarith [ht.2]))
    exact ⟨by linarith [Real.arctan_pos.mpr hy_pos],
      by linarith [Real.arctan_lt_pi_div_two (((1 + r) / (1 - r)) * Real.tan (t / 2))]⟩
  · intro hw
    set u := ((1 - r) / (1 + r)) * Real.tan (w / 2)
    have hu_pos : 0 < u := mul_pos (div_pos (by linarith) (by linarith))
      (Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hw.1]) (by linarith [hw.2]))
    refine ⟨2 * Real.arctan u, ⟨by linarith [Real.arctan_pos.mpr hu_pos],
      by linarith [Real.arctan_lt_pi_div_two u]⟩, ?_⟩
    dsimp only; rw [mul_div_cancel_left₀ _ two_ne_zero, Real.tan_arctan]
    have hmul : ((1 + r) / (1 - r)) * u = Real.tan (w / 2) := by
      dsimp [u]; field_simp [show (1 - r) ≠ 0 by linarith, show (1 + r) ≠ 0 by linarith]
    rw [hmul, Real.arctan_tan (by linarith [hw.1, Real.pi_pos]) (by linarith [hw.2])]; ring

private lemma radial_hyp_subst_injOn {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    InjOn (fun t : ℝ ↦ 2 * Real.arctan (((1 + r) / (1 - r)) * Real.tan (t / 2)))
      (Ioo 0 Real.pi) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have harc : Real.arctan (((1 + r) / (1 - r)) * Real.tan (t₁ / 2)) =
      Real.arctan (((1 + r) / (1 - r)) * Real.tan (t₂ / 2)) := by linarith
  have htan := mul_left_cancel₀ (div_pos (by linarith) (by linarith)).ne'
    (Real.arctan_injective harc)
  have hhalf := Real.strictMonoOn_tan.injOn
    (⟨by linarith [ht₁.1, Real.pi_pos], by linarith [ht₁.2]⟩ :
      t₁ / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (⟨by linarith [ht₂.1, Real.pi_pos], by linarith [ht₂.2]⟩ :
      t₂ / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    htan
  linarith

/-- Radial mass-one identity for the hyperbolic Poisson kernel (`2 ≤ n`, `r ∈ [0, 1)`). -/
theorem integral_hyperbolicPoissonKernel_radial {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    sphereSurfaceConstant n * (1 - r ^ 2) ^ (n - 1) *
      ∫ t in (0 : ℝ)..Real.pi,
        Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ (n - 1) = 1 := by
  rcases eq_or_lt_of_le hr0 with rfl | hr0'
  · simp [integral_sin_pow_zero_pi hn]
  let w : ℝ → ℝ := fun t ↦ 2 * Real.arctan (((1 + r) / (1 - r)) * Real.tan (t / 2))
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo (fun t ht ↦ radial_hyp_subst_deriv hr0' hr1 ht)
    (radial_hyp_subst_injOn hr0' hr1) (fun u ↦ Real.sin u ^ (n - 2))
  rw [radial_hyp_subst_image hr0' hr1] at hcov
  have hint_rhs :
      EqOn (fun t ↦ |(1 - r ^ 2) / (1 - 2 * r * Real.cos t + r ^ 2)| • Real.sin (w t) ^ (n - 2))
        (fun t ↦ (1 - r ^ 2) ^ (n - 1) *
          (Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ (n - 1)))
        (Ioo 0 Real.pi) := by
    intro t ht
    have hnum : 0 < 1 - r ^ 2 := by nlinarith
    have hden : 0 < 1 - 2 * r * Real.cos t + r ^ 2 := radial_denom_pos hr0 hr1 t
    have hden_ne : 1 - 2 * r * Real.cos t + r ^ 2 ≠ 0 := hden.ne'
    dsimp only [w]
    rw [smul_eq_mul, abs_of_pos (div_pos hnum hden), radial_hyp_subst_sin hr0' hr1 ht, mul_pow,
      div_pow, show n - 1 = 1 + (n - 2) by omega, pow_add, pow_one]
    field_simp [hden_ne]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hint_rhs, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le] at hcov
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_const_mul] at hcov
  have hmul :
      sphereSurfaceConstant n * (1 - r ^ 2) ^ (n - 1) *
          ∫ t in (0 : ℝ)..Real.pi,
            Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ (n - 1) =
        sphereSurfaceConstant n *
          ((1 - r ^ 2) ^ (n - 1) *
            ∫ t in (0 : ℝ)..Real.pi,
              Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ (n - 1)) := by ring
  rw [hmul, ← hcov, integral_sin_pow_zero_pi hn]

/-- Mass-1 identity for the hyperbolic Poisson kernel (`\label{kernel}`,
`SchNM_MM_Malay.tex:947-949`) for `1 ≤ n` and `x ∈ Metric.ball 0 1`. -/
@[simp]
theorem integral_hyperbolicPoissonKernel {n : ℕ} (hn : 1 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) :
    ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      hyperbolicPoissonKernel n x (η : EuclideanSpace ℝ (Fin n)) ∂volume.toSphere = 1 := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have hconst :
        (fun η : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
            hyperbolicPoissonKernel 1 x (η : EuclideanSpace ℝ (Fin 1))) =
          fun _ ↦ (TauCeti.roundSphereVolume 0)⁻¹ := by
      ext η; rw [hyperbolicPoissonKernel_def]; simp [one_div]
    rw [hconst, integral_const, smul_eq_mul, toSphere_real_univ_eq_roundSphereVolume le_rfl]
    exact mul_inv_cancel₀ (TauCeti.roundSphereVolume_pos 0).ne'
  · set r := ‖x‖
    obtain ⟨v, hv, hxv⟩ : ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧ x = r • v := by
      rcases eq_or_ne x 0 with rfl | h0
      · have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanFin hn
        obtain ⟨v, hv⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin n)) zero_le_one
        exact ⟨v, hv, by simp [r]⟩
      · exact ⟨r⁻¹ • x, by simp [r, norm_smul, h0], by simp [r, smul_smul, h0]⟩
    have hprop := integral_toSphere_inner hn2 hv (measurable_radial_hyp_integrand n r)
    have hrad :
        (∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            hyperbolicPoissonKernel n x (η : EuclideanSpace ℝ (Fin n)) ∂volume.toSphere) =
          ((1 - r ^ 2) ^ (n - 1) / TauCeti.roundSphereVolume (n - 1)) *
            ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
              ((1 - 2 * r * inner ℝ (η : EuclideanSpace ℝ (Fin n)) v + r ^ 2) ^
                (n - 1))⁻¹ ∂volume.toSphere := by
      conv_lhs => rw [hxv]
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
      dsimp only
      rw [hyperbolicPoissonKernel_radial_eq r hv η, div_eq_mul_inv, mul_inv,
        div_eq_mul_inv, mul_assoc]
      exact (mul_assoc _ _ _).symm
    rw [hrad, hprop]
    have hrad_id := integral_hyperbolicPoissonKernel_radial hn2 (norm_nonneg x) hx
    rw [sphereSurfaceConstant_eq_roundSphereVolume_div hn2] at hrad_id
    have hmul :
        (∫ t in (0 : ℝ)..Real.pi,
            ((1 - 2 * r * Real.cos t + r ^ 2) ^ (n - 1))⁻¹ * Real.sin t ^ (n - 2)) =
          ∫ t in (0 : ℝ)..Real.pi,
            Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ (n - 1) :=
      intervalIntegral.integral_congr fun t _ ↦ by rw [mul_comm, ← div_eq_mul_inv]
    rw [hmul]
    calc
      (1 - r ^ 2) ^ (n - 1) / TauCeti.roundSphereVolume (n - 1) *
          (TauCeti.roundSphereVolume (n - 2) *
            ∫ t in (0 : ℝ)..Real.pi,
              Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ (n - 1))
        = TauCeti.roundSphereVolume (n - 2) / TauCeti.roundSphereVolume (n - 1) *
            (1 - r ^ 2) ^ (n - 1) *
            ∫ t in (0 : ℝ)..Real.pi,
              Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ (n - 1) := by ring
      _ = 1 := hrad_id

/-- Strict positivity of `hyperbolicPoissonKernel n x y` for `1 ≤ n`, `‖x‖ < 1`, `‖y‖ = 1`. -/
theorem hyperbolicPoissonKernel_pos_on_sphere {n : ℕ} (_hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ < 1)
    (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 < hyperbolicPoissonKernel n x (y : EuclideanSpace ℝ (Fin n)) := by
  have h1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hy : ‖(y : EuclideanSpace ℝ (Fin n))‖ = 1 := norm_eq_of_mem_sphere y
  have hxy : x - (y : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h ↦ by
    rw [sub_eq_zero.mp h, hy] at hx; exact lt_irrefl 1 hx
  have hdist : 0 < ‖x - (y : EuclideanSpace ℝ (Fin n))‖ := norm_pos_iff.mpr hxy
  have hvol : 0 < TauCeti.roundSphereVolume (n - 1) := TauCeti.roundSphereVolume_pos (n - 1)
  rw [hyperbolicPoissonKernel_def]; positivity

/-- Continuity of `η ↦ hyperbolicPoissonKernel n x η` on the unit sphere when `‖x‖ ≠ 1`. -/
theorem continuous_hyperbolicPoissonKernel_on_sphere {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (hx : ‖x‖ ≠ 1) :
    Continuous (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      hyperbolicPoissonKernel n x (y : EuclideanSpace ℝ (Fin n))) := by
  have hne : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      TauCeti.roundSphereVolume (n - 1) *
        ‖x - (y : EuclideanSpace ℝ (Fin n))‖ ^ (2 * (n - 1)) ≠ 0 := by
    intro y
    have hxy : x - (y : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h ↦
      hx (by rw [sub_eq_zero.mp h, norm_eq_of_mem_sphere y])
    have hdist : 0 < ‖x - (y : EuclideanSpace ℝ (Fin n))‖ := norm_pos_iff.mpr hxy
    have hvol : 0 < TauCeti.roundSphereVolume (n - 1) := TauCeti.roundSphereVolume_pos (n - 1)
    positivity
  have hfun :
      (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          hyperbolicPoissonKernel n x (y : EuclideanSpace ℝ (Fin n))) =
        fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          (1 - ‖x‖ ^ 2) ^ (n - 1) /
            (TauCeti.roundSphereVolume (n - 1) *
              ‖x - (y : EuclideanSpace ℝ (Fin n))‖ ^ (2 * (n - 1))) :=
    funext fun y ↦ hyperbolicPoissonKernel_def n x y
  rw [hfun]
  exact continuous_const.div
    (continuous_const.mul ((continuous_const.sub continuous_subtype_val).norm.pow _)) hne

/-- Integrability of `η ↦ hyperbolicPoissonKernel n x η * g η` on `S^{n-1}` when `‖x‖ ≠ 1`. -/
theorem integrable_hyperbolicPoissonKernel_mul
    {n : ℕ} {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hg : Integrable g volume.toSphere) {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≠ 1) :
    Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      hyperbolicPoissonKernel n x y * g y) volume.toSphere := by
  have hK := continuous_hyperbolicPoissonKernel_on_sphere x hx
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  exact hg.bdd_mul hK.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ hC y (mem_univ y))

/-- `hyperbolicPoissonIntegral` preserves constants on `Metric.ball 0 1` (`1 ≤ n`). -/
@[simp]
theorem hyperbolicPoissonIntegral_const {n : ℕ} (hn : 1 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) (a : ℝ) :
    hyperbolicPoissonIntegral (fun _ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ a) x = a := by
  rw [hyperbolicPoissonIntegral_def, integral_mul_const, integral_hyperbolicPoissonKernel hn hx,
    one_mul]

/-- Additivity of `hyperbolicPoissonIntegral`. -/
theorem hyperbolicPoissonIntegral_add {n : ℕ}
    {g₁ g₂ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hg₁ : Integrable g₁ volume.toSphere) (hg₂ : Integrable g₂ volume.toSphere)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≠ 1) :
    hyperbolicPoissonIntegral (g₁ + g₂) x =
      hyperbolicPoissonIntegral g₁ x + hyperbolicPoissonIntegral g₂ x := by
  simp only [hyperbolicPoissonIntegral_def, Pi.add_apply, mul_add]
  exact integral_add (integrable_hyperbolicPoissonKernel_mul hg₁ hx)
    (integrable_hyperbolicPoissonKernel_mul hg₂ hx)

/-- Scalar homogeneity of `hyperbolicPoissonIntegral`. -/
@[simp]
theorem hyperbolicPoissonIntegral_smul {n : ℕ} (a : ℝ)
    (g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hyperbolicPoissonIntegral (a • g) x = a • hyperbolicPoissonIntegral g x := by
  simp only [hyperbolicPoissonIntegral_def, Pi.smul_apply, smul_eq_mul, mul_left_comm _ a,
    integral_const_mul]

/-- Constant-subtraction linearity of `hyperbolicPoissonIntegral` on `Metric.ball 0 1`. -/
theorem hyperbolicPoissonIntegral_sub_const {n : ℕ} (hn : 1 ≤ n)
    {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hg : Integrable g volume.toSphere)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) (a : ℝ) :
    hyperbolicPoissonIntegral g x - a =
      ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        hyperbolicPoissonKernel n x y * (g y - a) ∂volume.toSphere := by
  conv_lhs => rw [← hyperbolicPoissonIntegral_const hn hx a]
  simp only [hyperbolicPoissonIntegral_def, mul_sub]
  exact (integral_sub (integrable_hyperbolicPoissonKernel_mul hg hx.ne)
    (integrable_hyperbolicPoissonKernel_mul (integrable_const a) hx.ne)).symm

/-- Monotonicity of `hyperbolicPoissonIntegral` on `Metric.ball 0 1`. -/
theorem hyperbolicPoissonIntegral_mono {n : ℕ} (hn : 1 ≤ n)
    {g₁ g₂ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hg₁ : Integrable g₁ volume.toSphere) (hg₂ : Integrable g₂ volume.toSphere)
    (hle : g₁ ≤ g₂) {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) :
    hyperbolicPoissonIntegral g₁ x ≤ hyperbolicPoissonIntegral g₂ x := by
  rw [hyperbolicPoissonIntegral_def, hyperbolicPoissonIntegral_def]
  exact integral_mono (integrable_hyperbolicPoissonKernel_mul hg₁ hx.ne)
    (integrable_hyperbolicPoissonKernel_mul hg₂ hx.ne) fun y ↦
      mul_le_mul_of_nonneg_left (hle y) (hyperbolicPoissonKernel_pos_on_sphere hn x hx y).le

/-- Nonnegativity of `hyperbolicPoissonIntegral` on `Metric.ball 0 1`. -/
theorem hyperbolicPoissonIntegral_nonneg {n : ℕ} (hn : 1 ≤ n)
    {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hg : 0 ≤ g)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) :
    0 ≤ hyperbolicPoissonIntegral g x := by
  rw [hyperbolicPoissonIntegral_def]
  exact integral_nonneg fun y ↦
    mul_nonneg (hyperbolicPoissonKernel_pos_on_sphere hn x hx y).le (hg y)

private lemma complement_interval_split_eq {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 Real.pi))
    {α : ℝ} (hα : α ∈ Icc 0 Real.pi) :
    (∫ t in (0 : ℝ)..(Real.pi - α), f t) + (∫ t in (Real.pi - α)..Real.pi, f t) =
      ∫ t in (0 : ℝ)..Real.pi, f t := by
  have hi1 : IntervalIntegrable f volume 0 (Real.pi - α) :=
    (hf.mono (Icc_subset_Icc_right (by linarith [hα.1]))).intervalIntegrable_of_Icc
      (by linarith [hα.2])
  have hi2 : IntervalIntegrable f volume (Real.pi - α) Real.pi :=
    (hf.mono (Icc_subset_Icc_left (by linarith [hα.2]))).intervalIntegrable_of_Icc
      (by linarith [hα.1])
  exact intervalIntegral.integral_add_adjacent_intervals hi1 hi2

/-- Complement symmetry for the harmonic extremal bounds (`2 ≤ n`, `c ∈ (0, 1)`, `r ∈ [0, 1)`):
`m_c^n(r) = -M_{1-c}^n(r)`. -/
theorem harmonicExtremalLower_eq_neg_harmonicExtremalUpper_complement {n : ℕ} (hn : 2 ≤ n)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    harmonicExtremalLower n c r = -harmonicExtremalUpper n (1 - c) r := by
  rw [harmonicExtremalLower_def, harmonicExtremalUpper_def, realSphericalCapAngle_one_sub hn hc]
  have hcont : ContinuousOn
      (fun t : ℝ ↦ Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ ((n : ℝ) / 2))
      (Icc 0 Real.pi) := by
    refine ContinuousOn.div (Continuous.continuousOn (by fun_prop)) ?_
      fun t _ ↦ (Real.rpow_pos_of_pos (radial_denom_pos hr0 hr1 t) _).ne'
    exact ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).add
      continuous_const).continuousOn.rpow_const fun t _ ↦ Or.inl (radial_denom_pos hr0 hr1 t).ne'
  have hsplit := complement_interval_split_eq hcont (realSphericalCapAngle_mem_Icc n c)
  have hrad := integral_ballPoissonKernel_radial hn hr0 hr1
  set I₁ := ∫ t in (0 : ℝ)..(Real.pi - realSphericalCapAngle n c),
    Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ ((n : ℝ) / 2)
  set I₂ := ∫ t in (Real.pi - realSphericalCapAngle n c)..Real.pi,
    Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ ((n : ℝ) / 2)
  have hsum : sphereSurfaceConstant n * (1 - r ^ 2) * (I₁ + I₂) = 1 := by
    dsimp [I₁, I₂]; rw [hsplit]; exact hrad
  linarith

/-- Complement symmetry for the hyperbolic extremal bounds (`2 ≤ n`, `c ∈ (0, 1)`, `r ∈ [0, 1)`):
`m_c^n(r) = -M_{1-c}^n(r)`. -/
theorem hyperbolicExtremalLower_eq_neg_hyperbolicExtremalUpper_complement {n : ℕ} (hn : 2 ≤ n)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    hyperbolicExtremalLower n c r = -hyperbolicExtremalUpper n (1 - c) r := by
  rw [hyperbolicExtremalLower_def, hyperbolicExtremalUpper_def, realSphericalCapAngle_one_sub hn hc]
  have hcont : ContinuousOn
      (fun t : ℝ ↦ Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ (n - 1))
      (Icc 0 Real.pi) :=
    ContinuousOn.div (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) fun t _ ↦
      (pow_pos (radial_denom_pos hr0 hr1 t) _).ne'
  have hsplit := complement_interval_split_eq hcont (realSphericalCapAngle_mem_Icc n c)
  have hrad := integral_hyperbolicPoissonKernel_radial hn hr0 hr1
  set I₁ := ∫ t in (0 : ℝ)..(Real.pi - realSphericalCapAngle n c),
    Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ (n - 1)
  set I₂ := ∫ t in (Real.pi - realSphericalCapAngle n c)..Real.pi,
    Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ (n - 1)
  have hsum : sphereSurfaceConstant n * (1 - r ^ 2) ^ (n - 1) * (I₁ + I₂) = 1 := by
    dsimp [I₁, I₂]; rw [hsplit]; exact hrad
  linarith

end HyperbolicMassOne

end Papers.arxiv_2111_02384
end
