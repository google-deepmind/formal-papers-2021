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

public import Papers.arxiv_2111_02384.HarmonicPoissonRep
public import Papers.arxiv_2111_02384.HyperbolicPoissonRep

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Burgeth's Extremal Theorem and Kalaj's Spherical Schwarz Lemma (`arxiv-2111.02384`)

This module formalizes Burgeth's spherical-cap extremal bounds with equality rigidity for bounded
harmonic and hyperbolic-harmonic functions on the unit ball `Bⁿ ⊂ ℝⁿ` (`2 ≤ n`), together with
Kalaj's higher-dimensional Schwarz lemma for harmonic mappings from `Bⁿ` into real or complex
inner product spaces, from M. Mateljević and N. Mutavdžić, *"The Boundary Schwarz lemma for
harmonic and pluriharmonic mappings and some generalisations"* (`arXiv:2111.02384v5`, source
`SchNM_MM_Malay.tex`):

1. **Burgeth's Theorem (`SchNM_MM_Malay.tex:982-992`)**: for `2 ≤ n` and a harmonic (respectively
   hyperbolic-harmonic) function `h : Bⁿ → (-1, 1)` with `h 0 = a` and `c = (a + 1) / 2`,
   `m_c^n(‖x‖) ≤ h x ≤ M_c^n(‖x‖)` on `Bⁿ`, with equality at `z ∈ Bⁿ \ {0}` forcing `h` to equal
   the corresponding shifted cap Poisson integral everywhere on `Bⁿ`.
2. **Kalaj's Extremal Function (`SchNM_MM_Malay.tex:699-710`)**: `kalajNorthPole`,
   `kalajUpperExtremal` (`\label{kalaj 1.5}`), harmonicity and strict range `(-1, 1)` on `Bⁿ`,
   radial evaluation `kalaj_1_5_eq_harmonicExtremalUpper_half`, and Kalaj's Schwarz lemma
   `\label{kalaj 1.4}` (`kalaj_1_4`, `kalaj_1_4_complex`, `kalaj_1_4_self`).

All results are proved under standard Lean axioms without additional axioms.

## Main declarations

* `Papers.«arxiv-2111.02384».burgeth_harmonic`,
  `Papers.«arxiv-2111.02384».burgeth_harmonic_eq_right`,
  `Papers.«arxiv-2111.02384».burgeth_harmonic_eq_left`: Burgeth's extremal bounds and equality
  rigidity for bounded harmonic functions on `ball 0 1`.
* `Papers.«arxiv-2111.02384».burgeth_hyperbolic`,
  `Papers.«arxiv-2111.02384».burgeth_hyperbolic_eq_right`,
  `Papers.«arxiv-2111.02384».burgeth_hyperbolic_eq_left`: Burgeth's extremal bounds and equality
  rigidity for bounded hyperbolic-harmonic functions on `ball 0 1`.
* `Papers.«arxiv-2111.02384».kalajNorthPole`,
  `Papers.«arxiv-2111.02384».norm_kalajNorthPole`,
  `Papers.«arxiv-2111.02384».inner_kalajNorthPole`: north pole `N = (0, ..., 0, 1) ∈ S^{n-1}`.
* `Papers.«arxiv-2111.02384».kalajUpperExtremal`,
  `Papers.«arxiv-2111.02384».harmonicOnNhd_kalajUpperExtremal`,
  `Papers.«arxiv-2111.02384».kalajUpperExtremal_mem_Ioo`,
  `Papers.«arxiv-2111.02384».kalajUpperExtremal_zero`: Kalaj's extremal function `U`
  (`\label{kalaj 1.5}`).
* `Papers.«arxiv-2111.02384».kalaj_1_5_eq_harmonicExtremalUpper_half`: identification
  `U(r • N) = M_{1/2}^n(r)` for `r ∈ [0, 1)`.
* `Papers.«arxiv-2111.02384».kalaj_1_4`,
  `Papers.«arxiv-2111.02384».kalaj_1_4_complex`,
  `Papers.«arxiv-2111.02384».kalaj_1_4_self`: Kalaj's higher-dimensional harmonic Schwarz lemma
  (`\label{kalaj 1.4}`).

## Source correspondence

* `SchNM_MM_Malay.tex:982-992`: Burgeth's theorem for harmonic and hyperbolic-harmonic functions
  on `Bⁿ` and equality rigidity.
* `SchNM_MM_Malay.tex:699-710`: Kalaj's extremal function `U` (`\label{kalaj 1.5}`) and harmonic
  Schwarz inequality (`\label{kalaj 1.4}`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_02384

open Filter InnerProductSpace MeasureTheory Metric Set Real
open scoped ENNReal RealInnerProductSpace

/-! ### 1. Shared Spherical-Cap Extremal Comparison Lemmas -/

section BurgethHelpers

private lemma isFiniteMeasure_toSphere {n : ℕ} (hn : 1 ≤ n) :
    IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
  ⟨by rw [toSphere_univ_eq_ofReal_roundSphereVolume hn]; exact ENNReal.ofReal_lt_top⟩

private lemma integrable_of_meas_bound {n : ℕ} (hn : 1 ≤ n)
    {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hg_meas : Measurable g) {M : ℝ} (hg_bd : ∀ y, |g y| ≤ M) :
    Integrable g (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
    isFiniteMeasure_toSphere hn
  exact Integrable.of_bound hg_meas.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun y ↦ by simpa only [Real.norm_eq_abs] using hg_bd y)

private lemma norm_sub_sq_radial {n : ℕ} (r : ℝ)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    (η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ‖r • v - (η : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
      1 - 2 * r * inner ℝ (η : EuclideanSpace ℝ (Fin n)) v + r ^ 2 := by
  have hη : ‖(η : EuclideanSpace ℝ (Fin n))‖ = 1 := norm_eq_of_mem_sphere η
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv, one_pow, mul_one,
    hη, one_pow, real_inner_smul_left, real_inner_comm v (η : EuclideanSpace ℝ (Fin n))]
  ring

private lemma radial_denom_pos_of_mem_Ioo {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {t : ℝ}
    (ht : t ≤ 1) : 0 < 1 - 2 * r * t + r ^ 2 := by
  nlinarith [sq_nonneg (1 - r)]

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

private lemma integral_capExtremal_eq {n : ℕ} (hn : 2 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (2 * (Metric.closedSphericalCap v (Real.cos (realSphericalCapAngle n c))).indicator
          (fun _ ↦ (1 : ℝ)) η - 1) ∂volume.toSphere =
      (2 * c - 1) * TauCeti.roundSphereVolume (n - 1) := by
  let μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  have : IsFiniteMeasure μ := isFiniteMeasure_toSphere (by omega)
  let S : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    Metric.closedSphericalCap v (Real.cos (realSphericalCapAngle n c))
  have hS : MeasurableSet S := (Metric.isClosed_closedSphericalCap v _).measurableSet
  have h_ind_int : Integrable (S.indicator fun _ ↦ (1 : ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hS
  have hS_real : μ.real S = c * TauCeti.roundSphereVolume (n - 1) := by
    rw [Measure.real, toSphere_closedSphericalCap_cos_angle hn hv hc,
      ENNReal.toReal_ofReal (mul_nonneg hc.1.le (TauCeti.roundSphereVolume_pos (n - 1)).le)]
  have huniv_real : μ.real Set.univ = TauCeti.roundSphereVolume (n - 1) :=
    toSphere_real_univ_eq_roundSphereVolume (by omega)
  rw [integral_sub (h_ind_int.const_mul 2) (integrable_const 1), integral_const_mul,
    integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one,
    integral_const, smul_eq_mul, mul_one, hS_real, huniv_real]
  ring

private lemma measurable_capExtremal {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (κ : ℝ) :
    Measurable (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      2 * (Metric.closedSphericalCap v κ).indicator (fun _ ↦ (1 : ℝ)) η - 1) := by
  have hS : MeasurableSet (Metric.closedSphericalCap v κ) :=
    (Metric.isClosed_closedSphericalCap v κ).measurableSet
  exact ((measurable_const.indicator hS).const_mul 2).sub measurable_const

private lemma abs_capExtremal_le_one {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (κ : ℝ)
    (η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    |2 * (Metric.closedSphericalCap v κ).indicator (fun _ ↦ (1 : ℝ)) η - 1| ≤ 1 := by
  by_cases hη : η ∈ Metric.closedSphericalCap v κ
  · simp [hη]; norm_num
  · simp [hη]

private lemma ae_toSphere_inner_ne {n : ℕ} (hn : 2 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) (κ : ℝ) :
    ∀ᵐ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere,
      inner ℝ (η : EuclideanSpace ℝ (Fin n)) v ≠ κ := by
  rw [ae_iff]
  have hset : {η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
      ¬inner ℝ (η : EuclideanSpace ℝ (Fin n)) v ≠ κ} =
      {η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        inner ℝ (η : EuclideanSpace ℝ (Fin n)) v = κ} := by
    ext η; simp
  rw [hset]
  exact toSphere_inner_eq_zero hn hv κ

private lemma burgeth_kernel_upper_and_rigidity {n : ℕ} (hn : 2 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    {K : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (k₀ : ℝ)
    {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hg_meas : Measurable g) (hg_bd : ∀ η, |g η| ≤ 1)
    (hg_int_eq : ∫ η, g η ∂volume.toSphere = (2 * c - 1) * TauCeti.roundSphereVolume (n - 1))
    (hK_int : ∀ {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ},
      Integrable f volume.toSphere → Integrable (fun η ↦ K η * f η) volume.toSphere)
    (hK_lt : ∀ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      inner ℝ (η : EuclideanSpace ℝ (Fin n)) v < Real.cos (realSphericalCapAngle n c) →
        K η < k₀)
    (hK_gt : ∀ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Real.cos (realSphericalCapAngle n c) < inner ℝ (η : EuclideanSpace ℝ (Fin n)) v →
        k₀ < K η)
    (hK_ge : ∀ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Real.cos (realSphericalCapAngle n c) ≤ inner ℝ (η : EuclideanSpace ℝ (Fin n)) v →
        k₀ ≤ K η) :
    let κ := Real.cos (realSphericalCapAngle n c)
    let g_plus : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
      fun η ↦ 2 * (Metric.closedSphericalCap v κ).indicator (fun _ ↦ (1 : ℝ)) η - 1
    (∫ η, K η * g η ∂volume.toSphere ≤ ∫ η, K η * g_plus η ∂volume.toSphere) ∧
      (∫ η, K η * g η ∂volume.toSphere = ∫ η, K η * g_plus η ∂volume.toSphere →
        g =ᵐ[volume.toSphere] g_plus) := by
  let μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  let κ := Real.cos (realSphericalCapAngle n c)
  let S : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := Metric.closedSphericalCap v κ
  let g_plus : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    fun η ↦ 2 * S.indicator (fun _ ↦ (1 : ℝ)) η - 1
  have hgp_int : Integrable g_plus μ :=
    integrable_of_meas_bound (by omega) (measurable_capExtremal v κ) (abs_capExtremal_le_one v κ)
  have hg_int : Integrable g μ := integrable_of_meas_bound (by omega) hg_meas hg_bd
  have hdiff_int0 : ∫ η, (g_plus η - g η) ∂μ = 0 := by
    rw [integral_sub hgp_int hg_int, integral_capExtremal_eq hn hv hc, hg_int_eq, sub_self]
  let F : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun η ↦ (K η - k₀) * (g_plus η - g η)
  have hF_int : Integrable F μ := by
    have h1 := ((hK_int hgp_int).sub (hK_int hg_int)).sub ((hgp_int.sub hg_int).const_mul k₀)
    refine h1.congr (Filter.Eventually.of_forall fun η ↦ ?_)
    simp only [Pi.sub_apply, F]; ring
  have hF_eq : ∫ η, F η ∂μ = ∫ η, K η * g_plus η ∂μ - ∫ η, K η * g η ∂μ := by
    have hsplit : F = fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (K η * g_plus η - K η * g η) - k₀ * (g_plus η - g η) := by
      ext η; simp only [F]; ring
    have hsub_int : Integrable (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        K η * g_plus η - K η * g η) μ :=
      (hK_int hgp_int).sub (hK_int hg_int)
    have hk_int : Integrable (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        k₀ * (g_plus η - g η)) μ :=
      (hgp_int.sub hg_int).const_mul k₀
    rw [hsplit, integral_sub hsub_int hk_int,
      integral_sub (hK_int hgp_int) (hK_int hg_int), integral_const_mul, hdiff_int0,
      mul_zero, sub_zero]
  have hF_nonneg : ∀ η, 0 ≤ F η := fun η ↦ by
    have hg_bounds := abs_le.mp (hg_bd η)
    by_cases hη : η ∈ S
    · have hK : k₀ ≤ K η := hK_ge η (Metric.mem_closedSphericalCap.mp hη)
      have hgp : g_plus η = 1 := by simp [g_plus, hη]; norm_num
      exact mul_nonneg (sub_nonneg.mpr hK) (by linarith [hg_bounds.2])
    · have hlt : inner ℝ (η : EuclideanSpace ℝ (Fin n)) v < κ :=
        not_le.mp (fun h ↦ hη (Metric.mem_closedSphericalCap.mpr h))
      have hK : K η < k₀ := hK_lt η hlt
      have hgp : g_plus η = -1 := by simp [g_plus, hη]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hK.le) (by linarith [hg_bounds.1])
  have hle : ∫ η, K η * g η ∂μ ≤ ∫ η, K η * g_plus η ∂μ := by
    have h0 : 0 ≤ ∫ η, F η ∂μ := integral_nonneg hF_nonneg
    linarith [hF_eq]
  refine ⟨hle, fun heq ↦ ?_⟩
  have hF_zero : ∫ η, F η ∂μ = 0 := by linarith [hF_eq]
  have hF_ae : F =ᵐ[μ] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hF_nonneg)
      hF_int).mp hF_zero
  have hneq_ae := ae_toSphere_inner_ne hn hv κ
  filter_upwards [hF_ae, hneq_ae] with η hFη hne
  change g η = g_plus η
  have hK_ne : K η - k₀ ≠ 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact sub_ne_zero.mpr (hK_lt η hlt).ne
    · exact sub_ne_zero.mpr (hK_gt η hgt).ne'
  dsimp only [F, Pi.zero_apply] at hFη
  rcases mul_eq_zero.mp hFη with h0 | h0
  · exact absurd h0 hK_ne
  · linarith

private lemma ae_indicator_compl_cap {n : ℕ} (hn : 2 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (Metric.closedSphericalCap v (Real.cos (realSphericalCapAngle n (1 - c)))).indicator
          (fun _ ↦ (1 : ℝ)) η) =ᵐ[volume.toSphere]
      fun η ↦ 1 - (Metric.closedSphericalCap (-v) (Real.cos (realSphericalCapAngle n c))).indicator
        (fun _ ↦ (1 : ℝ)) η := by
  have hcos : Real.cos (realSphericalCapAngle n (1 - c)) =
      -Real.cos (realSphericalCapAngle n c) := by
    rw [realSphericalCapAngle_one_sub hn hc, Real.cos_pi_sub]
  have hnull := ae_toSphere_inner_ne hn hv (-Real.cos (realSphericalCapAngle n c))
  filter_upwards [hnull] with η hne
  rw [hcos]
  by_cases hη : η ∈ Metric.closedSphericalCap (-v) (Real.cos (realSphericalCapAngle n c))
  · have h1 : -Real.cos (realSphericalCapAngle n c) ≥ inner ℝ (η : EuclideanSpace ℝ (Fin n)) v := by
      have := Metric.mem_closedSphericalCap.mp hη
      rw [inner_neg_right] at this
      linarith
    have hnot : η ∉ Metric.closedSphericalCap v (-Real.cos (realSphericalCapAngle n c)) := by
      intro hmem
      have h2 := Metric.mem_closedSphericalCap.mp hmem
      exact hne (le_antisymm h1 h2)
    simp [hη, hnot]
  · have h1 : -Real.cos (realSphericalCapAngle n c) < inner ℝ (η : EuclideanSpace ℝ (Fin n)) v := by
      have hnot := mt Metric.mem_closedSphericalCap.mpr hη
      rw [inner_neg_right, not_le] at hnot
      linarith
    have hmem : η ∈ Metric.closedSphericalCap v (-Real.cos (realSphericalCapAngle n c)) :=
      Metric.mem_closedSphericalCap.mpr h1.le
    simp [hη, hmem]

end BurgethHelpers

/-! ### 2. Burgeth's Harmonic and Hyperbolic-Harmonic Extremal Theorems -/

section BurgethTheorems

private lemma burgeth_harmonic_upper_and_rigidity {n : ℕ} (hn : 2 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : HarmonicOnNhd h (ball 0 1))
    (hh_bd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, h x ∈ Ioo (-1 : ℝ) 1)
    {a : ℝ} (ha : h 0 = a) :
    let c : ℝ := (a + 1) / 2
    (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, h x ≤ harmonicExtremalUpper n c ‖x‖) ∧
      (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, z ≠ 0 →
        h z = harmonicExtremalUpper n c ‖z‖ →
          ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
            h x = 2 * TauCeti.ballPoissonIntegral
              ((Metric.closedSphericalCap (‖z‖⁻¹ • z)
                  (Real.cos (realSphericalCapAngle n c))).indicator
                fun _ ↦ (1 : ℝ)) x - 1) := by
  have ha_mem : a ∈ Ioo (-1 : ℝ) 1 := ha ▸ hh_bd 0 (mem_ball_self zero_lt_one)
  let c : ℝ := (a + 1) / 2
  have hc : c ∈ Ioo (0 : ℝ) 1 :=
    ⟨show 0 < (a + 1) / 2 by linarith [ha_mem.1], show (a + 1) / 2 < 1 by linarith [ha_mem.2]⟩
  have hh_abs : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, |h x| ≤ 1 := fun x hx ↦
    abs_le.mpr ⟨(hh_bd x hx).1.le, (hh_bd x hx).2.le⟩
  obtain ⟨g, hg_meas, hg_bd, hg_eq⟩ :=
    exists_ballPoissonIntegral_eq_of_harmonicOnNhd (by omega : 1 ≤ n) hh hh_abs
  have hg_int_eq :
      ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, g η ∂volume.toSphere =
        (2 * c - 1) * TauCeti.roundSphereVolume (n - 1) := by
    have h0 : a = TauCeti.ballPoissonIntegral g 0 :=
      ha.symm.trans (hg_eq (mem_ball_self zero_lt_one))
    rw [ballPoissonIntegral_zero_eq_integral_uniformSphereMeasure (by omega)] at h0
    rw [integral_toSphere_eq_roundSphereVolume_mul_uniformSphereMeasure (by omega), ← h0]
    simp only [c]; ring
  have hstep : ∀ {z : EuclideanSpace ℝ (Fin n)}, z ∈ ball 0 1 → z ≠ 0 →
      (h z ≤ harmonicExtremalUpper n c ‖z‖) ∧
        (h z = harmonicExtremalUpper n c ‖z‖ →
          ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
            h x = 2 * TauCeti.ballPoissonIntegral
              ((Metric.closedSphericalCap (‖z‖⁻¹ • z)
                  (Real.cos (realSphericalCapAngle n c))).indicator
                fun _ ↦ (1 : ℝ)) x - 1) := by
    intro z hz hz0
    let r : ℝ := ‖z‖
    have hr0 : 0 < r := norm_pos_iff.mpr hz0
    have hr1 : r < 1 := mem_ball_zero_iff.mp hz
    let v : EuclideanSpace ℝ (Fin n) := r⁻¹ • z
    have hv : ‖v‖ = 1 := by simp [v, r, norm_smul, hz0]
    have hrv : r • v = z := by simp [v, r, smul_smul, hz0]
    let κ : ℝ := Real.cos (realSphericalCapAngle n c)
    let K : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun η ↦ TauCeti.ballPoissonKernel n z η
    let k₀ : ℝ := (1 - r ^ 2) /
      (TauCeti.roundSphereVolume (n - 1) * (1 - 2 * r * κ + r ^ 2) ^ ((n : ℝ) / 2))
    have hnum_pos : 0 < 1 - r ^ 2 := by nlinarith
    have hvol_pos : 0 < TauCeti.roundSphereVolume (n - 1) := TauCeti.roundSphereVolume_pos (n - 1)
    have hexp_pos : (0 : ℝ) < (n : ℝ) / 2 := by
      have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
    have hden_κ_pos : 0 < 1 - 2 * r * κ + r ^ 2 :=
      radial_denom_pos_of_mem_Ioo hr0 hr1 (Real.cos_le_one _)
    have hden_η_pos : ∀ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        0 < 1 - 2 * r * inner ℝ (η : EuclideanSpace ℝ (Fin n)) v + r ^ 2 := fun η ↦ by
      have hle : inner ℝ (η : EuclideanSpace ℝ (Fin n)) v ≤ 1 := by
        have h := real_inner_le_norm (η : EuclideanSpace ℝ (Fin n)) v
        simpa [norm_eq_of_mem_sphere η, hv] using h
      exact radial_denom_pos_of_mem_Ioo hr0 hr1 hle
    have hK_eq : ∀ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        K η = (1 - r ^ 2) /
          (TauCeti.roundSphereVolume (n - 1) *
            (1 - 2 * r * inner ℝ (η : EuclideanSpace ℝ (Fin n)) v + r ^ 2) ^ ((n : ℝ) / 2)) :=
      fun η ↦ by
        dsimp only [K]
        rw [← hrv, ballPoissonKernel_radial_eq (by omega) r hv η]
    have hK_lt : ∀ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        inner ℝ (η : EuclideanSpace ℝ (Fin n)) v < κ → K η < k₀ := fun η hlt ↦ by
      rw [hK_eq η]
      have hbase : 1 - 2 * r * κ + r ^ 2 <
          1 - 2 * r * inner ℝ (η : EuclideanSpace ℝ (Fin n)) v + r ^ 2 := by nlinarith
      have hrpow : (1 - 2 * r * κ + r ^ 2) ^ ((n : ℝ) / 2) <
          (1 - 2 * r * inner ℝ (η : EuclideanSpace ℝ (Fin n)) v + r ^ 2) ^ ((n : ℝ) / 2) :=
        Real.rpow_lt_rpow hden_κ_pos.le hbase hexp_pos
      exact div_lt_div_of_pos_left hnum_pos
        (mul_pos hvol_pos (Real.rpow_pos_of_pos hden_κ_pos _))
        (mul_lt_mul_of_pos_left hrpow hvol_pos)
    have hK_gt : ∀ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        κ < inner ℝ (η : EuclideanSpace ℝ (Fin n)) v → k₀ < K η := fun η hgt ↦ by
      rw [hK_eq η]
      have hbase : 1 - 2 * r * inner ℝ (η : EuclideanSpace ℝ (Fin n)) v + r ^ 2 <
          1 - 2 * r * κ + r ^ 2 := by nlinarith
      have hrpow : (1 - 2 * r * inner ℝ (η : EuclideanSpace ℝ (Fin n)) v + r ^ 2) ^ ((n : ℝ) / 2) <
          (1 - 2 * r * κ + r ^ 2) ^ ((n : ℝ) / 2) :=
        Real.rpow_lt_rpow (hden_η_pos η).le hbase hexp_pos
      exact div_lt_div_of_pos_left hnum_pos
        (mul_pos hvol_pos (Real.rpow_pos_of_pos (hden_η_pos η) _))
        (mul_lt_mul_of_pos_left hrpow hvol_pos)
    have hK_ge : ∀ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        κ ≤ inner ℝ (η : EuclideanSpace ℝ (Fin n)) v → k₀ ≤ K η := fun η hle ↦ by
      rw [hK_eq η]
      have hbase : 1 - 2 * r * inner ℝ (η : EuclideanSpace ℝ (Fin n)) v + r ^ 2 ≤
          1 - 2 * r * κ + r ^ 2 := by nlinarith
      have hrpow : (1 - 2 * r * inner ℝ (η : EuclideanSpace ℝ (Fin n)) v + r ^ 2) ^ ((n : ℝ) / 2) ≤
          (1 - 2 * r * κ + r ^ 2) ^ ((n : ℝ) / 2) :=
        Real.rpow_le_rpow (hden_η_pos η).le hbase hexp_pos.le
      exact div_le_div_of_nonneg_left hnum_pos.le
        (mul_pos hvol_pos (Real.rpow_pos_of_pos (hden_η_pos η) _))
        (mul_le_mul_of_nonneg_left hrpow hvol_pos.le)
    have hmain := burgeth_kernel_upper_and_rigidity hn hv hc k₀ hg_meas hg_bd hg_int_eq
      (fun hf ↦ TauCeti.integrable_ballPoissonKernel_mul hf) hK_lt hK_gt hK_ge
    let S : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := Metric.closedSphericalCap v κ
    let g_plus : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
      fun η ↦ 2 * S.indicator (fun _ ↦ (1 : ℝ)) η - 1
    have hS : MeasurableSet S := (Metric.isClosed_closedSphericalCap v κ).measurableSet
    have h_ind_int : Integrable (S.indicator fun _ ↦ (1 : ℝ)) volume.toSphere := by
      have : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
        isFiniteMeasure_toSphere (by omega)
      exact (integrable_const (1 : ℝ)).indicator hS
    have h_gp_eval : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        TauCeti.ballPoissonIntegral g_plus x =
          2 * TauCeti.ballPoissonIntegral (S.indicator fun _ ↦ (1 : ℝ)) x - 1 := fun x hx ↦ by
      have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
      have hlin : (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            TauCeti.ballPoissonKernel n x η * g_plus η) =
          fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            2 * (TauCeti.ballPoissonKernel n x η * S.indicator (fun _ ↦ (1 : ℝ)) η) -
              TauCeti.ballPoissonKernel n x η * (1 : ℝ) := by
        ext η; simp only [g_plus]; ring
      rw [TauCeti.ballPoissonIntegral_def, hlin,
        integral_sub ((TauCeti.integrable_ballPoissonKernel_mul h_ind_int).const_mul 2)
          (TauCeti.integrable_ballPoissonKernel_mul (integrable_const 1)),
        integral_const_mul, ← TauCeti.ballPoissonIntegral_def, ← TauCeti.ballPoissonIntegral_def,
        TauCeti.ballPoissonIntegral_const (by omega) hx1 1]
    have h_ext : harmonicExtremalUpper n c ‖z‖ = ∫ η, K η * g_plus η ∂volume.toSphere := by
      rw [harmonicExtremalUpper_norm_eq_ballPoissonIntegral hn hc hz0 hr1,
        ← h_gp_eval z hz, TauCeti.ballPoissonIntegral_def]
    have h_hz : h z = ∫ η, K η * g η ∂volume.toSphere := by
      rw [hg_eq hz, TauCeti.ballPoissonIntegral_def]
    refine ⟨?_, fun heq x hx ↦ ?_⟩
    · rw [h_hz, h_ext]; exact hmain.1
    · have hae : g =ᵐ[volume.toSphere] g_plus := hmain.2 (by rw [← h_hz, ← h_ext, heq])
      rw [hg_eq hx, TauCeti.ballPoissonIntegral_def]
      have hcongr : ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            TauCeti.ballPoissonKernel n x η * g η ∂volume.toSphere =
          ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            TauCeti.ballPoissonKernel n x η * g_plus η ∂volume.toSphere :=
        integral_congr_ae (Filter.EventuallyEq.mul Filter.EventuallyEq.rfl hae)
      rw [hcongr, ← TauCeti.ballPoissonIntegral_def, h_gp_eval x hx]
  refine ⟨fun x hx ↦ ?_, fun z hz hz0 heq ↦ (hstep hz hz0).2 heq⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [norm_zero, harmonicExtremalUpper_zero hn hc, ha]
    simp only [c]; linarith
  · exact (hstep hx hx0).1

/-- **Burgeth's theorem for harmonic functions (`SchNM_MM_Malay.tex:982-985`)**: for `2 ≤ n` and
any harmonic function `h : Bⁿ → (-1, 1)` with `h 0 = a`, setting `c = (a + 1) / 2`, we have
`m_c^n(‖x‖) ≤ h x ≤ M_c^n(‖x‖)` for every `x ∈ Bⁿ`. -/
theorem burgeth_harmonic {n : ℕ} (hn : 2 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : HarmonicOnNhd h (ball 0 1))
    (hh_bd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, h x ∈ Ioo (-1 : ℝ) 1)
    {a : ℝ} (ha : h 0 = a) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 1) :
    let c : ℝ := (a + 1) / 2
    harmonicExtremalLower n c ‖x‖ ≤ h x ∧ h x ≤ harmonicExtremalUpper n c ‖x‖ := by
  have ha_mem : a ∈ Ioo (-1 : ℝ) 1 := ha ▸ hh_bd 0 (mem_ball_self zero_lt_one)
  have hc : (a + 1) / 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [ha_mem.1], by linarith [ha_mem.2]⟩
  have hup := (burgeth_harmonic_upper_and_rigidity hn hh hh_bd ha).1 x hx
  have hneg_bd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, (-h) y ∈ Ioo (-1 : ℝ) 1 :=
    fun y hy ↦ by
      simp only [Pi.neg_apply]
      exact ⟨by linarith [(hh_bd y hy).2], by linarith [(hh_bd y hy).1]⟩
  have hlo0 := (burgeth_harmonic_upper_and_rigidity hn hh.neg hneg_bd
    (show (-h) 0 = -a by simp [ha])).1 x hx
  have hc' : (-a + 1) / 2 = 1 - (a + 1) / 2 := by ring
  rw [hc', Pi.neg_apply, neg_le] at hlo0
  dsimp only
  rw [harmonicExtremalLower_eq_neg_harmonicExtremalUpper_complement hn hc (norm_nonneg x)
    (mem_ball_zero_iff.mp hx)]
  exact ⟨hlo0, hup⟩

/-- **Burgeth right-equality rigidity for harmonic functions (`SchNM_MM_Malay.tex:986-991`)**: if
`h z = M_{(a+1)/2}^n(‖z‖)` at some `z ∈ Bⁿ \ {0}`, then `h = 2 P[χ_{S(c, z/‖z‖)}] - 1` on `Bⁿ`. -/
theorem burgeth_harmonic_eq_right {n : ℕ} (hn : 2 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : HarmonicOnNhd h (ball 0 1))
    (hh_bd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, h x ∈ Ioo (-1 : ℝ) 1)
    {a : ℝ} (ha : h 0 = a) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 1)
    (hz0 : z ≠ 0) (heq : h z = harmonicExtremalUpper n ((a + 1) / 2) ‖z‖) :
    ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      h x = 2 * TauCeti.ballPoissonIntegral
        ((Metric.closedSphericalCap (‖z‖⁻¹ • z)
            (Real.cos (realSphericalCapAngle n ((a + 1) / 2)))).indicator
          fun _ ↦ (1 : ℝ)) x - 1 :=
  (burgeth_harmonic_upper_and_rigidity hn hh hh_bd ha).2 z hz hz0 heq

/-- **Burgeth left-equality rigidity for harmonic functions (`SchNM_MM_Malay.tex:986-991`)**: if
`h z = m_{(a+1)/2}^n(‖z‖)` at some `z ∈ Bⁿ \ {0}`, then `h = 2 P[χ_{S(c, -z/‖z‖)}] - 1` on `Bⁿ`. -/
theorem burgeth_harmonic_eq_left {n : ℕ} (hn : 2 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : HarmonicOnNhd h (ball 0 1))
    (hh_bd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, h x ∈ Ioo (-1 : ℝ) 1)
    {a : ℝ} (ha : h 0 = a) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 1)
    (hz0 : z ≠ 0) (heq : h z = harmonicExtremalLower n ((a + 1) / 2) ‖z‖) :
    ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      h x = 2 * TauCeti.ballPoissonIntegral
        ((Metric.closedSphericalCap (-(‖z‖⁻¹ • z))
            (Real.cos (realSphericalCapAngle n ((a + 1) / 2)))).indicator
          fun _ ↦ (1 : ℝ)) x - 1 := by
  have ha_mem : a ∈ Ioo (-1 : ℝ) 1 := ha ▸ hh_bd 0 (mem_ball_self zero_lt_one)
  let c : ℝ := (a + 1) / 2
  have hc : c ∈ Ioo (0 : ℝ) 1 :=
    ⟨show 0 < (a + 1) / 2 by linarith [ha_mem.1], show (a + 1) / 2 < 1 by linarith [ha_mem.2]⟩
  have hneg_bd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, (-h) y ∈ Ioo (-1 : ℝ) 1 :=
    fun y hy ↦ by
      simp only [Pi.neg_apply]
      exact ⟨by linarith [(hh_bd y hy).2], by linarith [(hh_bd y hy).1]⟩
  have heq_neg : (-h) z = harmonicExtremalUpper n ((-a + 1) / 2) ‖z‖ := by
    rw [show (-a + 1) / 2 = 1 - c by simp only [c]; ring, Pi.neg_apply, heq,
      harmonicExtremalLower_eq_neg_harmonicExtremalUpper_complement hn hc (norm_nonneg z)
        (mem_ball_zero_iff.mp hz), neg_neg]
  have hrig := burgeth_harmonic_eq_right hn hh.neg hneg_bd
    (show (-h) 0 = -a by simp [ha]) hz hz0 heq_neg
  have hv : ‖‖z‖⁻¹ • z‖ = 1 := by simp [norm_smul, hz0]
  have hae := ae_indicator_compl_cap hn hv hc
  intro x hx
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hrigx := hrig x hx
  rw [Pi.neg_apply, show (-a + 1) / 2 = 1 - c by simp only [c]; ring] at hrigx
  have hP_eq :
      TauCeti.ballPoissonIntegral
          ((Metric.closedSphericalCap (‖z‖⁻¹ • z)
              (Real.cos (realSphericalCapAngle n (1 - c)))).indicator fun _ ↦ (1 : ℝ)) x =
        1 - TauCeti.ballPoissonIntegral
          ((Metric.closedSphericalCap (-(‖z‖⁻¹ • z))
              (Real.cos (realSphericalCapAngle n c))).indicator fun _ ↦ (1 : ℝ)) x := by
    let Sneg : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      Metric.closedSphericalCap (-(‖z‖⁻¹ • z)) (Real.cos (realSphericalCapAngle n c))
    have hSneg : MeasurableSet Sneg := (Metric.isClosed_closedSphericalCap _ _).measurableSet
    have : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
      isFiniteMeasure_toSphere (by omega)
    have hintS : Integrable (Sneg.indicator fun _ ↦ (1 : ℝ)) volume.toSphere :=
      (integrable_const (1 : ℝ)).indicator hSneg
    have hcongr :
        (∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            TauCeti.ballPoissonKernel n x η *
              (Metric.closedSphericalCap (‖z‖⁻¹ • z)
                (Real.cos (realSphericalCapAngle n (1 - c)))).indicator
                (fun _ ↦ (1 : ℝ)) η ∂volume.toSphere) =
          ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            TauCeti.ballPoissonKernel n x η *
              (1 - Sneg.indicator (fun _ ↦ (1 : ℝ)) η) ∂volume.toSphere := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with η hη
      rw [hη]
    have hsub : (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          TauCeti.ballPoissonKernel n x η * (1 - Sneg.indicator (fun _ ↦ (1 : ℝ)) η)) =
        fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          TauCeti.ballPoissonKernel n x η * (1 : ℝ) -
            TauCeti.ballPoissonKernel n x η * Sneg.indicator (fun _ ↦ (1 : ℝ)) η := by
      ext η; ring
    rw [TauCeti.ballPoissonIntegral_def, hcongr, hsub,
      integral_sub (TauCeti.integrable_ballPoissonKernel_mul (integrable_const 1))
        (TauCeti.integrable_ballPoissonKernel_mul hintS),
      ← TauCeti.ballPoissonIntegral_def, TauCeti.ballPoissonIntegral_const (by omega) hx1 1,
      ← TauCeti.ballPoissonIntegral_def]
  rw [hP_eq] at hrigx
  linarith

private lemma burgeth_hyperbolic_upper_and_rigidity {n : ℕ} (hn : 2 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : IsHyperbolicHarmonicOn n h (ball 0 1))
    (hh_bd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, h x ∈ Ioo (-1 : ℝ) 1)
    {a : ℝ} (ha : h 0 = a) :
    let c : ℝ := (a + 1) / 2
    (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, h x ≤ hyperbolicExtremalUpper n c ‖x‖) ∧
      (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, z ≠ 0 →
        h z = hyperbolicExtremalUpper n c ‖z‖ →
          ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
            h x = 2 * hyperbolicPoissonIntegral
              ((Metric.closedSphericalCap (‖z‖⁻¹ • z)
                  (Real.cos (realSphericalCapAngle n c))).indicator
                fun _ ↦ (1 : ℝ)) x - 1) := by
  have ha_mem : a ∈ Ioo (-1 : ℝ) 1 := ha ▸ hh_bd 0 (mem_ball_self zero_lt_one)
  let c : ℝ := (a + 1) / 2
  have hc : c ∈ Ioo (0 : ℝ) 1 :=
    ⟨show 0 < (a + 1) / 2 by linarith [ha_mem.1], show (a + 1) / 2 < 1 by linarith [ha_mem.2]⟩
  have hh_abs : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, |h x| ≤ 1 := fun x hx ↦
    abs_le.mpr ⟨(hh_bd x hx).1.le, (hh_bd x hx).2.le⟩
  obtain ⟨g, hg_meas, hg_bd, hg_eq⟩ :=
    exists_hyperbolicPoissonIntegral_eq_of_isHyperbolicHarmonicOn hn hh hh_abs
  have hg_int_eq :
      ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, g η ∂volume.toSphere =
        (2 * c - 1) * TauCeti.roundSphereVolume (n - 1) := by
    have h0 : a = hyperbolicPoissonIntegral g 0 := ha.symm.trans (hg_eq (mem_ball_self zero_lt_one))
    rw [hyperbolicPoissonIntegral_zero_eq_integral_uniformSphereMeasure (by omega)] at h0
    rw [integral_toSphere_eq_roundSphereVolume_mul_uniformSphereMeasure (by omega), ← h0]
    simp only [c]; ring
  have hstep : ∀ {z : EuclideanSpace ℝ (Fin n)}, z ∈ ball 0 1 → z ≠ 0 →
      (h z ≤ hyperbolicExtremalUpper n c ‖z‖) ∧
        (h z = hyperbolicExtremalUpper n c ‖z‖ →
          ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
            h x = 2 * hyperbolicPoissonIntegral
              ((Metric.closedSphericalCap (‖z‖⁻¹ • z)
                  (Real.cos (realSphericalCapAngle n c))).indicator
                fun _ ↦ (1 : ℝ)) x - 1) := by
    intro z hz hz0
    let r : ℝ := ‖z‖
    have hr0 : 0 < r := norm_pos_iff.mpr hz0
    have hr1 : r < 1 := mem_ball_zero_iff.mp hz
    let v : EuclideanSpace ℝ (Fin n) := r⁻¹ • z
    have hv : ‖v‖ = 1 := by simp [v, r, norm_smul, hz0]
    have hrv : r • v = z := by simp [v, r, smul_smul, hz0]
    let κ : ℝ := Real.cos (realSphericalCapAngle n c)
    let K : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun η ↦ hyperbolicPoissonKernel n z η
    let k₀ : ℝ := (1 - r ^ 2) ^ (n - 1) /
      (TauCeti.roundSphereVolume (n - 1) * (1 - 2 * r * κ + r ^ 2) ^ (n - 1))
    have hnum_pos : 0 < (1 - r ^ 2) ^ (n - 1) := pow_pos (by nlinarith) _
    have hvol_pos : 0 < TauCeti.roundSphereVolume (n - 1) := TauCeti.roundSphereVolume_pos (n - 1)
    have hn1_pos : 0 < n - 1 := by omega
    have hden_κ_pos : 0 < 1 - 2 * r * κ + r ^ 2 :=
      radial_denom_pos_of_mem_Ioo hr0 hr1 (Real.cos_le_one _)
    have hden_η_pos : ∀ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        0 < 1 - 2 * r * inner ℝ (η : EuclideanSpace ℝ (Fin n)) v + r ^ 2 := fun η ↦ by
      have hle : inner ℝ (η : EuclideanSpace ℝ (Fin n)) v ≤ 1 := by
        have h := real_inner_le_norm (η : EuclideanSpace ℝ (Fin n)) v
        simpa [norm_eq_of_mem_sphere η, hv] using h
      exact radial_denom_pos_of_mem_Ioo hr0 hr1 hle
    have hK_eq : ∀ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        K η = (1 - r ^ 2) ^ (n - 1) /
          (TauCeti.roundSphereVolume (n - 1) *
            (1 - 2 * r * inner ℝ (η : EuclideanSpace ℝ (Fin n)) v + r ^ 2) ^ (n - 1)) :=
      fun η ↦ by
        dsimp only [K]
        rw [← hrv, hyperbolicPoissonKernel_radial_eq r hv η]
    have hK_lt : ∀ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        inner ℝ (η : EuclideanSpace ℝ (Fin n)) v < κ → K η < k₀ := fun η hlt ↦ by
      rw [hK_eq η]
      have hbase : 1 - 2 * r * κ + r ^ 2 <
          1 - 2 * r * inner ℝ (η : EuclideanSpace ℝ (Fin n)) v + r ^ 2 := by nlinarith
      have hpow : (1 - 2 * r * κ + r ^ 2) ^ (n - 1) <
          (1 - 2 * r * inner ℝ (η : EuclideanSpace ℝ (Fin n)) v + r ^ 2) ^ (n - 1) :=
        pow_lt_pow_left₀ hbase hden_κ_pos.le hn1_pos.ne'
      exact div_lt_div_of_pos_left hnum_pos
        (mul_pos hvol_pos (pow_pos hden_κ_pos _))
        (mul_lt_mul_of_pos_left hpow hvol_pos)
    have hK_gt : ∀ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        κ < inner ℝ (η : EuclideanSpace ℝ (Fin n)) v → k₀ < K η := fun η hgt ↦ by
      rw [hK_eq η]
      have hbase : 1 - 2 * r * inner ℝ (η : EuclideanSpace ℝ (Fin n)) v + r ^ 2 <
          1 - 2 * r * κ + r ^ 2 := by nlinarith
      have hpow : (1 - 2 * r * inner ℝ (η : EuclideanSpace ℝ (Fin n)) v + r ^ 2) ^ (n - 1) <
          (1 - 2 * r * κ + r ^ 2) ^ (n - 1) :=
        pow_lt_pow_left₀ hbase (hden_η_pos η).le hn1_pos.ne'
      exact div_lt_div_of_pos_left hnum_pos
        (mul_pos hvol_pos (pow_pos (hden_η_pos η) _))
        (mul_lt_mul_of_pos_left hpow hvol_pos)
    have hK_ge : ∀ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        κ ≤ inner ℝ (η : EuclideanSpace ℝ (Fin n)) v → k₀ ≤ K η := fun η hle ↦ by
      rw [hK_eq η]
      have hbase : 1 - 2 * r * inner ℝ (η : EuclideanSpace ℝ (Fin n)) v + r ^ 2 ≤
          1 - 2 * r * κ + r ^ 2 := by nlinarith
      have hpow : (1 - 2 * r * inner ℝ (η : EuclideanSpace ℝ (Fin n)) v + r ^ 2) ^ (n - 1) ≤
          (1 - 2 * r * κ + r ^ 2) ^ (n - 1) :=
        pow_le_pow_left₀ (hden_η_pos η).le hbase _
      exact div_le_div_of_nonneg_left hnum_pos.le
        (mul_pos hvol_pos (pow_pos (hden_η_pos η) _))
        (mul_le_mul_of_nonneg_left hpow hvol_pos.le)
    have hmain := burgeth_kernel_upper_and_rigidity hn hv hc k₀ hg_meas hg_bd hg_int_eq
      (fun hf ↦ integrable_hyperbolicPoissonKernel_mul hf hr1.ne) hK_lt hK_gt hK_ge
    let S : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := Metric.closedSphericalCap v κ
    let g_plus : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
      fun η ↦ 2 * S.indicator (fun _ ↦ (1 : ℝ)) η - 1
    have hS : MeasurableSet S := (Metric.isClosed_closedSphericalCap v κ).measurableSet
    have h_ind_int : Integrable (S.indicator fun _ ↦ (1 : ℝ)) volume.toSphere := by
      have : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
        isFiniteMeasure_toSphere (by omega)
      exact (integrable_const (1 : ℝ)).indicator hS
    have h_gp_eval : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        hyperbolicPoissonIntegral g_plus x =
          2 * hyperbolicPoissonIntegral (S.indicator fun _ ↦ (1 : ℝ)) x - 1 := fun x hx ↦ by
      have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
      have hlin : (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            hyperbolicPoissonKernel n x η * g_plus η) =
          fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            2 * (hyperbolicPoissonKernel n x η * S.indicator (fun _ ↦ (1 : ℝ)) η) -
              hyperbolicPoissonKernel n x η * (1 : ℝ) := by
        ext η; simp only [g_plus]; ring
      rw [hyperbolicPoissonIntegral_def, hlin,
        integral_sub ((integrable_hyperbolicPoissonKernel_mul h_ind_int hx1.ne).const_mul 2)
          (integrable_hyperbolicPoissonKernel_mul (integrable_const 1) hx1.ne),
        integral_const_mul, ← hyperbolicPoissonIntegral_def, ← hyperbolicPoissonIntegral_def,
        hyperbolicPoissonIntegral_const (by omega) hx1 1]
    have h_ext : hyperbolicExtremalUpper n c ‖z‖ = ∫ η, K η * g_plus η ∂volume.toSphere := by
      rw [hyperbolicExtremalUpper_norm_eq_hyperbolicPoissonIntegral hn hc hz0 hr1,
        ← h_gp_eval z hz, hyperbolicPoissonIntegral_def]
    have h_hz : h z = ∫ η, K η * g η ∂volume.toSphere := by
      rw [hg_eq hz, hyperbolicPoissonIntegral_def]
    refine ⟨?_, fun heq x hx ↦ ?_⟩
    · rw [h_hz, h_ext]; exact hmain.1
    · have hae : g =ᵐ[volume.toSphere] g_plus := hmain.2 (by rw [← h_hz, ← h_ext, heq])
      rw [hg_eq hx, hyperbolicPoissonIntegral_def]
      have hcongr : ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            hyperbolicPoissonKernel n x η * g η ∂volume.toSphere =
          ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            hyperbolicPoissonKernel n x η * g_plus η ∂volume.toSphere :=
        integral_congr_ae (Filter.EventuallyEq.mul Filter.EventuallyEq.rfl hae)
      rw [hcongr, ← hyperbolicPoissonIntegral_def, h_gp_eval x hx]
  refine ⟨fun x hx ↦ ?_, fun z hz hz0 heq ↦ (hstep hz hz0).2 heq⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [norm_zero, hyperbolicExtremalUpper_zero hn hc, ha]
    simp only [c]; linarith
  · exact (hstep hx hx0).1

/-- **Burgeth's theorem for hyperbolic-harmonic functions (`SchNM_MM_Malay.tex:982-985`)**: for
`2 ≤ n` and any hyperbolic-harmonic function `h : Bⁿ → (-1, 1)` with `h 0 = a`, setting
`c = (a + 1) / 2`, we have `m_c^n(‖x‖) ≤ h x ≤ M_c^n(‖x‖)` for every `x ∈ Bⁿ`. -/
theorem burgeth_hyperbolic {n : ℕ} (hn : 2 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : IsHyperbolicHarmonicOn n h (ball 0 1))
    (hh_bd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, h x ∈ Ioo (-1 : ℝ) 1)
    {a : ℝ} (ha : h 0 = a) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 1) :
    let c : ℝ := (a + 1) / 2
    hyperbolicExtremalLower n c ‖x‖ ≤ h x ∧ h x ≤ hyperbolicExtremalUpper n c ‖x‖ := by
  have ha_mem : a ∈ Ioo (-1 : ℝ) 1 := ha ▸ hh_bd 0 (mem_ball_self zero_lt_one)
  have hc : (a + 1) / 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [ha_mem.1], by linarith [ha_mem.2]⟩
  have hup := (burgeth_hyperbolic_upper_and_rigidity hn hh hh_bd ha).1 x hx
  have hneg_bd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, (-h) y ∈ Ioo (-1 : ℝ) 1 :=
    fun y hy ↦ by
      simp only [Pi.neg_apply]
      exact ⟨by linarith [(hh_bd y hy).2], by linarith [(hh_bd y hy).1]⟩
  have hlo0 := (burgeth_hyperbolic_upper_and_rigidity hn hh.neg hneg_bd
    (show (-h) 0 = -a by simp [ha])).1 x hx
  have hc' : (-a + 1) / 2 = 1 - (a + 1) / 2 := by ring
  rw [hc', Pi.neg_apply, neg_le] at hlo0
  dsimp only
  rw [hyperbolicExtremalLower_eq_neg_hyperbolicExtremalUpper_complement hn hc (norm_nonneg x)
    (mem_ball_zero_iff.mp hx)]
  exact ⟨hlo0, hup⟩

/-- **Burgeth right-equality rigidity for hyperbolic-harmonic functions
(`SchNM_MM_Malay.tex:986-991`)**: if `h z = M_{(a+1)/2}^n(‖z‖)` at some `z ∈ Bⁿ \ {0}`, then
`h = 2 P_hyp[χ_{S(c, z/‖z‖)}] - 1` on `Bⁿ`. -/
theorem burgeth_hyperbolic_eq_right {n : ℕ} (hn : 2 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : IsHyperbolicHarmonicOn n h (ball 0 1))
    (hh_bd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, h x ∈ Ioo (-1 : ℝ) 1)
    {a : ℝ} (ha : h 0 = a) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 1)
    (hz0 : z ≠ 0) (heq : h z = hyperbolicExtremalUpper n ((a + 1) / 2) ‖z‖) :
    ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      h x = 2 * hyperbolicPoissonIntegral
        ((Metric.closedSphericalCap (‖z‖⁻¹ • z)
            (Real.cos (realSphericalCapAngle n ((a + 1) / 2)))).indicator
          fun _ ↦ (1 : ℝ)) x - 1 :=
  (burgeth_hyperbolic_upper_and_rigidity hn hh hh_bd ha).2 z hz hz0 heq

/-- **Burgeth left-equality rigidity for hyperbolic-harmonic functions
(`SchNM_MM_Malay.tex:986-991`)**: if `h z = m_{(a+1)/2}^n(‖z‖)` at some `z ∈ Bⁿ \ {0}`, then
`h = 2 P_hyp[χ_{S(c, -z/‖z‖)}] - 1` on `Bⁿ`. -/
theorem burgeth_hyperbolic_eq_left {n : ℕ} (hn : 2 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : IsHyperbolicHarmonicOn n h (ball 0 1))
    (hh_bd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, h x ∈ Ioo (-1 : ℝ) 1)
    {a : ℝ} (ha : h 0 = a) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 1)
    (hz0 : z ≠ 0) (heq : h z = hyperbolicExtremalLower n ((a + 1) / 2) ‖z‖) :
    ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      h x = 2 * hyperbolicPoissonIntegral
        ((Metric.closedSphericalCap (-(‖z‖⁻¹ • z))
            (Real.cos (realSphericalCapAngle n ((a + 1) / 2)))).indicator
          fun _ ↦ (1 : ℝ)) x - 1 := by
  have ha_mem : a ∈ Ioo (-1 : ℝ) 1 := ha ▸ hh_bd 0 (mem_ball_self zero_lt_one)
  let c : ℝ := (a + 1) / 2
  have hc : c ∈ Ioo (0 : ℝ) 1 :=
    ⟨show 0 < (a + 1) / 2 by linarith [ha_mem.1], show (a + 1) / 2 < 1 by linarith [ha_mem.2]⟩
  have hneg_bd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, (-h) y ∈ Ioo (-1 : ℝ) 1 :=
    fun y hy ↦ by
      simp only [Pi.neg_apply]
      exact ⟨by linarith [(hh_bd y hy).2], by linarith [(hh_bd y hy).1]⟩
  have heq_neg : (-h) z = hyperbolicExtremalUpper n ((-a + 1) / 2) ‖z‖ := by
    rw [show (-a + 1) / 2 = 1 - c by simp only [c]; ring, Pi.neg_apply, heq,
      hyperbolicExtremalLower_eq_neg_hyperbolicExtremalUpper_complement hn hc (norm_nonneg z)
        (mem_ball_zero_iff.mp hz), neg_neg]
  have hrig := burgeth_hyperbolic_eq_right hn hh.neg hneg_bd
    (show (-h) 0 = -a by simp [ha]) hz hz0 heq_neg
  have hv : ‖‖z‖⁻¹ • z‖ = 1 := by simp [norm_smul, hz0]
  have hae := ae_indicator_compl_cap hn hv hc
  intro x hx
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hrigx := hrig x hx
  rw [Pi.neg_apply, show (-a + 1) / 2 = 1 - c by simp only [c]; ring] at hrigx
  have hP_eq :
      hyperbolicPoissonIntegral
          ((Metric.closedSphericalCap (‖z‖⁻¹ • z)
              (Real.cos (realSphericalCapAngle n (1 - c)))).indicator fun _ ↦ (1 : ℝ)) x =
        1 - hyperbolicPoissonIntegral
          ((Metric.closedSphericalCap (-(‖z‖⁻¹ • z))
              (Real.cos (realSphericalCapAngle n c))).indicator fun _ ↦ (1 : ℝ)) x := by
    let Sneg : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      Metric.closedSphericalCap (-(‖z‖⁻¹ • z)) (Real.cos (realSphericalCapAngle n c))
    have hSneg : MeasurableSet Sneg := (Metric.isClosed_closedSphericalCap _ _).measurableSet
    have : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
      isFiniteMeasure_toSphere (by omega)
    have hintS : Integrable (Sneg.indicator fun _ ↦ (1 : ℝ)) volume.toSphere :=
      (integrable_const (1 : ℝ)).indicator hSneg
    have hcongr :
        (∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            hyperbolicPoissonKernel n x η *
              (Metric.closedSphericalCap (‖z‖⁻¹ • z)
                (Real.cos (realSphericalCapAngle n (1 - c)))).indicator
                (fun _ ↦ (1 : ℝ)) η ∂volume.toSphere) =
          ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            hyperbolicPoissonKernel n x η *
              (1 - Sneg.indicator (fun _ ↦ (1 : ℝ)) η) ∂volume.toSphere := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with η hη
      rw [hη]
    have hsub : (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          hyperbolicPoissonKernel n x η * (1 - Sneg.indicator (fun _ ↦ (1 : ℝ)) η)) =
        fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          hyperbolicPoissonKernel n x η * (1 : ℝ) -
            hyperbolicPoissonKernel n x η * Sneg.indicator (fun _ ↦ (1 : ℝ)) η := by
      ext η; ring
    rw [hyperbolicPoissonIntegral_def, hcongr, hsub,
      integral_sub (integrable_hyperbolicPoissonKernel_mul (integrable_const 1) hx1.ne)
        (integrable_hyperbolicPoissonKernel_mul hintS hx1.ne),
      ← hyperbolicPoissonIntegral_def, hyperbolicPoissonIntegral_const (by omega) hx1 1,
      ← hyperbolicPoissonIntegral_def]
  rw [hP_eq] at hrigx
  linarith

end BurgethTheorems

/-! ### 3. Kalaj's Extremal Function and Higher-Dimensional Schwarz Lemma (`\label{kalaj 1.4}`) -/

section KalajSchwarz

/-- The north pole `N = (0, ..., 0, 1)` on the unit sphere `S^{n-1} ⊂ ℝⁿ` (`2 ≤ n`). -/
def kalajNorthPole (n : ℕ) (hn : 2 ≤ n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ)

theorem kalajNorthPole_def (n : ℕ) (hn : 2 ≤ n) :
    kalajNorthPole n hn = EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ) := by
  rfl

@[simp]
theorem norm_kalajNorthPole {n : ℕ} (hn : 2 ≤ n) : ‖kalajNorthPole n hn‖ = 1 := by
  simp [kalajNorthPole_def]

@[simp]
theorem inner_kalajNorthPole {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (kalajNorthPole n hn) = x ⟨n - 1, by omega⟩ := by
  rw [kalajNorthPole_def, EuclideanSpace.inner_single_right, conj_trivial, one_mul]

/-- Kalaj's extremal harmonic function `U(x) = P[χ_{S^+} - χ_{S^-}](x)` on `Bⁿ` (`2 ≤ n`),
where `S^+ = {η ∈ S^{n-1} | ηₙ ≥ 0}` and `S^- = {η ∈ S^{n-1} | ηₙ ≤ 0}`
(`SchNM_MM_Malay.tex:706-710`, `\label{kalaj 1.5}`). -/
def kalajUpperExtremal (n : ℕ) (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  TauCeti.ballPoissonIntegral
    (({η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        0 ≤ (η : EuclideanSpace ℝ (Fin n)) ⟨n - 1, by omega⟩}.indicator fun _ ↦ (1 : ℝ)) -
      ({η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        (η : EuclideanSpace ℝ (Fin n)) ⟨n - 1, by omega⟩ ≤ 0}.indicator fun _ ↦ (1 : ℝ))) x

theorem kalajUpperExtremal_def (n : ℕ) (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    kalajUpperExtremal n hn x =
      TauCeti.ballPoissonIntegral
        (({η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
            0 ≤ (η : EuclideanSpace ℝ (Fin n)) ⟨n - 1, by omega⟩}.indicator fun _ ↦ (1 : ℝ)) -
          ({η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
            (η : EuclideanSpace ℝ (Fin n)) ⟨n - 1, by omega⟩ ≤ 0}.indicator
            fun _ ↦ (1 : ℝ))) x := by
  rfl

/-- `kalajUpperExtremal n hn` is harmonic on the unit ball `ball 0 1 ⊂ ℝⁿ`. -/
theorem harmonicOnNhd_kalajUpperExtremal {n : ℕ} (hn : 2 ≤ n) :
    HarmonicOnNhd (kalajUpperExtremal n hn) (ball 0 1) := by
  have hsub : ball (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ :=
    fun x hx hmem ↦ (mem_ball_zero_iff.mp hx).ne (mem_sphere_zero_iff_norm.mp hmem)
  have hfun : kalajUpperExtremal n hn =
      TauCeti.ballPoissonIntegral
        (({η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
            0 ≤ (η : EuclideanSpace ℝ (Fin n)) ⟨n - 1, by omega⟩}.indicator fun _ ↦ (1 : ℝ)) -
          ({η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
            (η : EuclideanSpace ℝ (Fin n)) ⟨n - 1, by omega⟩ ≤ 0}.indicator
            fun _ ↦ (1 : ℝ))) := funext fun x ↦ kalajUpperExtremal_def n hn x
  rw [hfun]
  exact TauCeti.harmonicOnNhd_ballPoissonIntegral.mono hsub

private lemma kalajUpperExtremal_integrable {n : ℕ} (hn : 2 ≤ n) :
    Integrable
      (({η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          0 ≤ (η : EuclideanSpace ℝ (Fin n)) ⟨n - 1, by omega⟩}.indicator fun _ ↦ (1 : ℝ)) -
        ({η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          (η : EuclideanSpace ℝ (Fin n)) ⟨n - 1, by omega⟩ ≤ 0}.indicator fun _ ↦ (1 : ℝ)))
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
    isFiniteMeasure_toSphere (by omega)
  have hmeas_coord : Measurable (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (η : EuclideanSpace ℝ (Fin n)) ⟨n - 1, by omega⟩) := by
    simp_rw [← inner_kalajNorthPole hn]
    fun_prop
  have hm1 : MeasurableSet {η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
      0 ≤ (η : EuclideanSpace ℝ (Fin n)) ⟨n - 1, by omega⟩} :=
    measurableSet_le measurable_const hmeas_coord
  have hm2 : MeasurableSet {η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
      (η : EuclideanSpace ℝ (Fin n)) ⟨n - 1, by omega⟩ ≤ 0} :=
    measurableSet_le hmeas_coord measurable_const
  exact ((integrable_const (1 : ℝ)).indicator hm1).sub ((integrable_const (1 : ℝ)).indicator hm2)

private lemma toSphere_openHemisphere_ne_zero {n : ℕ} (hn : 2 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      {η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        0 < inner ℝ (η : EuclideanSpace ℝ (Fin n)) v} ≠ 0 := by
  have hcos : Real.cos (realSphericalCapAngle n (1 / 2)) = 0 := by
    rw [realSphericalCapAngle_half hn, Real.cos_pi_div_two]
  have hcap := toSphere_closedSphericalCap_cos_angle hn hv (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)
  rw [hcos] at hcap
  have hdiff :
      Metric.closedSphericalCap v 0 \
          {η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
            inner ℝ (η : EuclideanSpace ℝ (Fin n)) v = 0} =
        {η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          0 < inner ℝ (η : EuclideanSpace ℝ (Fin n)) v} := by
    ext η
    rw [Set.mem_sdiff, Metric.mem_closedSphericalCap, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle (Ne.symm hne),
      fun hlt ↦ ⟨hlt.le, hlt.ne'⟩⟩
  rw [← hdiff, measure_sdiff_null (toSphere_inner_eq_zero hn hv 0), hcap]
  have hpos : 0 < (1 / 2 : ℝ) * TauCeti.roundSphereVolume (n - 1) :=
    mul_pos (by norm_num) (TauCeti.roundSphereVolume_pos (n - 1))
  exact (ENNReal.ofReal_pos.mpr hpos).ne'

/-- On the unit ball `ball 0 1`, `kalajUpperExtremal n hn` takes values strictly in `(-1, 1)`. -/
theorem kalajUpperExtremal_mem_Ioo {n : ℕ} (hn : 2 ≤ n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ball 0 1) : kalajUpperExtremal n hn x ∈ Ioo (-1 : ℝ) 1 := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  let Spos : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    {η | 0 ≤ (η : EuclideanSpace ℝ (Fin n)) ⟨n - 1, by omega⟩}
  let Sneg : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    {η | (η : EuclideanSpace ℝ (Fin n)) ⟨n - 1, by omega⟩ ≤ 0}
  let gU : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    Spos.indicator (fun _ ↦ (1 : ℝ)) - Sneg.indicator (fun _ ↦ (1 : ℝ))
  have hgU_int : Integrable gU volume.toSphere := kalajUpperExtremal_integrable hn
  have hgU_le : ∀ η, gU η ≤ 1 := fun η ↦ by
    dsimp [gU, Spos, Sneg]
    by_cases h1 : 0 ≤ (η : EuclideanSpace ℝ (Fin n)) ⟨n - 1, by omega⟩ <;>
      by_cases h2 : (η : EuclideanSpace ℝ (Fin n)) ⟨n - 1, by omega⟩ ≤ 0 <;>
      simp [h1, h2]
  have hgU_ge : ∀ η, -1 ≤ gU η := fun η ↦ by
    dsimp [gU, Spos, Sneg]
    by_cases h1 : 0 ≤ (η : EuclideanSpace ℝ (Fin n)) ⟨n - 1, by omega⟩ <;>
      by_cases h2 : (η : EuclideanSpace ℝ (Fin n)) ⟨n - 1, by omega⟩ ≤ 0 <;>
      simp [h1, h2]
  have hU_eq : kalajUpperExtremal n hn x = TauCeti.ballPoissonIntegral gU x :=
    kalajUpperExtremal_def n hn x
  have h_upper : kalajUpperExtremal n hn x < 1 := by
    have hdiff_eq : 1 - kalajUpperExtremal n hn x =
        ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          TauCeti.ballPoissonKernel n x η * (1 - gU η) ∂volume.toSphere := by
      have hsub := TauCeti.ballPoissonIntegral_sub_const (by omega) hgU_int hx1 1
      have hneg : 1 - TauCeti.ballPoissonIntegral gU x =
          -(TauCeti.ballPoissonIntegral gU x - 1) := by
        ring
      rw [hU_eq, hneg, hsub, ← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ by ring)
    have hnn : ∀ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        0 ≤ TauCeti.ballPoissonKernel n x η * (1 - gU η) := fun η ↦
      mul_nonneg (TauCeti.ballPoissonKernel_pos_on_sphere x hx1 η).le (sub_nonneg.mpr (hgU_le η))
    have hint_diff : Integrable (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        TauCeti.ballPoissonKernel n x η * (1 - gU η)) volume.toSphere := by
      have : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
        isFiniteMeasure_toSphere (by omega)
      exact TauCeti.integrable_ballPoissonKernel_mul ((integrable_const 1).sub hgU_int)
    have hpos_int : 0 < 1 - kalajUpperExtremal n hn x := by
      rw [hdiff_eq]
      refine lt_of_le_of_ne (integral_nonneg hnn) (fun heq ↦ ?_)
      have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall hnn) hint_diff).mp heq.symm
      have hv_neg : ‖-kalajNorthPole n hn‖ = 1 := by simp
      have hne0 := toSphere_openHemisphere_ne_zero hn hv_neg
      have hsub :
          {η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
              0 < inner ℝ (η : EuclideanSpace ℝ (Fin n)) (-kalajNorthPole n hn)} ⊆
            {η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
              TauCeti.ballPoissonKernel n x η * (1 - gU η) ≠ 0} := by
        intro η hη
        rw [mem_ofPred_eq, inner_neg_right, inner_kalajNorthPole] at hη
        have hg_eq : gU η = -1 := by
          have hnot : ¬(0 ≤ (η : EuclideanSpace ℝ (Fin n)) ⟨n - 1, by omega⟩) := by linarith
          have hle : (η : EuclideanSpace ℝ (Fin n)) ⟨n - 1, by omega⟩ ≤ 0 := by linarith
          simp [gU, Spos, Sneg, hnot, hle]
        have hK := (TauCeti.ballPoissonKernel_pos_on_sphere x hx1 η).ne'
        rw [mem_ofPred_eq, hg_eq]
        exact mul_ne_zero hK (by norm_num)
      have hnull : (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
          {η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
            TauCeti.ballPoissonKernel n x η * (1 - gU η) ≠ 0} = 0 := ae_iff.mp hae
      exact hne0 (measure_mono_null hsub hnull)
    linarith
  have h_lower : -1 < kalajUpperExtremal n hn x := by
    have hdiff_eq : kalajUpperExtremal n hn x - (-1) =
        ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          TauCeti.ballPoissonKernel n x η * (gU η - (-1)) ∂volume.toSphere := by
      rw [hU_eq, TauCeti.ballPoissonIntegral_sub_const (by omega) hgU_int hx1 (-1)]
    have hnn : ∀ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        0 ≤ TauCeti.ballPoissonKernel n x η * (gU η - (-1)) := fun η ↦
      mul_nonneg (TauCeti.ballPoissonKernel_pos_on_sphere x hx1 η).le (sub_nonneg.mpr (hgU_ge η))
    have hint_diff : Integrable (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        TauCeti.ballPoissonKernel n x η * (gU η - (-1))) volume.toSphere := by
      have : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
        isFiniteMeasure_toSphere (by omega)
      exact TauCeti.integrable_ballPoissonKernel_mul (hgU_int.sub (integrable_const (-1)))
    have hpos_int : 0 < kalajUpperExtremal n hn x - (-1) := by
      rw [hdiff_eq]
      refine lt_of_le_of_ne (integral_nonneg hnn) (fun heq ↦ ?_)
      have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall hnn) hint_diff).mp heq.symm
      have hne0 := toSphere_openHemisphere_ne_zero hn (norm_kalajNorthPole hn)
      have hsub :
          {η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
              0 < inner ℝ (η : EuclideanSpace ℝ (Fin n)) (kalajNorthPole n hn)} ⊆
            {η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
              TauCeti.ballPoissonKernel n x η * (gU η - (-1)) ≠ 0} := by
        intro η hη
        rw [mem_ofPred_eq, inner_kalajNorthPole] at hη
        have hg_eq : gU η = 1 := by
          have hge : 0 ≤ (η : EuclideanSpace ℝ (Fin n)) ⟨n - 1, by omega⟩ := hη.le
          have hnot : ¬((η : EuclideanSpace ℝ (Fin n)) ⟨n - 1, by omega⟩ ≤ 0) := by linarith
          simp [gU, Spos, Sneg, hge, hnot]
        have hK := (TauCeti.ballPoissonKernel_pos_on_sphere x hx1 η).ne'
        rw [mem_ofPred_eq, hg_eq]
        exact mul_ne_zero hK (by norm_num)
      have hnull : (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
          {η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
            TauCeti.ballPoissonKernel n x η * (gU η - (-1)) ≠ 0} = 0 := ae_iff.mp hae
      exact hne0 (measure_mono_null hsub hnull)
    linarith
  exact ⟨h_lower, h_upper⟩

private lemma kalajUpperExtremal_eq_ballPoissonIntegral_half {n : ℕ} (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) :
    kalajUpperExtremal n hn x =
      2 * TauCeti.ballPoissonIntegral
          ((Metric.closedSphericalCap (kalajNorthPole n hn)
              (Real.cos (realSphericalCapAngle n (1 / 2)))).indicator
            fun _ ↦ (1 : ℝ)) x - 1 := by
  let S : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    Metric.closedSphericalCap (kalajNorthPole n hn) (Real.cos (realSphericalCapAngle n (1 / 2)))
  have hS_eq : S = {η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
      0 ≤ (η : EuclideanSpace ℝ (Fin n)) ⟨n - 1, by omega⟩} := by
    ext η
    simp [S, Metric.mem_closedSphericalCap, realSphericalCapAngle_inv_two hn]
  have hS_meas : MeasurableSet S := (Metric.isClosed_closedSphericalCap _ _).measurableSet
  have hae_eq :
      (({η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          0 ≤ (η : EuclideanSpace ℝ (Fin n)) ⟨n - 1, by omega⟩}.indicator fun _ ↦ (1 : ℝ)) -
        ({η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          (η : EuclideanSpace ℝ (Fin n)) ⟨n - 1, by omega⟩ ≤ 0}.indicator fun _ ↦ (1 : ℝ)))
        =ᵐ[volume.toSphere]
      fun η ↦ 2 * S.indicator (fun _ ↦ (1 : ℝ)) η - 1 := by
    have hnull := ae_toSphere_inner_ne hn (norm_kalajNorthPole hn) 0
    filter_upwards [hnull] with η hne
    rw [inner_kalajNorthPole] at hne
    rw [hS_eq]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : ¬(0 ≤ (η : EuclideanSpace ℝ (Fin n)) ⟨n - 1, by omega⟩) := by linarith
      have h2 : (η : EuclideanSpace ℝ (Fin n)) ⟨n - 1, by omega⟩ ≤ 0 := hlt.le
      simp [h1, h2]
    · have h1 : 0 ≤ (η : EuclideanSpace ℝ (Fin n)) ⟨n - 1, by omega⟩ := hgt.le
      have h2 : ¬((η : EuclideanSpace ℝ (Fin n)) ⟨n - 1, by omega⟩ ≤ 0) := by linarith
      simp [h1, h2]; norm_num
  have : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
    isFiniteMeasure_toSphere (by omega)
  have h_ind_int : Integrable (S.indicator fun _ ↦ (1 : ℝ)) volume.toSphere :=
    (integrable_const (1 : ℝ)).indicator hS_meas
  have hcongr :
      (∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          TauCeti.ballPoissonKernel n x η *
            (({η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
                0 ≤ (η : EuclideanSpace ℝ (Fin n)) ⟨n - 1, by omega⟩}.indicator fun _ ↦ (1 : ℝ)) -
              ({η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
                (η : EuclideanSpace ℝ (Fin n)) ⟨n - 1, by omega⟩ ≤ 0}.indicator
                fun _ ↦ (1 : ℝ))) η ∂volume.toSphere) =
        ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          TauCeti.ballPoissonKernel n x η *
            (2 * S.indicator (fun _ ↦ (1 : ℝ)) η - 1) ∂volume.toSphere := by
    refine integral_congr_ae ?_
    filter_upwards [hae_eq] with η hη
    rw [hη]
  have hlin : (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        TauCeti.ballPoissonKernel n x η * (2 * S.indicator (fun _ ↦ (1 : ℝ)) η - 1)) =
      fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        2 * (TauCeti.ballPoissonKernel n x η * S.indicator (fun _ ↦ (1 : ℝ)) η) -
          TauCeti.ballPoissonKernel n x η * (1 : ℝ) := by
    ext η; ring
  rw [kalajUpperExtremal_def, TauCeti.ballPoissonIntegral_def, hcongr, hlin,
    integral_sub ((TauCeti.integrable_ballPoissonKernel_mul h_ind_int).const_mul 2)
      (TauCeti.integrable_ballPoissonKernel_mul (integrable_const 1)),
    integral_const_mul, ← TauCeti.ballPoissonIntegral_def, ← TauCeti.ballPoissonIntegral_def,
    TauCeti.ballPoissonIntegral_const (by omega) hx 1]

/-- Radial evaluation of Kalaj's extremal function (`\label{kalaj 1.5}`,
`SchNM_MM_Malay.tex:701-708`): `U(r • N) = M_{1/2}^n(r)` for `r ∈ [0, 1)`. -/
theorem kalaj_1_5_eq_harmonicExtremalUpper_half {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    kalajUpperExtremal n hn (r • kalajNorthPole n hn) = harmonicExtremalUpper n (1 / 2) r := by
  have hnorm : ‖r • kalajNorthPole n hn‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg hr0, norm_kalajNorthPole, mul_one]; exact hr1
  rw [kalajUpperExtremal_eq_ballPoissonIntegral_half hn hnorm,
    harmonicExtremalUpper_eq_ballPoissonIntegral hn (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)
      (norm_kalajNorthPole hn) hr0 hr1]

@[simp]
theorem kalajUpperExtremal_zero {n : ℕ} (hn : 2 ≤ n) :
    kalajUpperExtremal n hn 0 = 0 := by
  have h := kalaj_1_5_eq_harmonicExtremalUpper_half hn le_rfl zero_lt_one
  rw [zero_smul, harmonicExtremalUpper_zero hn (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)] at h
  linarith

/-- **Kalaj's higher-dimensional harmonic Schwarz lemma (`\label{kalaj 1.4}`,
`SchNM_MM_Malay.tex:699-703`)**: if `u : Bⁿ → E` is harmonic on `Bⁿ` (`2 ≤ n`), maps `Bⁿ` into
the unit ball of a real inner product space `E`, and satisfies `u 0 = 0`, then for all `x ∈ Bⁿ`,
`‖u x‖ ≤ M_{1/2}^n(‖x‖)` and `‖u x‖ ≤ U(‖x‖ • N)`. -/
theorem kalaj_1_4 {n : ℕ} (hn : 2 ≤ n)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : EuclideanSpace ℝ (Fin n) → E} (hu : HarmonicOnNhd u (ball 0 1))
    (hu_maps : MapsTo u (ball 0 1) (ball 0 1)) (hu0 : u 0 = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 1) :
    ‖u x‖ ≤ harmonicExtremalUpper n (1 / 2) ‖x‖ ∧
      ‖u x‖ ≤ kalajUpperExtremal n hn (‖x‖ • kalajNorthPole n hn) := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hU_eq : kalajUpperExtremal n hn (‖x‖ • kalajNorthPole n hn) =
      harmonicExtremalUpper n (1 / 2) ‖x‖ :=
    kalaj_1_5_eq_harmonicExtremalUpper_half hn (norm_nonneg x) hx1
  suffices hle : ‖u x‖ ≤ harmonicExtremalUpper n (1 / 2) ‖x‖ from ⟨hle, hU_eq ▸ hle⟩
  rcases eq_or_ne (u x) 0 with h0 | hne
  · have h_const := (burgeth_harmonic hn (harmonicOnNhd_const (0 : ℝ))
      (fun _ _ ↦ ⟨by norm_num, by norm_num⟩) (rfl : (fun _ : EuclideanSpace ℝ (Fin n) ↦
        (0 : ℝ)) 0 = 0) hx).2
    rw [show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num] at h_const
    simpa [h0] using h_const
  · let w : E := ‖u x‖⁻¹ • u x
    have hw : ‖w‖ = 1 := by
      simp [w, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
    let h : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ inner ℝ w (u y)
    have hh : HarmonicOnNhd h (ball 0 1) := by
      have heq : h = (innerSL ℝ w) ∘ u := by
        ext y; simp [h, coe_innerSL_apply]
      rw [heq]
      exact hu.comp_CLM (innerSL ℝ w)
    have hh_bd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, h y ∈ Ioo (-1 : ℝ) 1 := by
      intro y hy
      have hy_ball : ‖u y‖ < 1 := mem_ball_zero_iff.mp (hu_maps hy)
      have habs : |h y| < 1 := by
        have hle := abs_real_inner_le_norm w (u y)
        rw [hw, one_mul] at hle
        exact hle.trans_lt hy_ball
      exact abs_lt.mp habs
    have hh0 : h 0 = 0 := by simp [h, hu0]
    have hbur := (burgeth_harmonic hn hh hh_bd hh0 hx).2
    rw [show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num] at hbur
    have hhx : h x = ‖u x‖ := by
      dsimp [h, w]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne), one_mul]
    linarith

/-- Complex-Hilbert-space corollary of Kalaj's higher-dimensional harmonic Schwarz lemma
(`\label{kalaj 1.4}`, `SchNM_MM_Malay.tex:728-755`). -/
theorem kalaj_1_4_complex {n : ℕ} (hn : 2 ≤ n)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u : EuclideanSpace ℝ (Fin n) → H} (hu : HarmonicOnNhd u (ball 0 1))
    (hu_maps : MapsTo u (ball 0 1) (ball 0 1)) (hu0 : u 0 = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 1) :
    ‖u x‖ ≤ harmonicExtremalUpper n (1 / 2) ‖x‖ ∧
      ‖u x‖ ≤ kalajUpperExtremal n hn (‖x‖ • kalajNorthPole n hn) := by
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  exact kalaj_1_4 hn hu hu_maps hu0 hx

/-- Self-mapping corollary of Kalaj's higher-dimensional harmonic Schwarz lemma
(`SchNM_MM_Malay.tex:699-703`, `\label{kalaj 1.4}`) for `u : Bⁿ → Bⁿ`. -/
theorem kalaj_1_4_self {n : ℕ} (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hu : HarmonicOnNhd u (ball 0 1))
    (hu_maps : MapsTo u (ball 0 1) (ball 0 1)) (hu0 : u 0 = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 1) :
    ‖u x‖ ≤ harmonicExtremalUpper n (1 / 2) ‖x‖ ∧
      ‖u x‖ ≤ kalajUpperExtremal n hn (‖x‖ • kalajNorthPole n hn) :=
  kalaj_1_4 hn hu hu_maps hu0 hx

end KalajSchwarz

end Papers.arxiv_2111_02384
end
