module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haixia Li, "Finite time blow-up for the
   heat flow of H-surface with constant mean curvature", arXiv:2104.01513v1,
   https://arxiv.org/abs/2104.01513v1. Original paper copyright (c) 2021 Haixia Li, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01513.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.PDE.WeakLaplacian
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Temporal Evolution of `‖u(t)‖₂²` and the Energy Identity (Lemma 1)

This module establishes the temporal differential identities for regular solutions
`u : ℝ → ℝ² → ℝ³` of the constant mean curvature `H₀` surface heat flow on an open
domain `Ω ⊆ ℝ²`:

1. **`L²` norm evolution (Section 2, (2.5))**:
   `(d/dt) ‖u(t)‖₂² = -2 N(u(t))` on `(0, T)`.
2. **Differential energy dissipation (Section 2, Lemma 1)**:
   `(d/dt) E(u(t)) = -‖u_t(t)‖₂²` on `(0, T)`.
3. **Integrated energy identity (Lemma 1, Section 2, (2.3))**:
   `∫_{t₁}^{t₂} ∫_Ω ‖u_t(s, x)‖² dx ds + E(u(t₂)) = E(u(t₁))` for all `0 ≤ t₁ ≤ t₂ < T`,
   together with monotonicity `E(u(t₂)) ≤ E(u(t₁))`.

## Main declarations

* `Papers.arxiv_2104_01513.hasDerivAt_l2NormSq`: `(d/dt) ‖u(t)‖₂² = -2 N(u(t))` ((2.5)).
* `Papers.arxiv_2104_01513.hasDerivAt_potentialEnergy`: `(d/dt) E(u(t)) = -‖u_t(t)‖₂²`.
* `Papers.arxiv_2104_01513.energy_identity`: Lemma 1 ((2.3)).
* `Papers.arxiv_2104_01513.potentialEnergy_antitone`: monotonicity `E(u(t₂)) ≤ E(u(t₁))`.

## Source correspondence

* Section 2, Lemma 1 ((2.3)): `hasDerivAt_potentialEnergy`,
  `energy_identity`, `potentialEnergy_antitone`.
* Section 2, Theorem 1 Step I ((2.5)): `hasDerivAt_l2NormSq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_01513

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private def basisX2 : E2 := EuclideanSpace.single 0 1

private def basisY2 : E2 := EuclideanSpace.single 1 1

private lemma norm_basisX2 : ‖basisX2‖ = 1 := by
  simp [basisX2, PiLp.norm_single]

private lemma norm_basisY2 : ‖basisY2‖ = 1 := by
  simp [basisY2, PiLp.norm_single]

/-- From the PDE `u_t = Δu - 2 H₀ (u_x ∧ u_y)` and continuous extensions of `u_t` and `Du` to
`closure Ω`, each coordinate Laplacian `Δ(uᵢ)` lies in `L²(Ω)`. -/
theorem memLp_laplacian_coord_of_pde
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {H₀ : ℝ} {u ut : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {du : EuclideanSpace ℝ (Fin 2) →
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3))}
    (hu_cd : ContDiffOn ℝ 2 u (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hdu_cl : ContinuousOn du (closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (hdu_eq : EqOn (fderiv ℝ u) du (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hut_cl : ContinuousOn ut (closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (hpde : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))),
      ut x = Δ u x - (2 * H₀) • vec3Cross (partialX u x) (partialY u x))
    (i : Fin 3) :
    MemLp (Δ (fun y ↦ u y i)) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))
  have hO := Omega.isOpen
  have hOm := hO.measurableSet
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hOmega_bdd.measure_lt_top.ne
  have hwi : ContDiffOn ℝ 2 (fun y ↦ u y i) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp_contDiffOn hu_cd
  have hmeas : AEStronglyMeasurable (Δ (fun y ↦ u y i)) μ :=
    (hwi.continuousOn_laplacian hO).aestronglyMeasurable hOm
  obtain ⟨Sut, hSut⟩ := hOmega_bdd.isCompact_closure.exists_bound_of_continuousOn hut_cl
  obtain ⟨Sdu, hSdu⟩ := hOmega_bdd.isCompact_closure.exists_bound_of_continuousOn hdu_cl
  let Mut := max Sut 0
  let Mdu := max Sdu 0
  refine MemLp.of_bound hmeas (Mut + |2 * H₀| * (Mdu * Mdu)) ?_
  filter_upwards [ae_restrict_mem hOm] with x hx
  have hx_cd : ContDiffAt ℝ 2 u x := (hu_cd x hx).contDiffAt (hO.mem_nhds hx)
  have hlap_eq : Δ (fun y ↦ u y i) x = Δ u x i := (laplacian_apply hx_cd i).symm
  have hΔ_eq : Δ u x = ut x + (2 * H₀) • vec3Cross (partialX u x) (partialY u x) := by
    have hp := hpde x hx
    ext j
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v j) hp
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply] at this ⊢
    linarith
  have hut_le : ‖ut x‖ ≤ Mut := (hSut x (subset_closure hx)).trans (le_max_left _ _)
  have hpx_le : ‖partialX u x‖ ≤ Mdu := by
    calc ‖partialX u x‖ = ‖du x basisX2‖ := by simp [partialX_def, basisX2, hdu_eq hx]
      _ ≤ ‖du x‖ * ‖basisX2‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ Mdu * 1 := mul_le_mul ((hSdu x (subset_closure hx)).trans (le_max_left _ _))
          norm_basisX2.le (norm_nonneg _) (le_max_right _ _)
      _ = Mdu := mul_one _
  have hpy_le : ‖partialY u x‖ ≤ Mdu := by
    calc ‖partialY u x‖ = ‖du x basisY2‖ := by simp [partialY_def, basisY2, hdu_eq hx]
      _ ≤ ‖du x‖ * ‖basisY2‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ Mdu * 1 := mul_le_mul ((hSdu x (subset_closure hx)).trans (le_max_left _ _))
          norm_basisY2.le (norm_nonneg _) (le_max_right _ _)
      _ = Mdu := mul_one _
  have hcross_le : ‖(2 * H₀) • vec3Cross (partialX u x) (partialY u x)‖ ≤
      |2 * H₀| * (Mdu * Mdu) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      ((norm_vec3Cross_le _ _).trans
        (mul_le_mul hpx_le hpy_le (norm_nonneg _) (le_max_right _ _)))
      (abs_nonneg _)
  rw [hlap_eq, Real.norm_eq_abs]
  calc |Δ u x i| ≤ ‖Δ u x‖ := PiLp.norm_apply_le (Δ u x) i
    _ = ‖ut x + (2 * H₀) • vec3Cross (partialX u x) (partialY u x)‖ := by rw [hΔ_eq]
    _ ≤ ‖ut x‖ + ‖(2 * H₀) • vec3Cross (partialX u x) (partialY u x)‖ := norm_add_le _ _
    _ ≤ Mut + |2 * H₀| * (Mdu * Mdu) := add_le_add hut_le hcross_le

private lemma value_utSob_ae_eq_ut
    {Omega : Opens E2} {uSob : ℝ → H10Vec3 Omega} {utSob : H10Vec3 Omega}
    {u : ℝ → E2 → EuclideanSpace ℝ (Fin 3)} {ut : E2 → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hu_deriv : HasDerivAt uSob utSob t)
    (hu_ae : ∀ᶠ s in 𝓝 t, ∀ i : Fin 3,
      (TauCeti.W1p.value (uSob s i : TauCeti.W1p volume Omega 2) : E2 → ℝ) =ᵐ[volume.restrict Omega]
        fun x ↦ u s x i)
    (hut_pt : ∀ x ∈ (Omega : Set E2), HasDerivAt (fun s ↦ u s x) (ut x) t) :
    ∀ i : Fin 3,
      (TauCeti.W1p.value (utSob i : TauCeti.W1p volume Omega 2) : E2 → ℝ) =ᵐ[volume.restrict Omega]
        fun x ↦ ut x i := by
  intro i
  let μ := volume.restrict (Omega : Set E2)
  let L : H10Vec3 Omega →L[ℝ] Lp ℝ 2 μ :=
    TauCeti.W1p.valueL.comp
      ((TauCeti.w1p0Submodule volume Omega 2).toSubmodule.subtypeL.comp
        (PiLp.proj (p := 2) (fun _ : Fin 3 ↦ TauCeti.W1p0 volume Omega 2) i))
  have hL (v : H10Vec3 Omega) :
      L v = TauCeti.W1p.value (v i : TauCeti.W1p volume Omega 2) :=
    TauCeti.W1p.valueL_apply _
  have hderiv : HasDerivAt (fun s ↦ L (uSob s)) (L utSob) t :=
    L.hasFDerivAt.comp_hasDerivAt t hu_deriv
  have hslope : Tendsto (fun s ↦ (s - t)⁻¹ • (L (uSob s) - L (uSob t)))
      (𝓝[≠] t) (𝓝 (L utSob)) := hderiv.tendsto_slope
  let s_n : ℕ → ℝ := fun n ↦ t + ((n + 1 : ℕ) : ℝ)⁻¹
  have hs_ne (n : ℕ) : s_n n ≠ t := by
    dsimp only [s_n]
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
    linarith
  have hs_nhds : Tendsto s_n atTop (𝓝 t) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa [s_n] using tendsto_const_nhds.add hinv
  have hs_tend : Tendsto s_n atTop (𝓝[≠] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s_n hs_nhds
      (Filter.Eventually.of_forall hs_ne)
  have hlim_lp : Tendsto (fun n ↦ (s_n n - t)⁻¹ • (L (uSob (s_n n)) - L (uSob t)))
      atTop (𝓝 (L utSob)) := hslope.comp hs_tend
  have hlim_meas : TendstoInMeasure μ
      (fun n x ↦ ((s_n n - t)⁻¹ • (L (uSob (s_n n)) - L (uSob t)) : Lp ℝ 2 μ) x)
      atTop (L utSob : Lp ℝ 2 μ) :=
    tendstoInMeasure_of_tendsto_Lp hlim_lp
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := hlim_meas.exists_seq_tendsto_ae
  have hsφ_nhds : Tendsto (fun k ↦ s_n (φ k)) atTop (𝓝 t) := hs_nhds.comp hφ_mono.tendsto_atTop
  have hev_ae : ∀ᶠ k in atTop, ∀ i',
      (TauCeti.W1p.value (uSob (s_n (φ k)) i' : TauCeti.W1p volume Omega 2) : E2 → ℝ) =ᵐ[μ]
        fun x ↦ u (s_n (φ k)) x i' := hsφ_nhds hu_ae
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev_ae
  have hu_ae_t := hu_ae.self_of_nhds i
  have hae_k : ∀ᵐ x ∂μ, ∀ k : ℕ,
      ((s_n (φ (k + N)) - t)⁻¹ •
        (L (uSob (s_n (φ (k + N)))) - L (uSob t)) : Lp ℝ 2 μ) x =
        (s_n (φ (k + N)) - t)⁻¹ * (u (s_n (φ (k + N))) x i - u t x i) := by
    rw [ae_all_iff]
    intro k
    filter_upwards [hN (k + N) (Nat.le_add_left N k) i, hu_ae_t,
      Lp.coeFn_smul (s_n (φ (k + N)) - t)⁻¹ (L (uSob (s_n (φ (k + N)))) - L (uSob t)),
      Lp.coeFn_sub (L (uSob (s_n (φ (k + N))))) (L (uSob t))] with x hx_k hx_t hx_smul hx_sub
    have ha : ((s_n (φ (k + N)) - t)⁻¹ •
        (L (uSob (s_n (φ (k + N)))) - L (uSob t)) : Lp ℝ 2 μ) x =
        (s_n (φ (k + N)) - t)⁻¹ *
          ((L (uSob (s_n (φ (k + N)))) : Lp ℝ 2 μ) x - (L (uSob t) : Lp ℝ 2 μ) x) :=
      hx_smul.trans (congrArg ((s_n (φ (k + N)) - t)⁻¹ * ·) hx_sub)
    have hxk' : (L (uSob (s_n (φ (k + N)))) : Lp ℝ 2 μ) x = u (s_n (φ (k + N))) x i :=
      (congrArg (fun f : Lp ℝ 2 μ ↦ f x) (hL _)).trans hx_k
    have hxt' : (L (uSob t) : Lp ℝ 2 μ) x = u t x i :=
      (congrArg (fun f : Lp ℝ 2 μ ↦ f x) (hL _)).trans hx_t
    exact ha.trans (congrArg ((s_n (φ (k + N)) - t)⁻¹ * ·) (congrArg₂ (· - ·) hxk' hxt'))
  filter_upwards [hφ_ae, hae_k, ae_restrict_mem Omega.isOpen.measurableSet]
    with x hlim_x hval_x hxΩ
  have hpt_i : HasDerivAt (fun s ↦ u s x i) (ut x i) t :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      t (hut_pt x hxΩ)
  have hlim_rhs : Tendsto (fun k ↦
      (s_n (φ (k + N)) - t)⁻¹ * (u (s_n (φ (k + N))) x i - u t x i))
      atTop (𝓝 (ut x i)) := by
    have h0 := (hpt_i.tendsto_slope.comp (hs_tend.comp hφ_mono.tendsto_atTop)).comp
      (tendsto_add_atTop_nat N)
    simpa only [Function.comp_def, slope_def_field, div_eq_inv_mul] using h0
  have hlim_lhs : Tendsto (fun k ↦
      (s_n (φ (k + N)) - t)⁻¹ * (u (s_n (φ (k + N))) x i - u t x i))
      atTop (𝓝 ((TauCeti.W1p.value (utSob i : TauCeti.W1p volume Omega 2) : E2 → ℝ) x)) := by
    have hlim' := (hlim_x.comp (tendsto_add_atTop_nat N)).congr fun k ↦ hval_x k
    rwa [congrArg (fun f : Lp ℝ 2 μ ↦ f x) (hL utSob)] at hlim'
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

private lemma continuous_test_mul {Omega : Opens E2} (φ : 𝓓(Omega, ℝ)) {F : E2 → ℝ}
    (hF : ContinuousOn F (Omega : Set E2)) :
    Continuous (fun x : E2 ↦ (φ : E2 → ℝ) x * F x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ (Omega : Set E2)
  · exact φ.continuous.continuousAt.mul ((hF x hx).continuousAt (Omega.isOpen.mem_nhds hx))
  · have hx_not : x ∉ tsupport (φ : E2 → ℝ) := fun h ↦ hx (φ.tsupport_subset h)
    have hloc : (fun y : E2 ↦ (φ : E2 → ℝ) y * F y) =ᶠ[𝓝 x] fun _ ↦ 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hx_not).mono fun y hy ↦ by simp [hy]
    exact (continuousAt_const (y := (0 : ℝ))).congr hloc.symm

private lemma integrable_test_mul {Omega : Opens E2} (φ : 𝓓(Omega, ℝ)) {F : E2 → ℝ}
    (hF : ContinuousOn F (Omega : Set E2)) :
    Integrable (fun x : E2 ↦ (φ : E2 → ℝ) x * F x) volume :=
  (continuous_test_mul φ hF).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right

private lemma cross_coord_eq (i₀ : Fin 3) (φ : ℝ)
    {v0 v1 v2 ux0 ux1 ux2 uy0 uy1 uy2 a0 a1 a2 b0 b1 b2 : ℝ}
    (hv0 : v0 = if (0 : Fin 3) = i₀ then φ else 0)
    (hv1 : v1 = if (1 : Fin 3) = i₀ then φ else 0)
    (hv2 : v2 = if (2 : Fin 3) = i₀ then φ else 0)
    (hx0 : ux0 = a0) (hx1 : ux1 = a1) (hx2 : ux2 = a2)
    (hy0 : uy0 = b0) (hy1 : uy1 = b1) (hy2 : uy2 = b2) :
    v0 * (ux1 * uy2 - uy1 * ux2) + v1 * (ux2 * uy0 - uy2 * ux0) +
        v2 * (ux0 * uy1 - uy0 * ux1) =
      φ * ((WithLp.toLp 2 (crossProduct ![a0, a1, a2] ![b0, b1, b2]) :
        EuclideanSpace ℝ (Fin 3)) i₀) := by
  subst hv0 hv1 hv2 hx0 hx1 hx2 hy0 hy1 hy2
  have h01 : ((0 : Fin 3) = (1 : Fin 3)) = False := by decide
  have h02 : ((0 : Fin 3) = (2 : Fin 3)) = False := by decide
  have h10 : ((1 : Fin 3) = (0 : Fin 3)) = False := by decide
  have h12 : ((1 : Fin 3) = (2 : Fin 3)) = False := by decide
  have h20 : ((2 : Fin 3) = (0 : Fin 3)) = False := by decide
  have h21 : ((2 : Fin 3) = (1 : Fin 3)) = False := by decide
  rcases i₀ with ⟨_ | _ | _ | k, hk⟩
  · have hi0 : (⟨0, hk⟩ : Fin 3) = 0 := rfl
    rw [hi0]
    simp only [h10, h20, ↓reduceIte, cross_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  · have hi1 : (⟨1, hk⟩ : Fin 3) = 1 := rfl
    rw [hi1]
    simp only [h01, h21, ↓reduceIte, cross_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  · have hi2 : (⟨2, hk⟩ : Fin 3) = 2 := rfl
    rw [hi2]
    simp only [h02, h12, ↓reduceIte, cross_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  · omega

private lemma weak_pde_identity_pd_ae
    {Omega : Opens E2} {uSob : H10Vec3 Omega} {u : E2 → EuclideanSpace ℝ (Fin 3)}
    (hu_cd : ContDiffOn ℝ 2 u (Omega : Set E2))
    (hu_ae : ∀ i : Fin 3,
      (TauCeti.W1p.value (uSob i : TauCeti.W1p volume Omega 2) : E2 → ℝ) =ᵐ[volume.restrict Omega]
        fun x ↦ u x i)
    (j : Fin 2) (i : Fin 3) :
    (TauCeti.PDE.w1pPartialDerivL j (uSob i : TauCeti.W1p volume Omega 2) : E2 → ℝ) =ᵐ[
        volume.restrict Omega]
      fun x ↦ fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.single j 1) := by
  have hO := Omega.isOpen
  have hdiff : ∀ x ∈ (Omega : Set E2), DifferentiableAt ℝ u x :=
    fun x hx ↦ (hu_cd.differentiableOn two_ne_zero x hx).differentiableAt (hO.mem_nhds hx)
  have hgrad_ae :
      (TauCeti.W1p.gradient (uSob i : TauCeti.W1p volume Omega 2) : E2 → E2) =ᵐ[
          volume.restrict Omega]
        ∇ (fun y ↦ u y i) := by
    have hwi : ContDiffOn ℝ 1 (fun y ↦ u y i) (Omega : Set E2) :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp_contDiffOn
        hu_cd).of_le one_le_two
    have hf : ContinuousOn (fderiv ℝ (fun y ↦ u y i)) (Omega : Set E2) :=
      hwi.continuousOn_fderiv_of_isOpen hO le_rfl
    have hdi : ∀ y ∈ (Omega : Set E2), DifferentiableAt ℝ (fun z ↦ u z i) y :=
      fun y hy ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt.comp
        y (hdiff y hy)
    have heq := ((TauCeti.W1p.hasWeakFDerivOn (uSob i : TauCeti.W1p volume Omega 2)).congr_ae
      (hu_ae i)).ae_eq_fderiv (hf.locallyIntegrableOn hO.measurableSet) hdi
    filter_upwards [heq] with y hy
    exact (toDual ℝ E2).injective (by rw [toDual_gradient]; exact hy)
  filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae j
    (uSob i : TauCeti.W1p volume Omega 2), hgrad_ae] with x hx1 hx2
  rw [hx1, hx2, ← toDual_apply_apply, toDual_gradient]

private lemma weak_pde_identity_test_grad
    {Omega : Opens E2} {uSob : H10Vec3 Omega} {u : E2 → EuclideanSpace ℝ (Fin 3)}
    (hu_cd : ContDiffOn ℝ 2 u (Omega : Set E2))
    (hu_ae : ∀ i : Fin 3,
      (TauCeti.W1p.value (uSob i : TauCeti.W1p volume Omega 2) : E2 → ℝ) =ᵐ[volume.restrict Omega]
        fun x ↦ u x i)
    (i₀ : Fin 3) (φ : 𝓓(Omega, ℝ)) :
    ∑ i : Fin 3, ⟪TauCeti.W1p.gradient (uSob i : TauCeti.W1p volume Omega 2),
      TauCeti.W1p.gradient (((PiLp.single 2 i₀ (ofTestW1p0 Omega φ) : H10Vec3 Omega) i :
          TauCeti.W1p0 volume Omega 2) : TauCeti.W1p volume Omega 2)⟫_ℝ =
      -(∫ x : E2, (φ : E2 → ℝ) x * Δ (fun y ↦ u y i₀) x) := by
  let v : H10Vec3 Omega := PiLp.single 2 i₀ (ofTestW1p0 Omega φ)
  change ∑ i : Fin 3, ⟪TauCeti.W1p.gradient (uSob i : TauCeti.W1p volume Omega 2),
      TauCeti.W1p.gradient (v i : TauCeti.W1p volume Omega 2)⟫_ℝ = _
  rw [Finset.sum_eq_single i₀]
  · have hv_at : v i₀ = ofTestW1p0 Omega φ := by simp only [v, PiLp.single_apply, ↓reduceIte]
    rw [hv_at, coe_ofTestW1p0 Omega φ]
    have he1 :
        ⟪TauCeti.W1p.gradient (uSob i₀ : TauCeti.W1p volume Omega 2),
          TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ)⟫_ℝ =
          TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
            (uSob i₀ : TauCeti.W1p volume Omega 2)
            (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) := by
      rw [TauCeti.PDE.energyFormH1_one_zero_zero_apply]
      dsimp only
      rw [L2.inner_def]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    have he2 :=
      TauCeti.PDE.energyFormH1_one_zero_zero_ofTestFunctionₗ_eq_neg_integral_laplacian_smul
        (hu_ae i₀) φ
    have hwi : ContDiffOn ℝ 2 (fun y ↦ u y i₀) (Omega : Set E2) :=
      (EuclideanSpace.proj i₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp_contDiffOn hu_cd
    have he3 := hwi.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) φ
    simp only [smul_eq_mul] at he2 he3
    rw [he1, he2, he3]
  · intro i _ hi
    have hv0 : v i = 0 := by simp only [v, PiLp.single_apply, hi, ↓reduceIte]
    rw [hv0]
    change ⟪TauCeti.W1p.gradient (uSob i : TauCeti.W1p volume Omega 2),
      TauCeti.W1p.gradient (0 : TauCeti.W1p volume Omega 2)⟫_ℝ = 0
    rw [← TauCeti.W1p.gradientL_apply (0 : TauCeti.W1p volume Omega 2),
      map_zero, inner_zero_right]
  · intro h; exact absurd (Finset.mem_univ i₀) h

private lemma weak_pde_identity_test_ut
    {Omega : Opens E2} {utSob : H10Vec3 Omega} {ut : E2 → EuclideanSpace ℝ (Fin 3)}
    (hut_ae : ∀ i : Fin 3,
      (TauCeti.W1p.value (utSob i : TauCeti.W1p volume Omega 2) : E2 → ℝ) =ᵐ[volume.restrict Omega]
        fun x ↦ ut x i)
    (i₀ : Fin 3) (φ : 𝓓(Omega, ℝ)) :
    ∑ i : Fin 3, ⟪TauCeti.W1p.value (utSob i : TauCeti.W1p volume Omega 2),
      TauCeti.W1p.value (((PiLp.single 2 i₀ (ofTestW1p0 Omega φ) : H10Vec3 Omega) i :
          TauCeti.W1p0 volume Omega 2) : TauCeti.W1p volume Omega 2)⟫_ℝ =
      ∫ x : E2, (φ : E2 → ℝ) x * ut x i₀ := by
  let v : H10Vec3 Omega := PiLp.single 2 i₀ (ofTestW1p0 Omega φ)
  change ∑ i : Fin 3, ⟪TauCeti.W1p.value (utSob i : TauCeti.W1p volume Omega 2),
      TauCeti.W1p.value (v i : TauCeti.W1p volume Omega 2)⟫_ℝ = _
  rw [Finset.sum_eq_single i₀]
  · have hv_at : v i₀ = ofTestW1p0 Omega φ := by simp only [v, PiLp.single_apply, ↓reduceIte]
    rw [hv_at, coe_ofTestW1p0 Omega φ, L2.inner_def]
    have hset :
        ∫ x in (Omega : Set E2),
          ⟪TauCeti.W1p.value (utSob i₀ : TauCeti.W1p volume Omega 2) x,
            TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) x⟫_ℝ =
          ∫ x in (Omega : Set E2), (φ : E2 → ℝ) x * ut x i₀ := by
      refine integral_congr_ae ?_
      filter_upwards [hut_ae i₀,
          TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ]
        with x hx1 hx2
      rw [hx2, hx1, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hset]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hx_not : x ∉ tsupport (φ : E2 → ℝ) := fun h ↦ hx (φ.tsupport_subset h)
    have hφ0 : (φ : E2 → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport hx_not
    simp [hφ0]
  · intro i _ hi
    have hv0 : v i = 0 := by simp only [v, PiLp.single_apply, hi, ↓reduceIte]
    rw [hv0]
    change ⟪TauCeti.W1p.value (utSob i : TauCeti.W1p volume Omega 2),
      TauCeti.W1p.value (0 : TauCeti.W1p volume Omega 2)⟫_ℝ = 0
    rw [← TauCeti.W1p.valueL_apply (0 : TauCeti.W1p volume Omega 2), map_zero, inner_zero_right]
  · intro h; exact absurd (Finset.mem_univ i₀) h

private lemma weak_pde_identity_test_hv_ae
    {Omega : Opens E2} (i₀ : Fin 3) (φ : 𝓓(Omega, ℝ)) (i : Fin 3) :
    (TauCeti.W1p.value (((PiLp.single 2 i₀ (ofTestW1p0 Omega φ) : H10Vec3 Omega) i :
        TauCeti.W1p0 volume Omega 2) : TauCeti.W1p volume Omega 2) : E2 → ℝ) =ᵐ[
        volume.restrict Omega]
      fun x ↦ if i = i₀ then (φ : E2 → ℝ) x else 0 := by
  let v : H10Vec3 Omega := PiLp.single 2 i₀ (ofTestW1p0 Omega φ)
  change (TauCeti.W1p.value (v i : TauCeti.W1p volume Omega 2) : E2 → ℝ) =ᵐ[
      volume.restrict Omega] _
  by_cases hi : i = i₀
  · subst hi
    have hv_at : v i = ofTestW1p0 Omega φ := by simp only [v, PiLp.single_apply, ↓reduceIte]
    rw [hv_at, coe_ofTestW1p0 Omega φ]
    filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ] with x hx
    simp only [↓reduceIte]
    exact hx
  · have hv0 : v i = 0 := by simp only [v, PiLp.single_apply, hi, ↓reduceIte]
    rw [hv0]
    have hval0 : TauCeti.W1p.value ((0 : TauCeti.W1p0 volume Omega 2) :
        TauCeti.W1p volume Omega 2) = 0 := by
      change TauCeti.W1p.value (0 : TauCeti.W1p volume Omega 2) = 0
      rw [← TauCeti.W1p.valueL_apply (0 : TauCeti.W1p volume Omega 2), map_zero]
    rw [hval0]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Omega : Set E2))] with x hx
    simp only [hi, ↓reduceIte]
    exact hx

private lemma weak_pde_identity_test_wente
    {Omega : Opens E2} {uSob : H10Vec3 Omega} {u : E2 → EuclideanSpace ℝ (Fin 3)}
    (hu_cd : ContDiffOn ℝ 2 u (Omega : Set E2))
    (hu_ae : ∀ i : Fin 3,
      (TauCeti.W1p.value (uSob i : TauCeti.W1p volume Omega 2) : E2 → ℝ) =ᵐ[volume.restrict Omega]
        fun x ↦ u x i)
    (i₀ : Fin 3) (φ : 𝓓(Omega, ℝ)) :
    wenteTripleBilin Omega (PiLp.single 2 i₀ (ofTestW1p0 Omega φ) : H10Vec3 Omega) uSob uSob =
      ∫ x : E2, (φ : E2 → ℝ) x * vec3Cross (partialX u x) (partialY u x) i₀ := by
  have hO := Omega.isOpen
  have hdiff : ∀ x ∈ (Omega : Set E2), DifferentiableAt ℝ u x :=
    fun x hx ↦ (hu_cd.differentiableOn two_ne_zero x hx).differentiableAt (hO.mem_nhds hx)
  have hv_ae := weak_pde_identity_test_hv_ae (Omega := Omega) i₀ φ
  have hbound : ∃ Mφ : ℝ, ∀ x ∈ tsupport (φ : E2 → ℝ),
      ‖(φ : E2 → ℝ) x‖ ≤ Mφ :=
    φ.hasCompactSupport.isCompact.exists_bound_of_continuousOn φ.continuous.continuousOn
  obtain ⟨Mφ, hMφ⟩ := hbound
  have hv_bd (i : Fin 3) : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict Omega,
      |TauCeti.W1p.value (((PiLp.single 2 i₀ (ofTestW1p0 Omega φ) : H10Vec3 Omega) i :
          TauCeti.W1p0 volume Omega 2) : TauCeti.W1p volume Omega 2) x| ≤ M := by
    refine ⟨max Mφ 0, ?_⟩
    filter_upwards [hv_ae i] with x hx
    rw [hx]
    split_ifs
    · by_cases hts : x ∈ tsupport (φ : E2 → ℝ)
      · exact (hMφ x hts).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hts, abs_zero]
        exact le_max_right _ _
    · rw [abs_zero]
      exact le_max_right _ _
  rw [wenteTripleBilin_eq_setIntegral_of_bounded_left_diag hv_bd]
  let v : H10Vec3 Omega := PiLp.single 2 i₀ (ofTestW1p0 Omega φ)
  have hset :
      ∫ x in (Omega : Set E2),
        (TauCeti.W1p.value (v 0 : TauCeti.W1p volume Omega 2) x *
          (TauCeti.PDE.w1pPartialDerivL 0 (uSob 1 : TauCeti.W1p volume Omega 2) x *
            TauCeti.PDE.w1pPartialDerivL 1 (uSob 2 : TauCeti.W1p volume Omega 2) x -
          TauCeti.PDE.w1pPartialDerivL 1 (uSob 1 : TauCeti.W1p volume Omega 2) x *
            TauCeti.PDE.w1pPartialDerivL 0 (uSob 2 : TauCeti.W1p volume Omega 2) x) +
        TauCeti.W1p.value (v 1 : TauCeti.W1p volume Omega 2) x *
          (TauCeti.PDE.w1pPartialDerivL 0 (uSob 2 : TauCeti.W1p volume Omega 2) x *
            TauCeti.PDE.w1pPartialDerivL 1 (uSob 0 : TauCeti.W1p volume Omega 2) x -
          TauCeti.PDE.w1pPartialDerivL 1 (uSob 2 : TauCeti.W1p volume Omega 2) x *
            TauCeti.PDE.w1pPartialDerivL 0 (uSob 0 : TauCeti.W1p volume Omega 2) x) +
        TauCeti.W1p.value (v 2 : TauCeti.W1p volume Omega 2) x *
          (TauCeti.PDE.w1pPartialDerivL 0 (uSob 0 : TauCeti.W1p volume Omega 2) x *
            TauCeti.PDE.w1pPartialDerivL 1 (uSob 1 : TauCeti.W1p volume Omega 2) x -
          TauCeti.PDE.w1pPartialDerivL 1 (uSob 0 : TauCeti.W1p volume Omega 2) x *
            TauCeti.PDE.w1pPartialDerivL 0 (uSob 1 : TauCeti.W1p volume Omega 2) x)) =
      ∫ x in (Omega : Set E2), (φ : E2 → ℝ) x * vec3Cross (partialX u x) (partialY u x) i₀ := by
    refine integral_congr_ae ?_
    have hpd_ae (j : Fin 2) (i : Fin 3) := weak_pde_identity_pd_ae hu_cd hu_ae j i
    filter_upwards [ae_all_iff.2 hv_ae, ae_all_iff.2 (hpd_ae 0), ae_all_iff.2 (hpd_ae 1),
      ae_restrict_mem hO.measurableSet] with x hvx hpx hpy hxΩ
    have hd := hdiff x hxΩ
    have h1 := cross_coord_eq i₀ ((φ : E2 → ℝ) x)
      (hvx 0) (hvx 1) (hvx 2)
      ((hpx 0).trans (partialX_apply hd 0).symm)
      ((hpx 1).trans (partialX_apply hd 1).symm)
      ((hpx 2).trans (partialX_apply hd 2).symm)
      ((hpy 0).trans (partialY_apply hd 0).symm)
      ((hpy 1).trans (partialY_apply hd 1).symm)
      ((hpy 2).trans (partialY_apply hd 2).symm)
    refine h1.trans (congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ (φ : E2 → ℝ) x * z i₀) ?_)
    refine PiLp.ext fun k ↦ ?_
    fin_cases k <;>
      simp [vec3Cross_apply, cross_apply, Matrix.head_cons, Matrix.tail_cons,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  rw [hset]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  have hx_not : x ∉ tsupport (φ : E2 → ℝ) := fun h ↦ hx (φ.tsupport_subset h)
  simp [image_eq_zero_of_notMem_tsupport hx_not]

private lemma weak_pde_identity_test
    {Omega : Opens E2} {H₀ : ℝ}
    {uSob utSob : H10Vec3 Omega}
    {u ut : E2 → EuclideanSpace ℝ (Fin 3)}
    (hu_cd : ContDiffOn ℝ 2 u (Omega : Set E2))
    (hu_ae : ∀ i : Fin 3,
      (TauCeti.W1p.value (uSob i : TauCeti.W1p volume Omega 2) : E2 → ℝ) =ᵐ[volume.restrict Omega]
        fun x ↦ u x i)
    (hut_ae : ∀ i : Fin 3,
      (TauCeti.W1p.value (utSob i : TauCeti.W1p volume Omega 2) : E2 → ℝ) =ᵐ[volume.restrict Omega]
        fun x ↦ ut x i)
    (hpde : ∀ x ∈ (Omega : Set E2),
      ut x = Δ u x - (2 * H₀) • vec3Cross (partialX u x) (partialY u x))
    (i₀ : Fin 3) (φ : 𝓓(Omega, ℝ)) :
    ∑ i : Fin 3, ⟪TauCeti.W1p.gradient (uSob i : TauCeti.W1p volume Omega 2),
      TauCeti.W1p.gradient (((PiLp.single 2 i₀ (ofTestW1p0 Omega φ) : H10Vec3 Omega) i :
          TauCeti.W1p0 volume Omega 2) : TauCeti.W1p volume Omega 2)⟫_ℝ +
      2 * H₀ * wenteTripleBilin Omega
        (PiLp.single 2 i₀ (ofTestW1p0 Omega φ) : H10Vec3 Omega) uSob uSob =
    -(∑ i : Fin 3, ⟪TauCeti.W1p.value (utSob i : TauCeti.W1p volume Omega 2),
      TauCeti.W1p.value (((PiLp.single 2 i₀ (ofTestW1p0 Omega φ) : H10Vec3 Omega) i :
          TauCeti.W1p0 volume Omega 2) : TauCeti.W1p volume Omega 2)⟫_ℝ) := by
  have hO := Omega.isOpen
  have hcont_px : ContinuousOn (partialX u) (Omega : Set E2) :=
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) basisX2).continuous.comp_continuousOn
      (hu_cd.continuousOn_fderiv_of_isOpen hO (by decide))).congr fun x _ ↦ by
      simp [partialX_def, basisX2]
  have hcont_py : ContinuousOn (partialY u) (Omega : Set E2) :=
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) basisY2).continuous.comp_continuousOn
      (hu_cd.continuousOn_fderiv_of_isOpen hO (by decide))).congr fun x _ ↦ by
      simp [partialY_def, basisY2]
  have hcont_cross : ContinuousOn (fun x ↦ vec3Cross (partialX u x) (partialY u x) i₀)
      (Omega : Set E2) :=
    ((EuclideanSpace.proj i₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp_continuousOn
      (vec3CrossBilinL.continuous₂.comp_continuousOn (hcont_px.prodMk hcont_py))).congr
      fun _ _ ↦ by simp [vec3CrossBilinL_apply]
  have hwi2 : ContDiffOn ℝ 2 (fun y ↦ u y i₀) (Omega : Set E2) :=
    (EuclideanSpace.proj i₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp_contDiffOn hu_cd
  have hcont_lap : ContinuousOn (Δ (fun y ↦ u y i₀)) (Omega : Set E2) :=
    hwi2.continuousOn_laplacian hO
  have hint1 := integrable_test_mul φ hcont_lap
  have hint2 := integrable_test_mul φ hcont_cross
  rw [weak_pde_identity_test_grad hu_cd hu_ae i₀ φ,
    weak_pde_identity_test_wente hu_cd hu_ae i₀ φ,
    weak_pde_identity_test_ut hut_ae i₀ φ]
  have hsub :
      ∫ x : E2, (φ : E2 → ℝ) x * ut x i₀ =
        ∫ x : E2,
          ((φ : E2 → ℝ) x * Δ (fun y ↦ u y i₀) x -
            2 * H₀ * ((φ : E2 → ℝ) x * vec3Cross (partialX u x) (partialY u x) i₀)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ (Omega : Set E2)
    · have hx_cd : ContDiffAt ℝ 2 u x := (hu_cd x hx).contDiffAt (hO.mem_nhds hx)
      have hlap := laplacian_apply hx_cd i₀
      have hp := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z i₀) (hpde x hx)
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hp
      dsimp only
      rw [hp, hlap]
      ring
    · have hx_not : x ∉ tsupport (φ : E2 → ℝ) := fun h ↦ hx (φ.tsupport_subset h)
      simp [image_eq_zero_of_notMem_tsupport hx_not]
  rw [hsub, integral_sub hint1 (hint2.const_mul (2 * H₀)), integral_const_mul]
  ring

private lemma weak_pde_identity_coord
    {Omega : Opens E2} {H₀ : ℝ}
    {uSob utSob : H10Vec3 Omega}
    {u ut : E2 → EuclideanSpace ℝ (Fin 3)}
    (hu_cd : ContDiffOn ℝ 2 u (Omega : Set E2))
    (hu_ae : ∀ i : Fin 3,
      (TauCeti.W1p.value (uSob i : TauCeti.W1p volume Omega 2) : E2 → ℝ) =ᵐ[volume.restrict Omega]
        fun x ↦ u x i)
    (hut_ae : ∀ i : Fin 3,
      (TauCeti.W1p.value (utSob i : TauCeti.W1p volume Omega 2) : E2 → ℝ) =ᵐ[volume.restrict Omega]
        fun x ↦ ut x i)
    (hpde : ∀ x ∈ (Omega : Set E2),
      ut x = Δ u x - (2 * H₀) • vec3Cross (partialX u x) (partialY u x))
    (i₀ : Fin 3) (w : TauCeti.W1p0 volume Omega 2) :
    ∑ i : Fin 3, ⟪TauCeti.W1p.gradient (uSob i : TauCeti.W1p volume Omega 2),
      TauCeti.W1p.gradient (((PiLp.single 2 i₀ w : H10Vec3 Omega) i :
          TauCeti.W1p0 volume Omega 2) : TauCeti.W1p volume Omega 2)⟫_ℝ +
      2 * H₀ * wenteTripleBilin Omega (PiLp.single 2 i₀ w : H10Vec3 Omega) uSob uSob =
    -(∑ i : Fin 3, ⟪TauCeti.W1p.value (utSob i : TauCeti.W1p volume Omega 2),
      TauCeti.W1p.value (((PiLp.single 2 i₀ w : H10Vec3 Omega) i :
          TauCeti.W1p0 volume Omega 2) : TauCeti.W1p volume Omega 2)⟫_ℝ) := by
  let g₁ : TauCeti.W1p0 volume Omega 2 → ℝ := fun w ↦
    ∑ i : Fin 3, ⟪TauCeti.W1p.gradient (uSob i : TauCeti.W1p volume Omega 2),
      TauCeti.W1p.gradient (((PiLp.single 2 i₀ w : H10Vec3 Omega) i :
          TauCeti.W1p0 volume Omega 2) : TauCeti.W1p volume Omega 2)⟫_ℝ +
      2 * H₀ * wenteTripleBilin Omega (PiLp.single 2 i₀ w : H10Vec3 Omega) uSob uSob
  let g₂ : TauCeti.W1p0 volume Omega 2 → ℝ := fun w ↦
    -(∑ i : Fin 3, ⟪TauCeti.W1p.value (utSob i : TauCeti.W1p volume Omega 2),
      TauCeti.W1p.value (((PiLp.single 2 i₀ w : H10Vec3 Omega) i :
          TauCeti.W1p0 volume Omega 2) : TauCeti.W1p volume Omega 2)⟫_ℝ)
  have hsingle_cont : Continuous (fun w : TauCeti.W1p0 volume Omega 2 ↦
      (PiLp.single 2 i₀ w : H10Vec3 Omega)) := by
    refine Metric.continuous_iff.2 fun w ε hε ↦ ⟨ε, hε, fun w' hw' ↦ ?_⟩
    rw [dist_eq_norm] at hw' ⊢
    have hsub : (PiLp.single 2 i₀ w' : H10Vec3 Omega) - PiLp.single 2 i₀ w =
        PiLp.single 2 i₀ (w' - w) := by
      refine PiLp.ext fun j ↦ ?_
      by_cases hj : j = i₀ <;> simp [hj]
    rw [hsub, PiLp.norm_single]
    exact hw'
  have hg1_cont : Continuous g₁ := by
    have hterm (i : Fin 3) : Continuous (fun w : TauCeti.W1p0 volume Omega 2 ↦
        ⟪TauCeti.W1p.gradient (uSob i : TauCeti.W1p volume Omega 2),
          TauCeti.W1p.gradient (((PiLp.single 2 i₀ w : H10Vec3 Omega) i :
              TauCeti.W1p0 volume Omega 2) : TauCeti.W1p volume Omega 2)⟫_ℝ) :=
      ((innerSL ℝ (TauCeti.W1p.gradient (uSob i : TauCeti.W1p volume Omega 2))).continuous.comp
        (TauCeti.W1p.gradientL.continuous.comp
          ((TauCeti.w1p0Submodule volume Omega 2).toSubmodule.subtypeL.continuous.comp
            ((PiLp.continuous_apply (p := 2)
              (β := fun _ : Fin 3 ↦ TauCeti.W1p0 volume Omega 2) i).comp hsingle_cont)))).congr
        fun w ↦ by simp [TauCeti.W1p.gradientL_apply]
    have hsum : Continuous (fun w : TauCeti.W1p0 volume Omega 2 ↦
        ∑ i : Fin 3, ⟪TauCeti.W1p.gradient (uSob i : TauCeti.W1p volume Omega 2),
          TauCeti.W1p.gradient (((PiLp.single 2 i₀ w : H10Vec3 Omega) i :
              TauCeti.W1p0 volume Omega 2) : TauCeti.W1p volume Omega 2)⟫_ℝ) := by
      simp_rw [Fin.sum_univ_three]
      exact ((hterm 0).add (hterm 1)).add (hterm 2)
    have hw_lin : Continuous (fun v : H10Vec3 Omega ↦
        wenteTripleBilin Omega v uSob uSob) :=
      (LinearMap.mkContinuous
        { toFun := fun v ↦ wenteTripleBilin Omega v uSob uSob
          map_add' := fun a b ↦ wenteTripleBilin_add_left Omega a b uSob uSob
          map_smul' := fun c a ↦
            (wenteTripleBilin_smul_left Omega c a uSob uSob).trans
              (by rw [RingHom.id_apply, smul_eq_mul]) }
        (3 * ‖uSob‖ * ‖uSob‖) fun v ↦ by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
          exact (wenteTripleBilin_norm_le Omega v uSob uSob).trans_eq (by ring)).continuous
    exact hsum.add (continuous_const.mul (hw_lin.comp hsingle_cont))
  have hg2_cont : Continuous g₂ := by
    have hterm (i : Fin 3) : Continuous (fun w : TauCeti.W1p0 volume Omega 2 ↦
        ⟪TauCeti.W1p.value (utSob i : TauCeti.W1p volume Omega 2),
          TauCeti.W1p.value (((PiLp.single 2 i₀ w : H10Vec3 Omega) i :
              TauCeti.W1p0 volume Omega 2) : TauCeti.W1p volume Omega 2)⟫_ℝ) :=
      ((innerSL ℝ (TauCeti.W1p.value (utSob i : TauCeti.W1p volume Omega 2))).continuous.comp
        (TauCeti.W1p.valueL.continuous.comp
          ((TauCeti.w1p0Submodule volume Omega 2).toSubmodule.subtypeL.continuous.comp
            ((PiLp.continuous_apply (p := 2)
              (β := fun _ : Fin 3 ↦ TauCeti.W1p0 volume Omega 2) i).comp hsingle_cont)))).congr
        fun w ↦ by simp [TauCeti.W1p.valueL_apply]
    have hsum : Continuous (fun w : TauCeti.W1p0 volume Omega 2 ↦
        ∑ i : Fin 3, ⟪TauCeti.W1p.value (utSob i : TauCeti.W1p volume Omega 2),
          TauCeti.W1p.value (((PiLp.single 2 i₀ w : H10Vec3 Omega) i :
              TauCeti.W1p0 volume Omega 2) : TauCeti.W1p volume Omega 2)⟫_ℝ) := by
      simp_rw [Fin.sum_univ_three]
      exact ((hterm 0).add (hterm 1)).add (hterm 2)
    exact hsum.neg
  exact congrFun ((denseRange_ofTestW1p0 Omega).equalizer hg1_cont hg2_cont
    (funext fun φ ↦ weak_pde_identity_test hu_cd hu_ae hut_ae hpde i₀ φ)) w

private lemma weak_pde_identity
    {Omega : Opens E2} {H₀ : ℝ}
    {uSob utSob : H10Vec3 Omega}
    {u ut : E2 → EuclideanSpace ℝ (Fin 3)}
    (hu_cd : ContDiffOn ℝ 2 u (Omega : Set E2))
    (hu_ae : ∀ i : Fin 3,
      (TauCeti.W1p.value (uSob i : TauCeti.W1p volume Omega 2) : E2 → ℝ) =ᵐ[volume.restrict Omega]
        fun x ↦ u x i)
    (hut_ae : ∀ i : Fin 3,
      (TauCeti.W1p.value (utSob i : TauCeti.W1p volume Omega 2) : E2 → ℝ) =ᵐ[volume.restrict Omega]
        fun x ↦ ut x i)
    (hpde : ∀ x ∈ (Omega : Set E2),
      ut x = Δ u x - (2 * H₀) • vec3Cross (partialX u x) (partialY u x)) :
    ∀ v : H10Vec3 Omega,
      ∑ i : Fin 3, ⟪TauCeti.W1p.gradient (uSob i : TauCeti.W1p volume Omega 2),
        TauCeti.W1p.gradient (v i : TauCeti.W1p volume Omega 2)⟫_ℝ +
        2 * H₀ * wenteTripleBilin Omega v uSob uSob =
      -(∑ i : Fin 3, ⟪TauCeti.W1p.value (utSob i : TauCeti.W1p volume Omega 2),
        TauCeti.W1p.value (v i : TauCeti.W1p volume Omega 2)⟫_ℝ) := by
  intro v
  have hcoord := fun i₀ w ↦ weak_pde_identity_coord hu_cd hu_ae hut_ae hpde i₀ w
  have hv_decomp : v =
      (PiLp.single 2 0 (v 0) : H10Vec3 Omega) +
        (PiLp.single 2 1 (v 1) : H10Vec3 Omega) +
        (PiLp.single 2 2 (v 2) : H10Vec3 Omega) := by
    refine PiLp.ext fun i ↦ ?_
    fin_cases i <;> simp
  have h0 := hcoord 0 (v 0)
  have h1 := hcoord 1 (v 1)
  have h2 := hcoord 2 (v 2)
  have hgrad_add (a b : H10Vec3 Omega) (i : Fin 3) :
      TauCeti.W1p.gradient ((a + b) i : TauCeti.W1p volume Omega 2) =
        TauCeti.W1p.gradient (a i : TauCeti.W1p volume Omega 2) +
          TauCeti.W1p.gradient (b i : TauCeti.W1p volume Omega 2) := by
    rw [← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.gradientL_apply,
      ← TauCeti.W1p.gradientL_apply, ← map_add]
    rfl
  have hval_add (a b : H10Vec3 Omega) (i : Fin 3) :
      TauCeti.W1p.value ((a + b) i : TauCeti.W1p volume Omega 2) =
        TauCeti.W1p.value (a i : TauCeti.W1p volume Omega 2) +
          TauCeti.W1p.value (b i : TauCeti.W1p volume Omega 2) := by
    rw [← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply,
      ← TauCeti.W1p.valueL_apply, ← map_add]
    rfl
  rw [hv_decomp]
  simp only [hgrad_add, hval_add, inner_add_right, Finset.sum_add_distrib,
    wenteTripleBilin_add_left]
  have hcomb :
      ∀ s0 s1 s2 w0 w1 w2 v0 v1 v2 : ℝ,
        s0 + 2 * H₀ * w0 = -v0 → s1 + 2 * H₀ * w1 = -v1 → s2 + 2 * H₀ * w2 = -v2 →
        s0 + s1 + s2 + 2 * H₀ * (w0 + w1 + w2) = -(v0 + v1 + v2) := by
    intros
    linarith
  exact hcomb _ _ _ _ _ _ _ _ _ h0 h1 h2

/-- Differential identity (Section 2, (2.5)) for a regular solution to the `H₀`-surface
heat flow: `(d/dt) ‖u(t)‖₂² = -2 N(u(t))` for every `t ∈ (0, T)`. -/
theorem hasDerivAt_l2NormSq
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    {H₀ : ℝ} {u₀ : H10Vec3 Omega} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hflow : IsRegularHSurfaceFlow H₀ Omega u₀ T u) :
    ∃ uSob : ℝ → H10Vec3 Omega,
      uSob 0 = u₀ ∧
      ContinuousOn uSob (Ico 0 T) ∧
      (∀ t ∈ Ico 0 T, ∀ i : Fin 3,
        (TauCeti.W1p.value (uSob t i : TauCeti.W1p volume Omega 2) :
          EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Omega] fun x ↦ u t x i) ∧
      ∀ t ∈ Ioo 0 T,
        HasDerivAt (fun s ↦ l2NormSq (uSob s)) (-2 * nehariFunctional H₀ (uSob t)) t := by
  obtain ⟨hT, uSob, utSob, ut, hu₀, huSob_cont, hu_ae, hreg⟩ := hflow
  refine ⟨uSob, hu₀, huSob_cont, hu_ae, fun t ht ↦ ?_⟩
  let μ := volume.restrict (Omega : Set E2)
  let L_val (i : Fin 3) : H10Vec3 Omega →L[ℝ] Lp ℝ 2 μ :=
    TauCeti.W1p.valueL.comp
      ((TauCeti.w1p0Submodule volume Omega 2).toSubmodule.subtypeL.comp
        (PiLp.proj (p := 2) (fun _ : Fin 3 ↦ TauCeti.W1p0 volume Omega 2) i))
  obtain ⟨huSob_deriv, hu_cd, hpt⟩ := hreg t ht
  have hut_ae : ∀ i : Fin 3,
      (TauCeti.W1p.value (utSob t i : TauCeti.W1p volume Omega 2) : E2 → ℝ) =ᵐ[μ]
        fun x ↦ ut t x i :=
    value_utSob_ae_eq_ut huSob_deriv
      (Filter.Eventually.mono (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ hu_ae s (Ioo_subset_Ico_self hs))
      fun x hx ↦ (hpt x hx).1
  have hweak := weak_pde_identity hu_cd (hu_ae t (Ioo_subset_Ico_self ht)) hut_ae
    (fun x hx ↦ (hpt x hx).2) (uSob t)
  have hterm (i : Fin 3) :
      HasDerivAt (fun s ↦ ‖TauCeti.W1p.value (uSob s i : TauCeti.W1p volume Omega 2)‖ ^ 2)
        (2 * ⟪TauCeti.W1p.value (utSob t i : TauCeti.W1p volume Omega 2),
          TauCeti.W1p.value (uSob t i : TauCeti.W1p volume Omega 2)⟫_ℝ) t := by
    have hL (v : H10Vec3 Omega) :
        L_val i v = TauCeti.W1p.value (v i : TauCeti.W1p volume Omega 2) :=
      TauCeti.W1p.valueL_apply _
    have hd : HasDerivAt (fun s ↦ TauCeti.W1p.value (uSob s i : TauCeti.W1p volume Omega 2))
        (TauCeti.W1p.value (utSob t i : TauCeti.W1p volume Omega 2)) t := by
      simpa only [Function.comp_def, hL] using (L_val i).hasFDerivAt.comp_hasDerivAt t huSob_deriv
    simpa only [real_inner_comm (TauCeti.W1p.value (utSob t i : TauCeti.W1p volume Omega 2))]
      using hd.norm_sq
  have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) ↦ hterm i
  have hderiv_eq :
      (∑ i : Fin 3, 2 * ⟪TauCeti.W1p.value (utSob t i : TauCeti.W1p volume Omega 2),
        TauCeti.W1p.value (uSob t i : TauCeti.W1p volume Omega 2)⟫_ℝ) =
        -2 * nehariFunctional H₀ (uSob t) := by
    rw [← Finset.mul_sum]
    have hgrad_sq :
        ∑ i : Fin 3, ⟪TauCeti.W1p.gradient (uSob t i : TauCeti.W1p volume Omega 2),
          TauCeti.W1p.gradient (uSob t i : TauCeti.W1p volume Omega 2)⟫_ℝ =
          dirichletNormSq (uSob t) := by
      rw [dirichletNormSq_def]
      exact Finset.sum_congr rfl fun i _ ↦ real_inner_self_eq_norm_sq _
    rw [hgrad_sq, ← tripleVolumeIntegral_def, ← nehariFunctional_def] at hweak
    have hcomb : ∀ a b : ℝ, b = -a → 2 * a = -2 * b := fun a b h ↦ by linarith
    exact hcomb _ _ hweak
  rw [hderiv_eq] at hsum
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ l2NormSq_def (uSob s))

/-- Differential energy dissipation identity on `(0, T)` (Section 2, Lemma 1):
`(d/dt) E(u(t)) = -‖u_t(t)‖₂² = -∫_Ω ‖u_t(t, x)‖² dx` for every `t ∈ (0, T)`. -/
theorem hasDerivAt_potentialEnergy
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    {H₀ : ℝ} {u₀ : H10Vec3 Omega} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hflow : IsRegularHSurfaceFlow H₀ Omega u₀ T u) :
    ∃ (uSob utSob : ℝ → H10Vec3 Omega)
      (ut : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)),
      uSob 0 = u₀ ∧
      ContinuousOn uSob (Ico 0 T) ∧
      (∀ t ∈ Ico 0 T, ∀ i : Fin 3,
        (TauCeti.W1p.value (uSob t i : TauCeti.W1p volume Omega 2) :
          EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Omega] fun x ↦ u t x i) ∧
      ∀ t ∈ Ioo 0 T,
        HasDerivAt uSob (utSob t) t ∧
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))), HasDerivAt (fun s ↦ u s x) (ut t x) t) ∧
        (∀ i : Fin 3,
          (TauCeti.W1p.value (utSob t i : TauCeti.W1p volume Omega 2) :
            EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Omega] fun x ↦ ut t x i) ∧
        l2NormSq (utSob t) =
          ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖ut t x‖ ^ 2 ∧
        HasDerivAt (fun s ↦ potentialEnergy H₀ (uSob s)) (-l2NormSq (utSob t)) t := by
  obtain ⟨hT, uSob, utSob, ut, hu₀, huSob_cont, hu_ae, hreg⟩ := hflow
  refine ⟨uSob, utSob, ut, hu₀, huSob_cont, hu_ae, fun t ht ↦ ?_⟩
  let μ := volume.restrict (Omega : Set E2)
  let L_grad (i : Fin 3) : H10Vec3 Omega →L[ℝ] Lp E2 2 μ :=
    TauCeti.W1p.gradientL.comp
      ((TauCeti.w1p0Submodule volume Omega 2).toSubmodule.subtypeL.comp
        (PiLp.proj (p := 2) (fun _ : Fin 3 ↦ TauCeti.W1p0 volume Omega 2) i))
  obtain ⟨huSob_deriv, hu_cd, hpt⟩ := hreg t ht
  have hut_ae : ∀ i : Fin 3,
      (TauCeti.W1p.value (utSob t i : TauCeti.W1p volume Omega 2) : E2 → ℝ) =ᵐ[μ]
        fun x ↦ ut t x i :=
    value_utSob_ae_eq_ut huSob_deriv
      (Filter.Eventually.mono (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ hu_ae s (Ioo_subset_Ico_self hs))
      fun x hx ↦ (hpt x hx).1
  have hl2_eq : l2NormSq (utSob t) = ∫ x in (Omega : Set E2), ‖ut t x‖ ^ 2 :=
    l2NormSq_eq_setIntegral_of_ae_eq hut_ae
  have hweak := weak_pde_identity hu_cd (hu_ae t (Ioo_subset_Ico_self ht)) hut_ae
    (fun x hx ↦ (hpt x hx).2) (utSob t)
  have hterm (i : Fin 3) :
      HasDerivAt (fun s ↦ ‖TauCeti.W1p.gradient (uSob s i : TauCeti.W1p volume Omega 2)‖ ^ 2)
        (2 * ⟪TauCeti.W1p.gradient (uSob t i : TauCeti.W1p volume Omega 2),
          TauCeti.W1p.gradient (utSob t i : TauCeti.W1p volume Omega 2)⟫_ℝ) t := by
    have hL (v : H10Vec3 Omega) :
        L_grad i v = TauCeti.W1p.gradient (v i : TauCeti.W1p volume Omega 2) :=
      TauCeti.W1p.gradientL_apply _
    have hd : HasDerivAt (fun s ↦ TauCeti.W1p.gradient (uSob s i : TauCeti.W1p volume Omega 2))
        (TauCeti.W1p.gradient (utSob t i : TauCeti.W1p volume Omega 2)) t := by
      simpa only [Function.comp_def, hL] using
        (L_grad i).hasFDerivAt.comp_hasDerivAt t huSob_deriv
    exact hd.norm_sq
  have hdir_deriv :
      HasDerivAt (fun s ↦ dirichletNormSq (uSob s))
        (2 * ∑ i : Fin 3, ⟪TauCeti.W1p.gradient (uSob t i : TauCeti.W1p volume Omega 2),
          TauCeti.W1p.gradient (utSob t i : TauCeti.W1p volume Omega 2)⟫_ℝ) t := by
    have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) ↦ hterm i
    rw [← Finset.mul_sum] at hsum
    exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ dirichletNormSq_def _)
  have hvol_deriv :
      HasDerivAt (fun s ↦ tripleVolumeIntegral (uSob s))
        (3 * wenteTripleBilin Omega (utSob t) (uSob t) (uSob t)) t :=
    (hasDerivAt_wenteTripleBilin_diag huSob_deriv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ tripleVolumeIntegral_def _)
  have hE_deriv := (hdir_deriv.const_mul (1 / 2 : ℝ)).add (hvol_deriv.const_mul (2 * H₀ / 3 : ℝ))
  have hderiv_val :
      (1 / 2 : ℝ) * (2 * ∑ i : Fin 3, ⟪TauCeti.W1p.gradient
        (uSob t i : TauCeti.W1p volume Omega 2),
        TauCeti.W1p.gradient (utSob t i : TauCeti.W1p volume Omega 2)⟫_ℝ) +
        (2 * H₀ / 3 : ℝ) * (3 * wenteTripleBilin Omega (utSob t) (uSob t) (uSob t)) =
        -l2NormSq (utSob t) := by
    have hl2_inner :
        ∑ i : Fin 3, ⟪TauCeti.W1p.value (utSob t i : TauCeti.W1p volume Omega 2),
          TauCeti.W1p.value (utSob t i : TauCeti.W1p volume Omega 2)⟫_ℝ =
          l2NormSq (utSob t) := by
      rw [l2NormSq_def]
      exact Finset.sum_congr rfl fun i _ ↦ real_inner_self_eq_norm_sq _
    rw [hl2_inner] at hweak
    have hcomb : ∀ a b c : ℝ, a + 2 * H₀ * b = -c →
        (1 / 2 : ℝ) * (2 * a) + (2 * H₀ / 3 : ℝ) * (3 * b) = -c := fun a b c h ↦ by linarith
    exact hcomb _ _ _ hweak
  rw [hderiv_val] at hE_deriv
  refine ⟨huSob_deriv, fun x hx ↦ (hpt x hx).1, hut_ae, hl2_eq, ?_⟩
  exact hE_deriv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ potentialEnergy_def _ _)

private lemma integrableOn_and_integral_of_hasDerivAt_neg_nonneg
    {f g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf_cont : ContinuousOn f (Icc 0 t))
    (hf_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt f (-g s) s)
    (hg_nonneg : ∀ s ∈ Ioo 0 t, 0 ≤ g s) :
    IntegrableOn g (Ioc 0 t) ∧ (∫ s in (0 : ℝ)..t, g s) = f 0 - f t := by
  have hf_neg_cont : ContinuousOn (fun s ↦ -f s) (Icc 0 t) := hf_cont.neg
  have hf_neg_deriv : ∀ s ∈ Ioo 0 t, 0 ≤ deriv (fun x ↦ -f x) s := by
    intro s hs
    have hd : HasDerivAt (fun x ↦ -f x) (g s) s :=
      (hf_deriv s hs).fun_neg.congr_deriv (neg_neg (g s))
    rw [hd.deriv]
    exact hg_nonneg s hs
  have hint_deriv : IntervalIntegrable (deriv (fun x ↦ -f x)) volume 0 t := by
    refine intervalIntegral.intervalIntegrable_deriv_of_nonneg
      (g := fun x ↦ -f x) (g' := deriv (fun x ↦ -f x)) ?_ ?_ ?_
    · simpa [uIcc_of_le ht] using hf_neg_cont
    · intro s hs
      rw [min_eq_left ht, max_eq_right ht] at hs
      exact (hf_deriv s hs).fun_neg.differentiableAt.hasDerivAt
    · intro s hs
      rw [min_eq_left ht, max_eq_right ht] at hs
      exact hf_neg_deriv s hs
  have hderiv_ae : deriv (fun x ↦ -f x) =ᵐ[volume.restrict (uIoc 0 t)] g := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc, uIoc_of_le ht]
    have hae_ne : ∀ᵐ s ∂volume, s ≠ t := compl_mem_ae_iff.2 (measure_singleton t)
    filter_upwards [hae_ne] with s hne hs
    have hs_oo : s ∈ Ioo 0 t := ⟨hs.1, lt_of_le_of_ne hs.2 hne⟩
    have hd : HasDerivAt (fun x ↦ -f x) (g s) s :=
      (hf_deriv s hs_oo).fun_neg.congr_deriv (neg_neg (g s))
    exact hd.deriv
  have hint_g : IntervalIntegrable g volume 0 t := hint_deriv.congr_ae hderiv_ae
  have hint_on : IntegrableOn g (Ioc 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1 hint_g
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hf_cont hf_deriv hint_g.neg
  rw [intervalIntegral.integral_neg] at hftc
  exact ⟨hint_on, by linarith⟩

/-- **Lemma 1 (Section 2, (2.3))**: for any regular solution
`u : Ω × [0, T) → ℝ³` (`0 < T ≤ ∞`) to problem (1.2) with `H ≡ H₀` and `χ = 0`,
`∫_{t₁}^{t₂} ∫_Ω ‖u_t(s, x)‖² dx ds + E(u(t₂)) = E(u(t₁))` for all `0 ≤ t₁ ≤ t₂ < T`. -/
theorem energy_identity
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    {H₀ : ℝ} {u₀ : H10Vec3 Omega} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hflow : IsRegularHSurfaceFlow H₀ Omega u₀ T u) :
    ∃ (uSob utSob : ℝ → H10Vec3 Omega)
      (ut : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)),
      uSob 0 = u₀ ∧
      ContinuousOn uSob (Ico 0 T) ∧
      (∀ t ∈ Ico 0 T, ∀ i : Fin 3,
        (TauCeti.W1p.value (uSob t i : TauCeti.W1p volume Omega 2) :
          EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Omega] fun x ↦ u t x i) ∧
      (∀ t ∈ Ioo 0 T,
        HasDerivAt uSob (utSob t) t ∧
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))), HasDerivAt (fun s ↦ u s x) (ut t x) t) ∧
        (∀ i : Fin 3,
          (TauCeti.W1p.value (utSob t i : TauCeti.W1p volume Omega 2) :
            EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Omega] fun x ↦ ut t x i) ∧
        l2NormSq (utSob t) =
          ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖ut t x‖ ^ 2) ∧
      (∀ t ∈ Ico 0 T, IntegrableOn (fun s ↦ l2NormSq (utSob s)) (Ioc 0 t)) ∧
      (∀ t ∈ Ico 0 T,
        IntegrableOn (fun s ↦ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖ut s x‖ ^ 2)
          (Ioc 0 t)) ∧
      ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ < T →
        (∫ s in t₁..t₂, ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖ut s x‖ ^ 2) +
          potentialEnergy H₀ (uSob t₂) = potentialEnergy H₀ (uSob t₁) := by
  obtain ⟨uSob, utSob, ut, hu₀, huSob_cont, hu_ae, hreg⟩ := hasDerivAt_potentialEnergy hflow
  have hE_cont : ContinuousOn (fun s ↦ potentialEnergy H₀ (uSob s)) (Ico 0 T) := by
    have hdir_cont : Continuous (fun v : H10Vec3 Omega ↦ dirichletNormSq v) := by
      rw [funext dirichletNormSq_def]
      have hcomp (i : Fin 3) : Continuous (fun v : H10Vec3 Omega ↦
          ‖TauCeti.W1p.gradient (v i : TauCeti.W1p volume Omega 2)‖ ^ 2) := by
        have hg : Continuous (fun v : H10Vec3 Omega ↦
            TauCeti.W1p.gradientL (v i : TauCeti.W1p volume Omega 2)) :=
          TauCeti.W1p.gradientL.continuous.comp
            ((TauCeti.w1p0Submodule volume Omega 2).toSubmodule.subtypeL.continuous.comp
              (PiLp.continuous_apply (p := 2)
                (β := fun _ : Fin 3 ↦ TauCeti.W1p0 volume Omega 2) i))
        exact ((continuous_norm.comp hg).pow 2).congr fun v ↦ by simp [TauCeti.W1p.gradientL_apply]
      simp_rw [Fin.sum_univ_three]
      exact ((hcomp 0).add ((hcomp 1).add (hcomp 2))).congr fun v ↦ by simp [Pi.add_apply]; ring
    have hE_cont_all : Continuous (fun v : H10Vec3 Omega ↦ potentialEnergy H₀ v) := by
      rw [funext (potentialEnergy_def H₀)]
      exact (continuous_const.mul hdir_cont).add
        (continuous_const.mul continuous_tripleVolumeIntegral)
    exact hE_cont_all.comp_continuousOn huSob_cont
  have hutSob_int : ∀ t ∈ Ico 0 T, IntegrableOn (fun s ↦ l2NormSq (utSob s)) (Ioc 0 t) := by
    intro t ht
    exact (integrableOn_and_integral_of_hasDerivAt_neg_nonneg ht.1
      (hE_cont.mono (Icc_subset_Ico_right ht.2))
      (fun s hs ↦ (hreg s ⟨hs.1, hs.2.trans ht.2⟩).2.2.2.2)
      (fun s _ ↦ l2NormSq_nonneg _)).1
  have hut_int : ∀ t ∈ Ico 0 T,
      IntegrableOn (fun s ↦ ∫ x in (Omega : Set E2), ‖ut s x‖ ^ 2) (Ioc 0 t) := by
    intro t ht
    refine Integrable.congr (hutSob_int t ht) ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    have hae_ne : ∀ᵐ s ∂volume, s ≠ t := compl_mem_ae_iff.2 (measure_singleton t)
    filter_upwards [hae_ne] with s hne hs
    have hs_oo : s ∈ Ioo 0 T := ⟨hs.1, (lt_of_le_of_ne hs.2 hne).trans ht.2⟩
    exact (hreg s hs_oo).2.2.2.1
  refine ⟨uSob, utSob, ut, hu₀, huSob_cont, hu_ae, fun t ht ↦ ?_, hutSob_int, hut_int, ?_⟩
  · have hr := hreg t ht
    exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1⟩
  · intro t₁ t₂ ht₁ ht₁₂ ht₂
    rcases eq_or_lt_of_le ht₁₂ with rfl | ht₁₂_lt
    · simp
    let D : ℝ → ℝ := fun s ↦ ∫ x in (Omega : Set E2), ‖ut s x‖ ^ 2
    have hD_int : IntervalIntegrable D volume t₁ t₂ := by
      have hsub : Ioc t₁ t₂ ⊆ Ioc 0 t₂ := Ioc_subset_Ioc_left ht₁
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₁₂_lt.le).2
        ((hut_int t₂ ⟨ht₁.trans ht₁₂_lt.le, ht₂⟩).mono_set hsub)
    have hE_Icc : ContinuousOn (fun s ↦ potentialEnergy H₀ (uSob s)) (Icc t₁ t₂) :=
      hE_cont.mono fun s hs ↦ ⟨ht₁.trans hs.1, hs.2.trans_lt ht₂⟩
    have hE_deriv_oo : ∀ s ∈ Ioo t₁ t₂,
        HasDerivAt (fun r ↦ potentialEnergy H₀ (uSob r)) (-D s) s := by
      intro s hs
      have hs_oo : s ∈ Ioo 0 T := ⟨lt_of_le_of_lt ht₁ hs.1, lt_trans hs.2 ht₂⟩
      have hr := hreg s hs_oo
      simpa only [D, ← hr.2.2.2.1] using hr.2.2.2.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁₂_lt.le hE_Icc
      hE_deriv_oo hD_int.neg
    rw [intervalIntegral.integral_neg] at hftc
    linarith

/-- Monotonicity of potential energy along regular solutions (Section 2, Lemma 1):
`E(u(t₂)) ≤ E(u(t₁))` for all `0 ≤ t₁ ≤ t₂ < T`. -/
theorem potentialEnergy_antitone
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    {H₀ : ℝ} {u₀ : H10Vec3 Omega} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hflow : IsRegularHSurfaceFlow H₀ Omega u₀ T u) :
    ∃ uSob : ℝ → H10Vec3 Omega,
      uSob 0 = u₀ ∧
      ContinuousOn uSob (Ico 0 T) ∧
      (∀ t ∈ Ico 0 T, ∀ i : Fin 3,
        (TauCeti.W1p.value (uSob t i : TauCeti.W1p volume Omega 2) :
          EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Omega] fun x ↦ u t x i) ∧
      ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ < T →
        potentialEnergy H₀ (uSob t₂) ≤ potentialEnergy H₀ (uSob t₁) := by
  obtain ⟨uSob, _, ut, hu₀, huSob_cont, hu_ae, _, _, _, hei⟩ := energy_identity hflow
  refine ⟨uSob, hu₀, huSob_cont, hu_ae, fun {t₁ t₂} ht₁ ht₁₂ ht₂ ↦ ?_⟩
  have hnn : 0 ≤ ∫ s in t₁..t₂, ∫ x in (Omega : Set E2), ‖ut s x‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht₁₂ fun s _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  linarith [hei ht₁ ht₁₂ ht₂]

end Papers.arxiv_2104_01513
