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
public import Papers.arxiv_2111_02384.HyperbolicPoisson

import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure
import PaperLib.Probability.Moments.UniformSphere
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral
import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Geometry.Sphere.LinearIsometry
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Mean-Value Property and Poisson Representation for Hyperbolic-Harmonic Functions

This module proves the spherical mean-value property (`SchNM_MM_Malay.tex:955`, item c) and the
hyperbolic Poisson integral representation (`SchNM_MM_Malay.tex:939-943`, item a) for bounded
hyperbolic-harmonic functions on the unit ball of `ℝⁿ`, together with the origin evaluation
formula against `uniformSphereMeasure`, from Section 4 of M. Mateljević and N. Mutavdžić,
*"The Boundary Schwarz lemma for harmonic and pluriharmonic mappings and some generalisations"*
(`arXiv:2111.02384v5`).

All results are proved under standard Lean axioms without additional axioms.

## Main declarations

* `Papers.«arxiv-2111.02384».integral_uniformSphereMeasure_smul_of_isHyperbolicHarmonicOn`,
  `Papers.«arxiv-2111.02384».integral_toSphere_smul_of_isHyperbolicHarmonicOn`: spherical
  mean-value property `∫_{S^{n-1}} u(r η) dσ₀(η) = u(0)` (`1 ≤ n`, `0 ≤ r < 1`).
* `Papers.«arxiv-2111.02384».exists_hyperbolicPoissonIntegral_eq_of_isHyperbolicHarmonicOn`:
  hyperbolic Poisson representation `u = P_hyp[g]` on `ball 0 1` for bounded hyperbolic-harmonic
  functions (`2 ≤ n`, `|g| ≤ M`).
* `Papers.«arxiv-2111.02384».hyperbolicPoissonIntegral_zero_eq_integral_uniformSphereMeasure`:
  origin evaluation `P_hyp[g](0) = ∫ g dσ₀` (`1 ≤ n`).

## Source correspondence

* `SchNM_MM_Malay.tex:939-943` (item a): hyperbolic Poisson representation for bounded
  hyperbolic-harmonic functions on `Bⁿ`.
* `SchNM_MM_Malay.tex:955` (item c): mean-value property on Euclidean spheres around `0`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_02384

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set
open scoped BoundedContinuousFunction ContDiff Gradient RealInnerProductSpace Topology

/-! ### 1. Orthogonal Haar Convolution and Spherical Mean-Value Property -/

section HaarConvolutionAndMeanValue

private def haarConv {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ : Matrix.orthogonalGroup (Fin n) ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ Q : Matrix.orthogonalGroup (Fin n) ℝ,
    φ Q • u (orthToLinearIsometryEquiv Q x) ∂orthogonalHaarProbMeasure n

private lemma continuous_orthToCLM_apply {n : ℕ} :
    Continuous fun p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      orthToLinearIsometryEquiv p.1 p.2 :=
  ((continuous_orthToLinearIsometryEquiv n).comp continuous_fst).clm_apply continuous_snd

private lemma isHyperbolicHarmonicOn_haarConv {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsHyperbolicHarmonicOn n u (ball 0 1))
    {φ : Matrix.orthogonalGroup (Fin n) ℝ → ℝ} (hφ : Continuous φ) :
    IsHyperbolicHarmonicOn n (haarConv u φ) (ball 0 1) := by
  let μ := orthogonalHaarProbMeasure n
  let E := EuclideanSpace ℝ (Fin n)
  let P := E →L[ℝ] E
  let W : Set (E × P) := {p | p.2 p.1 ∈ ball (0 : E) 1}
  let F : E × P → ℝ := fun p ↦ u (p.2 p.1)
  let ι : Matrix.orthogonalGroup (Fin n) ℝ → P :=
    fun Q ↦ (orthToLinearIsometryEquiv Q).toContinuousLinearMap
  have hι : Continuous ι := continuous_orthToLinearIsometryEquiv n
  have heval_cont : Continuous (fun p : E × P ↦ p.2 p.1) :=
    continuous_snd.clm_apply continuous_fst
  have hW : IsOpen W := isOpen_ball.preimage heval_cont
  have heval_cd : ContDiff ℝ ⊤ (fun p : E × P ↦ p.2 p.1) :=
    contDiff_snd.clm_apply contDiff_fst
  have hu_cd : ContDiffOn ℝ 2 u (ball 0 1) :=
    ((isHyperbolicHarmonicOn_def n u (ball 0 1)).mp hu).1
  have hF2 : ContDiffOn ℝ ((2 : ℕ∞) : ℕ∞ω) F W :=
    (hu_cd.of_le (by norm_num)).comp (heval_cd.contDiffOn.of_le le_top) (fun _ hp ↦ hp)
  have hF2' : ContDiffOn ℝ 2 F W :=
    hu_cd.comp (heval_cd.contDiffOn.of_le le_top) (fun _ hp ↦ hp)
  have hF1 : ContDiffOn ℝ 1 F W := hF2'.of_le (by norm_num)
  have hUW : ∀ x ∈ ball (0 : E) 1, ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ, (x, ι Q) ∈ W :=
    fun x hx Q ↦ by
      change (orthToLinearIsometryEquiv Q x) ∈ ball (0 : E) 1
      rw [mem_ball_zero_iff, (orthToLinearIsometryEquiv Q).norm_map]
      exact mem_ball_zero_iff.mp hx
  have hφ_int : Integrable φ μ := hφ.integrable_of_hasCompactSupport (.of_compactSpace φ)
  have hcd : ContDiffOn ℝ 2 (haarConv u φ) (ball 0 1) := by
    have hcd0 := TauCeti.contDiffOn_integral_smul_of_contDiffOn
      (n := (2 : ℕ∞)) hφ_int hι hW hF2 hUW
    have heq : (fun x ↦ ∫ y, φ y • F (x, ι y) ∂μ) = haarConv u φ := rfl
    rw [heq] at hcd0
    exact_mod_cast hcd0
  rw [isHyperbolicHarmonicOn_def]
  refine ⟨hcd, fun x hx ↦ ?_⟩
  have hD : ContDiffOn ℝ 1 (fun p : E × P ↦ fderiv ℝ (fun z ↦ F (z, p.2)) p.1) W :=
    ContDiffOn.fderiv_partial_of_isOpen (m := 1) hF2' hW
  have hD_int : Integrable (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
      φ Q • fderiv ℝ (fun z ↦ F (z, ι Q)) x) μ :=
    TauCeti.integrable_smul_of_continuousOn hφ_int hι
      (ContDiffOn.fderiv_partial_of_isOpen (m := 0) (by simpa using hF1) hW).continuousOn
      (hUW x hx)
  have hlap_cont : ContinuousOn (fun p : E × P ↦ Δ (fun z ↦ F (z, p.2)) p.1) W :=
    (TauCeti.traceL.continuous.comp_continuousOn
      (ContDiffOn.fderiv_partial_of_isOpen (m := 0) (by simpa using hD) hW).continuousOn).congr
      fun p _ ↦ TauCeti.laplacian_eq_traceL (fun z ↦ F (z, p.2)) p.1
  have hlap_int : Integrable (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
      φ Q • Δ (fun z ↦ F (z, ι Q)) x) μ :=
    TauCeti.integrable_smul_of_continuousOn hφ_int hι hlap_cont (hUW x hx)
  have hgrad_int : Integrable (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
      φ Q • inner ℝ x (∇ (fun z ↦ F (z, ι Q)) x)) μ := by
    have heq : (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
        φ Q • inner ℝ x (∇ (fun z ↦ F (z, ι Q)) x)) =
        fun Q ↦ (φ Q • fderiv ℝ (fun z ↦ F (z, ι Q)) x) x := by
      ext Q
      rw [smul_apply, real_inner_comm, inner_gradient_left]
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ x).integrable_comp hD_int
  have hlap_eq := TauCeti.laplacian_integral_smul_of_contDiffOn hφ_int hι hW hF2' (hUW x hx)
  have hfderiv_eq := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn hφ_int hι hW hF1 (hUW x hx)
  have hgrad_eq : inner ℝ x (∇ (haarConv u φ) x) =
      ∫ Q : Matrix.orthogonalGroup (Fin n) ℝ,
        φ Q • inner ℝ x (∇ (fun z ↦ F (z, ι Q)) x) ∂μ := by
    rw [real_inner_comm, inner_gradient_left,
      show haarConv u φ = fun z ↦ ∫ Q, φ Q • F (z, ι Q) ∂μ from rfl,
      hfderiv_eq.fderiv, ContinuousLinearMap.integral_apply hD_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun Q ↦ ?_)
    dsimp only
    rw [smul_apply, real_inner_comm, inner_gradient_left]
  rw [hyperbolicLaplacian_def, show Δ (haarConv u φ) x =
      ∫ Q : Matrix.orthogonalGroup (Fin n) ℝ, φ Q • Δ (fun z ↦ F (z, ι Q)) x ∂μ from hlap_eq,
    hgrad_eq, ← integral_const_mul (2 * ((n : ℝ) - 2) / (1 - ‖x‖ ^ 2)),
    ← integral_add hlap_int (hgrad_int.const_mul _)]
  have hzero : (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
      φ Q • Δ (fun z ↦ F (z, ι Q)) x +
        2 * ((n : ℝ) - 2) / (1 - ‖x‖ ^ 2) * (φ Q • inner ℝ x (∇ (fun z ↦ F (z, ι Q)) x))) =
      fun _ ↦ (0 : ℝ) := by
    ext Q
    have hcomp : IsHyperbolicHarmonicOn n (u ∘ orthToLinearIsometryEquiv Q) (ball 0 1) :=
      hu.comp_linearIsometryEquiv (orthToLinearIsometryEquiv Q)
    have hlap0 := ((isHyperbolicHarmonicOn_def n _ (ball 0 1)).mp hcomp).2 x hx
    have hF_eq : (fun z ↦ F (z, ι Q)) = u ∘ orthToLinearIsometryEquiv Q := rfl
    have h1x : (1 - ‖x‖ ^ 2) / 4 ≠ 0 := by
      have : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
      nlinarith [norm_nonneg x]
    rw [← hF_eq, hyperbolicLaplacian_def, mul_eq_zero] at hlap0
    simp only [smul_eq_mul]
    linear_combination φ Q * (hlap0.resolve_left h1x)
  rw [hzero, integral_zero, mul_zero]

private lemma haarConv_one_comp_linearIsometryEquiv {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (l : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    haarConv u (fun _ ↦ 1) (l x) = haarConv u (fun _ ↦ 1) x := by
  obtain ⟨R, rfl⟩ := orthToLinearIsometryEquiv_surjective n l
  simp only [haarConv, one_smul]
  have hcomp : (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
      u (orthToLinearIsometryEquiv Q (orthToLinearIsometryEquiv R x))) =
      fun Q ↦ u (orthToLinearIsometryEquiv (Q * R) x) := by
    ext Q; rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]
  rw [hcomp]
  exact integral_mul_right_eq_self (fun Q ↦ u (orthToLinearIsometryEquiv Q x)) R

/-- Spherical mean-value property for hyperbolic-harmonic functions (`SchNM_MM_Malay.tex:955`,
item c, `1 ≤ n`): the average of `u` over the sphere of radius `r ∈ [0, 1)` equals `u 0`. -/
theorem integral_uniformSphereMeasure_smul_of_isHyperbolicHarmonicOn {n : ℕ} (hn : 1 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsHyperbolicHarmonicOn n u (ball 0 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        u (r • (η : EuclideanSpace ℝ (Fin n)))
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) = u 0 := by
  let μ_S := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  let μ_O := orthogonalHaarProbMeasure n
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  rcases eq_or_lt_of_le hr0 with rfl | hrp
  · simp [integral_const]
  · let v := haarConv u (fun _ ↦ 1)
    have hv_hyp : IsHyperbolicHarmonicOn n v (ball 0 1) :=
      isHyperbolicHarmonicOn_haarConv hu continuous_const
    let w₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
    have hv_const :
        EqOn v (fun _ ↦ v (r • (w₀ : EuclideanSpace ℝ (Fin n)))) (sphere 0 r) := by
      intro y hy
      let w : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        ⟨r⁻¹ • y, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hrp).le,
            mem_sphere_zero_iff_norm.mp hy, inv_mul_cancel₀ hrp.ne']⟩
      obtain ⟨l, hl⟩ := MulAction.exists_smul_eq
        (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) w₀ w
      have hlw : l (w₀ : EuclideanSpace ℝ (Fin n)) = (w : EuclideanSpace ℝ (Fin n)) := by
        rw [← LinearIsometryEquiv.coe_smul_unitSphere, hl]
      have hy_eq : l (r • (w₀ : EuclideanSpace ℝ (Fin n))) = y := by
        rw [map_smul, hlw]
        dsimp [w]
        rw [smul_smul, mul_inv_cancel₀ hrp.ne', one_smul]
      dsimp only [v]
      rw [← hy_eq, haarConv_one_comp_linearIsometryEquiv u l (r • (w₀ : EuclideanSpace ℝ (Fin n)))]
    have hball_sub : closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ ball 0 1 :=
      closedBall_subset_ball hr1
    have heq_cb : EqOn v (fun _ ↦ v (r • (w₀ : EuclideanSpace ℝ (Fin n)))) (closedBall 0 r) :=
      eqOn_closedBall_of_isHyperbolicHarmonicOn hn hrp hr1
        (((isHyperbolicHarmonicOn_def n v (ball 0 1)).mp hv_hyp).1.continuousOn.mono hball_sub)
        continuousOn_const (hv_hyp.mono (ball_subset_ball hr1.le))
        (IsHyperbolicHarmonicOn.const n _ _) hv_const
    have hv0 : v 0 = u 0 := by simp [v, haarConv]
    have hv_pt : ∀ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        v (r • (η : EuclideanSpace ℝ (Fin n))) = u 0 := fun η ↦ by
      have hη_cb : r • (η : EuclideanSpace ℝ (Fin n)) ∈
          closedBall (0 : EuclideanSpace ℝ (Fin n)) r := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hrp.le,
          norm_eq_of_mem_sphere η, mul_one]
      rw [heq_cb hη_cb, ← heq_cb (mem_closedBall_self hrp.le), hv0]
    have hint_prod : Integrable (Function.uncurry
        fun (η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
          (Q : Matrix.orthogonalGroup (Fin n) ℝ) ↦
        u (orthToLinearIsometryEquiv Q (r • (η : EuclideanSpace ℝ (Fin n)))))
        (μ_S.prod μ_O) := by
      have hcont_arg : Continuous (fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
            Matrix.orthogonalGroup (Fin n) ℝ ↦
          orthToLinearIsometryEquiv p.2 (r • (p.1 : EuclideanSpace ℝ (Fin n)))) :=
        continuous_orthToCLM_apply.comp
          (continuous_snd.prodMk ((continuous_const_smul r).comp
            (continuous_subtype_val.comp continuous_fst)))
      have hcont :=
        ((isHyperbolicHarmonicOn_def n u (ball 0 1)).mp hu).1.continuousOn.comp_continuous
          hcont_arg fun p ↦ by
            rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map, norm_smul,
              Real.norm_of_nonneg hrp.le, norm_eq_of_mem_sphere p.1, mul_one]
            exact hr1
      exact hcont.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hmean_v :
        (∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          v (r • (η : EuclideanSpace ℝ (Fin n))) ∂μ_S) = u 0 := by
      simp_rw [hv_pt]
      simp [integral_const]
    rw [← hmean_v]
    have hLHS :
        (∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          v (r • (η : EuclideanSpace ℝ (Fin n))) ∂μ_S) =
          ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            ∫ Q : Matrix.orthogonalGroup (Fin n) ℝ,
              u (orthToLinearIsometryEquiv Q (r • (η : EuclideanSpace ℝ (Fin n)))) ∂μ_O ∂μ_S := by
      simp only [v, haarConv, one_smul]; rfl
    rw [hLHS, MeasureTheory.integral_integral_swap hint_prod]
    have hQ_const : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ,
        (∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          u (orthToLinearIsometryEquiv Q (r • (η : EuclideanSpace ℝ (Fin n)))) ∂μ_S) =
          ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            u (r • (η : EuclideanSpace ℝ (Fin n))) ∂μ_S := fun Q ↦ by
      have hinv := ProbabilityTheory.integral_sphereMeasurableEquiv_uniformSphereMeasure
        (orthToLinearIsometryEquiv Q) (fun η ↦ u (r • (η : EuclideanSpace ℝ (Fin n))))
      refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)) hinv.symm
      dsimp only
      rw [ProbabilityTheory.coe_sphereMeasurableEquiv_apply, map_smul]
    simp_rw [hQ_const]
    simp [integral_const]; rfl

/-- Surface-measure `volume.toSphere` version of the spherical mean-value property
(`SchNM_MM_Malay.tex:955`, item c, `1 ≤ n`). -/
theorem integral_toSphere_smul_of_isHyperbolicHarmonicOn {n : ℕ} (hn : 1 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsHyperbolicHarmonicOn n u (ball 0 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        u (r • (η : EuclideanSpace ℝ (Fin n))) ∂volume.toSphere =
      TauCeti.roundSphereVolume (n - 1) * u 0 := by
  rw [integral_toSphere_eq_roundSphereVolume_mul_uniformSphereMeasure hn,
    integral_uniformSphereMeasure_smul_of_isHyperbolicHarmonicOn hn hu hr0 hr1]

end HaarConvolutionAndMeanValue

/-! ### 2. Hyperbolic Poisson Integral Representation for Bounded Hyperbolic-Harmonic Functions -/

section HyperbolicPoissonRepresentation

private def sphereTransferEquiv {n : ℕ} (w₀ w : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((ℝ ∙ (w₀ : EuclideanSpace ℝ (Fin n)))ᗮ.reflection).trans
    ((ℝ ∙ ((w₀ : EuclideanSpace ℝ (Fin n)) + (w : EuclideanSpace ℝ (Fin n))))ᗮ.reflection)

private def sphereTransferOrth {n : ℕ} (w₀ w : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm
      (sphereTransferEquiv w₀ w).toContinuousLinearMap, by
    rw [Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM]
    intro x y
    rw [StarAlgEquiv.apply_symm_apply]
    exact (sphereTransferEquiv w₀ w).inner_map_map x y⟩

private lemma orthToLinearIsometryEquiv_sphereTransferOrth {n : ℕ}
    (w₀ w : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    orthToLinearIsometryEquiv (sphereTransferOrth w₀ w) = sphereTransferEquiv w₀ w := by
  refine LinearIsometryEquiv.ext fun x ↦ ?_
  rw [orthToLinearIsometryEquiv_apply, ← Matrix.toLpLin_apply]
  change Matrix.toEuclideanLin
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm
        (sphereTransferEquiv w₀ w).toContinuousLinearMap) x =
    sphereTransferEquiv w₀ w x
  rw [← Matrix.toEuclideanCLM_apply, StarAlgEquiv.apply_symm_apply]
  rfl

private lemma sphereTransferOrth_self {n : ℕ} (w₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphereTransferOrth w₀ w₀ = 1 := by
  apply orthToLinearIsometryEquiv_injective n
  rw [orthToLinearIsometryEquiv_sphereTransferOrth, map_one]
  refine LinearIsometryEquiv.ext fun x ↦ ?_
  change (ℝ ∙ ((w₀ : EuclideanSpace ℝ (Fin n)) + (w₀ : EuclideanSpace ℝ (Fin n))))ᗮ.reflection
      ((ℝ ∙ (w₀ : EuclideanSpace ℝ (Fin n)))ᗮ.reflection x) = x
  have hadd : (w₀ : EuclideanSpace ℝ (Fin n)) + (w₀ : EuclideanSpace ℝ (Fin n)) =
      (2 : ℝ) • (w₀ : EuclideanSpace ℝ (Fin n)) := (two_smul ℝ _).symm
  have href : ∀ y : EuclideanSpace ℝ (Fin n),
      (ℝ ∙ ((w₀ : EuclideanSpace ℝ (Fin n)) + (w₀ : EuclideanSpace ℝ (Fin n))))ᗮ.reflection y =
        (ℝ ∙ (w₀ : EuclideanSpace ℝ (Fin n)))ᗮ.reflection y := fun y ↦ by
    rw [TauCeti.reflection_orthogonal_singleton_apply_div_norm_sq,
      TauCeti.reflection_orthogonal_singleton_apply (norm_eq_of_mem_sphere w₀), hadd,
      norm_smul, Real.norm_of_nonneg (by norm_num), norm_eq_of_mem_sphere w₀, mul_one,
      real_inner_smul_left, smul_smul]
    have hcoeff : 2 * ((2 * ⟪(w₀ : EuclideanSpace ℝ (Fin n)), y⟫_ℝ) / 2 ^ 2) * 2 =
        2 * ⟪(w₀ : EuclideanSpace ℝ (Fin n)), y⟫_ℝ := by ring
    rw [hcoeff]
  rw [href, Submodule.reflection_reflection]

private lemma sphereTransferOrth_apply {n : ℕ}
    (w₀ w : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    orthToLinearIsometryEquiv (sphereTransferOrth w₀ w) (w₀ : EuclideanSpace ℝ (Fin n)) =
      (w : EuclideanSpace ℝ (Fin n)) := by
  rw [orthToLinearIsometryEquiv_sphereTransferOrth]
  change (ℝ ∙ ((w₀ : EuclideanSpace ℝ (Fin n)) + (w : EuclideanSpace ℝ (Fin n))))ᗮ.reflection
      ((ℝ ∙ (w₀ : EuclideanSpace ℝ (Fin n)))ᗮ.reflection (w₀ : EuclideanSpace ℝ (Fin n))) =
    (w : EuclideanSpace ℝ (Fin n))
  rw [Submodule.reflection_orthogonalComplement_singleton_eq_neg]
  exact TauCeti.reflection_orthogonal_singleton_add_apply_neg
    ((norm_eq_of_mem_sphere w₀).trans (norm_eq_of_mem_sphere w).symm)

private lemma continuousAt_sphereTransferOrth {n : ℕ}
    (w₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ContinuousAt (sphereTransferOrth w₀) w₀ := by
  let E := EuclideanSpace ℝ (Fin n)
  let R₀ : E →L[ℝ] E := (ℝ ∙ (w₀ : E))ᗮ.reflection.toContinuousLinearMap
  let reflCLM : E → (E →L[ℝ] E) := fun u ↦
    ContinuousLinearMap.id ℝ E - (2 / ‖u‖ ^ 2) • (innerSL ℝ u).smulRight u
  have hrefl_cont : ContinuousOn reflCLM {u : E | u ≠ 0} :=
    continuousOn_const.sub
      ((continuousOn_const.div (continuous_norm.pow 2).continuousOn fun u hu ↦
        pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)).smul
        (((ContinuousLinearMap.smulRightL ℝ E E).continuous.comp
          (innerSL ℝ).continuous).clm_apply continuous_id).continuousOn)
  let U : Set (sphere (0 : E) 1) := {w | (w₀ : E) + (w : E) ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage (continuous_const.add continuous_subtype_val)
  have hw₀U : w₀ ∈ U := by
    change (w₀ : E) + (w₀ : E) ≠ 0
    rw [← two_smul ℝ (w₀ : E)]
    exact smul_ne_zero (by norm_num) fun h0 ↦ by
      have h1 := norm_eq_of_mem_sphere w₀
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
  have hclm_cont : ContinuousOn
      (fun w : sphere (0 : E) 1 ↦ (sphereTransferEquiv w₀ w).toContinuousLinearMap) U := by
    have h1 : ContinuousOn (fun w : sphere (0 : E) 1 ↦
        (reflCLM ((w₀ : E) + (w : E))).comp R₀) U :=
      ((ContinuousLinearMap.compL ℝ E E E).flip R₀).continuous.continuousOn.comp
        (hrefl_cont.comp (continuous_const.add continuous_subtype_val).continuousOn
          fun _ hw ↦ hw)
        (mapsTo_univ _ _)
    refine h1.congr fun w _ ↦ ContinuousLinearMap.ext fun x ↦ ?_
    change ((ℝ ∙ ((w₀ : E) + (w : E)))ᗮ.reflection ((ℝ ∙ (w₀ : E))ᗮ.reflection x)) =
      R₀ x - (2 / ‖(w₀ : E) + (w : E)‖ ^ 2) •
        (⟪(w₀ : E) + (w : E), R₀ x⟫_ℝ • ((w₀ : E) + (w : E)))
    rw [TauCeti.reflection_orthogonal_singleton_apply_div_norm_sq, smul_smul]
    change R₀ x - (2 * (⟪(w₀ : E) + (w : E), R₀ x⟫_ℝ / ‖(w₀ : E) + (w : E)‖ ^ 2)) •
        ((w₀ : E) + (w : E)) = _
    rw [show 2 * (⟪(w₀ : E) + (w : E), R₀ x⟫_ℝ / ‖(w₀ : E) + (w : E)‖ ^ 2) =
      (2 / ‖(w₀ : E) + (w : E)‖ ^ 2) * ⟪(w₀ : E) + (w : E), R₀ x⟫_ℝ by ring]
  have hmat_cont : ContinuousOn
      (fun w : sphere (0 : E) 1 ↦ ((sphereTransferOrth w₀ w : Matrix (Fin n) (Fin n) ℝ))) U :=
    Matrix.continuous_toEuclideanCLM_symm.comp_continuousOn hclm_cont
  have hT_cont : ContinuousOn (sphereTransferOrth w₀) U :=
    continuousOn_iff_continuous_domRestrict.mpr
      (continuous_induced_rng.mpr (continuousOn_iff_continuous_domRestrict.mp hmat_cont))
  exact hT_cont.continuousAt (hU_open.mem_nhds hw₀U)

private lemma exists_hyperbolicPoissonIntegral_eq_haarConv {n : ℕ} (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsHyperbolicHarmonicOn n u (ball 0 1))
    {M : ℝ} (hu_bd : ∀ x ∈ ball 0 1, |u x| ≤ M)
    {φ : Matrix.orthogonalGroup (Fin n) ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_nn : ∀ Q, 0 ≤ φ Q) (hφ_int1 : ∫ Q, φ Q ∂orthogonalHaarProbMeasure n = 1) :
    ∃ g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
      Continuous g ∧ (∀ y, |g y| ≤ M) ∧
        EqOn (haarConv u φ) (hyperbolicPoissonIntegral g) (ball 0 1) := by
  let E := EuclideanSpace ℝ (Fin n)
  let μ_O := orthogonalHaarProbMeasure n
  have hu_cont : ContinuousOn u (ball 0 1) :=
    ((isHyperbolicHarmonicOn_def n u (ball 0 1)).mp hu).1.continuousOn
  have hmem_ball : ∀ {z : E}, z ∈ ball (0 : E) 1 →
      ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ,
        orthToLinearIsometryEquiv Q z ∈ ball (0 : E) 1 := fun {z} hz Q ↦ by
    rw [mem_ball_zero_iff, (orthToLinearIsometryEquiv Q).norm_map]
    exact mem_ball_zero_iff.mp hz
  have hv_hyp : IsHyperbolicHarmonicOn n (haarConv u φ) (ball 0 1) :=
    isHyperbolicHarmonicOn_haarConv hu hφ_cont
  have hv_cont : ContinuousOn (haarConv u φ) (ball 0 1) :=
    ((isHyperbolicHarmonicOn_def n (haarConv u φ) (ball 0 1)).mp hv_hyp).1.continuousOn
  have hint : ∀ {f : Matrix.orthogonalGroup (Fin n) ℝ → ℝ}, Continuous f → Integrable f μ_O :=
    fun hf ↦ hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hv_bd : ∀ x ∈ ball (0 : E) 1, |haarConv u φ x| ≤ M := fun x hx ↦ by
    have hcont_Q : Continuous (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
        φ Q • u (orthToLinearIsometryEquiv Q x)) :=
      hφ_cont.smul (hu_cont.comp_continuous
        (continuous_orthToCLM_apply.comp (continuous_id.prodMk continuous_const))
        (hmem_ball hx))
    calc |haarConv u φ x|
        ≤ ∫ Q, |φ Q • u (orthToLinearIsometryEquiv Q x)| ∂μ_O := abs_integral_le_integral_abs
      _ ≤ ∫ Q, φ Q * M ∂μ_O := by
          refine integral_mono (hint hcont_Q).abs (hint (hφ_cont.mul continuous_const))
            fun Q ↦ ?_
          rw [smul_eq_mul, abs_mul, abs_of_nonneg (hφ_nn Q)]
          exact mul_le_mul_of_nonneg_left (hu_bd _ (hmem_ball hx Q)) (hφ_nn Q)
      _ = M := by rw [integral_mul_const, hφ_int1, one_mul]
  have hM : 0 ≤ M := (abs_nonneg (u 0)).trans (hu_bd 0 (mem_ball_self zero_lt_one))
  have hr_ball : ∀ (r : Ico (0 : ℝ) 1) (w : sphere (0 : E) 1), r.1 • (w : E) ∈ ball (0 : E) 1 :=
    fun r w ↦ by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg r.2.1, norm_eq_of_mem_sphere w, mul_one]
      exact r.2.2
  let F : Ico (0 : ℝ) 1 → (sphere (0 : E) 1 →ᵇ ℝ) := fun r ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun w ↦ haarConv u φ (r.1 • (w : E)),
        hv_cont.comp_continuous
          ((continuous_const_smul r.1).comp continuous_subtype_val) (hr_ball r)⟩
  have hF_bd : ∀ (f : sphere (0 : E) 1 →ᵇ ℝ) (w : sphere (0 : E) 1),
      f ∈ Set.range F → f w ∈ Icc (-M) M := by
    rintro _ w ⟨r, rfl⟩
    exact abs_le.mp (hv_bd _ (hr_ball r w))
  have hF_equi : Equicontinuous (fun (r : Ico (0 : ℝ) 1) (w : sphere (0 : E) 1) ↦ F r w) := by
    intro w₀
    let diffInt : Matrix.orthogonalGroup (Fin n) ℝ → ℝ := fun R ↦
      ∫ Q : Matrix.orthogonalGroup (Fin n) ℝ, |φ (Q * R⁻¹) - φ Q| ∂μ_O
    have hdiff_cont : ContinuousAt diffInt 1 := by
      have hF_cont : Continuous (fun p : Matrix.orthogonalGroup (Fin n) ℝ ×
          Matrix.orthogonalGroup (Fin n) ℝ ↦ |φ (p.2 * p.1⁻¹) - φ p.2|) :=
        ((hφ_cont.comp (continuous_snd.mul continuous_fst.inv)).sub
          (hφ_cont.comp continuous_snd)).abs
      simpa only [diffInt, one_smul, id_eq] using
        TauCeti.continuousAt_integral_smul_of_continuousOn (integrable_const (1 : ℝ))
          continuous_id isOpen_univ hF_cont.continuousOn
          (x₀ := (1 : Matrix.orthogonalGroup (Fin n) ℝ)) fun _ ↦ mem_univ _
    have hdiff1 : diffInt 1 = 0 := by simp [diffInt]
    have htend : Tendsto (fun w : sphere (0 : E) 1 ↦ M * diffInt (sphereTransferOrth w₀ w))
        (𝓝 w₀) (𝓝 0) := by
      have hT_tend : Tendsto (sphereTransferOrth w₀) (𝓝 w₀) (𝓝 1) := by
        simpa only [sphereTransferOrth_self] using (continuousAt_sphereTransferOrth w₀).tendsto
      have h1 : Tendsto (fun w ↦ M * diffInt (sphereTransferOrth w₀ w)) (𝓝 w₀)
          (𝓝 (M * diffInt 1)) :=
        (continuous_const_mul M).continuousAt.tendsto.comp (hdiff_cont.tendsto.comp hT_tend)
      rwa [hdiff1, mul_zero] at h1
    refine Metric.equicontinuousAt_of_continuity_modulus
      (fun w ↦ M * diffInt (sphereTransferOrth w₀ w)) htend _
      (Filter.Eventually.of_forall fun w r ↦ ?_)
    let Tw := sphereTransferOrth w₀ w
    have hTw_w₀ : orthToLinearIsometryEquiv Tw (w₀ : E) = (w : E) :=
      sphereTransferOrth_apply w₀ w
    have hrewrite : haarConv u φ (r.1 • (w : E)) =
        ∫ Q : Matrix.orthogonalGroup (Fin n) ℝ,
          φ (Q * Tw⁻¹) * u (orthToLinearIsometryEquiv Q (r.1 • (w₀ : E))) ∂μ_O := by
      have h1 : (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
          φ Q • u (orthToLinearIsometryEquiv Q (r.1 • (w : E)))) =
          fun Q ↦ φ Q * u (orthToLinearIsometryEquiv (Q * Tw) (r.1 • (w₀ : E))) := by
        ext Q
        rw [smul_eq_mul, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, ← hTw_w₀,
          ← map_smul]
      rw [haarConv, h1]
      have hinv := integral_mul_right_eq_self (μ := μ_O)
        (fun Q ↦ φ (Q * Tw⁻¹) * u (orthToLinearIsometryEquiv Q (r.1 • (w₀ : E)))) Tw
      change ∫ Q, φ Q * u (orthToLinearIsometryEquiv (Q * Tw) (r.1 • (w₀ : E))) ∂μ_O = _
      simpa only [mul_assoc, mul_inv_cancel, mul_one] using hinv
    have huQ_cont : Continuous (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
        u (orthToLinearIsometryEquiv Q (r.1 • (w₀ : E)))) :=
      hu_cont.comp_continuous
        (continuous_orthToCLM_apply.comp (continuous_id.prodMk continuous_const))
        (hmem_ball (hr_ball r w₀))
    have hint1 : Integrable (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
        φ (Q * Tw⁻¹) * u (orthToLinearIsometryEquiv Q (r.1 • (w₀ : E)))) μ_O :=
      hint ((hφ_cont.comp (continuous_id.mul continuous_const)).mul huQ_cont)
    have hint2 : Integrable (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
        φ Q * u (orthToLinearIsometryEquiv Q (r.1 • (w₀ : E)))) μ_O :=
      hint (hφ_cont.mul huQ_cont)
    have hint_diff : Integrable (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
        |φ (Q * Tw⁻¹) - φ Q| * M) μ_O :=
      hint (((hφ_cont.comp (continuous_id.mul continuous_const)).sub hφ_cont).abs.mul
        continuous_const)
    have hdiff_eq : F r w₀ - F r w =
        ∫ Q : Matrix.orthogonalGroup (Fin n) ℝ,
          (φ Q - φ (Q * Tw⁻¹)) * u (orthToLinearIsometryEquiv Q (r.1 • (w₀ : E))) ∂μ_O := by
      change haarConv u φ (r.1 • (w₀ : E)) - haarConv u φ (r.1 • (w : E)) = _
      rw [hrewrite, haarConv]
      simp only [smul_eq_mul]
      rw [← integral_sub hint2 hint1]
      exact integral_congr_ae (Filter.Eventually.of_forall fun Q ↦ by ring)
    rw [Real.dist_eq, hdiff_eq]
    calc |∫ Q, (φ Q - φ (Q * Tw⁻¹)) * u (orthToLinearIsometryEquiv Q (r.1 • (w₀ : E))) ∂μ_O|
        ≤ ∫ Q, |(φ Q - φ (Q * Tw⁻¹)) * u (orthToLinearIsometryEquiv Q (r.1 • (w₀ : E)))| ∂μ_O :=
          abs_integral_le_integral_abs
      _ ≤ ∫ Q, |φ (Q * Tw⁻¹) - φ Q| * M ∂μ_O := by
          refine integral_mono ((hint2.sub hint1).congr (Filter.Eventually.of_forall fun Q ↦ by
            simp only [Pi.sub_apply]; ring)).abs hint_diff fun Q ↦ ?_
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul_of_nonneg_left (hu_bd _ (hmem_ball (hr_ball r w₀) Q)) (abs_nonneg _)
      _ = M * diffInt Tw := by rw [integral_mul_const, mul_comm]
  have hcomp : IsCompact (closure (Set.range F)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Icc (-M) M) isCompact_Icc
      (Set.range F) hF_bd ?_
    have heq : (fun f : Set.range F ↦ ⇑(f : sphere (0 : E) 1 →ᵇ ℝ)) =
        (fun (r : Ico (0 : ℝ) 1) (w : sphere (0 : E) 1) ↦ F r w) ∘
          fun f : Set.range F ↦ f.2.choose := by
      ext f w
      exact congr_fun (congrArg DFunLike.coe f.2.choose_spec.symm) w
    rw [heq]
    exact hF_equi.comp _
  let r : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hr_mem : ∀ k : ℕ, r k ∈ Ico (0 : ℝ) 1 := fun k ↦ by
    have hdiv : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hpos : 0 < 1 / ((k : ℝ) + 2) := by positivity
    exact ⟨by linarith, by linarith⟩
  have hseq : IsSeqCompact (closure (Set.range F)) := hcomp.isSeqCompact
  obtain ⟨g_bcf, _, ψ, hψ_mono, hψ_tend⟩ := hseq fun k ↦
    subset_closure (Set.mem_range_self ⟨r k, hr_mem k⟩)
  let g : sphere (0 : E) 1 → ℝ := g_bcf
  have hg_cont : Continuous g := g_bcf.continuous
  have hg_unif : TendstoUniformly
      (fun k (w : sphere (0 : E) 1) ↦ haarConv u φ (r (ψ k) • (w : E))) g atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hψ_tend
  have hg_bd : ∀ y, |g y| ≤ M := fun y ↦ by
    have heval : Tendsto (fun k ↦ haarConv u φ (r (ψ k) • (y : E))) atTop (𝓝 (g y)) :=
      hg_unif.tendsto_at y
    have hmem : g y ∈ Icc (-M) M := isClosed_Icc.mem_of_tendsto heval
      (Filter.Eventually.of_forall fun k ↦
        hF_bd (F ⟨r (ψ k), hr_mem (ψ k)⟩) y (Set.mem_range_self _))
    exact abs_le.mpr hmem
  have hp_hyp := isHyperbolicHarmonicOn_hyperbolicPoissonIntegral (by omega : 1 ≤ n)
    (hg_cont.integrable_of_hasCompactSupport (.of_compactSpace g))
  have hp_cont : ContinuousOn (hyperbolicPoissonIntegral g) (ball 0 1) :=
    ((isHyperbolicHarmonicOn_def n _ (ball 0 1)).mp hp_hyp).1.continuousOn
  have hp_unif := tendstoUniformly_hyperbolicPoissonIntegral_smul hn hg_cont
  refine ⟨g, hg_cont, hg_bd, fun x hx ↦ ?_⟩
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  suffices hle : ∀ ε > 0, |haarConv u φ x - hyperbolicPoissonIntegral g x| ≤ ε from
    sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ by simpa using hle ε hε))
  intro ε hε
  have h1 : ∀ᶠ k in atTop, ∀ w : sphere (0 : E) 1,
      |haarConv u φ (r (ψ k) • (w : E)) - g w| < ε / 2 := by
    filter_upwards [Metric.tendstoUniformly_iff.mp hg_unif (ε / 2) (half_pos hε)] with k hk w
    simpa [Real.dist_eq, abs_sub_comm] using hk w
  have hr_lim : Tendsto r atTop (𝓝 1) := by
    have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun k ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  have hr_within : Tendsto (fun k ↦ r (ψ k)) atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr_lim.comp hψ_mono.tendsto_atTop,
      Filter.Eventually.of_forall fun k ↦ (hr_mem (ψ k)).2⟩
  have h2 : ∀ᶠ k in atTop, ∀ w : sphere (0 : E) 1,
      |hyperbolicPoissonIntegral g (r (ψ k) • (w : E)) - g w| < ε / 2 := by
    filter_upwards [hr_within (Metric.tendstoUniformly_iff.mp hp_unif (ε / 2) (half_pos hε))]
      with k hk w
    simpa [Real.dist_eq, abs_sub_comm] using hk w
  have h3 : ∀ᶠ k in atTop, max (1 / 2) ‖x‖ < r (ψ k) :=
    (hr_lim.comp hψ_mono.tendsto_atTop).eventually (lt_mem_nhds (max_lt (by norm_num) hx1))
  obtain ⟨k, hk1, hk2, hk3⟩ := (h1.and (h2.and h3)).exists
  let R := r (ψ k)
  have hR0 : 0 < R := by linarith [le_max_left (1 / 2 : ℝ) ‖x‖]
  have hR1 : R < 1 := (hr_mem (ψ k)).2
  have hxR : ‖x‖ ≤ R := (le_max_right (1 / 2 : ℝ) ‖x‖).trans hk3.le
  have hball_sub : ball (0 : E) R ⊆ ball 0 1 := ball_subset_ball hR1.le
  have hbdry : ∀ y ∈ sphere (0 : E) R,
      |(haarConv u φ - hyperbolicPoissonIntegral g) y| ≤ ε := fun y hy ↦ by
    let w : sphere (0 : E) 1 :=
      ⟨R⁻¹ • y, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR0).le,
          mem_sphere_zero_iff_norm.mp hy, inv_mul_cancel₀ hR0.ne']⟩
    have hRw : R • (w : E) = y := by
      dsimp [w]; rw [smul_smul, mul_inv_cancel₀ hR0.ne', one_smul]
    rw [Pi.sub_apply, ← hRw]
    calc |haarConv u φ (R • (w : E)) - hyperbolicPoissonIntegral g (R • (w : E))|
        = |(haarConv u φ (R • (w : E)) - g w) -
            (hyperbolicPoissonIntegral g (R • (w : E)) - g w)| := by ring_nf
      _ ≤ |haarConv u φ (R • (w : E)) - g w| +
            |hyperbolicPoissonIntegral g (R • (w : E)) - g w| := abs_sub _ _
      _ ≤ ε := by linarith [hk1 w, hk2 w]
  exact abs_le_of_isHyperbolicHarmonicOn_closedBall (by omega) hR0 hR1
    ((hv_cont.mono (closedBall_subset_ball hR1)).sub
      (hp_cont.mono (closedBall_subset_ball hR1)))
    ((hv_hyp.mono hball_sub).sub isOpen_ball (hp_hyp.mono hball_sub))
    hbdry x (mem_closedBall_zero_iff.mpr hxR)

/-- **Hyperbolic Poisson representation (`SchNM_MM_Malay.tex:939-943`, item a, `2 ≤ n`)**:
every bounded hyperbolic-harmonic function `u` on `ball 0 1 ⊂ ℝⁿ` (`|u| ≤ M`) is the hyperbolic
Poisson integral of a measurable function `g : S^{n-1} → ℝ` satisfying `|g| ≤ M` everywhere. -/
theorem exists_hyperbolicPoissonIntegral_eq_of_isHyperbolicHarmonicOn {n : ℕ} (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsHyperbolicHarmonicOn n u (ball 0 1))
    {M : ℝ} (hu_bd : ∀ x ∈ ball 0 1, |u x| ≤ M) :
    ∃ g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
      Measurable g ∧ (∀ y, |g y| ≤ M) ∧ EqOn u (hyperbolicPoissonIntegral g) (ball 0 1) := by
  let E := EuclideanSpace ℝ (Fin n)
  let μ_O := orthogonalHaarProbMeasure n
  have hu_cont : ContinuousOn u (ball 0 1) :=
    ((isHyperbolicHarmonicOn_def n u (ball 0 1)).mp hu).1.continuousOn
  have hmem_ball : ∀ {z : E}, z ∈ ball (0 : E) 1 →
      ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ,
        orthToLinearIsometryEquiv Q z ∈ ball (0 : E) 1 := fun {z} hz Q ↦ by
    rw [mem_ball_zero_iff, (orthToLinearIsometryEquiv Q).norm_map]
    exact mem_ball_zero_iff.mp hz
  have hM : 0 ≤ M := (abs_nonneg (u 0)).trans (hu_bd 0 (mem_ball_self zero_lt_one))
  let d : Matrix.orthogonalGroup (Fin n) ℝ → ℝ := fun Q ↦
    ‖(orthToLinearIsometryEquiv Q).toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖
  have hd_cont : Continuous d :=
    ((continuous_orthToLinearIsometryEquiv n).sub continuous_const).norm
  let ψ : ℕ → Matrix.orthogonalGroup (Fin n) ℝ → ℝ := fun m Q ↦
    max (0 : ℝ) (1 - ((m : ℝ) + 1) * d Q)
  have hψ_cont : ∀ m, Continuous (ψ m) := fun m ↦
    continuous_const.max (continuous_const.sub (continuous_const.mul hd_cont))
  have hψ_pos : ∀ m, 0 < ∫ Q, ψ m Q ∂μ_O := fun m ↦ by
    have hψ_int : Integrable (ψ m) μ_O :=
      (hψ_cont m).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hψ_nn : 0 ≤ ψ m := fun Q ↦ le_max_left _ _
    have hψ_1 : ψ m 1 ≠ 0 := by
      have hd1 : d 1 = 0 := by
        simp only [d, map_one, norm_eq_zero, sub_eq_zero]
        exact ContinuousLinearMap.ext fun _ ↦ rfl
      simp [ψ, hd1]
    exact integral_pos_of_integrable_nonneg_ne_zero (hψ_cont m) hψ_int hψ_nn hψ_1
  let φ : ℕ → Matrix.orthogonalGroup (Fin n) ℝ → ℝ := fun m Q ↦
    (∫ Q', ψ m Q' ∂μ_O)⁻¹ * ψ m Q
  have hφ_cont : ∀ m, Continuous (φ m) := fun m ↦ continuous_const.mul (hψ_cont m)
  have hφ_nn : ∀ m Q, 0 ≤ φ m Q := fun m Q ↦
    mul_nonneg (inv_pos.mpr (hψ_pos m)).le (le_max_left _ _)
  have hφ_int1 : ∀ m, ∫ Q, φ m Q ∂μ_O = 1 := fun m ↦ by
    simp only [φ, integral_const_mul]
    exact inv_mul_cancel₀ (hψ_pos m).ne'
  have hrep : ∀ m, ∃ g : sphere (0 : E) 1 → ℝ,
      Continuous g ∧ (∀ y, |g y| ≤ M) ∧
        EqOn (haarConv u (φ m)) (hyperbolicPoissonIntegral g) (ball 0 1) :=
    fun m ↦ exists_hyperbolicPoissonIntegral_eq_haarConv hn hu hu_bd
      (hφ_cont m) (hφ_nn m) (hφ_int1 m)
  choose g hg_cont hg_bd hg_eq using hrep
  obtain ⟨g₀, χ, hχ_mono, hg₀_meas, hg₀_bd, hweak⟩ :=
    exists_weak_L2_subseq_on_sphere (by omega : 1 ≤ n) hM (fun m ↦ (hg_cont m).measurable) hg_bd
  refine ⟨g₀, hg₀_meas, hg₀_bd, fun x hx ↦ ?_⟩
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  let h : sphere (0 : E) 1 → ℝ := fun y ↦ hyperbolicPoissonKernel n x y
  have hh_cont : Continuous h := by
    have hmaps : MapsTo (fun y : sphere (0 : E) 1 ↦ (x, (y : E))) Set.univ
        {p : E × E | p.1 ≠ p.2} := by
      intro y _ hxy
      dsimp only at hxy
      rw [hxy, norm_eq_of_mem_sphere y] at hx1
      exact lt_irrefl 1 hx1
    exact (contDiffOn_hyperbolicPoissonKernel (n := n) (k := 0)).continuousOn.comp_continuous
      (continuous_const.prodMk continuous_subtype_val) (fun y ↦ hmaps (mem_univ y))
  have hh_mem : MemLp h 2 volume.toSphere :=
    hh_cont.memLp_of_hasCompactSupport (.of_compactSpace h)
  have hlim_P :
      Tendsto (fun k ↦ hyperbolicPoissonIntegral (g (χ k)) x) atTop
        (𝓝 (hyperbolicPoissonIntegral g₀ x)) := by
    simpa only [hyperbolicPoissonIntegral_def] using hweak h hh_mem
  have hlim_haar : Tendsto (fun m ↦ haarConv u (φ m) x) atTop (𝓝 (u x)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδu⟩ := Metric.continuousAt_iff.mp
      (hu_cont.continuousAt (isOpen_ball.mem_nhds hx)) (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ :=
      (Metric.tendsto_atTop.mp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))) δ hδ
    refine ⟨N, fun m hm ↦ ?_⟩
    have hmδ : 1 / ((m : ℝ) + 1) < δ := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : 0 ≤ 1 / ((m : ℝ) + 1))]
        using hN m hm
    have hint : ∀ {f : Matrix.orthogonalGroup (Fin n) ℝ → ℝ}, Continuous f → Integrable f μ_O :=
      fun hf ↦ hf.integrable_of_hasCompactSupport (.of_compactSpace _)
    have huQ_cont : Continuous (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
        u (orthToLinearIsometryEquiv Q x)) :=
      hu_cont.comp_continuous
        (continuous_orthToCLM_apply.comp (continuous_id.prodMk continuous_const)) (hmem_ball hx)
    have hsub_eq : haarConv u (φ m) x - u x =
        ∫ Q, φ m Q * (u (orthToLinearIsometryEquiv Q x) - u x) ∂μ_O := by
      have hu_eq : u x = ∫ Q, φ m Q * u x ∂μ_O := by rw [integral_mul_const, hφ_int1 m, one_mul]
      change (∫ Q, φ m Q • u (orthToLinearIsometryEquiv Q x) ∂μ_O) - u x = _
      conv_lhs => rw [hu_eq]
      simp only [smul_eq_mul]
      rw [← integral_sub]
      · exact integral_congr_ae (Filter.Eventually.of_forall fun Q ↦ by ring)
      · exact hint ((hφ_cont m).mul huQ_cont)
      · exact hint ((hφ_cont m).mul continuous_const)
    have hpt : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ,
        |φ m Q * (u (orthToLinearIsometryEquiv Q x) - u x)| ≤ φ m Q * (ε / 2) := fun Q ↦ by
      rw [abs_mul, abs_of_nonneg (hφ_nn m Q)]
      rcases eq_or_lt_of_le (hφ_nn m Q) with h0 | hpos
      · rw [← h0, zero_mul, zero_mul]
      · have hd_lt : d Q < 1 / ((m : ℝ) + 1) := by
          have h1 : 0 < 1 - ((m : ℝ) + 1) * d Q := by
            by_contra hle
            have hψ0 : ψ m Q = 0 := max_eq_left (not_lt.mp hle)
            simp [φ, hψ0] at hpos
          exact (lt_div_iff₀' (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mpr (by linarith)
        have hdist : dist (orthToLinearIsometryEquiv Q x) x < δ := by
          rw [dist_eq_norm]
          have hle1 : ‖orthToLinearIsometryEquiv Q x - x‖ ≤ d Q * ‖x‖ :=
            ContinuousLinearMap.le_opNorm
              ((orthToLinearIsometryEquiv Q).toContinuousLinearMap - ContinuousLinearMap.id ℝ E) x
          have hle2 : d Q * ‖x‖ ≤ d Q := mul_le_of_le_one_right (norm_nonneg _) hx1.le
          linarith
        exact mul_le_mul_of_nonneg_left (Real.dist_eq _ _ ▸ hδu hdist).le (hφ_nn m Q)
    have hbound : |haarConv u (φ m) x - u x| ≤ ε / 2 := by
      rw [hsub_eq]
      calc |∫ Q, φ m Q * (u (orthToLinearIsometryEquiv Q x) - u x) ∂μ_O|
          ≤ ∫ Q, |φ m Q * (u (orthToLinearIsometryEquiv Q x) - u x)| ∂μ_O :=
            abs_integral_le_integral_abs
        _ ≤ ∫ Q, φ m Q * (ε / 2) ∂μ_O :=
            integral_mono (hint ((hφ_cont m).mul (huQ_cont.sub continuous_const))).abs
              (hint ((hφ_cont m).mul continuous_const)) hpt
        _ = ε / 2 := by rw [integral_mul_const, hφ_int1 m, one_mul]
    rw [Real.dist_eq]; linarith
  rw [show (fun k ↦ hyperbolicPoissonIntegral (g (χ k)) x) = fun k ↦ haarConv u (φ (χ k)) x from
    funext fun k ↦ (hg_eq (χ k) hx).symm] at hlim_P
  exact tendsto_nhds_unique (hlim_haar.comp hχ_mono.tendsto_atTop) hlim_P

/-- Evaluation of `hyperbolicPoissonIntegral g` at the origin as the uniform sphere probability
integral (`1 ≤ n`). -/
theorem hyperbolicPoissonIntegral_zero_eq_integral_uniformSphereMeasure {n : ℕ} (hn : 1 ≤ n)
    (g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    hyperbolicPoissonIntegral g 0 =
      ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        g y ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  have hker : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      hyperbolicPoissonKernel n 0 (y : EuclideanSpace ℝ (Fin n)) =
        (TauCeti.roundSphereVolume (n - 1))⁻¹ := fun y ↦ by
    rw [hyperbolicPoissonKernel_def]
    simp [norm_eq_of_mem_sphere y]
  rw [hyperbolicPoissonIntegral_def]
  simp_rw [hker]
  rw [integral_const_mul, integral_toSphere_eq_roundSphereVolume_mul_uniformSphereMeasure hn g]
  have hpos : TauCeti.roundSphereVolume (n - 1) ≠ 0 := (TauCeti.roundSphereVolume_pos (n - 1)).ne'
  rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]

end HyperbolicPoissonRepresentation

end Papers.arxiv_2111_02384
end
