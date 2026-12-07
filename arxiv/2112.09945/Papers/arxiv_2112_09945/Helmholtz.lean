module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Štěpán Hudeček and Svatopluk Krýsl,
   "Separation and symmetry on two dimensional manifolds", arXiv:2112.09945 (v2),
   https://arxiv.org/abs/2112.09945. Original paper copyright (c) 2021 Štěpán Hudeček and
   Svatopluk Krýsl, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2112_09945.PolarCoordinates
public import PaperLib.Analysis.SpecialFunctions.Bessel

import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Example 1 and Section 3: Separated Bessel Solutions of the Helmholtz Equation

Formalizes Example 1 (`main.tex`, lines 195–216) and Section 3 (`main.tex`, lines 444–458) of
Štěpán Hudeček and Svatopluk Krýsl, *"Separation and symmetry on two dimensional manifolds"*,
`arXiv:2112.09945v2`.

## Main declarations

* `polarExpTheta`, `polarReducedOp`, `polarHelmholtzOp_polarExpTheta_mul`: exponential angular
  separation `(∂_r² + (1/r) ∂_r + (1/r²) ∂_θ² + w²)(e^{λ θ} h) = e^{λ θ} D'(w, λ)(h)`
  (`main.tex`, lines 203–208, 446–448).
* `example1_laplacian_exp_chartInvariant`, `example1_helmholtz_exp_chartInvariant`,
  `example1_reducedOp_nonunique`: `e^{λ θ}`-invariance of `Δ` and `D` and non-uniqueness of the
  reduced operator `D'` (Example 1, `main.tex`, lines 195–216).
* `polarBesselRadialFun`, `helmholtzBesselFun`, `helmholtz_bessel_separated_solution`,
  `helmholtz_bessel_zero_order_nonconstant`: the separated Bessel solutions
  `f^{±}_λ(r, θ) = e^{λ θ} J_{± i λ}(w r)` for `w > 0`, `λ ≠ 0`, together with non-constancy of
  `J_0(w r)` (`main.tex`, lines 444–457).

## Source correspondence

* Source paper: Štěpán Hudeček and Svatopluk Krýsl, *Separation and symmetry on two dimensional
  manifolds*, `arXiv:2112.09945v2`.
* Section 2, Example 1 (`main.tex`, lines 195–216): `polarExpTheta`, `polarReducedOp`,
  `example1_laplacian_exp_chartInvariant`, `example1_reducedOp_nonunique`.
* Section 3 (`main.tex`, lines 444–458): `polarHelmholtzOp_polarExpTheta_mul`,
  `example1_helmholtz_exp_chartInvariant`, `polarBesselRadialFun`, `helmholtzBesselFun`,
  `polarBesselRadialFun_nonconstant`, `helmholtz_bessel_separated_solution`,
  `helmholtz_bessel_zero_order_nonconstant`.
-/

public section

open scoped Manifold ContDiff Topology

namespace Papers.arxiv_2112_09945

section HelmholtzBessel

/-- The exponential angular factor `g(r, θ) = e^{λ θ}` on `chartOpens polarChart`
(`main.tex`, lines 198, 446). -/
@[expose] noncomputable def polarExpTheta (lam : ℂ) : SmoothCFun 2 (chartOpens polarChart) :=
  ⟨fun x : chartOpens polarChart ↦
      Complex.exp (lam * coordFun polarChart polarChart_mem_maximalAtlas 1 x),
    Complex.contDiff_exp.contMDiff.comp
      (contMDiff_const.mul (coordFun polarChart polarChart_mem_maximalAtlas 1).contMDiff)⟩

@[simp, grind =]
theorem polarExpTheta_apply (lam : ℂ) (x : chartOpens polarChart) :
    polarExpTheta lam x = Complex.exp (lam * ((polarChart x.1 1 : ℝ) : ℂ)) := rfl

theorem polarExpTheta_notChartDependFirst (lam : ℂ) :
    NotChartDependFirst polarChart 1 (polarExpTheta lam) := by
  intro x y hagree
  simp only [polarExpTheta_apply]
  rw [hagree (1 : Fin 2) le_rfl]

/-- The reduced radial operator `D'(w, λ) = ∂_r² + (1/r) ∂_r + (λ²/r² + w²)` on
`chartOpens polarChart` (`main.tex`, lines 209–210, 450–451). -/
noncomputable def polarReducedOp (w : ℝ) (lam : ℂ) : DiffOp 2 (chartOpens polarChart) :=
  let dr : DiffOp 2 (chartOpens polarChart) :=
    ⟨(coordPartial polarChart polarChart_mem_maximalAtlas 0).toLinearMap,
      ⟨1, Derivation.mem_differentialOperators_one _⟩⟩
  dr ^ 2 + smulDiffOp (polarRadialInv 1) dr +
    smulDiffOp (lam ^ 2 • polarRadialInv 2) 1 +
    algebraMap ℂ (DiffOp 2 (chartOpens polarChart)) ((w : ℂ) ^ 2)

private theorem coordPartial_theta_polarExpTheta (lam : ℂ) :
    coordPartial polarChart polarChart_mem_maximalAtlas 1 (polarExpTheta lam) =
      lam • polarExpTheta lam := by
  ext x
  rw [coordPartial_apply]
  have hx_tgt : polarChart x.1 ∈ polarChart.target := polarChart.map_source x.2
  have hev : Function.extend Subtype.val
      (fun z : polarChart.target ↦
        polarExpTheta lam ⟨polarChart.symm z.1, polarChart.map_target z.2⟩) 0 =ᶠ[
      𝓝 (polarChart x.1)]
      fun z : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (lam * (z 1 : ℂ)) := by
    filter_upwards [polarChart.open_target.mem_nhds hx_tgt] with z hz
    rw [Subtype.val_injective.extend_apply
      (fun w : polarChart.target ↦
        polarExpTheta lam ⟨polarChart.symm w.1, polarChart.map_target w.2⟩) 0 ⟨z, hz⟩,
      polarExpTheta_apply, polarChart.right_inv hz]
  rw [hev.fderiv_eq]
  have hp1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1)
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (polarChart x.1) :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have hof : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 1 : ℂ))
      (Complex.ofRealCLM.comp (EuclideanSpace.proj (1 : Fin 2))) (polarChart x.1) :=
    Complex.ofRealCLM.hasFDerivAt.comp (polarChart x.1) hp1
  have hmul : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ lam * (z 1 : ℂ))
      (lam • (Complex.ofRealCLM.comp (EuclideanSpace.proj (1 : Fin 2)))) (polarChart x.1) :=
    hof.const_mul lam
  have hexp := (Complex.hasDerivAt_exp (lam * ((polarChart x.1 1 : ℝ) : ℂ))).comp_hasFDerivAt
    (polarChart x.1) hmul
  change (fderiv ℝ
    (Complex.exp ∘ fun z : EuclideanSpace ℝ (Fin 2) ↦ lam * (z 1 : ℂ))
    (polarChart x.1)) (EuclideanSpace.single 1 1) = _
  rw [hexp.fderiv]
  simp [PiLp.proj_apply, mul_comm]

/-- **Polar exponential separation identity (`main.tex`, lines 203–208, 446–448):**
`(∂_r² + (1/r) ∂_r + (1/r²) ∂_θ² + w²)(e^{λ θ} h) = e^{λ θ} D'(w, λ)(h)` whenever `h` does not
`polarChart`-depend on `θ`. -/
theorem polarHelmholtzOp_polarExpTheta_mul (w : ℝ) (lam : ℂ)
    {h : SmoothCFun 2 (chartOpens polarChart)}
    (hh : NotChartDependLast polarChart 1 h) :
    (polarHelmholtzOp w).1 (polarExpTheta lam * h) =
      polarExpTheta lam * (polarReducedOp w lam).1 h := by
  have hh_θ : coordPartial polarChart polarChart_mem_maximalAtlas 1 h = 0 :=
    coordPartial_eq_zero_of_notChartDependLast polarChart polarChart_mem_maximalAtlas hh (by decide)
  have hg_r : coordPartial polarChart polarChart_mem_maximalAtlas 0 (polarExpTheta lam) = 0 :=
    coordPartial_eq_zero_of_notChartDependFirst polarChart polarChart_mem_maximalAtlas
      (polarExpTheta_notChartDependFirst lam) (by decide)
  have h_dr1 : coordPartial polarChart polarChart_mem_maximalAtlas 0 (polarExpTheta lam * h) =
      polarExpTheta lam * coordPartial polarChart polarChart_mem_maximalAtlas 0 h := by
    rw [(coordPartial polarChart polarChart_mem_maximalAtlas 0).leibniz, hg_r,
      smul_zero, add_zero, smul_eq_mul]
  have h_dr2 :
      coordPartial polarChart polarChart_mem_maximalAtlas 0
        (coordPartial polarChart polarChart_mem_maximalAtlas 0 (polarExpTheta lam * h)) =
      polarExpTheta lam *
        coordPartial polarChart polarChart_mem_maximalAtlas 0
          (coordPartial polarChart polarChart_mem_maximalAtlas 0 h) := by
    rw [h_dr1, (coordPartial polarChart polarChart_mem_maximalAtlas 0).leibniz, hg_r,
      smul_zero, add_zero, smul_eq_mul]
  have h_dθ1 : coordPartial polarChart polarChart_mem_maximalAtlas 1 (polarExpTheta lam * h) =
      (lam • polarExpTheta lam) * h := by
    rw [(coordPartial polarChart polarChart_mem_maximalAtlas 1).leibniz, hh_θ, smul_zero,
      zero_add, coordPartial_theta_polarExpTheta, smul_eq_mul, mul_comm]
  have h_dθ2 :
      coordPartial polarChart polarChart_mem_maximalAtlas 1
        (coordPartial polarChart polarChart_mem_maximalAtlas 1 (polarExpTheta lam * h)) =
      polarExpTheta lam * (lam ^ 2 • h) := by
    rw [h_dθ1, (coordPartial polarChart polarChart_mem_maximalAtlas 1).leibniz, hh_θ, smul_zero,
      zero_add, smul_eq_mul, (coordPartial _ _ 1).map_smul, coordPartial_theta_polarExpTheta]
    ext x
    simp only [Algebra.smul_def, TauCeti.algebraMap_eq_complexSmoothConstants,
      ContMDiffMap.coe_mul, Pi.mul_apply, TauCeti.complexSmoothConstants_apply]
    ring
  rw [polarHelmholtzOp_apply]
  ext x
  simp only [polarReducedOp, Subalgebra.coe_add, Subalgebra.coe_mul, LinearMap.add_apply,
    mul_apply_eq_comp, Derivation.coeFn_coe, smulDiffOp_apply, ContMDiffMap.coe_add,
    ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply, sq, Algebra.algebraMap_eq_smul_one,
    Subalgebra.coe_smul, LinearMap.smul_apply, Subalgebra.coe_one, one_apply_eq_self,
    TauCeti.algebraMap_eq_complexSmoothConstants, TauCeti.complexSmoothConstants_apply]
  rw [h_dr2, h_dθ2, h_dr1]
  simp only [Algebra.smul_def, TauCeti.algebraMap_eq_complexSmoothConstants,
    ContMDiffMap.coe_mul, Pi.mul_apply, TauCeti.complexSmoothConstants_apply]
  ring

/-- **Example 1 (`main.tex`, lines 197–211).** For every `λ ∈ ℂ`, the Euclidean Laplacian `Δ`
restricted to the slit plane `ℝ² \ ((-∞, 0] × {0})` is `e^{λ θ}`-invariant with respect to the
polar chart `(r, θ)`. -/
theorem example1_laplacian_exp_chartInvariant (lam : ℂ) :
    IsChartInvariantFirst polarChart 1 (polarExpTheta lam)
      (restrictDiffOp (chartOpens polarChart) laplacianOp) := by
  refine ⟨polarExpTheta_notChartDependFirst lam, polarReducedOp 0 lam, fun h hh ↦ ?_⟩
  rw [← helmholtzOp_zero_eq_laplacianOp, restrictDiffOp_helmholtzOp_eq_polar 0,
    polarHelmholtzOp_polarExpTheta_mul 0 lam hh]

/-- **Section 3 invariance (`main.tex`, lines 444–451).** For every `w ∈ ℝ` and `λ ∈ ℂ`, the
Helmholtz operator `D = ∂_x² + ∂_y² + w²` restricted to `ℝ² \ ((-∞, 0] × {0})` is
`e^{λ θ}`-invariant with respect to the polar chart `(r, θ)`. -/
theorem example1_helmholtz_exp_chartInvariant (w : ℝ) (lam : ℂ) :
    IsChartInvariantFirst polarChart 1 (polarExpTheta lam)
      (restrictDiffOp (chartOpens polarChart) (helmholtzOp w)) := by
  refine ⟨polarExpTheta_notChartDependFirst lam, polarReducedOp w lam, fun h hh ↦ ?_⟩
  rw [restrictDiffOp_helmholtzOp_eq_polar w, polarHelmholtzOp_polarExpTheta_mul w lam hh]

/-- **Example 1 non-uniqueness (`main.tex`, lines 212–216).** The reduced operator `D'` witnessing
`e^{λ θ}`-invariance of `D` is not unique and may contain derivatives with respect to `θ`: both
`D'₁ = polarReducedOp w lam` and `D'₂ = D'₁ + ∂_θ` satisfy `D(e^{λ θ} h) = e^{λ θ} D'(h)` for all
`h` independent of `θ`, while `D'₁ ≠ D'₂`. -/
theorem example1_reducedOp_nonunique (w : ℝ) (lam : ℂ) :
    ∃ D'₁ D'₂ : DiffOp 2 (chartOpens polarChart),
      D'₁ ≠ D'₂ ∧
      (∀ h : SmoothCFun 2 (chartOpens polarChart), NotChartDependLast polarChart 1 h →
        (restrictDiffOp (chartOpens polarChart) (helmholtzOp w)).1 (polarExpTheta lam * h) =
          polarExpTheta lam * D'₁.1 h) ∧
      (∀ h : SmoothCFun 2 (chartOpens polarChart), NotChartDependLast polarChart 1 h →
        (restrictDiffOp (chartOpens polarChart) (helmholtzOp w)).1 (polarExpTheta lam * h) =
          polarExpTheta lam * D'₂.1 h) := by
  let dtheta : DiffOp 2 (chartOpens polarChart) :=
    ⟨(coordPartial polarChart polarChart_mem_maximalAtlas 1).toLinearMap,
      ⟨1, Derivation.mem_differentialOperators_one _⟩⟩
  refine ⟨polarReducedOp w lam, polarReducedOp w lam + dtheta, ?_, ?_, ?_⟩
  · intro heq
    have h0 : dtheta = 0 := add_eq_left.mp heq.symm
    let z₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    have hz₁_rect : z₁ ∈ polarRect := by
      rw [mem_polarRect_iff]
      simp [z₁, Real.pi_pos]
    let p₁ : chartOpens polarChart := ⟨polarChart.symm z₁, symm_mem_chartOpens_polarChart hz₁_rect⟩
    have hval := DFunLike.congr_fun
      (DFunLike.congr_fun (congrArg Subtype.val h0)
        (coordFun polarChart polarChart_mem_maximalAtlas 1)) p₁
    have h1 := DFunLike.congr_fun
      (coordPartial_coordFun polarChart polarChart_mem_maximalAtlas 1 1) p₁
    simp only [↓reduceIte] at h1
    change coordPartial polarChart polarChart_mem_maximalAtlas 1
      (coordFun polarChart polarChart_mem_maximalAtlas 1) p₁ = 0 at hval
    rw [hval] at h1
    simp at h1
  · intro h hh
    rw [restrictDiffOp_helmholtzOp_eq_polar w, polarHelmholtzOp_polarExpTheta_mul w lam hh]
  · intro h hh
    have hh_θ : dtheta.1 h = 0 :=
      coordPartial_eq_zero_of_notChartDependLast polarChart polarChart_mem_maximalAtlas
        hh (by decide)
    rw [restrictDiffOp_helmholtzOp_eq_polar w, polarHelmholtzOp_polarExpTheta_mul w lam hh]
    simp [dtheta, hh_θ]

private theorem contDiffOn_besselJ_slitPlane (ν : ℂ) :
    ContDiffOn ℝ ∞ (Complex.besselJ ν) Complex.slitPlane := by
  have hdiff_on : DifferentiableOn ℂ (Complex.besselJ ν) Complex.slitPlane :=
    fun z hz ↦ (Complex.hasDerivAt_besselJ ν hz).differentiableAt.differentiableWithinAt
  exact (hdiff_on.contDiffOn Complex.isOpen_slitPlane).restrict_scalars ℝ

/-- The radial Bessel factor `(r, θ) ↦ J_ν(w r)` on `chartOpens polarChart` for `w > 0`. -/
@[expose] noncomputable def polarBesselRadialFun {w : ℝ} (hw : 0 < w) (ν : ℂ) :
    SmoothCFun 2 (chartOpens polarChart) :=
  ⟨fun x : chartOpens polarChart ↦ Complex.besselJ ν (((w * polarChart x.1 0 : ℝ) : ℂ)), by
    have harg : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞
        (fun x : chartOpens polarChart ↦ (((w * polarChart x.1 0 : ℝ) : ℂ))) := by
      have hmul : (fun x : chartOpens polarChart ↦ (((w * polarChart x.1 0 : ℝ) : ℂ))) =
          fun x : chartOpens polarChart ↦
            (w : ℂ) * coordFun polarChart polarChart_mem_maximalAtlas 0 x := by
        ext x
        push_cast
        rfl
      rw [hmul]
      exact contMDiff_const.mul (coordFun polarChart polarChart_mem_maximalAtlas 0).contMDiff
    exact (contDiffOn_besselJ_slitPlane ν).contMDiffOn.comp_contMDiff harg fun x ↦
      Complex.ofReal_mem_slitPlane.mpr (mul_pos hw (polarChart_coord_pos x))⟩

@[simp, grind =]
theorem polarBesselRadialFun_apply {w : ℝ} (hw : 0 < w) (ν : ℂ) (x : chartOpens polarChart) :
    polarBesselRadialFun hw ν x = Complex.besselJ ν (((w * polarChart x.1 0 : ℝ) : ℂ)) := rfl

theorem polarBesselRadialFun_notChartDependLast {w : ℝ} (hw : 0 < w) (ν : ℂ) :
    NotChartDependLast polarChart 1 (polarBesselRadialFun hw ν) := by
  intro x y hagree
  simp only [polarBesselRadialFun_apply]
  rw [hagree (0 : Fin 2) (by decide)]

/-- **Separated Bessel functions `f^{±}_λ(r, θ) = e^{λ θ} J_ν(w r)` (`main.tex`, line 456).** -/
@[expose] noncomputable def helmholtzBesselFun {w : ℝ} (hw : 0 < w) (lam ν : ℂ) :
    SmoothCFun 2 (chartOpens polarChart) :=
  polarExpTheta lam * polarBesselRadialFun hw ν

@[simp, grind =]
theorem helmholtzBesselFun_apply {w : ℝ} (hw : 0 < w) (lam ν : ℂ) (x : chartOpens polarChart) :
    helmholtzBesselFun hw lam ν x =
      Complex.exp (lam * ((polarChart x.1 1 : ℝ) : ℂ)) *
        Complex.besselJ ν (((w * polarChart x.1 0 : ℝ) : ℂ)) := rfl

private theorem polarReducedOp_polarBesselRadialFun {w : ℝ} (hw : 0 < w)
    {lam ν : ℂ} (hν : ν ^ 2 = -lam ^ 2) :
    (polarReducedOp w lam).1 (polarBesselRadialFun hw ν) = 0 := by
  ext x
  have hr_pos : 0 < polarChart x.1 0 := polarChart_coord_pos x
  have hwr_slit : (((w * polarChart x.1 0 : ℝ) : ℂ)) ∈ Complex.slitPlane :=
    Complex.ofReal_mem_slitPlane.mpr (mul_pos hw hr_pos)
  have hx_tgt : polarChart x.1 ∈ polarChart.target := polarChart.map_source x.2
  have h_dr1 : ∀ y : chartOpens polarChart,
      coordPartial polarChart polarChart_mem_maximalAtlas 0 (polarBesselRadialFun hw ν) y =
        (w : ℂ) * deriv (Complex.besselJ ν) (((w * polarChart y.1 0 : ℝ) : ℂ)) := by
    intro y
    rw [coordPartial_apply]
    have hy_tgt : polarChart y.1 ∈ polarChart.target := polarChart.map_source y.2
    have hev : Function.extend Subtype.val
        (fun z : polarChart.target ↦
          polarBesselRadialFun hw ν ⟨polarChart.symm z.1, polarChart.map_target z.2⟩) 0 =ᶠ[
        𝓝 (polarChart y.1)]
        fun z : EuclideanSpace ℝ (Fin 2) ↦ Complex.besselJ ν (((w * z 0 : ℝ) : ℂ)) := by
      filter_upwards [polarChart.open_target.mem_nhds hy_tgt] with z hz
      rw [Subtype.val_injective.extend_apply
        (fun q : polarChart.target ↦
          polarBesselRadialFun hw ν ⟨polarChart.symm q.1, polarChart.map_target q.2⟩) 0 ⟨z, hz⟩,
        polarBesselRadialFun_apply, polarChart.right_inv hz]
    rw [hev.fderiv_eq]
    have hy_slit : (((w * polarChart y.1 0 : ℝ) : ℂ)) ∈ Complex.slitPlane :=
      Complex.ofReal_mem_slitPlane.mpr (mul_pos hw (polarChart_coord_pos y))
    have hp0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (polarChart y.1) :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    have hmul : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (((w * z 0 : ℝ) : ℂ)))
        ((w : ℂ) • (Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 2))))
        (polarChart y.1) := by
      simpa [Complex.ofReal_mul] using
        (Complex.ofRealCLM.hasFDerivAt.comp (polarChart y.1) hp0).const_mul (w : ℂ)
    have hcomp := (Complex.hasDerivAt_besselJ ν hy_slit).comp_hasFDerivAt (polarChart y.1) hmul
    change (fderiv ℝ
      (Complex.besselJ ν ∘ fun z : EuclideanSpace ℝ (Fin 2) ↦ (((w * z 0 : ℝ) : ℂ)))
      (polarChart y.1)) (EuclideanSpace.single 0 1) = _
    rw [hcomp.fderiv, (Complex.hasDerivAt_besselJ ν hy_slit).deriv]
    simp [mul_comm]
  have h_dr2 :
      coordPartial polarChart polarChart_mem_maximalAtlas 0
        (coordPartial polarChart polarChart_mem_maximalAtlas 0 (polarBesselRadialFun hw ν)) x =
      (w : ℂ) ^ 2 * deriv (deriv (Complex.besselJ ν)) (((w * polarChart x.1 0 : ℝ) : ℂ)) := by
    rw [coordPartial_apply]
    have hev : Function.extend Subtype.val
        (fun z : polarChart.target ↦
          coordPartial polarChart polarChart_mem_maximalAtlas 0 (polarBesselRadialFun hw ν)
            ⟨polarChart.symm z.1, polarChart.map_target z.2⟩) 0 =ᶠ[
        𝓝 (polarChart x.1)]
        fun z : EuclideanSpace ℝ (Fin 2) ↦
          (w : ℂ) * deriv (Complex.besselJ ν) (((w * z 0 : ℝ) : ℂ)) := by
      filter_upwards [polarChart.open_target.mem_nhds hx_tgt] with z hz
      rw [Subtype.val_injective.extend_apply
        (fun q : polarChart.target ↦
          coordPartial polarChart polarChart_mem_maximalAtlas 0 (polarBesselRadialFun hw ν)
            ⟨polarChart.symm q.1, polarChart.map_target q.2⟩) 0 ⟨z, hz⟩,
        h_dr1, polarChart.right_inv hz]
    rw [hev.fderiv_eq]
    have hdiff_on : DifferentiableOn ℂ (Complex.besselJ ν) Complex.slitPlane :=
      fun z hz ↦ (Complex.hasDerivAt_besselJ ν hz).differentiableAt.differentiableWithinAt
    have hd_on : DifferentiableOn ℂ (deriv (Complex.besselJ ν)) Complex.slitPlane :=
      hdiff_on.deriv Complex.isOpen_slitPlane
    have hd2 : HasDerivAt (deriv (Complex.besselJ ν))
        (deriv (deriv (Complex.besselJ ν)) (((w * polarChart x.1 0 : ℝ) : ℂ)))
        (((w * polarChart x.1 0 : ℝ) : ℂ)) :=
      (hd_on.differentiableAt (Complex.isOpen_slitPlane.mem_nhds hwr_slit)).hasDerivAt
    have hp0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (polarChart x.1) :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    have hmul : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (((w * z 0 : ℝ) : ℂ)))
        ((w : ℂ) • (Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 2))))
        (polarChart x.1) := by
      simpa [Complex.ofReal_mul] using
        (Complex.ofRealCLM.hasFDerivAt.comp (polarChart x.1) hp0).const_mul (w : ℂ)
    have hcomp := (hd2.comp_hasFDerivAt (polarChart x.1) hmul).const_mul (w : ℂ)
    change (fderiv ℝ
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (w : ℂ) * (deriv (Complex.besselJ ν) ∘ fun z : EuclideanSpace ℝ (Fin 2) ↦
          (((w * z 0 : ℝ) : ℂ))) y)
      (polarChart x.1)) (EuclideanSpace.single 0 1) = _
    rw [hcomp.fderiv]
    simp [sq, mul_comm, mul_assoc]
  have hbessel := Complex.sq_mul_deriv_deriv_besselJ_add ν hwr_slit
  rw [hν, Complex.ofReal_mul] at hbessel
  have hr_ne : (((polarChart x.1 0 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  simp only [polarReducedOp, Subalgebra.coe_add, Subalgebra.coe_mul, LinearMap.add_apply,
    mul_apply_eq_comp, Derivation.coeFn_coe, Algebra.algebraMap_eq_smul_one,
    Subalgebra.coe_smul, LinearMap.smul_apply, Subalgebra.coe_one, one_apply_eq_self,
    ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply, smulDiffOp_apply,
    h_dr1 x, h_dr2, ContMDiffMap.coe_zero, Pi.zero_apply, sq]
  simp only [Algebra.smul_def, TauCeti.algebraMap_eq_complexSmoothConstants,
    ContMDiffMap.coe_mul, Pi.mul_apply, TauCeti.complexSmoothConstants_apply,
    polarRadialInv_apply, Complex.ofReal_mul]
  field_simp [hr_ne]
  have hb : (polarBesselRadialFun hw ν) x =
      Complex.besselJ ν ((w : ℂ) * ((polarChart x.1 0 : ℝ) : ℂ)) := by
    rw [polarBesselRadialFun_apply, Complex.ofReal_mul]
  rw [hb]
  linear_combination hbessel

/-- **Non-constancy of `J_ν(w r)` on `(0, ∞)` (`main.tex`, line 455).** For any `w > 0` and
`ν ∈ ℂ`, the radial Bessel function `(r, θ) ↦ J_ν(w r)` is non-constant on the slit plane
`chartOpens polarChart` (including `J_0(w r)`). -/
theorem polarBesselRadialFun_nonconstant {w : ℝ} (hw : 0 < w) (ν : ℂ) :
    ∃ x y : chartOpens polarChart,
      polarBesselRadialFun hw ν x ≠ polarBesselRadialFun hw ν y := by
  by_contra hconst
  push Not at hconst
  let z₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  have hz₁_rect : z₁ ∈ polarRect := by
    rw [mem_polarRect_iff]
    simp [z₁, Real.pi_pos]
  let p₁ : chartOpens polarChart := ⟨polarChart.symm z₁, symm_mem_chartOpens_polarChart hz₁_rect⟩
  let c₀ : ℂ := polarBesselRadialFun hw ν p₁
  have h_all_eq : ∀ r : ℝ, 0 < r → Complex.besselJ ν (((w * r : ℝ) : ℂ)) = c₀ := by
    intro r hr
    let zr : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![r, 0]
    have hzr_rect : zr ∈ polarRect := by
      rw [mem_polarRect_iff]
      simp [zr, hr, Real.pi_pos]
    let pr : chartOpens polarChart := ⟨polarChart.symm zr, symm_mem_chartOpens_polarChart hzr_rect⟩
    have hr0 : polarChart pr.1 0 = r := by
      rw [polarChart_symm_mem_apply hzr_rect]
      simp [zr]
    have hpr_eq := hconst pr p₁
    rw [polarBesselRadialFun_apply, hr0] at hpr_eq
    exact hpr_eq
  have hdiff_on : DifferentiableOn ℂ (Complex.besselJ ν) Complex.slitPlane :=
    fun z hz ↦ (Complex.hasDerivAt_besselJ ν hz).differentiableAt.differentiableWithinAt
  have hd_on : DifferentiableOn ℂ (deriv (Complex.besselJ ν)) Complex.slitPlane :=
    hdiff_on.deriv Complex.isOpen_slitPlane
  have h_zero_at : ∀ r : ℝ, 0 < r → (((w * r : ℝ) : ℂ) ^ 2 - ν ^ 2) * c₀ = 0 := by
    intro r hr
    have hwr_slit : (((w * r : ℝ) : ℂ)) ∈ Complex.slitPlane :=
      Complex.ofReal_mem_slitPlane.mpr (mul_pos hw hr)
    have hd1_ev : (fun s : ℝ ↦ deriv (Complex.besselJ ν) (((w * s : ℝ) : ℂ))) =ᶠ[𝓝 r]
        fun _ : ℝ ↦ 0 := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
      have hs_slit : (((w * s : ℝ) : ℂ)) ∈ Complex.slitPlane :=
        Complex.ofReal_mem_slitPlane.mpr (mul_pos hw hs)
      have hd_s : HasDerivAt (fun t : ℝ ↦ Complex.besselJ ν (((w * t : ℝ) : ℂ)))
          (deriv (Complex.besselJ ν) (((w * s : ℝ) : ℂ)) * (w : ℂ)) s := by
        have hmul : HasDerivAt (fun t : ℝ ↦ (((w * t : ℝ) : ℂ))) (w : ℂ) s := by
          simpa using ((hasDerivAt_id s).const_mul w).ofReal_comp
        simpa only [Function.comp_def, Complex.deriv_besselJ ν hs_slit] using
          (Complex.hasDerivAt_besselJ ν hs_slit).comp s hmul
      have hconst_s : (fun t : ℝ ↦ Complex.besselJ ν (((w * t : ℝ) : ℂ))) =ᶠ[𝓝 s]
          fun _ : ℝ ↦ c₀ := by
        filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
        exact h_all_eq t ht
      have h0 : deriv (fun t : ℝ ↦ Complex.besselJ ν (((w * t : ℝ) : ℂ))) s = 0 := by
        rw [hconst_s.deriv_eq, deriv_const]
      exact mul_eq_zero.mp (hd_s.deriv.symm.trans h0) |>.resolve_right
        (Complex.ofReal_ne_zero.mpr hw.ne')
    have hd2_at : deriv (deriv (Complex.besselJ ν)) (((w * r : ℝ) : ℂ)) = 0 := by
      have hd2 : HasDerivAt (deriv (Complex.besselJ ν))
          (deriv (deriv (Complex.besselJ ν)) (((w * r : ℝ) : ℂ)))
          (((w * r : ℝ) : ℂ)) :=
        (hd_on.differentiableAt (Complex.isOpen_slitPlane.mem_nhds hwr_slit)).hasDerivAt
      have hmul : HasDerivAt (fun t : ℝ ↦ (((w * t : ℝ) : ℂ))) (w : ℂ) r := by
        simpa using ((hasDerivAt_id r).const_mul w).ofReal_comp
      have hcomp := hd2.comp r hmul
      have h0 : deriv (deriv (Complex.besselJ ν) ∘ fun t : ℝ ↦ (((w * t : ℝ) : ℂ))) r = 0 := by
        change deriv (fun s : ℝ ↦ deriv (Complex.besselJ ν) (((w * s : ℝ) : ℂ))) r = 0
        rw [hd1_ev.deriv_eq, deriv_const]
      exact mul_eq_zero.mp (hcomp.deriv.symm.trans h0) |>.resolve_right
        (Complex.ofReal_ne_zero.mpr hw.ne')
    have hb_r := Complex.sq_mul_deriv_deriv_besselJ_add ν hwr_slit
    have hd1_r : deriv (Complex.besselJ ν) (((w * r : ℝ) : ℂ)) = 0 := hd1_ev.self_of_nhds
    rw [hd2_at, hd1_r, h_all_eq r hr, mul_zero, mul_zero, zero_add, zero_add] at hb_r
    exact hb_r
  have h1 := h_zero_at 1 zero_lt_one
  have h2 := h_zero_at 2 zero_lt_two
  have hc₀_zero : c₀ = 0 := by
    rcases mul_eq_zero.mp h1 with h1a | h1b
    · rcases mul_eq_zero.mp h2 with h2a | h2b
      · exfalso
        have hdiff : (((w * 2 : ℝ) : ℂ) ^ 2 - ((w * 1 : ℝ) : ℂ) ^ 2) = 0 := by
          linear_combination h2a - h1a
        have h3w : 3 * (w : ℂ) ^ 2 = 0 := by
          push_cast at hdiff
          linear_combination hdiff
        have hw0 : (w : ℂ) = 0 := by
          rcases mul_eq_zero.mp h3w with h3 | hw2
          · norm_num at h3
          · exact sq_eq_zero_iff.mp hw2
        exact Complex.ofReal_ne_zero.mpr hw.ne' hw0
      · exact h2b
    · exact h1b
  have hvanish : ∀ r : ℝ, 0 < r → Complex.besselJ ν (((w * r : ℝ) : ℂ)) = 0 := by
    intro r hr
    rw [h_all_eq r hr, hc₀_zero]
  have h_analytic : AnalyticOnNhd ℂ (Complex.besselJ ν) Complex.slitPlane :=
    DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (Complex.hasDerivAt_besselJ ν hz).differentiableAt.differentiableWithinAt)
      Complex.isOpen_slitPlane
  have h_slit_zero : ∀ z ∈ Complex.slitPlane, Complex.besselJ ν z = 0 := by
    intro z hz
    have hconn : IsPreconnected Complex.slitPlane :=
      (Complex.starConvex_one_slitPlane.isPathConnected Complex.one_mem_slitPlane
        ).isConnected.isPreconnected
    have hw_slit : ((w : ℂ)) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hw
    refine h_analytic.eqOn_zero_of_preconnected_of_frequently_eq_zero hconn hw_slit ?_ hz
    rw [frequently_nhdsWithin_iff, Metric.nhds_basis_ball.frequently_iff]
    intro ε hε
    let r : ℝ := 1 + min (ε / (2 * w)) (1 / 2)
    have hr_pos : 0 < r := by positivity
    have hδ_pos : 0 < min (ε / (2 * w)) (1 / 2) := lt_min (by positivity) (by norm_num)
    refine ⟨((w * r : ℝ) : ℂ), ?_, hvanish r hr_pos, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hdiff : w * r - w = w * min (ε / (2 * w)) (1 / 2) := by
        simp [r]
        ring
      rw [hdiff, abs_of_pos (mul_pos hw hδ_pos)]
      have hle : min (ε / (2 * w)) (1 / 2) ≤ ε / (2 * w) := min_le_left _ _
      calc w * min (ε / (2 * w)) (1 / 2)
          ≤ w * (ε / (2 * w)) := mul_le_mul_of_nonneg_left hle hw.le
        _ = ε / 2 := by field_simp [hw.ne']
        _ < ε := half_lt_self hε
    · intro heq_w
      have hreal := Complex.ofReal_injective heq_w
      nlinarith
  have hterm_ne : ∃ j : ℕ, Complex.Gamma ((j : ℂ) + ν + 1) ≠ 0 := by
    by_cases hneg : ∃ n : ℕ, ν + 1 = -(n : ℂ)
    · obtain ⟨n, hn⟩ := hneg
      refine ⟨n + 1, Complex.Gamma_ne_zero_of_re_pos ?_⟩
      have hval : ((n + 1 : ℕ) : ℂ) + ν + 1 = 1 := by
        push_cast
        linear_combination hn
      rw [hval]
      norm_num
    · refine ⟨0, ?_⟩
      rw [Nat.cast_zero, zero_add]
      exact Complex.Gamma_ne_zero fun n hn' ↦ hneg ⟨n, hn'⟩
  obtain ⟨j₀, hj₀⟩ := hterm_ne
  have h_shift_zero : ∀ (k : ℕ) (z : ℂ), z ∈ Complex.slitPlane →
      Complex.besselJ (ν + k) z = 0 := by
    intro k
    induction k with
    | zero =>
      intro z hz
      simpa using h_slit_zero z hz
    | succ k ih =>
      intro z hz
      have hd := Complex.deriv_besselJ (ν + k) hz
      have hev : Complex.besselJ (ν + k) =ᶠ[𝓝 z] (fun _ : ℂ ↦ (0 : ℂ)) := by
        filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with q hq
        exact ih q hq
      rw [hev.deriv_eq, deriv_const, ih z hz, mul_zero, zero_sub] at hd
      push_cast
      simpa [add_assoc] using neg_eq_zero.mp hd.symm
  let μ := ν + j₀
  have hμ_gam : Complex.Gamma (μ + 1) ≠ 0 := by
    simpa [μ, add_comm, add_left_comm] using hj₀
  have hμ_zero : ∀ t : ℝ, 0 < t → Complex.besselJ μ (((2 * t : ℝ) : ℂ)) = 0 :=
    fun t ht ↦ h_shift_zero j₀ _ (Complex.ofReal_mem_slitPlane.mpr (mul_pos two_pos ht))
  have h_dom : Summable fun j : ℕ ↦ ‖(-1 : ℂ) ^ j * (1 : ℂ) ^ (2 * j) /
      ((j.factorial : ℂ) * Complex.Gamma ((j : ℂ) + μ + 1))‖ := by
    have hs := (Complex.hasSum_besselJ μ 2).summable.norm
    refine hs.congr fun j ↦ ?_
    rw [div_self (by norm_num : (2 : ℂ) ≠ 0)]
    simp [Complex.one_cpow]
  have h_tendsto : Filter.Tendsto
      (fun t : ℝ ↦ ∑' j : ℕ, (-1 : ℂ) ^ j * ((t : ℂ) ^ (2 * j)) /
        ((j.factorial : ℂ) * Complex.Gamma ((j : ℂ) + μ + 1)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑' j : ℕ, if j = 0 then (1 : ℂ) / Complex.Gamma (μ + 1) else 0)) := by
    refine tendsto_tsum_of_dominated_convergence h_dom (fun j ↦ ?_) ?_
    · by_cases hj : j = 0
      · subst hj
        simp
      · have h0 : Filter.Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (2 * j)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have hc : ContinuousWithinAt (fun t : ℝ ↦ (t : ℂ) ^ (2 * j)) (Set.Ioi 0) 0 :=
            (Complex.continuous_ofReal.pow (2 * j)).continuousWithinAt
          rwa [ContinuousWithinAt, Complex.ofReal_zero,
            zero_pow (Nat.mul_ne_zero two_ne_zero hj)] at hc
        simpa [hj] using ((tendsto_const_nhds.mul h0).div_const _)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht j
      simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      gcongr
      exact pow_le_one₀ ht.1.le ht.2.le
  have h_tsum_eq : ∀ t : ℝ, 0 < t →
      (∑' j : ℕ, (-1 : ℂ) ^ j * ((t : ℂ) ^ (2 * j)) /
        ((j.factorial : ℂ) * Complex.Gamma ((j : ℂ) + μ + 1))) = 0 := by
    intro t ht
    have hs := (Complex.hasSum_besselJ μ (((2 * t : ℝ) : ℂ))).mul_left ((t : ℂ) ^ (-μ))
    rw [hμ_zero t ht, mul_zero] at hs
    rw [← hs.tsum_eq]
    refine tsum_congr fun j ↦ Eq.symm ?_
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have h2t : (((2 * t : ℝ) : ℂ)) / 2 = (t : ℂ) := by
      push_cast
      ring
    rw [h2t, show 2 * (j : ℂ) + μ = μ + ((2 * j : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_add _ _ ht_ne, Complex.cpow_natCast]
    have hcancel : (t : ℂ) ^ (-μ) * ((t : ℂ) ^ μ * (t : ℂ) ^ (2 * j)) = (t : ℂ) ^ (2 * j) := by
      rw [← mul_assoc, ← Complex.cpow_add _ _ ht_ne, neg_add_cancel, Complex.cpow_zero, one_mul]
    calc (t : ℂ) ^ (-μ) *
          ((-1 : ℂ) ^ j * ((t : ℂ) ^ μ * (t : ℂ) ^ (2 * j)) /
            ((j.factorial : ℂ) * Complex.Gamma ((j : ℂ) + μ + 1)))
        = (-1 : ℂ) ^ j * ((t : ℂ) ^ (-μ) * ((t : ℂ) ^ μ * (t : ℂ) ^ (2 * j))) /
            ((j.factorial : ℂ) * Complex.Gamma ((j : ℂ) + μ + 1)) := by ring
      _ = (-1 : ℂ) ^ j * (t : ℂ) ^ (2 * j) /
            ((j.factorial : ℂ) * Complex.Gamma ((j : ℂ) + μ + 1)) := by rw [hcancel]
  have h_lim_zero : Filter.Tendsto
      (fun t : ℝ ↦ ∑' j : ℕ, (-1 : ℂ) ^ j * ((t : ℂ) ^ (2 * j)) /
        ((j.factorial : ℂ) * Complex.Gamma ((j : ℂ) + μ + 1)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (h_tsum_eq t ht).symm
  have hunique := tendsto_nhds_unique h_tendsto h_lim_zero
  rw [tsum_ite_eq] at hunique
  exact div_ne_zero one_ne_zero hμ_gam hunique

/-- **Section 3 main application (`main.tex`, lines 456–457).** For every `w > 0`, every complex
`λ ≠ 0`, and either choice of order `ν = ± i λ` (`ν ^ 2 = -λ ^ 2`), the function
`f^{±}_λ(r, θ) = e^{λ θ} J_ν(w r)` is a non-constant `(r, θ)`-separated solution of the
Helmholtz equation `(∂_x² + ∂_y² + w²) f = 0` on `ℝ² \ ((-∞, 0] × {0})`. -/
theorem helmholtz_bessel_separated_solution {w : ℝ} (hw : 0 < w)
    {lam : ℂ} (hlam : lam ≠ 0) {ν : ℂ} (hν : ν ^ 2 = -lam ^ 2) :
    IsChartSeparatedSolution polarChart
      (restrictDiffOp (chartOpens polarChart) (helmholtzOp w))
      (helmholtzBesselFun hw lam ν) ∧
    ∃ x y : chartOpens polarChart,
      helmholtzBesselFun hw lam ν x ≠ helmholtzBesselFun hw lam ν y := by
  refine ⟨⟨?_, 1, polarExpTheta lam, polarBesselRadialFun hw ν, le_rfl, by decide,
    polarExpTheta_notChartDependFirst lam, polarBesselRadialFun_notChartDependLast hw ν, rfl⟩, ?_⟩
  · rw [restrictDiffOp_helmholtzOp_eq_polar w, helmholtzBesselFun,
      polarHelmholtzOp_polarExpTheta_mul w lam (polarBesselRadialFun_notChartDependLast hw ν),
      polarReducedOp_polarBesselRadialFun hw hν, mul_zero]
  · obtain ⟨x₁, x₂, hx⟩ := polarBesselRadialFun_nonconstant hw ν
    have hne0 : ∃ x₀ : chartOpens polarChart, polarBesselRadialFun hw ν x₀ ≠ 0 := by
      by_cases hx₁ : polarBesselRadialFun hw ν x₁ = 0
      · exact ⟨x₂, fun hx₂ ↦ hx (hx₁.trans hx₂.symm)⟩
      · exact ⟨x₁, hx₁⟩
    obtain ⟨x₀, hx₀⟩ := hne0
    let z₀ := polarChart x₀.1
    have hz₀_0 : 0 < z₀ 0 := polarChart_coord_pos x₀
    have hz₀_1 : z₀ 1 ∈ Set.Ioo (-Real.pi) Real.pi := polarChart_coord_mem_Ioo x₀
    let δ := min ((Real.pi - |z₀ 1|) / 2) (Real.pi / ‖lam‖)
    have hδ_pos : 0 < δ := by
      have h1 : |z₀ 1| < Real.pi := abs_lt.mpr hz₀_1
      exact lt_min (by linarith) (div_pos Real.pi_pos (norm_pos_iff.mpr hlam))
    let z₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![z₀ 0, z₀ 1 + δ]
    have hz₁_0 : z₁ 0 = z₀ 0 := by simp [z₁]
    have hz₁_1 : z₁ 1 = z₀ 1 + δ := by simp [z₁]
    have hz₁_rect : z₁ ∈ polarRect := by
      rw [mem_polarRect_iff, hz₁_0, hz₁_1]
      have h1 : |z₀ 1| < Real.pi := abs_lt.mpr hz₀_1
      have hδ_le : δ ≤ (Real.pi - |z₀ 1|) / 2 := min_le_left _ _
      have habs := abs_lt.mp h1
      have hneg_abs : -z₀ 1 ≤ |z₀ 1| := neg_le_abs (z₀ 1)
      have hpos_abs : z₀ 1 ≤ |z₀ 1| := le_abs_self (z₀ 1)
      exact ⟨hz₀_0, by linarith, by linarith⟩
    let y₀ : chartOpens polarChart := ⟨polarChart.symm z₁, symm_mem_chartOpens_polarChart hz₁_rect⟩
    have hy₀_chart : polarChart y₀.1 = z₁ := polarChart_symm_mem_apply hz₁_rect
    have hr_eq : polarBesselRadialFun hw ν y₀ = polarBesselRadialFun hw ν x₀ := by
      simp only [polarBesselRadialFun_apply, hy₀_chart, hz₁_0, z₀]
    refine ⟨x₀, y₀, fun heq ↦ ?_⟩
    simp only [helmholtzBesselFun, ContMDiffMap.coe_mul, Pi.mul_apply, hr_eq,
      polarExpTheta_apply] at heq
    have hexp_eq : Complex.exp (lam * ((polarChart x₀.1 1 : ℝ) : ℂ)) =
        Complex.exp (lam * ((polarChart y₀.1 1 : ℝ) : ℂ)) :=
      mul_left_cancel₀ hx₀ (by simpa only [mul_comm] using heq)
    have hdiff_eq : Complex.exp (lam * ((δ : ℝ) : ℂ)) = 1 := by
      have hθy : polarChart y₀.1 1 = z₀ 1 + δ := by
        rw [hy₀_chart, hz₁_1]
      rw [hθy] at hexp_eq
      have hsplit : lam * (((z₀ 1 + δ : ℝ) : ℂ)) =
          lam * ((z₀ 1 : ℝ) : ℂ) + lam * ((δ : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hsplit, Complex.exp_add] at hexp_eq
      exact mul_left_cancel₀ (Complex.exp_ne_zero (lam * ((z₀ 1 : ℝ) : ℂ)))
        (by simpa [z₀] using hexp_eq.symm)
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hdiff_eq
    have hnorm_eq : ‖lam * ((δ : ℝ) : ℂ)‖ = ‖(k : ℂ) * (2 * Real.pi * Complex.I)‖ :=
      congrArg norm hk
    simp only [norm_mul, Complex.norm_real, Complex.norm_intCast,
      Real.norm_of_nonneg hδ_pos.le, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, mul_one] at hnorm_eq
    norm_num at hnorm_eq
    have hk0 : k = 0 := by
      by_contra hk_ne
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
      have hle_pi : ‖lam‖ * δ ≤ Real.pi := by
        have h1 : δ ≤ Real.pi / ‖lam‖ := min_le_right _ _
        exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans
          (by rw [mul_div_cancel₀ _ (norm_pos_iff.mpr hlam).ne'])
      nlinarith [Real.pi_pos]
    rw [hk0] at hnorm_eq
    simp only [Int.cast_zero, abs_zero, zero_mul, mul_eq_zero, norm_eq_zero, hlam,
      false_or] at hnorm_eq
    linarith

/-- **Zero-order Bessel non-constancy (`main.tex`, line 455).** For every `w > 0`, the zero-order
solution `(r, θ) ↦ J_0(w r)` is non-constant on `ℝ² \ ((-∞, 0] × {0})`. -/
theorem helmholtz_bessel_zero_order_nonconstant {w : ℝ} (hw : 0 < w) :
    ∃ x y : chartOpens polarChart,
      helmholtzBesselFun hw 0 0 x ≠ helmholtzBesselFun hw 0 0 y := by
  obtain ⟨x, y, hxy⟩ := polarBesselRadialFun_nonconstant hw 0
  refine ⟨x, y, ?_⟩
  simpa [helmholtzBesselFun] using hxy

end HelmholtzBessel

end Papers.arxiv_2112_09945
