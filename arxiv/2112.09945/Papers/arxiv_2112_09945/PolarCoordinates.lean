module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Štěpán Hudeček and Svatopluk Krýsl,
   "Separation and symmetry on two dimensional manifolds", arXiv:2112.09945 (v2),
   https://arxiv.org/abs/2112.09945. Original paper copyright (c) 2021 Štěpán Hudeček and
   Svatopluk Krýsl, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2112_09945.ChartSeparation

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.VectorField.ComplexDerivation

/-!
# Polar Coordinates and Rotational Symmetry of the Planar Helmholtz Operator

Formalizes the planar differential operators, rotational symmetry calculation, and polar-chart
transformations from Example 1 (`main.tex`, lines 197–201) and Section 3 (`main.tex`,
lines 421–443) of Štěpán Hudeček and Svatopluk Krýsl, *"Separation and symmetry on two
dimensional manifolds"*, `arXiv:2112.09945v2`.

## Main declarations

* `laplacianOp`, `helmholtzOp`: the Euclidean Laplacian `Δ = ∂_x² + ∂_y²` and Helmholtz operator
  `D = ∂_x² + ∂_y² + w²` on `EuclideanSpace ℝ (Fin 2)`.
* `rotSymmetryOp`, `rotSymmetryOp_isSimpleSymmetry_helmholtzOp`: the rotational symmetry operator
  `L = x ∂_y - y ∂_x` and the proof that `[D, L] = 0` (`main.tex`, lines 425–434).
* `slitPlane2`, `polarRect`, `polarChart`, `polarChart_mem_maximalAtlas`: the polar coordinate
  chart `(r, θ)` on `ℝ² \ ((-∞, 0] × {0})` (`main.tex`, line 197).
* `restrictDiffOp_rotSymmetryOp_eq_coordPartial`, `restrictDiffOp_helmholtzOp_eq_polar`: on the
  slit plane, `L = ∂_θ` and `D = ∂_r² + (1/r) ∂_r + (1/r²) ∂_θ² + w²` (`main.tex`, lines 200–201,
  438–440).
* `not_generatesOp_rotSymmetryOp_helmholtzOp`: `L` does not generate `D` (`main.tex`, line 442).

## Source correspondence

* Source paper: Štěpán Hudeček and Svatopluk Krýsl, *Separation and symmetry on two dimensional
  manifolds*, `arXiv:2112.09945v2`.
* Section 2, Example 1 (`main.tex`, lines 197–201): `slitPlane2`, `polarRect`, `polarChart`,
  `restrictDiffOp_helmholtzOp_eq_polar`.
* Section 3 (`main.tex`, lines 421–443): `laplacianOp`, `helmholtzOp`, `rotSymmetryOp`,
  `rotSymmetryOp_eq`, `rotSymmetryOp_isSimpleSymmetry_helmholtzOp`,
  `restrictDiffOp_rotSymmetryOp_eq_coordPartial`, `restrictDiffOp_helmholtzOp_eq_polar`,
  `not_generatesOp_rotSymmetryOp_helmholtzOp`.
-/

public section

open scoped Manifold ContDiff Topology

namespace Papers.arxiv_2112_09945

section PlaneOperators

/-- The `i`-th complexified Cartesian coordinate function on `ℝ² = EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def euc2Coord (i : Fin 2) : SmoothCFun 2 (EuclideanSpace ℝ (Fin 2)) :=
  ⟨fun p : EuclideanSpace ℝ (Fin 2) ↦ (p i : ℂ),
    (Complex.ofRealCLM.comp (EuclideanSpace.proj i)).contDiff.contMDiff⟩

@[simp, grind =]
theorem euc2Coord_apply (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    euc2Coord i p = (p i : ℂ) := rfl

private theorem contMDiff_euc2Partial (i : Fin 2) (f : SmoothCFun 2 (EuclideanSpace ℝ (Fin 2))) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞
      (fun p : EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ (f : EuclideanSpace ℝ (Fin 2) → ℂ) p (EuclideanSpace.single i 1)) :=
  ((f.contMDiff.contDiff.fderiv_right (by simp)).clm_apply contDiff_const).contMDiff

/-- The `i`-th Cartesian partial derivative `∂_{x^i}` on `ℝ²` as a `ℂ`-derivation. -/
noncomputable def euc2Partial (i : Fin 2) :
    Derivation ℂ (SmoothCFun 2 (EuclideanSpace ℝ (Fin 2)))
      (SmoothCFun 2 (EuclideanSpace ℝ (Fin 2))) :=
  Derivation.mk'
    { toFun := fun f ↦
        ⟨fun p : EuclideanSpace ℝ (Fin 2) ↦
            fderiv ℝ (f : EuclideanSpace ℝ (Fin 2) → ℂ) p (EuclideanSpace.single i 1),
          contMDiff_euc2Partial i f⟩
      map_add' := fun f₁ f₂ ↦ by
        ext p
        have hd₁ : DifferentiableAt ℝ (f₁ : EuclideanSpace ℝ (Fin 2) → ℂ) p :=
          (f₁.contMDiff.contDiff.differentiable (by simp)).differentiableAt
        have hd₂ : DifferentiableAt ℝ (f₂ : EuclideanSpace ℝ (Fin 2) → ℂ) p :=
          (f₂.contMDiff.contDiff.differentiable (by simp)).differentiableAt
        change fderiv ℝ ((f₁ : EuclideanSpace ℝ (Fin 2) → ℂ) +
            (f₂ : EuclideanSpace ℝ (Fin 2) → ℂ)) p (EuclideanSpace.single i 1) =
          fderiv ℝ (f₁ : EuclideanSpace ℝ (Fin 2) → ℂ) p (EuclideanSpace.single i 1) +
          fderiv ℝ (f₂ : EuclideanSpace ℝ (Fin 2) → ℂ) p (EuclideanSpace.single i 1)
        rw [fderiv_add hd₁ hd₂, add_apply]
      map_smul' := fun c f ↦ by
        ext p
        have hd : DifferentiableAt ℝ (f : EuclideanSpace ℝ (Fin 2) → ℂ) p :=
          (f.contMDiff.contDiff.differentiable (by simp)).differentiableAt
        let g : SmoothCFun 2 (EuclideanSpace ℝ (Fin 2)) :=
          ⟨fun q ↦ fderiv ℝ (f : EuclideanSpace ℝ (Fin 2) → ℂ) q (EuclideanSpace.single i 1),
           contMDiff_euc2Partial i f⟩
        have h : (((RingHom.id ℂ) c • g : SmoothCFun 2 (EuclideanSpace ℝ (Fin 2))) :
              EuclideanSpace ℝ (Fin 2) → ℂ) p =
            c * fderiv ℝ (f : EuclideanSpace ℝ (Fin 2) → ℂ) p (EuclideanSpace.single i 1) := by
          rw [RingHom.id_apply, Algebra.smul_def, TauCeti.algebraMap_eq_complexSmoothConstants,
            ContMDiffMap.coe_mul, Pi.mul_apply, TauCeti.complexSmoothConstants_apply]
          rfl
        rw [h]
        have hcf : ((c • f : SmoothCFun 2 (EuclideanSpace ℝ (Fin 2))) :
              EuclideanSpace ℝ (Fin 2) → ℂ) =
            c • (f : EuclideanSpace ℝ (Fin 2) → ℂ) := by
          ext q
          rw [Algebra.smul_def, TauCeti.algebraMap_eq_complexSmoothConstants,
            ContMDiffMap.coe_mul, Pi.mul_apply, TauCeti.complexSmoothConstants_apply,
            Pi.smul_apply, smul_eq_mul]
        change fderiv ℝ ((c • f : SmoothCFun 2 (EuclideanSpace ℝ (Fin 2))) :
          EuclideanSpace ℝ (Fin 2) → ℂ) p (EuclideanSpace.single i 1) = _
        rw [hcf, fderiv_const_smul hd, smul_apply, smul_eq_mul] }
    fun f₁ f₂ ↦ by
      ext p
      have hd₁ : DifferentiableAt ℝ (f₁ : EuclideanSpace ℝ (Fin 2) → ℂ) p :=
        (f₁.contMDiff.contDiff.differentiable (by simp)).differentiableAt
      have hd₂ : DifferentiableAt ℝ (f₂ : EuclideanSpace ℝ (Fin 2) → ℂ) p :=
        (f₂.contMDiff.contDiff.differentiable (by simp)).differentiableAt
      change fderiv ℝ ((f₁ : EuclideanSpace ℝ (Fin 2) → ℂ) *
          (f₂ : EuclideanSpace ℝ (Fin 2) → ℂ)) p (EuclideanSpace.single i 1) =
        f₁ p * fderiv ℝ (f₂ : EuclideanSpace ℝ (Fin 2) → ℂ) p (EuclideanSpace.single i 1) +
        f₂ p * fderiv ℝ (f₁ : EuclideanSpace ℝ (Fin 2) → ℂ) p (EuclideanSpace.single i 1)
      rw [fderiv_mul hd₁ hd₂]
      simp [smul_eq_mul]

@[simp, grind =]
theorem euc2Partial_apply (i : Fin 2) (f : SmoothCFun 2 (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2)) :
    euc2Partial i f p =
      fderiv ℝ (f : EuclideanSpace ℝ (Fin 2) → ℂ) p (EuclideanSpace.single i 1) := by rfl

@[simp]
theorem euc2Partial_euc2Coord (i j : Fin 2) :
    euc2Partial i (euc2Coord j) = if j = i then 1 else 0 := by
  ext p
  have hlin : (euc2Coord j : EuclideanSpace ℝ (Fin 2) → ℂ) =
      Complex.ofRealCLM.comp (EuclideanSpace.proj j) := rfl
  rw [euc2Partial_apply, hlin, ContinuousLinearMap.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, EuclideanSpace.single, eq_comm]
  split_ifs with h <;> simp [h]

/-- The `i`-th Cartesian partial derivative `∂_{x^i}` as an element of `DiffOp 2 ℝ²`. -/
noncomputable def euc2PartialOp (i : Fin 2) : DiffOp 2 (EuclideanSpace ℝ (Fin 2)) :=
  ⟨(euc2Partial i).toLinearMap, ⟨1, Derivation.mem_differentialOperators_one (euc2Partial i)⟩⟩

@[simp, grind =]
theorem euc2PartialOp_apply (i : Fin 2) (f : SmoothCFun 2 (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2)) :
    (euc2PartialOp i).1 f p =
      fderiv ℝ (f : EuclideanSpace ℝ (Fin 2) → ℂ) p (EuclideanSpace.single i 1) := by rfl

theorem commute_euc2PartialOp :
    euc2PartialOp 0 * euc2PartialOp 1 = euc2PartialOp 1 * euc2PartialOp 0 := by
  ext f p
  simp only [Subalgebra.coe_mul, mul_apply_eq_comp]
  have hf2 : ContDiffAt ℝ 2 (f : EuclideanSpace ℝ (Fin 2) → ℂ) p :=
    (f.contMDiff.contDiff.contDiffAt).of_le (by simp)
  have hsym := hf2.isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ (f : EuclideanSpace ℝ (Fin 2) → ℂ)) p :=
    (hf2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h1 : fderiv ℝ (fun q ↦ fderiv ℝ (f : EuclideanSpace ℝ (Fin 2) → ℂ) q
      (EuclideanSpace.single 1 1)) p (EuclideanSpace.single 0 1) =
      fderiv ℝ (fderiv ℝ (f : EuclideanSpace ℝ (Fin 2) → ℂ)) p
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  have h2 : fderiv ℝ (fun q ↦ fderiv ℝ (f : EuclideanSpace ℝ (Fin 2) → ℂ) q
      (EuclideanSpace.single 0 1)) p (EuclideanSpace.single 1 1) =
      fderiv ℝ (fderiv ℝ (f : EuclideanSpace ℝ (Fin 2) → ℂ)) p
        (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) := by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  change fderiv ℝ (fun q ↦ fderiv ℝ (f : EuclideanSpace ℝ (Fin 2) → ℂ) q
      (EuclideanSpace.single 1 1)) p (EuclideanSpace.single 0 1) =
    fderiv ℝ (fun q ↦ fderiv ℝ (f : EuclideanSpace ℝ (Fin 2) → ℂ) q
      (EuclideanSpace.single 0 1)) p (EuclideanSpace.single 1 1)
  rw [h1, h2, hsym.eq]

/-- The Euclidean Laplacian `Δ = ∂_x² + ∂_y²` on `ℝ²`. -/
noncomputable def laplacianOp : DiffOp 2 (EuclideanSpace ℝ (Fin 2)) :=
  euc2PartialOp 0 ^ 2 + euc2PartialOp 1 ^ 2

/-- The two-dimensional Helmholtz operator `D = ∂_x² + ∂_y² + w²` (`main.tex`, line 422). -/
noncomputable def helmholtzOp (w : ℝ) : DiffOp 2 (EuclideanSpace ℝ (Fin 2)) :=
  laplacianOp + algebraMap ℂ (DiffOp 2 (EuclideanSpace ℝ (Fin 2))) ((w : ℂ) ^ 2)

theorem helmholtzOp_zero_eq_laplacianOp : helmholtzOp 0 = laplacianOp := by
  simp [helmholtzOp]

/-- The rotational vector field `X(x, y) = -y ∂_x + x ∂_y` on `ℝ²`. -/
noncomputable def rotVectorField :
    Cₛ^∞⟮𝓡 2; EuclideanSpace ℝ (Fin 2),
      (TangentSpace (𝓡 2) : EuclideanSpace ℝ (Fin 2) → Type _)⟯ :=
  ⟨fun p : EuclideanSpace ℝ (Fin 2) ↦
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![-p 1, p 0] : TangentSpace (𝓡 2) p), by
    intro x₀
    refine (Bundle.contMDiffAt_section_iff (IB := 𝓡 2) (F := EuclideanSpace ℝ (Fin 2))
      (E := TangentSpace (𝓡 2)) x₀).mpr ?_
    simp only [trivializationAt_model_space_apply]
    have hlin : (fun p : EuclideanSpace ℝ (Fin 2) ↦
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-p 1, p 0]) =
        fun p : EuclideanSpace ℝ (Fin 2) ↦
          (-p 1) • EuclideanSpace.single 0 1 + (p 0) • EuclideanSpace.single 1 1 := by
      funext p
      apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
      rw [map_add, map_smul, map_smul]
      ext k
      change ![-p 1, p 0] k =
        ((-p 1 • Pi.single 0 (1 : ℝ) + p 0 • Pi.single 1 (1 : ℝ)) : Fin 2 → ℝ) k
      fin_cases k <;> simp
    have hcd : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-p 1, p 0]) := by
      rw [hlin]
      exact ((EuclideanSpace.proj (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.neg.smul contDiff_const).add
        ((EuclideanSpace.proj (0 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.smul contDiff_const)
    exact hcd.contMDiff.contMDiffAt⟩

/-- The rotational symmetry operator `L = x ∂_y - y ∂_x` (`main.tex`, line 425). -/
noncomputable def rotSymmetryOp : DiffOp 2 (EuclideanSpace ℝ (Fin 2)) :=
  vectorFieldDiffOp rotVectorField

theorem rotSymmetryOp_isFirstOrderHomogeneous : IsFirstOrderHomogeneous rotSymmetryOp :=
  vectorFieldDiffOp_isFirstOrderHomogeneous rotVectorField

theorem rotSymmetryOp_isRealPreserving : IsRealPreserving rotSymmetryOp :=
  vectorFieldDiffOp_isRealPreserving rotVectorField

/-- Coordinate expansion `L = x ∂_y - y ∂_x` on `ℝ²`. -/
theorem rotSymmetryOp_eq :
    rotSymmetryOp =
      smulDiffOp (euc2Coord 0) (euc2PartialOp 1) - smulDiffOp (euc2Coord 1) (euc2PartialOp 0) := by
  ext f p
  simp only [rotSymmetryOp, vectorFieldDiffOp_apply, Derivation.complexify_apply,
    Subalgebra.coe_sub, LinearMap.sub_apply, smulDiffOp_apply,
    ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, ContMDiffMap.coe_add,
    ContMDiffMap.complex_smul_apply, ContMDiffMap.ofReal_apply,
    Pi.sub_apply, Pi.mul_apply, Pi.add_apply, euc2Coord_apply, euc2PartialOp_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply]
  have hf_diff : DifferentiableAt ℝ (f : EuclideanSpace ℝ (Fin 2) → ℂ) p :=
    (f.contMDiff.contDiff.differentiable (by simp)).differentiableAt
  have hF_re : (f.re : EuclideanSpace ℝ (Fin 2) → ℝ) =
      Complex.reCLM ∘ (f : EuclideanSpace ℝ (Fin 2) → ℂ) := by
    ext q
    simp [ContMDiffMap.re_apply]
  have hF_im : (f.im : EuclideanSpace ℝ (Fin 2) → ℝ) =
      Complex.imCLM ∘ (f : EuclideanSpace ℝ (Fin 2) → ℂ) := by
    ext q
    simp [ContMDiffMap.im_apply]
  have hre : mvfderiv (𝓡 2) (f.re : EuclideanSpace ℝ (Fin 2) → ℝ) p (rotVectorField p) =
      Complex.reCLM (fderiv ℝ (f : EuclideanSpace ℝ (Fin 2) → ℂ) p (rotVectorField p)) := by
    rw [hF_re, mvfderiv_eq_fderiv, fderiv_comp p Complex.reCLM.differentiableAt hf_diff,
      Complex.reCLM.fderiv]
    rfl
  have him : mvfderiv (𝓡 2) (f.im : EuclideanSpace ℝ (Fin 2) → ℝ) p (rotVectorField p) =
      Complex.imCLM (fderiv ℝ (f : EuclideanSpace ℝ (Fin 2) → ℂ) p (rotVectorField p)) := by
    rw [hF_im, mvfderiv_eq_fderiv, fderiv_comp p Complex.imCLM.differentiableAt hf_diff,
      Complex.imCLM.fderiv]
    rfl
  have hv_eq : (rotVectorField p : EuclideanSpace ℝ (Fin 2)) =
      ((-p 1) • EuclideanSpace.single 0 1 + (p 0) • EuclideanSpace.single 1 1 :
        EuclideanSpace ℝ (Fin 2)) := by
    change (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-p 1, p 0] =
      ((-p 1) • EuclideanSpace.single 0 1 + (p 0) • EuclideanSpace.single 1 1 :
        EuclideanSpace ℝ (Fin 2))
    apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
    rw [map_add, map_smul, map_smul]
    ext k
    change ![-p 1, p 0] k =
      ((-p 1 • Pi.single 0 (1 : ℝ) + p 0 • Pi.single 1 (1 : ℝ)) : Fin 2 → ℝ) k
    fin_cases k <;> simp
  have hre_val : Complex.reCLM ((fderiv ℝ (f : EuclideanSpace ℝ (Fin 2) → ℂ) p)
      (rotVectorField p)) =
      Complex.reCLM ((fderiv ℝ (f : EuclideanSpace ℝ (Fin 2) → ℂ) p)
        ((-p 1) • EuclideanSpace.single 0 1 + (p 0) • EuclideanSpace.single 1 1)) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦
      Complex.reCLM (fderiv ℝ (f : EuclideanSpace ℝ (Fin 2) → ℂ) p v)) hv_eq
  have him_val : Complex.imCLM ((fderiv ℝ (f : EuclideanSpace ℝ (Fin 2) → ℂ) p)
      (rotVectorField p)) =
      Complex.imCLM ((fderiv ℝ (f : EuclideanSpace ℝ (Fin 2) → ℂ) p)
        ((-p 1) • EuclideanSpace.single 0 1 + (p 0) • EuclideanSpace.single 1 1)) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦
      Complex.imCLM (fderiv ℝ (f : EuclideanSpace ℝ (Fin 2) → ℂ) p v)) hv_eq
  rw [hre, him, hre_val, him_val, map_add, map_smul, map_smul]
  simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.add_re, Complex.add_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.ofReal_add, Complex.ofReal_mul, zero_mul, sub_zero, add_zero]
  rw [Complex.ofReal_neg]
  have h0 := Complex.re_add_im
    (fderiv ℝ (f : EuclideanSpace ℝ (Fin 2) → ℂ) p (EuclideanSpace.single 0 1))
  have h1 := Complex.re_add_im
    (fderiv ℝ (f : EuclideanSpace ℝ (Fin 2) → ℂ) p (EuclideanSpace.single 1 1))
  linear_combination (-((p 1 : ℝ) : ℂ)) * h0 + ((p 0 : ℝ) : ℂ) * h1

/-- **Simple symmetry of the Helmholtz operator (`main.tex`, lines 425–434).**
`[D, L] = [∂_x² + ∂_y² + w², x ∂_y - y ∂_x] = 0`. -/
theorem rotSymmetryOp_isSimpleSymmetry_helmholtzOp (w : ℝ) :
    IsSimpleSymmetryOp (helmholtzOp w) rotSymmetryOp := by
  rw [isSimpleSymmetryOp_iff]
  ext f p
  have hcomm : ∀ g : SmoothCFun 2 (EuclideanSpace ℝ (Fin 2)),
      euc2Partial 0 (euc2Partial 1 g) = euc2Partial 1 (euc2Partial 0 g) := fun g ↦
    DFunLike.congr_fun (congrArg Subtype.val commute_euc2PartialOp) g
  have hLx : ∀ g : SmoothCFun 2 (EuclideanSpace ℝ (Fin 2)),
      euc2Partial 0 (euc2Coord 0 * euc2Partial 1 g - euc2Coord 1 * euc2Partial 0 g) =
        euc2Partial 1 g + euc2Coord 0 * euc2Partial 0 (euc2Partial 1 g) -
          euc2Coord 1 * euc2Partial 0 (euc2Partial 0 g) := by
    intro g
    rw [map_sub, (euc2Partial 0).leibniz, (euc2Partial 0).leibniz,
      euc2Partial_euc2Coord, euc2Partial_euc2Coord]
    simp only [↓reduceIte, Fin.reduceEq]
    ring
  have hLy : ∀ g : SmoothCFun 2 (EuclideanSpace ℝ (Fin 2)),
      euc2Partial 1 (euc2Coord 0 * euc2Partial 1 g - euc2Coord 1 * euc2Partial 0 g) =
        euc2Coord 0 * euc2Partial 1 (euc2Partial 1 g) - euc2Partial 0 g -
          euc2Coord 1 * euc2Partial 1 (euc2Partial 0 g) := by
    intro g
    rw [map_sub, (euc2Partial 1).leibniz, (euc2Partial 1).leibniz,
      euc2Partial_euc2Coord, euc2Partial_euc2Coord]
    simp only [↓reduceIte, Fin.reduceEq]
    ring
  have hLxx : euc2Partial 0 (euc2Partial 0
      (euc2Coord 0 * euc2Partial 1 f - euc2Coord 1 * euc2Partial 0 f)) =
      euc2Partial 0 (euc2Partial 1 f) + euc2Partial 1 (euc2Partial 0 f) +
        euc2Coord 0 * euc2Partial 0 (euc2Partial 0 (euc2Partial 1 f)) -
        euc2Coord 1 * euc2Partial 0 (euc2Partial 0 (euc2Partial 0 f)) := by
    rw [hLx, map_sub, map_add, (euc2Partial 0).leibniz, (euc2Partial 0).leibniz,
      euc2Partial_euc2Coord, euc2Partial_euc2Coord, hcomm f]
    simp only [↓reduceIte, Fin.reduceEq]
    ring
  have hLyy : euc2Partial 1 (euc2Partial 1
      (euc2Coord 0 * euc2Partial 1 f - euc2Coord 1 * euc2Partial 0 f)) =
      euc2Coord 0 * euc2Partial 1 (euc2Partial 1 (euc2Partial 1 f)) -
        euc2Partial 1 (euc2Partial 0 f) - euc2Partial 0 (euc2Partial 1 f) -
        euc2Coord 1 * euc2Partial 1 (euc2Partial 1 (euc2Partial 0 f)) := by
    rw [hLy, map_sub, map_sub, (euc2Partial 1).leibniz, (euc2Partial 1).leibniz,
      euc2Partial_euc2Coord, euc2Partial_euc2Coord, hcomm f]
    simp only [↓reduceIte, Fin.reduceEq]
    ring
  have hcomm_xx : euc2Partial 0 (euc2Partial 0 (euc2Partial 1 f)) =
      euc2Partial 1 (euc2Partial 0 (euc2Partial 0 f)) := by
    rw [congrArg (euc2Partial 0) (hcomm f), hcomm (euc2Partial 0 f)]
  have hcomm_yy : euc2Partial 1 (euc2Partial 1 (euc2Partial 0 f)) =
      euc2Partial 0 (euc2Partial 1 (euc2Partial 1 f)) := by
    rw [← congrArg (euc2Partial 1) (hcomm f), hcomm (euc2Partial 1 f)]
  have h_op : (helmholtzOp w * rotSymmetryOp).1 f = (rotSymmetryOp * helmholtzOp w).1 f := by
    rw [rotSymmetryOp_eq]
    simp only [helmholtzOp, laplacianOp, Algebra.algebraMap_eq_smul_one, pow_two,
      Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_smul,
      Subalgebra.coe_one, mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, one_apply_eq_self, smulDiffOp_apply]
    change euc2Partial 0 (euc2Partial 0
        (euc2Coord 0 * euc2Partial 1 f - euc2Coord 1 * euc2Partial 0 f)) +
      euc2Partial 1 (euc2Partial 1
        (euc2Coord 0 * euc2Partial 1 f - euc2Coord 1 * euc2Partial 0 f)) +
      ((w : ℂ) * (w : ℂ)) • (euc2Coord 0 * euc2Partial 1 f - euc2Coord 1 * euc2Partial 0 f) =
      euc2Coord 0 * euc2Partial 1 (euc2Partial 0 (euc2Partial 0 f) +
        euc2Partial 1 (euc2Partial 1 f) + ((w : ℂ) * (w : ℂ)) • f) -
      euc2Coord 1 * euc2Partial 0 (euc2Partial 0 (euc2Partial 0 f) +
        euc2Partial 1 (euc2Partial 1 f) + ((w : ℂ) * (w : ℂ)) • f)
    rw [hLxx, hLyy, hcomm_xx, hcomm_yy, map_add, map_add, map_add, map_add,
      (euc2Partial 1).map_smul, (euc2Partial 0).map_smul, smul_sub, Algebra.smul_def,
      Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
    ring
  exact DFunLike.congr_fun h_op p

end PlaneOperators

/-! ### Polar Coordinates on the Slit Plane `ℝ² \ ((-∞, 0] × {0})` -/

section PolarChart

/-- Identification of `(x, y) ∈ ℝ²` with `x + i y ∈ ℂ`. -/
private noncomputable def euc2ToComplexCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight 1 +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight Complex.I

@[simp]
private theorem euc2ToComplexCLM_apply (p : EuclideanSpace ℝ (Fin 2)) :
    euc2ToComplexCLM p = (p 0 : ℂ) + (p 1 : ℂ) * Complex.I := by
  simp [euc2ToComplexCLM, Complex.real_smul]

/-- The slit plane `M₀ = ℝ² \ ((-∞, 0] × {0})` (`main.tex`, line 197). -/
def slitPlane2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p : EuclideanSpace ℝ (Fin 2) | euc2ToComplexCLM p ∈ Complex.slitPlane}

theorem isOpen_slitPlane2 : IsOpen slitPlane2 :=
  Complex.isOpen_slitPlane.preimage euc2ToComplexCLM.continuous

/-- The polar parameter rectangle `(0, ∞) × (-π, π)` (`main.tex`, line 197). -/
def polarRect : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z : EuclideanSpace ℝ (Fin 2) | 0 < z 0 ∧ z 1 ∈ Set.Ioo (-Real.pi) Real.pi}

theorem mem_polarRect_iff (z : EuclideanSpace ℝ (Fin 2)) :
    z ∈ polarRect ↔ 0 < z 0 ∧ z 1 ∈ Set.Ioo (-Real.pi) Real.pi := Iff.rfl

theorem isOpen_polarRect : IsOpen polarRect :=
  (isOpen_Ioi.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)

private noncomputable def polarToFun (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![‖euc2ToComplexCLM p‖, Complex.arg (euc2ToComplexCLM p)]

/-- The inverse polar-to-Cartesian map `(r, θ) ↦ (r cos θ, r sin θ)` on `ℝ²`. -/
noncomputable def polarInvFun (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![z 0 * Real.cos (z 1), z 0 * Real.sin (z 1)]

@[simp]
private theorem polarToFun_zero (p : EuclideanSpace ℝ (Fin 2)) :
    polarToFun p 0 = ‖euc2ToComplexCLM p‖ := by
  simp [polarToFun]

@[simp]
private theorem polarToFun_one (p : EuclideanSpace ℝ (Fin 2)) :
    polarToFun p 1 = Complex.arg (euc2ToComplexCLM p) := by
  simp [polarToFun]

@[simp]
private theorem polarInvFun_zero (z : EuclideanSpace ℝ (Fin 2)) :
    polarInvFun z 0 = z 0 * Real.cos (z 1) := by
  simp [polarInvFun]

@[simp]
private theorem polarInvFun_one (z : EuclideanSpace ℝ (Fin 2)) :
    polarInvFun z 1 = z 0 * Real.sin (z 1) := by
  simp [polarInvFun]

private theorem euc2ToComplex_polarInvFun (z : EuclideanSpace ℝ (Fin 2)) :
    euc2ToComplexCLM (polarInvFun z) =
      (z 0 : ℂ) * (Complex.cos (z 1) + Complex.sin (z 1) * Complex.I) := by
  simp [euc2ToComplexCLM_apply, polarInvFun_zero, polarInvFun_one]
  ring

private theorem polarToFun_mapsTo : Set.MapsTo polarToFun slitPlane2 polarRect := by
  intro p hp
  refine ⟨norm_pos_iff.mpr (Complex.slitPlane_ne_zero hp), ?_⟩
  rw [polarToFun_one]
  exact ⟨Complex.neg_pi_lt_arg _,
    lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.mem_slitPlane_iff_arg.mp hp).1⟩

private theorem polarInvFun_mapsTo : Set.MapsTo polarInvFun polarRect slitPlane2 := by
  intro z hz
  change euc2ToComplexCLM (polarInvFun z) ∈ Complex.slitPlane
  rw [Complex.mem_slitPlane_iff_arg, euc2ToComplex_polarInvFun,
    Complex.arg_mul_cos_add_sin_mul_I hz.1 (Set.Ioo_subset_Ioc_self hz.2)]
  refine ⟨hz.2.2.ne, mul_ne_zero (Complex.ofReal_ne_zero.mpr hz.1.ne') ?_⟩
  rw [← Complex.exp_mul_I]
  exact Complex.exp_ne_zero _

private theorem polar_left_inv {p : EuclideanSpace ℝ (Fin 2)} (_hp : p ∈ slitPlane2) :
    polarInvFun (polarToFun p) = p := by
  have h := Complex.norm_mul_cos_add_sin_mul_I (euc2ToComplexCLM p)
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [euc2ToComplexCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.cos_ofReal_re, Complex.mul_im, Complex.sin_ofReal_re,
    Complex.sin_ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
    Complex.add_im, Complex.cos_ofReal_im, zero_mul] at hre him
  ext i
  fin_cases i
  · change polarInvFun (polarToFun p) 0 = p 0
    simp only [polarInvFun_zero, polarToFun_zero, polarToFun_one, euc2ToComplexCLM_apply]
    linarith
  · change polarInvFun (polarToFun p) 1 = p 1
    simp only [polarInvFun_one, polarToFun_zero, polarToFun_one, euc2ToComplexCLM_apply]
    linarith

private theorem polar_right_inv {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ polarRect) :
    polarToFun (polarInvFun z) = z := by
  have harg : Complex.arg (euc2ToComplexCLM (polarInvFun z)) = z 1 := by
    rw [euc2ToComplex_polarInvFun,
      Complex.arg_mul_cos_add_sin_mul_I hz.1 (Set.Ioo_subset_Ioc_self hz.2)]
  have hnorm : ‖euc2ToComplexCLM (polarInvFun z)‖ = z 0 := by
    rw [euc2ToComplex_polarInvFun, norm_mul, Complex.norm_real, Real.norm_of_nonneg hz.1.le]
    have hunit : ‖Complex.cos (z 1) + Complex.sin (z 1) * Complex.I‖ = 1 := by
      rw [← Complex.exp_mul_I, Complex.norm_exp_ofReal_mul_I]
    rw [hunit, mul_one]
  ext i
  fin_cases i
  · change polarToFun (polarInvFun z) 0 = z 0
    rw [polarToFun_zero]
    exact hnorm
  · change polarToFun (polarInvFun z) 1 = z 1
    rw [polarToFun_one]
    exact harg

private theorem contDiffOn_polarToFun : ContDiffOn ℝ ∞ polarToFun slitPlane2 := by
  intro p hp
  have hlog : ContDiffAt ℝ ∞ Complex.log (euc2ToComplexCLM p) :=
    ((Complex.contDiffAt_log (n := ⊤) hp).restrict_scalars ℝ).of_le (mod_cast le_top)
  have hlog_comp : ContDiffAt ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin 2) ↦ Complex.log (euc2ToComplexCLM q)) p :=
    hlog.comp p euc2ToComplexCLM.contDiff.contDiffAt
  have hr_at : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) ↦ polarToFun q 0) p := by
    have hnorm_eq : (fun q : EuclideanSpace ℝ (Fin 2) ↦ polarToFun q 0) =ᶠ[𝓝 p]
        fun q : EuclideanSpace ℝ (Fin 2) ↦
          Real.exp (Complex.log (euc2ToComplexCLM q)).re := by
      filter_upwards [isOpen_slitPlane2.mem_nhds hp] with q hq
      rw [polarToFun_zero, Complex.log_re, Real.exp_log
        (norm_pos_iff.mpr (Complex.slitPlane_ne_zero hq))]
    exact (Real.contDiff_exp.contDiffAt.comp p
      (Complex.reCLM.contDiff.contDiffAt.comp p hlog_comp)).congr_of_eventuallyEq hnorm_eq
  have hθ_at : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) ↦ polarToFun q 1) p := by
    have harg_eq : (fun q : EuclideanSpace ℝ (Fin 2) ↦ polarToFun q 1) =
        fun q : EuclideanSpace ℝ (Fin 2) ↦ (Complex.log (euc2ToComplexCLM q)).im := by
      ext q
      rw [polarToFun_one, Complex.log_im]
    rw [harg_eq]
    exact Complex.imCLM.contDiff.contDiffAt.comp p hlog_comp
  have hlin : polarToFun = fun q : EuclideanSpace ℝ (Fin 2) ↦
      (polarToFun q 0) • EuclideanSpace.single 0 1 +
        (polarToFun q 1) • EuclideanSpace.single 1 1 := by
    ext q k
    fin_cases k <;> simp
  rw [hlin]
  exact ((hr_at.smul contDiffAt_const).add (hθ_at.smul contDiffAt_const)).contDiffWithinAt

private theorem contDiff_polarInvFun : ContDiff ℝ ∞ polarInvFun := by
  have hlin : polarInvFun = fun z : EuclideanSpace ℝ (Fin 2) ↦
      (z 0 * Real.cos (z 1)) • EuclideanSpace.single 0 1 +
        (z 0 * Real.sin (z 1)) • EuclideanSpace.single 1 1 := by
    ext z k
    fin_cases k <;> simp
  rw [hlin]
  have hp0 : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hp1 : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  exact ((hp0.mul (Real.contDiff_cos.comp hp1)).smul contDiff_const).add
    ((hp0.mul (Real.contDiff_sin.comp hp1)).smul contDiff_const)

/-- **The polar coordinate chart `(r, θ)` on `ℝ² \ ((-∞, 0] × {0})` (`main.tex`, line 197).**
Maps `(x, y)` to `(r, θ) ∈ (0, ∞) × (-π, π)` with inverse `(r, θ) ↦ (r cos θ, r sin θ)`. -/
noncomputable def polarChart :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  toFun := polarToFun
  invFun := polarInvFun
  source := slitPlane2
  target := polarRect
  map_source' := polarToFun_mapsTo
  map_target' := polarInvFun_mapsTo
  left_inv' _ hp := polar_left_inv hp
  right_inv' _ hz := polar_right_inv hz
  open_source := isOpen_slitPlane2
  open_target := isOpen_polarRect
  continuousOn_toFun := contDiffOn_polarToFun.continuousOn
  continuousOn_invFun := contDiff_polarInvFun.continuous.continuousOn

@[simp]
theorem polarChart_source : polarChart.source = slitPlane2 := by rfl

@[simp]
theorem polarChart_target : polarChart.target = polarRect := by rfl

theorem polarChart_symm_zero (z : EuclideanSpace ℝ (Fin 2)) :
    polarChart.symm z 0 = z 0 * Real.cos (z 1) := by rfl

theorem polarChart_symm_one (z : EuclideanSpace ℝ (Fin 2)) :
    polarChart.symm z 1 = z 0 * Real.sin (z 1) := by rfl

@[simp]
theorem polarChart_symm_eq (z : EuclideanSpace ℝ (Fin 2)) :
    polarChart.symm z = polarInvFun z := by
  ext k
  fin_cases k <;> rfl

theorem symm_mem_chartOpens_polarChart {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ polarRect) :
    polarChart.symm z ∈ chartOpens polarChart :=
  polarChart.map_target hz

theorem polarChart_symm_mem_apply {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ polarRect) :
    polarChart (⟨polarChart.symm z, symm_mem_chartOpens_polarChart hz⟩ :
      chartOpens polarChart).1 = z :=
  polarChart.right_inv hz

theorem polarChart_coord_pos (x : chartOpens polarChart) :
    0 < polarChart x.1 0 :=
  (polarChart.map_source x.2).1

theorem polarChart_coord_mem_Ioo (x : chartOpens polarChart) :
    polarChart x.1 1 ∈ Set.Ioo (-Real.pi) Real.pi :=
  (polarChart.map_source x.2).2

theorem polarChart_mem_maximalAtlas :
    polarChart ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2)) :=
  polarChart.mem_maximalAtlas_of_contMDiffOn
    contDiffOn_polarToFun.contMDiffOn
    contDiff_polarInvFun.contDiffOn.contMDiffOn

private noncomputable def polarTargetOpens :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨polarChart.target, polarChart.open_target⟩

private noncomputable def polarPullbackSymm
    (f : SmoothCFun 2 (chartOpens polarChart)) : SmoothCFun 2 polarTargetOpens :=
  ⟨fun z ↦ f ⟨polarChart.symm z.1, polarChart.map_target z.2⟩, by
    have hcomp := f.contMDiff.comp
      (polarChart.toDiffeomorphSourceTarget polarChart_mem_maximalAtlas).symm.contMDiff
    refine hcomp.congr fun z ↦ ?_
    congr 1
    exact Subtype.ext
      (polarChart.toDiffeomorphSourceTarget_symm_apply_coe polarChart_mem_maximalAtlas z).symm⟩

private theorem hasFDerivAt_polarInvFun (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt polarInvFun
      (((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
          (Real.cos (z 1)) -
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
          (z 0 * Real.sin (z 1))).smulRight
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
          (Real.sin (z 1)) +
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
          (z 0 * Real.cos (z 1))).smulRight
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) z := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hcos : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (p1 w))
      ((-Real.sin (z 1)) • p1) z :=
    (Real.hasDerivAt_cos (p1 z)).comp_hasFDerivAt z p1.hasFDerivAt
  have hsin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (p1 w))
      ((Real.cos (z 1)) • p1) z :=
    (Real.hasDerivAt_sin (p1 z)).comp_hasFDerivAt z p1.hasFDerivAt
  have hc0 := (p0.hasFDerivAt.mul hcos).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have hc1 := (p0.hasFDerivAt.mul hsin).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hlin : polarInvFun = fun w : EuclideanSpace ℝ (Fin 2) ↦
      (p0 w * Real.cos (p1 w)) • EuclideanSpace.single 0 1 +
        (p0 w * Real.sin (p1 w)) • EuclideanSpace.single 1 1 := by
    ext w k
    fin_cases k <;> simp [p0, p1]
  rw [hlin]
  convert hc0.add hc1 using 1
  ext v k
  fin_cases k <;> simp [p0, p1] <;> ring

private theorem fderiv_polarInvFun_e0 (z : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ polarInvFun z (EuclideanSpace.single 0 1) =
      (Real.cos (z 1)) • EuclideanSpace.single 0 1 +
        (Real.sin (z 1)) • EuclideanSpace.single 1 1 := by
  have hd := (hasFDerivAt_polarInvFun z).fderiv
  rw [hd]
  ext k
  fin_cases k <;> simp

private theorem fderiv_polarInvFun_e1 (z : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ polarInvFun z (EuclideanSpace.single 1 1) =
      (-z 0 * Real.sin (z 1)) • EuclideanSpace.single 0 1 +
        (z 0 * Real.cos (z 1)) • EuclideanSpace.single 1 1 := by
  have hd := (hasFDerivAt_polarInvFun z).fderiv
  rw [hd]
  ext k
  fin_cases k <;> simp

private theorem exists_global_bump_eq_on_subchart
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    (_ : W ⊆ polarChart.source)
    (f : SmoothCFun 2 (chartOpens (polarChart.restrOpen W hW)))
    (x : chartOpens (polarChart.restrOpen W hW)) :
    ∃ F : SmoothCFun 2 (EuclideanSpace ℝ (Fin 2)),
      (restrictFun (chartOpens (polarChart.restrOpen W hW)) F :
        chartOpens (polarChart.restrOpen W hW) → ℂ) =ᶠ[𝓝 x] f := by
  obtain ⟨β, -, hβ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 2) (c := x.1)).mem_iff.mp
      ((polarChart.restrOpen W hW).open_source.mem_nhds x.2)
  have hF_cont : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (β y : ℂ) * Function.extend Subtype.val f 0 y) := by
    refine contMDiff_of_tsupport fun y hy ↦ ?_
    have hyU : y ∈ (chartOpens (polarChart.restrOpen W hW) : Set (EuclideanSpace ℝ (Fin 2))) := by
      apply hβ
      refine closure_mono (fun w hw ↦ ?_) hy
      rw [Function.mem_support] at hw ⊢
      intro h0
      exact hw (by simp [h0])
    have hfc : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (Function.extend Subtype.val f 0)
        (chartOpens (polarChart.restrOpen W hW)) := by
      intro w hw
      refine ((contMDiffAt_subtype_iff
        (x := (⟨w, hw⟩ : chartOpens (polarChart.restrOpen W hW)))).mp ?_).contMDiffWithinAt
      rw [show (fun q : chartOpens (polarChart.restrOpen W hW) ↦
          Function.extend Subtype.val f 0 q) = f from
        Function.extend_comp Subtype.val_injective _ _]
      exact f.contMDiff _
    exact (Complex.ofRealCLM.contMDiff.contMDiffAt.comp y
      (β.contMDiffAt.of_le (mod_cast le_top))).mul
      (hfc.contMDiffAt ((chartOpens (polarChart.restrOpen W hW)).isOpen.mem_nhds hyU))
  let F : SmoothCFun 2 (EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun y : EuclideanSpace ℝ (Fin 2) ↦
      (β y : ℂ) * Function.extend Subtype.val f 0 y, hF_cont⟩
  obtain ⟨V₀, hV₀_eq, hV₀o, hxV₀⟩ := _root_.eventually_nhds_iff.mp
    (Filter.inter_mem β.eventuallyEq_one
      ((polarChart.restrOpen W hW).open_source.mem_nhds x.2))
  refine ⟨F, ?_⟩
  have hnhds : {y : chartOpens (polarChart.restrOpen W hW) | y.1 ∈ V₀} ∈ 𝓝 x :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (hV₀o.mem_nhds hxV₀)
  filter_upwards [hnhds] with y hy
  rw [restrictFun_apply]
  change (β y.1 : ℂ) * Function.extend Subtype.val f 0 y.1 = f y
  have hβ1 : β y.1 = 1 := (hV₀_eq y.1 hy).1
  rw [hβ1, Complex.ofReal_one, one_mul,
    Subtype.val_injective.extend_apply f 0 y]

/-- **Coordinate expression of `L = x ∂_y - y ∂_x` in polar coordinates (`main.tex`, line 439).**
On the slit plane `chartOpens polarChart`, `L = ∂_θ`. -/
theorem restrictDiffOp_rotSymmetryOp_eq_coordPartial :
    (restrictDiffOp (chartOpens polarChart) rotSymmetryOp).1 =
      (coordPartial polarChart polarChart_mem_maximalAtlas 1).toLinearMap := by
  ext f x
  obtain ⟨β, -, hβ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 2) (c := x.1)).mem_iff.mp
      (polarChart.open_source.mem_nhds x.2)
  have hF_cont : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (β y : ℂ) * Function.extend Subtype.val f 0 y) := by
    refine contMDiff_of_tsupport fun y hy ↦ ?_
    have hyU : y ∈ (chartOpens polarChart : Set (EuclideanSpace ℝ (Fin 2))) := by
      apply hβ
      refine closure_mono (fun w hw ↦ ?_) hy
      rw [Function.mem_support] at hw ⊢
      intro h0
      exact hw (by simp [h0])
    have hfc : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (Function.extend Subtype.val f 0)
        (chartOpens polarChart) := by
      intro w hw
      refine ((contMDiffAt_subtype_iff (x := (⟨w, hw⟩ : chartOpens polarChart))).mp
        ?_).contMDiffWithinAt
      rw [show (fun q : chartOpens polarChart ↦ Function.extend Subtype.val f 0 q) = f from
        Function.extend_comp Subtype.val_injective _ _]
      exact f.contMDiff _
    exact (Complex.ofRealCLM.contMDiff.contMDiffAt.comp y
      (β.contMDiffAt.of_le (mod_cast le_top))).mul
      (hfc.contMDiffAt ((chartOpens polarChart).isOpen.mem_nhds hyU))
  let F : SmoothCFun 2 (EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun y : EuclideanSpace ℝ (Fin 2) ↦
      (β y : ℂ) * Function.extend Subtype.val f 0 y, hF_cont⟩
  obtain ⟨W, hW_eq, hWo, hxW⟩ := _root_.eventually_nhds_iff.mp
    (Filter.inter_mem β.eventuallyEq_one (polarChart.open_source.mem_nhds x.2))
  have hrest_ev :
      (restrictFun (chartOpens polarChart) F : chartOpens polarChart → ℂ) =ᶠ[𝓝 x] f := by
    have hnhds : {y : chartOpens polarChart | y.1 ∈ W} ∈ 𝓝 x :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (hWo.mem_nhds hxW)
    filter_upwards [hnhds] with y hy
    rw [restrictFun_apply]
    change (β y.1 : ℂ) * Function.extend Subtype.val f 0 y.1 = f y
    have hβ1 : β y.1 = 1 := (hW_eq y.1 hy).1
    rw [hβ1, Complex.ofReal_one, one_mul,
      Subtype.val_injective.extend_apply f 0 y]
  have hL_eq : (restrictDiffOp (chartOpens polarChart) rotSymmetryOp).1 f x =
      rotSymmetryOp.1 F x.1 := by
    have hsub := diffOp_apply_eq_zero_of_eventuallyEq
      (restrictDiffOp (chartOpens polarChart) rotSymmetryOp)
      (f := restrictFun (chartOpens polarChart) F - f) (x := x) (by
        filter_upwards [hrest_ev] with y hy
        simp [hy])
    rw [map_sub, ContMDiffMap.coe_sub, Pi.sub_apply, sub_eq_zero] at hsub
    rw [← hsub, restrictDiffOp_restrictFun_apply]
  rw [hL_eq, rotSymmetryOp_eq, Derivation.coeFn_coe, coordPartial_apply]
  simp only [Subalgebra.coe_sub, LinearMap.sub_apply, smulDiffOp_apply, ContMDiffMap.coe_sub,
    ContMDiffMap.coe_mul, Pi.sub_apply, Pi.mul_apply, euc2Coord_apply, euc2PartialOp_apply]
  let z := polarChart x.1
  have hz_tgt : z ∈ polarChart.target := polarChart.map_source x.2
  have hsymm_z : polarChart.symm z = x.1 := polarChart.left_inv x.2
  have hinv_z : polarInvFun z = x.1 := by simpa [polarChart_symm_eq] using hsymm_z
  have hG_ev : Function.extend Subtype.val
      (fun u : polarChart.target ↦ f ⟨polarChart.symm u.1, polarChart.map_target u.2⟩) 0 =ᶠ[𝓝 z]
      (F : EuclideanSpace ℝ (Fin 2) → ℂ) ∘ polarInvFun := by
    have hpre : polarInvFun ⁻¹' (W ∩ polarChart.source) ∈ 𝓝 z :=
      contDiff_polarInvFun.continuous.continuousAt.preimage_mem_nhds
        (Filter.inter_mem (hWo.mem_nhds (hinv_z.symm ▸ hxW))
          (polarChart.open_source.mem_nhds (hinv_z.symm ▸ x.2)))
    filter_upwards [polarChart.open_target.mem_nhds hz_tgt, hpre] with w hw hww
    simp only [Function.comp_apply, F]
    rw [Subtype.val_injective.extend_apply
      (fun u : polarChart.target ↦ f ⟨polarChart.symm u.1, polarChart.map_target u.2⟩) 0 ⟨w, hw⟩]
    change f ⟨polarChart.symm w, polarChart.map_target hw⟩ =
      (β (polarInvFun w) : ℂ) * Function.extend Subtype.val f 0 (polarInvFun w)
    rw [show β (polarInvFun w) = 1 from (hW_eq (polarInvFun w) hww.1).1,
      Complex.ofReal_one, one_mul,
      Subtype.val_injective.extend_apply f 0 ⟨polarInvFun w, hww.2⟩]
    rfl
  have hF_diff : DifferentiableAt ℝ (F : EuclideanSpace ℝ (Fin 2) → ℂ) (polarInvFun z) :=
    (F.contMDiff.contDiff.differentiable (by simp)).differentiableAt
  have hchain : fderiv ℝ (Function.extend Subtype.val
      (fun u : polarChart.target ↦ f ⟨polarChart.symm u.1, polarChart.map_target u.2⟩) 0) z =
      (fderiv ℝ (F : EuclideanSpace ℝ (Fin 2) → ℂ) (polarInvFun z)).comp
        (fderiv ℝ polarInvFun z) := by
    rw [hG_ev.fderiv_eq, fderiv_comp z hF_diff
      (contDiff_polarInvFun.differentiable (by simp)).differentiableAt]
  change (x.1 0 : ℂ) * fderiv ℝ (F : EuclideanSpace ℝ (Fin 2) → ℂ) x.1
      (EuclideanSpace.single 1 1) -
      (x.1 1 : ℂ) * fderiv ℝ (F : EuclideanSpace ℝ (Fin 2) → ℂ) x.1
      (EuclideanSpace.single 0 1) =
    fderiv ℝ (Function.extend Subtype.val
      (fun u : polarChart.target ↦ f ⟨polarChart.symm u.1, polarChart.map_target u.2⟩) 0) z
      (EuclideanSpace.single 1 1)
  rw [hchain, ContinuousLinearMap.comp_apply, fderiv_polarInvFun_e1, map_add, map_smul, map_smul,
    Complex.real_smul, Complex.real_smul]
  have hx0 : x.1 0 = z 0 * Real.cos (z 1) := by
    simpa [polarInvFun_zero] using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hinv_z.symm
  have hx1 : x.1 1 = z 0 * Real.sin (z 1) := by
    simpa [polarInvFun_one] using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hinv_z.symm
  rw [hinv_z, hx0, hx1]
  push_cast
  ring

/-- The negative radial power `r^{-k}` on `chartOpens polarChart`. -/
noncomputable def polarRadialInv (k : ℕ) : SmoothCFun 2 (chartOpens polarChart) where
  val x := (((polarChart x.1 0 : ℝ) : ℂ))⁻¹ ^ k
  property := by
    have hr : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (coordFun polarChart polarChart_mem_maximalAtlas 0) :=
      (coordFun polarChart polarChart_mem_maximalAtlas 0).contMDiff
    have hne : ∀ x : chartOpens polarChart,
        coordFun polarChart polarChart_mem_maximalAtlas 0 x ∈ ({0} : Set ℂ)ᶜ := by
      intro x
      rw [Set.mem_compl_iff, Set.mem_singleton_iff, coordFun_apply]
      exact Complex.ofReal_ne_zero.mpr (polarChart.map_source x.2).1.ne'
    exact (((contDiffOn_inv (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ).contMDiffOn.comp_contMDiff
      hr hne).pow k

@[simp, grind =]
theorem polarRadialInv_apply (k : ℕ) (x : chartOpens polarChart) :
    polarRadialInv k x = (((polarChart x.1 0 : ℝ) : ℂ))⁻¹ ^ k := by rfl

/-- **The polar form of the Helmholtz operator (`main.tex`, line 440):**
`D = ∂_r² + (1/r) ∂_r + (1/r²) ∂_θ² + w²` on `chartOpens polarChart`. -/
noncomputable def polarHelmholtzOp (w : ℝ) : DiffOp 2 (chartOpens polarChart) :=
  let dr : DiffOp 2 (chartOpens polarChart) :=
    coordDiffOp polarChart polarChart_mem_maximalAtlas 1
      (fun I ↦ if I = Pi.single 0 1 then 1 else 0)
  let dtheta : DiffOp 2 (chartOpens polarChart) :=
    coordDiffOp polarChart polarChart_mem_maximalAtlas 1
      (fun I ↦ if I = Pi.single 1 1 then 1 else 0)
  dr ^ 2 + smulDiffOp (polarRadialInv 1) dr + smulDiffOp (polarRadialInv 2) (dtheta ^ 2) +
    algebraMap ℂ (DiffOp 2 (chartOpens polarChart)) ((w : ℂ) ^ 2)

private theorem polarCoordDiffOp_single_apply (i : Fin 2)
    (f : SmoothCFun 2 (chartOpens polarChart)) (x : chartOpens polarChart) :
    (coordDiffOp polarChart polarChart_mem_maximalAtlas 1
      (fun I ↦ if I = Pi.single i 1 then 1 else 0)).1 f x =
      coordPartial polarChart polarChart_mem_maximalAtlas i f x := by
  rw [coordDiffOp_apply]
  simp only [ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.coe_mul, Pi.mul_apply]
  rw [Finset.sum_eq_single 1]
  · rw [Finset.sum_eq_single (Pi.single i 1)]
    · simp [TauCeti.multiIndexDeriv_single]
    · intro I _ hne
      simp [hne]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_piAntidiag]
      exact ⟨by simp, fun _ _ ↦ Finset.mem_univ _⟩
  · intro k hk hne
    rw [Finset.mem_range] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    refine Finset.sum_eq_zero fun I hI ↦ ?_
    rw [Finset.mem_piAntidiag] at hI
    have hne_single : I ≠ Pi.single i 1 := by
      intro heq
      have hsum := hI.1
      rw [heq, Finset.sum_pi_single'] at hsum
      simp at hsum
    simp [hne_single]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by decide)) hnot

private theorem polarCoordDiffOp_single (i : Fin 2)
    (f : SmoothCFun 2 (chartOpens polarChart)) :
    (coordDiffOp polarChart polarChart_mem_maximalAtlas 1
      (fun I ↦ if I = Pi.single i 1 then 1 else 0)).1 f =
      coordPartial polarChart polarChart_mem_maximalAtlas i f := by
  ext x
  exact polarCoordDiffOp_single_apply i f x

@[simp, grind =]
theorem polarHelmholtzOp_apply (w : ℝ) (f : SmoothCFun 2 (chartOpens polarChart)) :
    (polarHelmholtzOp w).1 f =
      coordPartial polarChart polarChart_mem_maximalAtlas 0
        (coordPartial polarChart polarChart_mem_maximalAtlas 0 f) +
      polarRadialInv 1 * coordPartial polarChart polarChart_mem_maximalAtlas 0 f +
      polarRadialInv 2 * coordPartial polarChart polarChart_mem_maximalAtlas 1
        (coordPartial polarChart polarChart_mem_maximalAtlas 1 f) +
      algebraMap ℂ (SmoothCFun 2 (chartOpens polarChart)) ((w : ℂ) ^ 2) * f := by
  ext x
  simp only [polarHelmholtzOp, Subalgebra.coe_add, Subalgebra.coe_mul, LinearMap.add_apply,
    mul_apply_eq_comp, smulDiffOp_apply, ContMDiffMap.coe_add, ContMDiffMap.coe_mul,
    Pi.add_apply, Pi.mul_apply, sq, polarCoordDiffOp_single,
    Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul, LinearMap.smul_apply,
    Subalgebra.coe_one, one_apply_eq_self]
  congr 1
  simp

private theorem fderiv2_polarInvFun_e0 (z : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ polarInvFun) z (EuclideanSpace.single 0 1)
      (EuclideanSpace.single 0 1) = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hphi_c2 : ContDiff ℝ 2 polarInvFun := contDiff_polarInvFun.of_le (by simp)
  have hDphi_diff : DifferentiableAt ℝ (fderiv ℝ polarInvFun) z :=
    ((hphi_c2.fderiv_right (by norm_num)).differentiable one_ne_zero).differentiableAt
  have hfun : (fun q : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ polarInvFun q e₀) =
      fun q : EuclideanSpace ℝ (Fin 2) ↦
        (Real.cos (p1 q)) • e₀ + (Real.sin (p1 q)) • e₁ :=
    funext fderiv_polarInvFun_e0
  have hd : fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ polarInvFun q e₀) z =
      (fderiv ℝ (fderiv ℝ polarInvFun) z).flip e₀ := by
    rw [fderiv_clm_apply hDphi_diff (differentiableAt_const e₀)]
    ext u
    simp
  have hc := ((Real.hasDerivAt_cos (p1 z)).comp_hasFDerivAt z p1.hasFDerivAt).smul_const e₀
  have hs := ((Real.hasDerivAt_sin (p1 z)).comp_hasFDerivAt z p1.hasFDerivAt).smul_const e₁
  have hval : fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦
      (Real.cos (p1 q)) • e₀ + (Real.sin (p1 q)) • e₁) z e₀ = 0 := by
    have hadd : (fun q : EuclideanSpace ℝ (Fin 2) ↦
        (Real.cos (p1 q)) • e₀ + (Real.sin (p1 q)) • e₁) =
        (fun y ↦ (Real.cos ∘ ⇑p1) y • e₀) + fun y ↦ (Real.sin ∘ ⇑p1) y • e₁ := rfl
    rw [hadd, (hc.add hs).fderiv]
    simp [e₀, p1]
  have hflip := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
    L e₀) hd
  rw [hfun, hval] at hflip
  simpa using hflip.symm

private theorem fderiv2_polarInvFun_e1 (z : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ polarInvFun) z (EuclideanSpace.single 1 1)
      (EuclideanSpace.single 1 1) =
      (-z 0 * Real.cos (z 1)) • EuclideanSpace.single 0 1 +
        (-z 0 * Real.sin (z 1)) • EuclideanSpace.single 1 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hphi_c2 : ContDiff ℝ 2 polarInvFun := contDiff_polarInvFun.of_le (by simp)
  have hDphi_diff : DifferentiableAt ℝ (fderiv ℝ polarInvFun) z :=
    ((hphi_c2.fderiv_right (by norm_num)).differentiable one_ne_zero).differentiableAt
  have hfun : (fun q : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ polarInvFun q e₁) =
      fun q : EuclideanSpace ℝ (Fin 2) ↦
        (-p0 q * Real.sin (p1 q)) • e₀ + (p0 q * Real.cos (p1 q)) • e₁ :=
    funext fderiv_polarInvFun_e1
  have hd : fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ polarInvFun q e₁) z =
      (fderiv ℝ (fderiv ℝ polarInvFun) z).flip e₁ := by
    rw [fderiv_clm_apply hDphi_diff (differentiableAt_const e₁)]
    ext u
    simp
  have hcos := (Real.hasDerivAt_cos (p1 z)).comp_hasFDerivAt z p1.hasFDerivAt
  have hsin := (Real.hasDerivAt_sin (p1 z)).comp_hasFDerivAt z p1.hasFDerivAt
  have hc := (p0.hasFDerivAt.neg.mul hsin).smul_const e₀
  have hs := (p0.hasFDerivAt.mul hcos).smul_const e₁
  have hval := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
    L e₁) ((hc.add hs).fderiv)
  have hflip := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
    L e₁) hd
  rw [hfun] at hflip
  have heq : fderiv ℝ (fderiv ℝ polarInvFun) z e₁ e₁ =
      fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦
        (-p0 q * Real.sin (p1 q)) • e₀ + (p0 q * Real.cos (p1 q)) • e₁) z e₁ := by
    simpa using hflip.symm
  have hadd : (fun q : EuclideanSpace ℝ (Fin 2) ↦
      (-p0 q * Real.sin (p1 q)) • e₀ + (p0 q * Real.cos (p1 q)) • e₁) =
      (fun y ↦ (-⇑p0 * Real.sin ∘ ⇑p1) y • e₀) + fun y ↦ (⇑p0 * Real.cos ∘ ⇑p1) y • e₁ := rfl
  rw [heq, hadd, hval]
  ext k
  fin_cases k <;> simp [e₀, e₁, p0, p1]

private theorem laplacian_comp_polarInvFun (F : SmoothCFun 2 (EuclideanSpace ℝ (Fin 2)))
    (z : EuclideanSpace ℝ (Fin 2)) (hz0 : z 0 ≠ 0) :
    fderiv ℝ (fun y ↦ fderiv ℝ (F : EuclideanSpace ℝ (Fin 2) → ℂ) y
        (EuclideanSpace.single 0 1)) (polarInvFun z) (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun y ↦ fderiv ℝ (F : EuclideanSpace ℝ (Fin 2) → ℂ) y
        (EuclideanSpace.single 1 1)) (polarInvFun z) (EuclideanSpace.single 1 1) =
    fderiv ℝ (fun q ↦ fderiv ℝ ((F : EuclideanSpace ℝ (Fin 2) → ℂ) ∘ polarInvFun) q
        (EuclideanSpace.single 0 1)) z (EuclideanSpace.single 0 1) +
      ((z 0 : ℂ))⁻¹ * fderiv ℝ ((F : EuclideanSpace ℝ (Fin 2) → ℂ) ∘ polarInvFun) z
        (EuclideanSpace.single 0 1) +
      (((z 0 : ℂ))⁻¹ ^ 2) * fderiv ℝ (fun q ↦
        fderiv ℝ ((F : EuclideanSpace ℝ (Fin 2) → ℂ) ∘ polarInvFun) q
          (EuclideanSpace.single 1 1)) z (EuclideanSpace.single 1 1) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let DF := fderiv ℝ (F : EuclideanSpace ℝ (Fin 2) → ℂ)
  let D2F := fderiv ℝ DF
  let H := (F : EuclideanSpace ℝ (Fin 2) → ℂ) ∘ polarInvFun
  have hF_c2 : ContDiff ℝ 2 (F : EuclideanSpace ℝ (Fin 2) → ℂ) :=
    F.contMDiff.contDiff.of_le (by simp)
  have hDF_diff : ∀ q : EuclideanSpace ℝ (Fin 2), DifferentiableAt ℝ DF q :=
    fun q ↦ ((hF_c2.fderiv_right (by norm_num)).differentiable one_ne_zero).differentiableAt
  have hF_diff : ∀ q : EuclideanSpace ℝ (Fin 2),
      DifferentiableAt ℝ (F : EuclideanSpace ℝ (Fin 2) → ℂ) q :=
    fun q ↦ (hF_c2.differentiable (by simp)).differentiableAt
  have hphi_c2 : ContDiff ℝ 2 polarInvFun := contDiff_polarInvFun.of_le (by simp)
  have hphi_diff : ∀ q : EuclideanSpace ℝ (Fin 2), DifferentiableAt ℝ polarInvFun q :=
    fun q ↦ (hphi_c2.differentiable (by simp)).differentiableAt
  have hDphi_diff : ∀ q : EuclideanSpace ℝ (Fin 2),
      DifferentiableAt ℝ (fderiv ℝ polarInvFun) q :=
    fun q ↦ ((hphi_c2.fderiv_right (by norm_num)).differentiable one_ne_zero).differentiableAt
  have hDH : ∀ q : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ H q = (DF (polarInvFun q)).comp (fderiv ℝ polarInvFun q) :=
    fun q ↦ fderiv_comp q (hF_diff (polarInvFun q)) (hphi_diff q)
  have hD2H : ∀ v₁ v₂ : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fun q ↦ fderiv ℝ H q v₁) z v₂ =
        D2F (polarInvFun z) (fderiv ℝ polarInvFun z v₂) (fderiv ℝ polarInvFun z v₁) +
          DF (polarInvFun z) (fderiv ℝ (fderiv ℝ polarInvFun) z v₂ v₁) := by
    intro v₁ v₂
    have hfun : (fun q ↦ fderiv ℝ H q v₁) =
        fun q ↦ DF (polarInvFun q) (fderiv ℝ polarInvFun q v₁) :=
      funext fun q ↦ by rw [hDH q, ContinuousLinearMap.comp_apply]
    have hcomp_eq : (fun q ↦ DF (polarInvFun q)) = DF ∘ polarInvFun := rfl
    rw [hfun]
    have h1 : DifferentiableAt ℝ (fun q ↦ DF (polarInvFun q)) z :=
      (hDF_diff (polarInvFun z)).comp z (hphi_diff z)
    have h2 : DifferentiableAt ℝ (fun q ↦ fderiv ℝ polarInvFun q v₁) z :=
      (hDphi_diff z).clm_apply (differentiableAt_const v₁)
    rw [fderiv_clm_apply h1 h2, hcomp_eq,
      fderiv_comp z (hDF_diff (polarInvFun z)) (hphi_diff z),
      fderiv_clm_apply (hDphi_diff z) (differentiableAt_const v₁)]
    simp [D2F, add_comm]
  have hsym_F : D2F (polarInvFun z) e₁ e₀ = D2F (polarInvFun z) e₀ e₁ :=
    ((hF_c2.contDiffAt).isSymmSndFDerivAt (by simp)).eq _ _
  have hD2F_00 : fderiv ℝ (fun y ↦ DF y e₀) (polarInvFun z) e₀ = D2F (polarInvFun z) e₀ e₀ := by
    rw [fderiv_clm_apply (hDF_diff _) (differentiableAt_const e₀)]
    simp [D2F]
  have hD2F_11 : fderiv ℝ (fun y ↦ DF y e₁) (polarInvFun z) e₁ = D2F (polarInvFun z) e₁ e₁ := by
    rw [fderiv_clm_apply (hDF_diff _) (differentiableAt_const e₁)]
    simp [D2F]
  change fderiv ℝ (fun y ↦ DF y e₀) (polarInvFun z) e₀ +
      fderiv ℝ (fun y ↦ DF y e₁) (polarInvFun z) e₁ =
    fderiv ℝ (fun q ↦ fderiv ℝ H q e₀) z e₀ +
      ((z 0 : ℂ))⁻¹ * fderiv ℝ H z e₀ +
      (((z 0 : ℂ))⁻¹ ^ 2) * fderiv ℝ (fun q ↦ fderiv ℝ H q e₁) z e₁
  rw [hD2F_00, hD2F_11, hD2H e₀ e₀, hD2H e₁ e₁, hDH z, ContinuousLinearMap.comp_apply,
    fderiv_polarInvFun_e0, fderiv_polarInvFun_e1, fderiv2_polarInvFun_e0, fderiv2_polarInvFun_e1]
  simp only [map_add, map_smul, add_apply, smul_apply,
    Complex.real_smul, map_zero, add_zero]
  dsimp only [e₀, e₁] at hsym_F ⊢
  rw [hsym_F]
  push_cast
  have hr_ne : ((z 0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz0
  have htrig : Complex.cos ((z 1 : ℝ) : ℂ) ^ 2 + Complex.sin ((z 1 : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (z 1)
  field_simp [hr_ne]
  linear_combination
    ((D2F (polarInvFun z) (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
      D2F (polarInvFun z) (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)) *
      (-(z 0 : ℂ))) * htrig

/-- **Polar coordinate representation of the Helmholtz operator (`main.tex`, lines 200–201, 440).**
On `ℝ² \ ((-∞, 0] × {0})`, `∂_x² + ∂_y² + w² = ∂_r² + (1/r) ∂_r + (1/r²) ∂_θ² + w²`. -/
theorem restrictDiffOp_helmholtzOp_eq_polar (w : ℝ) :
    restrictDiffOp (chartOpens polarChart) (helmholtzOp w) = polarHelmholtzOp w := by
  ext f x
  obtain ⟨β, -, hβ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 2) (c := x.1)).mem_iff.mp
      (polarChart.open_source.mem_nhds x.2)
  have hF_cont : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (β y : ℂ) * Function.extend Subtype.val f 0 y) := by
    refine contMDiff_of_tsupport fun y hy ↦ ?_
    have hyU : y ∈ (chartOpens polarChart : Set (EuclideanSpace ℝ (Fin 2))) := by
      apply hβ
      refine closure_mono (fun w hw ↦ ?_) hy
      rw [Function.mem_support] at hw ⊢
      intro h0
      exact hw (by simp [h0])
    have hfc : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (Function.extend Subtype.val f 0)
        (chartOpens polarChart) := by
      intro w hw
      refine ((contMDiffAt_subtype_iff (x := (⟨w, hw⟩ : chartOpens polarChart))).mp
        ?_).contMDiffWithinAt
      rw [show (fun q : chartOpens polarChart ↦ Function.extend Subtype.val f 0 q) = f from
        Function.extend_comp Subtype.val_injective _ _]
      exact f.contMDiff _
    exact (Complex.ofRealCLM.contMDiff.contMDiffAt.comp y
      (β.contMDiffAt.of_le (mod_cast le_top))).mul
      (hfc.contMDiffAt ((chartOpens polarChart).isOpen.mem_nhds hyU))
  let F : SmoothCFun 2 (EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun y : EuclideanSpace ℝ (Fin 2) ↦
      (β y : ℂ) * Function.extend Subtype.val f 0 y, hF_cont⟩
  obtain ⟨W, hW_eq, hWo, hxW⟩ := _root_.eventually_nhds_iff.mp
    (Filter.inter_mem β.eventuallyEq_one (polarChart.open_source.mem_nhds x.2))
  have hrest_ev :
      (restrictFun (chartOpens polarChart) F : chartOpens polarChart → ℂ) =ᶠ[𝓝 x] f := by
    have hnhds : {y : chartOpens polarChart | y.1 ∈ W} ∈ 𝓝 x :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (hWo.mem_nhds hxW)
    filter_upwards [hnhds] with y hy
    rw [restrictFun_apply]
    change (β y.1 : ℂ) * Function.extend Subtype.val f 0 y.1 = f y
    rw [show β y.1 = 1 from (hW_eq y.1 hy).1, Complex.ofReal_one, one_mul,
      Subtype.val_injective.extend_apply f 0 y]
  have hD_eq : (restrictDiffOp (chartOpens polarChart) (helmholtzOp w)).1 f x =
      (helmholtzOp w).1 F x.1 := by
    have hsub := diffOp_apply_eq_zero_of_eventuallyEq
      (restrictDiffOp (chartOpens polarChart) (helmholtzOp w))
      (f := restrictFun (chartOpens polarChart) F - f) (x := x) (by
        filter_upwards [hrest_ev] with y hy
        simp [hy])
    rw [map_sub, ContMDiffMap.coe_sub, Pi.sub_apply, sub_eq_zero] at hsub
    rw [← hsub, restrictDiffOp_restrictFun_apply]
  have hP_eq : (polarHelmholtzOp w).1 f x =
      (polarHelmholtzOp w).1 (restrictFun (chartOpens polarChart) F) x := by
    have hsub := diffOp_apply_eq_zero_of_eventuallyEq (polarHelmholtzOp w)
      (f := restrictFun (chartOpens polarChart) F - f) (x := x) (by
        filter_upwards [hrest_ev] with y hy
        simp [hy])
    rw [map_sub, ContMDiffMap.coe_sub, Pi.sub_apply, sub_eq_zero] at hsub
    exact hsub.symm
  rw [hD_eq, hP_eq]
  let z := polarChart x.1
  have hz_tgt : z ∈ polarChart.target := polarChart.map_source x.2
  have hsymm_z : polarChart.symm z = x.1 := polarChart.left_inv x.2
  let H : EuclideanSpace ℝ (Fin 2) → ℂ := (F : EuclideanSpace ℝ (Fin 2) → ℂ) ∘ polarInvFun
  have hG_ev : Function.extend Subtype.val
      (fun u : polarChart.target ↦
        (restrictFun (chartOpens polarChart) F)
          ⟨polarChart.symm u.1, polarChart.map_target u.2⟩) 0 =ᶠ[𝓝 z] H := by
    filter_upwards [polarChart.open_target.mem_nhds hz_tgt] with q hq
    rw [Subtype.val_injective.extend_apply
      (fun u : polarChart.target ↦
        (restrictFun (chartOpens polarChart) F)
          ⟨polarChart.symm u.1, polarChart.map_target u.2⟩) 0 ⟨q, hq⟩]
    simp only [restrictFun_apply, H, Function.comp_apply, polarChart_symm_eq]
  have h_part_ev : ∀ i : Fin 2,
      Function.extend Subtype.val
        (fun u : polarChart.target ↦
          (coordPartial polarChart polarChart_mem_maximalAtlas i
            (restrictFun (chartOpens polarChart) F))
            ⟨polarChart.symm u.1, polarChart.map_target u.2⟩) 0 =ᶠ[𝓝 z]
      fun q : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ H q (EuclideanSpace.single i 1) := by
    intro i
    filter_upwards [polarChart.open_target.mem_nhds hz_tgt] with q hq
    rw [Subtype.val_injective.extend_apply
      (fun u : polarChart.target ↦
        (coordPartial polarChart polarChart_mem_maximalAtlas i
          (restrictFun (chartOpens polarChart) F))
          ⟨polarChart.symm u.1, polarChart.map_target u.2⟩) 0 ⟨q, hq⟩,
      coordPartial_apply, polarChart.right_inv hq]
    have hGq : Function.extend Subtype.val
        (fun u : polarChart.target ↦
          (restrictFun (chartOpens polarChart) F)
            ⟨polarChart.symm u.1, polarChart.map_target u.2⟩) 0 =ᶠ[𝓝 q] H := by
      filter_upwards [polarChart.open_target.mem_nhds hq] with u hu
      rw [Subtype.val_injective.extend_apply
        (fun u : polarChart.target ↦
          (restrictFun (chartOpens polarChart) F)
            ⟨polarChart.symm u.1, polarChart.map_target u.2⟩) 0 ⟨u, hu⟩]
      simp only [restrictFun_apply, H, Function.comp_apply, polarChart_symm_eq]
    rw [hGq.fderiv_eq]
  have h_dr : (coordDiffOp polarChart polarChart_mem_maximalAtlas 1
      (fun I ↦ if I = Pi.single 0 1 then 1 else 0)).1
      (restrictFun (chartOpens polarChart) F) x = fderiv ℝ H z (EuclideanSpace.single 0 1) := by
    rw [polarCoordDiffOp_single, coordPartial_apply, hG_ev.fderiv_eq]
  have h_drr : ((coordDiffOp polarChart polarChart_mem_maximalAtlas 1
      (fun I ↦ if I = Pi.single 0 1 then 1 else 0)).1 ^ 2)
      (restrictFun (chartOpens polarChart) F) x =
      fderiv ℝ (fun q ↦ fderiv ℝ H q (EuclideanSpace.single 0 1)) z
        (EuclideanSpace.single 0 1) := by
    rw [sq, mul_apply_eq_comp, polarCoordDiffOp_single, polarCoordDiffOp_single,
      coordPartial_apply, (h_part_ev 0).fderiv_eq]
  have h_dθθ : ((coordDiffOp polarChart polarChart_mem_maximalAtlas 1
      (fun I ↦ if I = Pi.single 1 1 then 1 else 0)).1 ^ 2)
      (restrictFun (chartOpens polarChart) F) x =
      fderiv ℝ (fun q ↦ fderiv ℝ H q (EuclideanSpace.single 1 1)) z
        (EuclideanSpace.single 1 1) := by
    rw [sq, mul_apply_eq_comp, polarCoordDiffOp_single, polarCoordDiffOp_single,
      coordPartial_apply, (h_part_ev 1).fderiv_eq]
  have hinv_z : polarInvFun z = x.1 := by simpa [polarChart_symm_eq] using hsymm_z
  simp only [helmholtzOp, laplacianOp, polarHelmholtzOp, Subalgebra.coe_add, Subalgebra.coe_pow,
    LinearMap.add_apply, Algebra.algebraMap_eq_smul_one,
    Subalgebra.coe_smul, LinearMap.smul_apply, ContMDiffMap.coe_add,
    Pi.add_apply, smulDiffOp_apply, ContMDiffMap.coe_mul, Pi.mul_apply, polarRadialInv_apply]
  rw [h_dr, h_drr, h_dθθ]
  simp only [sq, mul_apply_eq_comp]
  have hp0F : (((euc2PartialOp 0).1 F : SmoothCFun 2 (EuclideanSpace ℝ (Fin 2))) :
      EuclideanSpace ℝ (Fin 2) → ℂ) =
      fun y ↦ fderiv ℝ (F : EuclideanSpace ℝ (Fin 2) → ℂ) y (EuclideanSpace.single 0 1) := by
    ext y
    rw [euc2PartialOp_apply]
  have hp1F : (((euc2PartialOp 1).1 F : SmoothCFun 2 (EuclideanSpace ℝ (Fin 2))) :
      EuclideanSpace ℝ (Fin 2) → ℂ) =
      fun y ↦ fderiv ℝ (F : EuclideanSpace ℝ (Fin 2) → ℂ) y (EuclideanSpace.single 1 1) := by
    ext y
    rw [euc2PartialOp_apply]
  rw [euc2PartialOp_apply, euc2PartialOp_apply, hp0F, hp1F]
  have hw_eq : (((w : ℂ) * (w : ℂ)) • (1 : DiffOp 2 (EuclideanSpace ℝ (Fin 2))).1 F) x.1 =
      (((w : ℂ) * (w : ℂ)) • (1 : DiffOp 2 (chartOpens polarChart)).1
        (restrictFun (chartOpens polarChart) F)) x := by
    simp only [Subalgebra.coe_one, one_apply_eq_self,
      Algebra.smul_def, TauCeti.algebraMap_eq_complexSmoothConstants,
      ContMDiffMap.coe_mul, Pi.mul_apply, TauCeti.complexSmoothConstants_apply,
      restrictFun_apply]
  rw [hw_eq]
  have hlap := laplacian_comp_polarInvFun F z (polarChart.map_source x.2).1.ne'
  rw [hinv_z] at hlap
  have hz0_cast : (((z 0 : ℝ) : ℂ)) = ((polarChart x.1 0 : ℝ) : ℂ) := rfl
  rw [← hz0_cast]
  linear_combination hlap

/-- **Non-generation (`main.tex`, line 442).** `L = x ∂_y - y ∂_x` does not generate the
Helmholtz operator `D = ∂_x² + ∂_y² + w²` because `D` contains radial derivatives `∂_r`. -/
theorem not_generatesOp_rotSymmetryOp_helmholtzOp (w : ℝ) :
    ¬ GeneratesOp rotSymmetryOp (helmholtzOp w) := by
  intro hgen
  obtain ⟨U, ⟨p₀, hp₀⟩, m, f, hgen⟩ := hgen
  let W : Set (EuclideanSpace ℝ (Fin 2)) := (U : Set (EuclideanSpace ℝ (Fin 2))) ∩ polarChart.source
  have hW_ne : W.Nonempty := by
    by_cases hp₀_slit : p₀ ∈ polarChart.source
    · exact ⟨p₀, hp₀, hp₀_slit⟩
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp U.isOpen p₀ hp₀
      let q : EuclideanSpace ℝ (Fin 2) := p₀ + (ε / 2) • EuclideanSpace.single 1 1
      have hq_U : q ∈ (U : Set (EuclideanSpace ℝ (Fin 2))) := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm]
        simp [q, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ε / 2)]
        linarith
      have hq_slit : q ∈ polarChart.source := by
        change euc2ToComplexCLM q ∈ Complex.slitPlane
        rw [Complex.mem_slitPlane_iff]
        right
        have hp₀_im : p₀ 1 = 0 := by
          by_contra him
          exact hp₀_slit (Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using him)))
        simp [q, euc2ToComplexCLM_apply, hp₀_im, hε.ne']
      exact ⟨q, hq_U, hq_slit⟩
  obtain ⟨q₀, hq₀U, -⟩ := hW_ne
  let q_U : U := ⟨q₀, hq₀U⟩
  let normSqU : SmoothCFun 2 U := restrictFun U (euc2Coord 0 ^ 2 + euc2Coord 1 ^ 2)
  have hx_d1 : euc2Partial 0 (euc2Coord 0 ^ 2 + euc2Coord 1 ^ 2) = euc2Coord 0 + euc2Coord 0 := by
    have h0 := (euc2Partial 0).leibniz (euc2Coord 0) (euc2Coord 0)
    have h1 := (euc2Partial 0).leibniz (euc2Coord 1) (euc2Coord 1)
    simp only [map_add, sq, h0, h1, euc2Partial_euc2Coord, ↓reduceIte, Fin.reduceEq]
    ring
  have hy_d1 : euc2Partial 1 (euc2Coord 0 ^ 2 + euc2Coord 1 ^ 2) = euc2Coord 1 + euc2Coord 1 := by
    have h0 := (euc2Partial 1).leibniz (euc2Coord 0) (euc2Coord 0)
    have h1 := (euc2Partial 1).leibniz (euc2Coord 1) (euc2Coord 1)
    simp only [map_add, sq, h0, h1, euc2Partial_euc2Coord, ↓reduceIte, Fin.reduceEq]
    ring
  have hD_normSq : (restrictDiffOp U (helmholtzOp w)).1 normSqU q_U =
      4 + ((w : ℂ) ^ 2) * normSqU q_U := by
    have hx_d2 : (euc2PartialOp 0 * euc2PartialOp 0).1
        (euc2Coord 0 * euc2Coord 0 + euc2Coord 1 * euc2Coord 1) q_U.1 = 2 := by
      change euc2Partial 0 (euc2Partial 0 (euc2Coord 0 * euc2Coord 0 + euc2Coord 1 * euc2Coord 1))
        q_U.1 = 2
      rw [← sq, ← sq, hx_d1, map_add, euc2Partial_euc2Coord]
      simp only [ContMDiffMap.coe_add, Pi.add_apply]
      norm_num
    have hy_d2 : (euc2PartialOp 1 * euc2PartialOp 1).1
        (euc2Coord 0 * euc2Coord 0 + euc2Coord 1 * euc2Coord 1) q_U.1 = 2 := by
      change euc2Partial 1 (euc2Partial 1 (euc2Coord 0 * euc2Coord 0 + euc2Coord 1 * euc2Coord 1))
        q_U.1 = 2
      rw [← sq, ← sq, hy_d1, map_add, euc2Partial_euc2Coord]
      simp only [ContMDiffMap.coe_add, Pi.add_apply]
      norm_num
    rw [restrictDiffOp_restrictFun_apply]
    simp only [helmholtzOp, laplacianOp, Subalgebra.coe_add,
      LinearMap.add_apply, Algebra.algebraMap_eq_smul_one,
      Subalgebra.coe_smul, LinearMap.smul_apply, Subalgebra.coe_one, one_apply_eq_self,
      ContMDiffMap.coe_add, ContMDiffMap.coe_mul,
      Pi.add_apply, Pi.mul_apply, pow_two,
      normSqU, restrictFun_apply, euc2Coord_apply]
    rw [hx_d2, hy_d2, Algebra.smul_def, TauCeti.algebraMap_eq_complexSmoothConstants]
    simp only [ContMDiffMap.coe_mul, ContMDiffMap.coe_add, Pi.mul_apply, Pi.add_apply,
      TauCeti.complexSmoothConstants_apply, euc2Coord_apply]
    ring
  have hL_normSq_1 : (restrictDiffOp U rotSymmetryOp).1 normSqU = 0 := by
    ext y
    rw [restrictDiffOp_restrictFun_apply, rotSymmetryOp_eq]
    simp only [Subalgebra.coe_sub, LinearMap.sub_apply, smulDiffOp_apply, ContMDiffMap.coe_sub,
      ContMDiffMap.coe_mul, Pi.sub_apply, Pi.mul_apply, euc2Coord_apply, euc2PartialOp_apply,
      ContMDiffMap.coe_zero, Pi.zero_apply]
    have hx1y := DFunLike.congr_fun hx_d1 y.1
    have hy1y := DFunLike.congr_fun hy_d1 y.1
    rw [euc2Partial_apply] at hx1y hy1y
    rw [hx1y, hy1y]
    simp only [ContMDiffMap.coe_add, Pi.add_apply, euc2Coord_apply]
    ring
  have hL_normSq_k : ∀ k : ℕ, 1 ≤ k →
      ((restrictDiffOp U rotSymmetryOp) ^ k).1 normSqU = 0 := by
    intro k hk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [pow_succ, Subalgebra.coe_mul, mul_apply_eq_comp, hL_normSq_1, map_zero]
  have hgen_eval := DFunLike.congr_fun
    (DFunLike.congr_fun (congrArg Subtype.val hgen) normSqU) q_U
  rw [← Subalgebra.coe_val, map_sum] at hgen_eval
  simp only [LinearMap.sum_apply, ContMDiffMap.coe_sum, Finset.sum_apply,
    Subalgebra.coe_val, smulDiffOp_apply, ContMDiffMap.coe_mul, Pi.mul_apply] at hgen_eval
  rw [Finset.sum_eq_single (0 : Fin (m + 1))] at hgen_eval
  · simp only [Fin.val_zero, pow_zero, Subalgebra.coe_one, one_apply_eq_self] at hgen_eval
    rw [hD_normSq] at hgen_eval
    have hgen_one := DFunLike.congr_fun
      (DFunLike.congr_fun (congrArg Subtype.val hgen) 1) q_U
    rw [← Subalgebra.coe_val, map_sum] at hgen_one
    simp only [LinearMap.sum_apply, ContMDiffMap.coe_sum, Finset.sum_apply,
      Subalgebra.coe_val, smulDiffOp_apply, ContMDiffMap.coe_mul, Pi.mul_apply] at hgen_one
    have hL_one_1 : (restrictDiffOp U rotSymmetryOp).1 1 = 0 := by
      ext y
      have h1_eq : (1 : SmoothCFun 2 U) = restrictFun U 1 := by
        ext z
        simp
      rw [h1_eq, restrictDiffOp_restrictFun_apply]
      simp [rotSymmetryOp, vectorFieldDiffOp_apply]
    have hL_one_k : ∀ k : ℕ, 1 ≤ k → ((restrictDiffOp U rotSymmetryOp) ^ k).1 1 = 0 := by
      intro k hk
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [pow_succ, Subalgebra.coe_mul, mul_apply_eq_comp, hL_one_1, map_zero]
    rw [Finset.sum_eq_single (0 : Fin (m + 1))] at hgen_one
    · simp only [Fin.val_zero, pow_zero, Subalgebra.coe_one, one_apply_eq_self,
        ContMDiffMap.coe_one, Pi.one_apply, mul_one] at hgen_one
      have hD_one : (restrictDiffOp U (helmholtzOp w)).1 1 q_U = (w : ℂ) ^ 2 := by
        have h1_eq : (1 : SmoothCFun 2 U) = restrictFun U 1 := by
          ext z
          simp
        rw [h1_eq, restrictDiffOp_restrictFun_apply]
        have hp1 : (euc2PartialOp 0).1 (1 : SmoothCFun 2 (EuclideanSpace ℝ (Fin 2))) = 0 := by
          ext p
          rw [euc2PartialOp_apply]
          exact DFunLike.congr_fun (Derivation.map_one_eq_zero (euc2Partial 0)) p
        have hp2 : (euc2PartialOp 1).1 (1 : SmoothCFun 2 (EuclideanSpace ℝ (Fin 2))) = 0 := by
          ext p
          rw [euc2PartialOp_apply]
          exact DFunLike.congr_fun (Derivation.map_one_eq_zero (euc2Partial 1)) p
        simp only [helmholtzOp, laplacianOp, Subalgebra.coe_add, Subalgebra.coe_mul,
          LinearMap.add_apply, Algebra.algebraMap_eq_smul_one,
          Subalgebra.coe_smul, LinearMap.smul_apply, ContMDiffMap.coe_add,
          Pi.add_apply, sq, mul_apply_eq_comp]
        rw [hp1, hp2]
        simp [one_apply_eq_self]
      rw [hD_one] at hgen_one
      rw [← hgen_one] at hgen_eval
      norm_num at hgen_eval
    · intro i _ hi0
      rw [hL_one_k (i : ℕ) (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi0)),
        ContMDiffMap.coe_zero, Pi.zero_apply, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · intro i _ hi0
    rw [hL_normSq_k (i : ℕ) (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi0)),
      ContMDiffMap.coe_zero, Pi.zero_apply, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

end PolarChart

end Papers.arxiv_2112_09945
