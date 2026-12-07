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

import TauCeti.Geometry.Manifold.VectorField.ComplexDerivation

/-!
# Counterexample to Unqualified Complex First-Order Homogeneous Operators as Real Vector Fields

Formalizes a counterexample to the unqualified identification of first-order homogeneous operators
in `DO(M)` with vector fields in Section 2 (`main.tex`, lines 136 and 357–362) of Štěpán Hudeček
and Svatopluk Krýsl, *"Separation and symmetry on two dimensional manifolds"*, `arXiv:2112.09945v2`.

Because `DO(M)` is defined over `ℂ` (`C^∞(M, ℂ)`, `main.tex`, lines 86–97), multiplying a real
vector field by `i` yields a non-zero first-order homogeneous simple symmetry operator
`L = i (x ∂_y - y ∂_x)` of the planar Helmholtz operator `D = ∂_x² + ∂_y² + w²` that does not
generate `D`, yet fails to preserve real-valued functions and does not arise from any real vector
field on `ℝ²`.

## Main declarations

* `complexRotSymmetryOp`: the complexified rotational derivation `L = i (x ∂_y - y ∂_x)`.
* `complexRotSymmetryOp_counterexample`: verifies all explicit hypotheses of Theorem 3 on
  `(ℝ², ∂_x² + ∂_y² + w², i (x ∂_y - y ∂_x))` while proving `¬ IsRealPreserving L` and
  `∀ X, L ≠ vectorFieldDiffOp X`.

## Source correspondence

* Source paper: Štěpán Hudeček and Svatopluk Krýsl, *Separation and symmetry on two dimensional
  manifolds*, `arXiv:2112.09945v2`.
* Section 2, Remark (`main.tex`, line 136) and Theorem 3 (`main.tex`, lines 350–362):
  `complexRotSymmetryOp`, `complexRotSymmetryOp_counterexample`.

## Formalization notes

* Section 2 (`main.tex`, lines 136, 357–362): first-order homogeneous elements of `DO(M)` are
  `ℂ`-derivations of `C^∞(M, ℂ)` and need not preserve `C^∞(M, ℝ)` or be real vector fields
  unless `IsRealPreserving L` is assumed (see `README.md#formalization-notes`).
-/

public section

open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2112_09945

section ErrataCounterexample

/-- The complex-valued first-order homogeneous differential operator
`L = i (x ∂_y - y ∂_x)` in `DO(ℝ²)`. -/
noncomputable def complexRotSymmetryOp : DiffOp 2 (EuclideanSpace ℝ (Fin 2)) :=
  Complex.I • rotSymmetryOp

private noncomputable def basePointX1 : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]

private theorem rotSymmetryOp_euc2Coord_one_at_base :
    rotSymmetryOp.1 (euc2Coord 1) basePointX1 = 1 := by
  rw [rotSymmetryOp_eq]
  simp only [Subalgebra.coe_sub, LinearMap.sub_apply, smulDiffOp_apply, ContMDiffMap.coe_sub,
    ContMDiffMap.coe_mul, Pi.sub_apply, Pi.mul_apply, euc2Coord_apply, euc2PartialOp_apply,
    ← euc2Partial_apply, euc2Partial_euc2Coord, ↓reduceIte, Fin.reduceEq, ContMDiffMap.coe_one,
    ContMDiffMap.coe_zero, Pi.one_apply, Pi.zero_apply]
  have hp0 : basePointX1 0 = 1 := by simp [basePointX1]
  have hp1 : basePointX1 1 = 0 := by simp [basePointX1]
  rw [hp0, hp1]
  norm_num

/-- `complexRotSymmetryOp` is first-order homogeneous (`L` has order `≤ 1` and `L(1) = 0`). -/
theorem complexRotSymmetryOp_isFirstOrderHomogeneous :
    IsFirstOrderHomogeneous complexRotSymmetryOp := by
  obtain ⟨hord, h1⟩ :=
    (isFirstOrderHomogeneous_iff rotSymmetryOp).mp rotSymmetryOp_isFirstOrderHomogeneous
  refine (isFirstOrderHomogeneous_iff complexRotSymmetryOp).mpr
    ⟨(TauCeti.differentialOperators ℂ (SmoothCFun 2 (EuclideanSpace ℝ (Fin 2)))
      (SmoothCFun 2 (EuclideanSpace ℝ (Fin 2)))
      (SmoothCFun 2 (EuclideanSpace ℝ (Fin 2))) 1).smul_mem Complex.I hord, ?_⟩
  change Complex.I • (rotSymmetryOp.1 1) = 0
  rw [h1, smul_zero]

/-- `complexRotSymmetryOp` is non-zero in `DO(ℝ²)`. -/
theorem complexRotSymmetryOp_ne_zero : complexRotSymmetryOp ≠ 0 := by
  intro h0
  have heval := DFunLike.congr_fun (DFunLike.congr_fun (congrArg Subtype.val h0) (euc2Coord 1))
    basePointX1
  simp only [complexRotSymmetryOp, Subalgebra.coe_smul, LinearMap.smul_apply,
    ContMDiffMap.complex_smul_apply, Subalgebra.coe_zero, LinearMap.zero_apply,
    ContMDiffMap.coe_zero, Pi.zero_apply] at heval
  rw [rotSymmetryOp_euc2Coord_one_at_base, mul_one] at heval
  exact Complex.I_ne_zero heval

/-- `complexRotSymmetryOp` is a simple symmetry operator of the planar Helmholtz operator
`D = ∂_x² + ∂_y² + w²` (`[D, i L] = 0`). -/
theorem complexRotSymmetryOp_isSimpleSymmetry (w : ℝ) :
    IsSimpleSymmetryOp (helmholtzOp w) complexRotSymmetryOp := by
  rw [isSimpleSymmetryOp_iff]
  have hcomm : helmholtzOp w * rotSymmetryOp = rotSymmetryOp * helmholtzOp w :=
    (isSimpleSymmetryOp_iff (helmholtzOp w) rotSymmetryOp).mp
      (rotSymmetryOp_isSimpleSymmetry_helmholtzOp w)
  simp only [complexRotSymmetryOp, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hcomm]

private theorem restrictDiffOp_complexRotSymmetryOp
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))) :
    restrictDiffOp U complexRotSymmetryOp = Complex.I • restrictDiffOp U rotSymmetryOp := by
  ext g x
  obtain ⟨β, -, hβ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 2) (c := x.1)).mem_iff.mp
      (U.isOpen.mem_nhds x.2)
  have hF_cont : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (β y : ℂ) * Function.extend Subtype.val g 0 y) := by
    refine contMDiff_of_tsupport fun y hy ↦ ?_
    have hyU : y ∈ (U : Set (EuclideanSpace ℝ (Fin 2))) := by
      apply hβ
      refine closure_mono (fun w hw ↦ ?_) hy
      rw [Function.mem_support] at hw ⊢
      intro h0
      exact hw (by simp [h0])
    have hfc : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (Function.extend Subtype.val g 0) U := by
      intro w hw
      refine ((contMDiffAt_subtype_iff (x := (⟨w, hw⟩ : U))).mp ?_).contMDiffWithinAt
      rw [show (fun q : U ↦ Function.extend Subtype.val g 0 q) = g from
        Function.extend_comp Subtype.val_injective _ _]
      exact g.contMDiff _
    exact (Complex.ofRealCLM.contMDiff.contMDiffAt.comp y
      (β.contMDiffAt.of_le (mod_cast le_top))).mul
      (hfc.contMDiffAt (U.isOpen.mem_nhds hyU))
  let F : SmoothCFun 2 (EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun y : EuclideanSpace ℝ (Fin 2) ↦ (β y : ℂ) * Function.extend Subtype.val g 0 y, hF_cont⟩
  obtain ⟨W, hW_eq, hWo, hxW⟩ := _root_.eventually_nhds_iff.mp
    (Filter.inter_mem β.eventuallyEq_one (U.isOpen.mem_nhds x.2))
  have hrest_ev : (restrictFun U F : U → ℂ) =ᶠ[𝓝 x] g := by
    have hnhds : {y : U | y.1 ∈ W} ∈ 𝓝 x :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (hWo.mem_nhds hxW)
    filter_upwards [hnhds] with y hy
    rw [restrictFun_apply]
    change (β y.1 : ℂ) * Function.extend Subtype.val g 0 y.1 = g y
    rw [show β y.1 = 1 from (hW_eq y.1 hy).1, Complex.ofReal_one, one_mul,
      Subtype.val_injective.extend_apply g 0 y]
  have hsub₁ := diffOp_apply_eq_zero_of_eventuallyEq (restrictDiffOp U complexRotSymmetryOp)
    (f := restrictFun U F - g) (x := x) (by
      filter_upwards [hrest_ev] with y hy; simp [hy])
  have hsub₂ := diffOp_apply_eq_zero_of_eventuallyEq (restrictDiffOp U rotSymmetryOp)
    (f := restrictFun U F - g) (x := x) (by
      filter_upwards [hrest_ev] with y hy; simp [hy])
  rw [map_sub, ContMDiffMap.coe_sub, Pi.sub_apply, sub_eq_zero] at hsub₁ hsub₂
  rw [← hsub₁, restrictDiffOp_restrictFun_apply]
  change (Complex.I • rotSymmetryOp.1) F x.1 =
    ((Complex.I • (restrictDiffOp U rotSymmetryOp).1) g) x
  simp only [LinearMap.smul_apply, ContMDiffMap.complex_smul_apply, ← hsub₂,
    restrictDiffOp_restrictFun_apply]

/-- `complexRotSymmetryOp` does not generate `helmholtzOp w` on any nonempty open subset of
`ℝ²`. -/
theorem not_generatesOp_complexRotSymmetryOp_helmholtzOp (w : ℝ) :
    ¬ GeneratesOp complexRotSymmetryOp (helmholtzOp w) := by
  rintro ⟨U, hU, m, f, hgen⟩
  apply not_generatesOp_rotSymmetryOp_helmholtzOp w
  refine ⟨U, hU, m, fun i ↦ (Complex.I ^ (i : ℕ)) • f i, ?_⟩
  rw [hgen]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ext g x
  rw [restrictDiffOp_complexRotSymmetryOp, smul_pow]
  simp only [smulDiffOp_apply, Subalgebra.coe_smul, LinearMap.smul_apply,
    ContMDiffMap.complex_smul_apply, ContMDiffMap.coe_mul, Pi.mul_apply]
  ring

/-- `complexRotSymmetryOp` is not real-preserving: it maps the real coordinate function `y` to
`i x`, whose imaginary part at `(1, 0)` is `1 ≠ 0`. -/
theorem not_isRealPreserving_complexRotSymmetryOp :
    ¬ IsRealPreserving complexRotSymmetryOp := by
  intro hreal
  let u : C^∞⟮𝓡 2, EuclideanSpace ℝ (Fin 2); ℝ⟯ :=
    ⟨fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1,
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contMDiff⟩
  have hof : ContMDiffMap.ofReal u = euc2Coord 1 := by
    ext p
    rw [ContMDiffMap.ofReal_apply, euc2Coord_apply]
    rfl
  have him := DFunLike.congr_fun ((isRealPreserving_iff complexRotSymmetryOp).mp hreal u)
    basePointX1
  rw [hof, ContMDiffMap.im_apply] at him
  simp only [complexRotSymmetryOp, Subalgebra.coe_smul, LinearMap.smul_apply,
    ContMDiffMap.complex_smul_apply] at him
  rw [rotSymmetryOp_euc2Coord_one_at_base, mul_one, Complex.I_im] at him
  exact one_ne_zero him

/-- `complexRotSymmetryOp` does not equal `vectorFieldDiffOp X` for any smooth real vector field
`X` on `ℝ²`. -/
theorem complexRotSymmetryOp_ne_vectorFieldDiffOp
    (X : Cₛ^∞⟮𝓡 2; EuclideanSpace ℝ (Fin 2),
      (TangentSpace (𝓡 2) : EuclideanSpace ℝ (Fin 2) → Type _)⟯) :
    complexRotSymmetryOp ≠ vectorFieldDiffOp X := by
  intro h
  exact not_isRealPreserving_complexRotSymmetryOp (h ▸ vectorFieldDiffOp_isRealPreserving X)

/-- **Combined counterexample to unqualified complex vector-field identification (`main.tex`,
lines 136, 357–362).** On `M = ℝ²` with `D = ∂_x² + ∂_y² + w²`, the operator
`L = i (x ∂_y - y ∂_x)` satisfies every explicit hypothesis of Theorem 3 (`IsFirstOrderHomogeneous`,
`L ≠ 0`, `IsSimpleSymmetryOp D L`, `¬ GeneratesOp L D`), yet `¬ IsRealPreserving L` and
`L ≠ vectorFieldDiffOp X` for every smooth real vector field `X`. -/
theorem complexRotSymmetryOp_counterexample (w : ℝ) :
    IsFirstOrderHomogeneous complexRotSymmetryOp ∧
    complexRotSymmetryOp ≠ 0 ∧
    IsSimpleSymmetryOp (helmholtzOp w) complexRotSymmetryOp ∧
    ¬ GeneratesOp complexRotSymmetryOp (helmholtzOp w) ∧
    ¬ IsRealPreserving complexRotSymmetryOp ∧
    ∀ X : Cₛ^∞⟮𝓡 2; EuclideanSpace ℝ (Fin 2),
        (TangentSpace (𝓡 2) : EuclideanSpace ℝ (Fin 2) → Type _)⟯,
      complexRotSymmetryOp ≠ vectorFieldDiffOp X :=
  ⟨complexRotSymmetryOp_isFirstOrderHomogeneous,
   complexRotSymmetryOp_ne_zero,
   complexRotSymmetryOp_isSimpleSymmetry w,
   not_generatesOp_complexRotSymmetryOp_helmholtzOp w,
   not_isRealPreserving_complexRotSymmetryOp,
   complexRotSymmetryOp_ne_vectorFieldDiffOp⟩

end ErrataCounterexample

end Papers.arxiv_2112_09945
