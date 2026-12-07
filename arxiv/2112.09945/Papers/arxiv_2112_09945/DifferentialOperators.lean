module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Štěpán Hudeček and Svatopluk Krýsl,
   "Separation and symmetry on two dimensional manifolds", arXiv:2112.09945 (v2),
   https://arxiv.org/abs/2112.09945. Original paper copyright (c) 2021 Štěpán Hudeček and
   Svatopluk Krýsl, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
public import TauCeti.Geometry.Manifold.ContMDiff.Atlas
public import TauCeti.Geometry.Manifold.DifferentialOperator.Coordinates
public import TauCeti.Geometry.Manifold.VectorField.ComplexDerivation
public import TauCeti.RingTheory.Derivation.Coordinates
public import TauCeti.RingTheory.Derivation.DifferentialOperator
public import TauCeti.RingTheory.Derivation.FirstOrder

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension

/-!
# Linear Differential Operators, Symmetries, and Local Chart Coordinates on Smooth Manifolds

This module formalizes the filtered associative `ℂ`-algebra `DO(M)` of finite-order complex linear
differential operators on a smooth manifold `M`, the notions of symmetry operator, simple symmetry
operator, and generation (`Definition 3`), kernel invariance under symmetries (`Lemma 1`),
first-order homogeneous operators as vector fields, locality and open-subset restriction of
differential operators, and local chart representations `∑_{|I| ≤ d} f^I ∂_I` with coefficient
uniqueness and commutator identities.

## Main declarations

* **Differential operator algebra & left `C^∞(M, ℂ)`-module**:
  * `Papers.arxiv_2112_09945.SmoothCFun`: abbreviation for `C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯`.
  * `Papers.arxiv_2112_09945.diffOpSubalgebra` and `Papers.arxiv_2112_09945.DiffOp`: the
    filtered subalgebra `DO(M)` of finite-order `ℂ`-linear differential operators on
    `SmoothCFun n M`.
  * `Papers.arxiv_2112_09945.smul_mem_diffOp`, `Papers.arxiv_2112_09945.leftMulDiffOp`,
    `Papers.arxiv_2112_09945.smulDiffOp`: left `SmoothCFun n M`-module action on `DiffOp n M`.
* **Symmetries, kernel preservation, and vector fields (`Definition 3`, `Lemma 1`)**:
  * `Papers.arxiv_2112_09945.IsSymmetryOp`, `Papers.arxiv_2112_09945.IsSimpleSymmetryOp`,
    `Papers.arxiv_2112_09945.isSymmetryOp_of_isSimpleSymmetryOp`,
    `Papers.arxiv_2112_09945.symmetryOp_mapsTo_ker`.
  * `Papers.arxiv_2112_09945.IsFirstOrderHomogeneous`,
    `Papers.arxiv_2112_09945.IsRealPreserving`,
    `Papers.arxiv_2112_09945.vectorFieldDiffOp`,
    `Papers.arxiv_2112_09945.exists_vectorFieldDiffOp_of_isFirstOrderHomogeneous`.
* **Locality, open restriction, and generation (`Definition 3`)**:
  * `Papers.arxiv_2112_09945.diffOp_apply_eq_zero_of_eventuallyEq`,
    `Papers.arxiv_2112_09945.restrictFun`, `Papers.arxiv_2112_09945.restrictDiffOp`,
    `Papers.arxiv_2112_09945.GeneratesOp`.
* **Local chart coordinates, multi-indices, and uniqueness**:
  * `Papers.arxiv_2112_09945.chartOpens`, `Papers.arxiv_2112_09945.coordFun`,
    `Papers.arxiv_2112_09945.coordPartial`, `Papers.arxiv_2112_09945.coordDiffOp`,
    `Papers.arxiv_2112_09945.coordDiffOp_eq_zero_iff`,
    `Papers.arxiv_2112_09945.comm_coordPartial_coordDiffOp`.

## Source correspondence

* Source paper: Štěpán Hudeček and Svatopluk Krýsl, *Separation and symmetry on two dimensional
  manifolds*, `arXiv:2112.09945v2`.
* Section 2, algebraic preliminaries (`main.tex`, lines 86–142): `DiffOp`,
  `IsFirstOrderHomogeneous`, `vectorFieldDiffOp`, `coordFun`, `coordPartial`, `coordDiffOp`, and
  coefficient uniqueness `coordDiffOp_eq_zero_iff`.
* Section 2, Definition 3 (`main.tex`, lines 225–236): `IsSymmetryOp`, `IsSimpleSymmetryOp`, and
  `GeneratesOp`.
* Section 2, Lemma 1 (`main.tex`, lines 275–283): `symmetryOp_mapsTo_ker`.
-/

open Filter Finset Function Set TopologicalSpace
open scoped ContDiff Manifold Topology

attribute [local instance] LieRing.ofAssociativeRing

namespace Papers.arxiv_2112_09945

private noncomputable def evalCAlgHom {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (x : M) :
    C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯ →ₐ[ℂ] ℂ where
  toFun f := f x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' z := by
    rw [TauCeti.algebraMap_eq_complexSmoothConstants, TauCeti.complexSmoothConstants_apply]
    simp

@[simp]
private theorem evalCAlgHom_apply {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (x : M) (f : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    evalCAlgHom x f = f x := rfl

public section

/-! ### 1. Filtered Ring `DO(M)` of Complex Linear Differential Operators -/

section DiffOpAlgebra

/-- Complex-valued `C^∞` functions on an `n`-dimensional real smooth manifold `M`. -/
abbrev SmoothCFun (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :=
  C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯

variable (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- The associative `ℂ`-subalgebra `DO(M)` of finite-order `ℂ`-linear differential operators on
`SmoothCFun n M`, defined as the union of Grothendieck's order filtration
`TauCeti.differentialOperators ℂ`. -/
@[expose] noncomputable def diffOpSubalgebra : Subalgebra ℂ (Module.End ℂ (SmoothCFun n M)) where
  carrier := {D | ∃ d : ℕ, D ∈ TauCeti.differentialOperators ℂ
    (SmoothCFun n M) (SmoothCFun n M) (SmoothCFun n M) d}
  mul_mem' {P Q} hP hQ := by
    obtain ⟨d₁, hd₁⟩ := hP
    obtain ⟨d₂, hd₂⟩ := hQ
    exact ⟨d₁ + d₂, TauCeti.comp_mem_differentialOperators hd₁ hd₂⟩
  one_mem' := ⟨0, LinearMap.restrictScalars_mem_differentialOperators_zero LinearMap.id⟩
  add_mem' {P Q} hP hQ := by
    obtain ⟨d₁, hd₁⟩ := hP
    obtain ⟨d₂, hd₂⟩ := hQ
    exact ⟨max d₁ d₂, add_mem
      (TauCeti.differentialOperators_mono (le_max_left d₁ d₂) hd₁)
      (TauCeti.differentialOperators_mono (le_max_right d₁ d₂) hd₂)⟩
  zero_mem' := ⟨0, zero_mem _⟩
  algebraMap_mem' z := ⟨0, by
    have hlin : (algebraMap ℂ (Module.End ℂ (SmoothCFun n M)) z) =
        (LinearMap.mulLeft (SmoothCFun n M) (algebraMap ℂ (SmoothCFun n M) z)).restrictScalars
          ℂ := by
      ext f x
      simp [Module.algebraMap_end_apply]
    rw [hlin]
    exact LinearMap.restrictScalars_mem_differentialOperators_zero _⟩

/-- The ring `DO(M)` of finite-order complex linear differential operators on `M`. -/
noncomputable abbrev DiffOp := diffOpSubalgebra n M

variable {n M}

/-- Left multiplication by a smooth function `f ∈ C^∞(M, ℂ)` preserves `DiffOp n M`. -/
theorem smul_mem_diffOp (f : SmoothCFun n M) {D : Module.End ℂ (SmoothCFun n M)}
    (hD : D ∈ diffOpSubalgebra n M) : f • D ∈ diffOpSubalgebra n M := by
  obtain ⟨d, hd⟩ := hD
  exact ⟨d, TauCeti.smul_mem_differentialOperators f hd⟩

private theorem leftMul_mem_diffOp (f : SmoothCFun n M) :
    ((LinearMap.mulLeft (SmoothCFun n M) f).restrictScalars ℂ) ∈ diffOpSubalgebra n M :=
  ⟨0, LinearMap.restrictScalars_mem_differentialOperators_zero
    (LinearMap.mulLeft (SmoothCFun n M) f)⟩

/-- Left multiplication by `f ∈ C^∞(M, ℂ)` as a zeroth-order differential operator in
`DiffOp n M`. -/
noncomputable def leftMulDiffOp (f : SmoothCFun n M) : DiffOp n M :=
  ({ val := (LinearMap.mulLeft (SmoothCFun n M) f).restrictScalars ℂ
     property := leftMul_mem_diffOp f } : Subtype (· ∈ diffOpSubalgebra n M))

@[simp, grind =]
theorem leftMulDiffOp_apply (f g : SmoothCFun n M) : (leftMulDiffOp f).1 g = f * g := by
  ext x
  rfl

theorem leftMulDiffOp_mul_apply (f : SmoothCFun n M) (D : DiffOp n M) (g : SmoothCFun n M) :
    (leftMulDiffOp f * D).1 g = f * D.1 g := by
  ext x
  rfl

/-- Left `SmoothCFun n M`-scalar multiplication on `DiffOp n M`. -/
@[expose] noncomputable def smulDiffOp (f : SmoothCFun n M) (D : DiffOp n M) : DiffOp n M :=
  leftMulDiffOp f * D

@[simp, grind =]
theorem smulDiffOp_apply (f : SmoothCFun n M) (D : DiffOp n M) (g : SmoothCFun n M) :
    (smulDiffOp f D).1 g = f * D.1 g := by
  ext x
  rfl

end DiffOpAlgebra

/-! ### 2. Symmetries, Kernel Invariance (Lemma 1), and Vector Fields -/

section SymmetriesAndVectorFields

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- **Definition 3 (Symmetry operator).** A differential operator `L` is a *symmetry operator* of
`D` if there exists a differential operator `G` such that `[D, L] = G D`. -/
def IsSymmetryOp (D L : DiffOp n M) : Prop :=
  ∃ G : DiffOp n M, D * L - L * D = G * D

/-- **Definition 3 (Simple symmetry operator).** A differential operator `L` is a *simple symmetry
operator* of `D` if `[D, L] = 0`. -/
def IsSimpleSymmetryOp (D L : DiffOp n M) : Prop :=
  D * L - L * D = 0

@[simp, grind =]
theorem isSimpleSymmetryOp_iff (D L : DiffOp n M) :
    IsSimpleSymmetryOp D L ↔ D * L = L * D :=
  sub_eq_zero

/-- Every simple symmetry operator is a symmetry operator (with `G = 0`). -/
theorem isSymmetryOp_of_isSimpleSymmetryOp {D L : DiffOp n M} (h : IsSimpleSymmetryOp D L) :
    IsSymmetryOp D L :=
  ⟨0, by simpa [IsSimpleSymmetryOp] using h⟩

/-- **Lemma 1.** If `L` is a symmetry operator of `D`, then `L` preserves the kernel of `D`:
whenever `D f = 0`, we also have `D (L f) = 0`. -/
theorem symmetryOp_mapsTo_ker {D L : DiffOp n M} (hL : IsSymmetryOp D L) {f : SmoothCFun n M}
    (hf : D.1 f = 0) : D.1 (L.1 f) = 0 := by
  obtain ⟨G, hG⟩ := hL
  have hcomm : D.1 (L.1 f) - L.1 (D.1 f) = G.1 (D.1 f) := by
    have h := DFunLike.congr_fun (congrArg Subtype.val hG) f
    simpa [Subalgebra.coe_mul, LinearMap.sub_apply, mul_apply_eq_comp] using h
  rw [hf, map_zero, map_zero, sub_zero] at hcomm
  exact hcomm

/-- **First-order homogeneous differential operator.** An operator `L ∈ DO(M)` is *first-order
homogeneous* if it has order at most `1` and its degree-zero term `L(1)` vanishes (equivalently, `L`
is a `ℂ`-derivation of `C^∞(M, ℂ)`). -/
def IsFirstOrderHomogeneous (L : DiffOp n M) : Prop :=
  L.1 ∈ TauCeti.differentialOperators ℂ
    (SmoothCFun n M) (SmoothCFun n M) (SmoothCFun n M) 1 ∧ L.1 1 = 0

theorem isFirstOrderHomogeneous_iff (L : DiffOp n M) :
    IsFirstOrderHomogeneous L ↔
      L.1 ∈ TauCeti.differentialOperators ℂ
        (SmoothCFun n M) (SmoothCFun n M) (SmoothCFun n M) 1 ∧ L.1 1 = 0 :=
  Iff.rfl

/-- A first-order homogeneous operator satisfies the Leibniz rule `L(f g) = f L(g) + g L(f)`. -/
theorem isFirstOrderHomogeneous_mul {L : DiffOp n M} (hL : IsFirstOrderHomogeneous L)
    (f g : SmoothCFun n M) : L.1 (f * g) = f * L.1 g + g * L.1 f := by
  obtain ⟨δ, hδ⟩ := TauCeti.mem_differentialOperators_one_iff.mp hL.1
  have hEq : L.1 = δ.toLinearMap := by
    ext u
    rw [hδ u, hL.2, smul_zero, add_zero, Derivation.coeFn_coe]
  rw [hEq, Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm]

/-- A differential operator on `M` is *real-preserving* if it maps real-valued smooth functions to
real-valued smooth functions. -/
def IsRealPreserving (L : DiffOp n M) : Prop :=
  ∀ u : C^∞⟮𝓡 n, M; ℝ⟯, (L.1 (ContMDiffMap.ofReal u)).im = 0

theorem isRealPreserving_iff (L : DiffOp n M) :
    IsRealPreserving L ↔ ∀ u : C^∞⟮𝓡 n, M; ℝ⟯, (L.1 (ContMDiffMap.ofReal u)).im = 0 :=
  Iff.rfl

/-- The first-order homogeneous differential operator induced by a smooth real vector field `X`
on `M`, acting by complexified directional differentiation `f ↦ df(X)`. -/
noncomputable def vectorFieldDiffOp [IsManifold (𝓡 n) ∞ M]
    (X : Cₛ^∞⟮𝓡 n; EuclideanSpace ℝ (Fin n), (TangentSpace (𝓡 n) : M → Type _)⟯) :
    DiffOp n M where
  val := (Derivation.complexify (TauCeti.vectorFieldDerivation X)).toLinearMap
  property := ⟨1, Derivation.mem_differentialOperators_one _⟩

@[simp, grind =]
theorem vectorFieldDiffOp_apply [IsManifold (𝓡 n) ∞ M]
    (X : Cₛ^∞⟮𝓡 n; EuclideanSpace ℝ (Fin n), (TangentSpace (𝓡 n) : M → Type _)⟯)
    (f : SmoothCFun n M) :
    (vectorFieldDiffOp X).1 f = Derivation.complexify (TauCeti.vectorFieldDerivation X) f := by
  rfl

theorem vectorFieldDiffOp_isFirstOrderHomogeneous [IsManifold (𝓡 n) ∞ M]
    (X : Cₛ^∞⟮𝓡 n; EuclideanSpace ℝ (Fin n), (TangentSpace (𝓡 n) : M → Type _)⟯) :
    IsFirstOrderHomogeneous (vectorFieldDiffOp X) :=
  ⟨Derivation.mem_differentialOperators_one _, by simp [vectorFieldDiffOp]⟩

theorem vectorFieldDiffOp_isRealPreserving [IsManifold (𝓡 n) ∞ M]
    (X : Cₛ^∞⟮𝓡 n; EuclideanSpace ℝ (Fin n), (TangentSpace (𝓡 n) : M → Type _)⟯) :
    IsRealPreserving (vectorFieldDiffOp X) := by
  intro u
  ext x
  simp [vectorFieldDiffOp]

/-- On a Hausdorff smooth manifold of dimension `n`, every real-preserving first-order homogeneous
operator arises from a smooth vector field `X`. -/
theorem exists_vectorFieldDiffOp_of_isFirstOrderHomogeneous [IsManifold (𝓡 n) ∞ M] [T2Space M]
    {L : DiffOp n M} (hL : IsFirstOrderHomogeneous L) (hreal : IsRealPreserving L) :
    ∃ X : Cₛ^∞⟮𝓡 n; EuclideanSpace ℝ (Fin n), (TangentSpace (𝓡 n) : M → Type _)⟯,
      L = vectorFieldDiffOp X := by
  let δ : Derivation ℂ (SmoothCFun n M) (SmoothCFun n M) :=
    Derivation.mk' L.1 (isFirstOrderHomogeneous_mul hL)
  let X : Cₛ^∞⟮𝓡 n; EuclideanSpace ℝ (Fin n), (TangentSpace (𝓡 n) : M → Type _)⟯ :=
    TauCeti.derivationEquivSmoothVectorField δ.re
  refine ⟨X, Subtype.ext ?_⟩
  have him : δ.im = 0 := by
    ext u x
    rw [Derivation.im_apply]
    exact DFunLike.congr_fun (hreal u) x
  have hre : Derivation.complexify δ.re = δ := by
    have h := Derivation.complexify_re_add_I_smul_complexify_im δ
    rw [him, map_zero, smul_zero, add_zero] at h
    exact h
  have hvec : TauCeti.vectorFieldDerivation X = δ.re := by
    rw [← ContMDiffSection.derivationEquivSmoothVectorField_symm_apply X]
    exact TauCeti.derivationEquivSmoothVectorField.symm_apply_apply δ.re
  change L.1 = (Derivation.complexify (TauCeti.vectorFieldDerivation X)).toLinearMap
  rw [hvec, hre]
  rfl

end SymmetriesAndVectorFields

/-! ### 3. Locality, Open Restriction, and Generation (Definition 3) -/

section LocalityAndRestriction

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- **Locality of differential operators.** If `D ∈ DO(M)` and `f : C^∞(M, ℂ)` vanishes on a
neighborhood of `x : M`, then `(D f) x = 0`. -/
theorem diffOp_apply_eq_zero_of_eventuallyEq [IsManifold (𝓡 n) ∞ M] [T2Space M] (D : DiffOp n M)
    {f : SmoothCFun n M} {x : M} (hf : (f : M → ℂ) =ᶠ[𝓝 x] 0) : D.1 f x = 0 := by
  obtain ⟨d, hd⟩ := D.2
  have hnhds : {y : M | f y = 0} ∈ 𝓝 x := hf
  obtain ⟨β, hβ, -⟩ := (SmoothBumpFunction.nhds_basis_support (I := 𝓡 n) hnhds).mem_iff.mp hnhds
  let β_map : C^∞⟮𝓡 n, M; ℝ⟯ := ⟨β, β.contMDiff⟩
  let b : SmoothCFun n M := ContMDiffMap.ofReal β_map
  let a : SmoothCFun n M := 1 - b
  have haf : a * f = f := by
    ext y
    have hby : b y = ((β y : ℝ) : ℂ) := ContMDiffMap.ofReal_apply β_map y
    simp only [a, ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.coe_sub, Pi.sub_apply,
      ContMDiffMap.coe_one, Pi.one_apply, hby]
    by_cases hfy : f y = 0
    · simp [hfy]
    · have hy_supp : y ∉ Function.support β := fun hmem ↦ hfy (hβ (subset_tsupport β hmem))
      rw [Function.notMem_support] at hy_supp
      simp [hy_supp]
  have hpowf : ∀ k : ℕ, a ^ k * f = f := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, haf, ih]
  let I : Ideal (SmoothCFun n M) := RingHom.ker (evalCAlgHom x)
  have haI : a ∈ I := by
    rw [RingHom.mem_ker, evalCAlgHom_apply]
    have hbx : b x = ((β x : ℝ) : ℂ) := ContMDiffMap.ofReal_apply β_map x
    simp [a, ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coe_one, hbx]
  have hf_mem : f ∈ I ^ (d + 1) • (⊤ : Submodule (SmoothCFun n M) (SmoothCFun n M)) := by
    rw [← hpowf (d + 1), smul_eq_mul, Ideal.mul_top]
    exact Ideal.mul_mem_right f _ (Ideal.pow_mem_pow haI (d + 1))
  have hDf := TauCeti.apply_mem_smul_top_of_mem_pow_smul_top hd I hf_mem
  rw [smul_eq_mul, Ideal.mul_top, RingHom.mem_ker, evalCAlgHom_apply] at hDf
  exact hDf

/-- Restriction `f|_U` of a smooth function `f : C^∞(M, ℂ)` to an open set `U : Opens M`. -/
@[expose] noncomputable def restrictFun (U : Opens M) : SmoothCFun n M →ₐ[ℂ] SmoothCFun n U :=
  let ι : C^∞⟮𝓡 n, U; 𝓡 n, M⟯ := ⟨Subtype.val, contMDiff_subtype_val⟩
  ContMDiffMap.compRightComplexAlgHom ι

@[simp, grind =]
theorem restrictFun_apply (U : Opens M) (f : SmoothCFun n M) (x : U) :
    restrictFun U f x = f x.1 := by
  let ι : C^∞⟮𝓡 n, U; 𝓡 n, M⟯ := ⟨Subtype.val, contMDiff_subtype_val⟩
  change ContMDiffMap.compRightComplexAlgHom ι f x = f x.1
  rw [ContMDiffMap.compRightComplexAlgHom_apply]
  rfl

/-- Bump-function extension of a local smooth function `g : C^∞(U, ℂ)` to `C^∞(M, ℂ)` using a
smooth bump function `β` at `c ∈ U` with `tsupport β ⊆ U`. -/
private noncomputable def bumpExtend [IsManifold (𝓡 n) ∞ M] [T2Space M] (U : Opens M) {c : M}
    (β : SmoothBumpFunction (𝓡 n) c) (hβ : tsupport β ⊆ (U : Set M)) (g : SmoothCFun n U) :
    SmoothCFun n M := by
  classical
  exact ⟨fun y ↦ if hy : y ∈ (U : Set M) then (β y : ℂ) * g ⟨y, hy⟩ else 0, by
    refine contMDiff_of_tsupport fun y hy ↦ ?_
    have hyU : y ∈ (U : Set M) := by
      apply hβ
      refine closure_mono (fun z hz ↦ ?_) hy
      rw [Function.mem_support] at hz ⊢
      intro hβz
      apply hz
      split_ifs <;> simp [hβz]
    have hg_ext : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℂ) ∞ (Function.extend Subtype.val g 0) U :=
      ContMDiffMap.contMDiffOn_extend U g 0
    have hprod : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℂ) ∞
        (fun z : M ↦ (β z : ℂ) * Function.extend Subtype.val g 0 z) y :=
      (Complex.ofRealCLM.contMDiff.contMDiffAt.comp y (β.contMDiffAt.of_le (mod_cast le_top))).mul
        (hg_ext.contMDiffAt (U.isOpen.mem_nhds hyU))
    refine hprod.congr_of_eventuallyEq ?_
    filter_upwards [U.isOpen.mem_nhds hyU] with z hz
    simp [hz, Subtype.val_injective.extend_apply g 0 ⟨z, hz⟩]⟩

private theorem bumpExtend_eventuallyEq [IsManifold (𝓡 n) ∞ M] [T2Space M] (U : Opens M) {c : M}
    (β : SmoothBumpFunction (𝓡 n) c) (hβ : tsupport β ⊆ (U : Set M)) (g : SmoothCFun n U) :
    ∃ (W : Set M) (_ : IsOpen W) (_ : c ∈ W) (hWU : W ⊆ (U : Set M)),
      ∀ (y : M) (hy : y ∈ W), (bumpExtend U β hβ g : M → ℂ) y = g ⟨y, hWU hy⟩ := by
  classical
  obtain ⟨W₀, hW₀, hW₀o, hcW₀⟩ := _root_.eventually_nhds_iff.1 β.eventuallyEq_one
  refine ⟨W₀ ∩ U, hW₀o.inter U.isOpen, ⟨hcW₀, hβ (subset_tsupport _ β.c_mem_support)⟩,
    inter_subset_right, fun y hy ↦ ?_⟩
  change (if hyU : y ∈ (U : Set M) then (β y : ℂ) * g ⟨y, hyU⟩ else 0) = g ⟨y, hy.2⟩
  split_ifs with h
  · rw [hW₀ y hy.1]
    simp
  · exact absurd hy.2 h

/-- Pointwise evaluation of the restriction of `D : DiffOp n M` to an open set `U : Opens M`. -/
private noncomputable def restrictDiffOpApply [IsManifold (𝓡 n) ∞ M] [T2Space M] (U : Opens M)
    (D : DiffOp n M) (g : SmoothCFun n U) (x : U) : ℂ :=
  let hβ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) (c := x.1)).mem_iff.mp
    (U.isOpen.mem_nhds x.2)
  D.1 (bumpExtend U hβ.choose hβ.choose_spec.2 g) x.1

private theorem restrictDiffOpApply_eq_of_eventuallyEq [IsManifold (𝓡 n) ∞ M] [T2Space M]
    (U : Opens M) (D : DiffOp n M) {g : SmoothCFun n U} {G : SmoothCFun n M} {x : U}
    (h : ∀ᶠ y : M in 𝓝 x.1, ∀ hy : y ∈ (U : Set M), G y = g ⟨y, hy⟩) :
    restrictDiffOpApply U D g x = D.1 G x.1 := by
  dsimp only [restrictDiffOpApply]
  set hβ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) (c := x.1)).mem_iff.mp
    (U.isOpen.mem_nhds x.2)
  obtain ⟨W, hWo, hxW, hWU, hW⟩ := bumpExtend_eventuallyEq U hβ.choose hβ.choose_spec.2 g
  have hdiff : ((bumpExtend U hβ.choose hβ.choose_spec.2 g - G : SmoothCFun n M) : M → ℂ) =ᶠ[𝓝 x.1]
      0 := by
    filter_upwards [hWo.mem_nhds hxW, h] with y hyW hyG
    rw [ContMDiffMap.coe_sub, Pi.sub_apply, Pi.zero_apply, hW y hyW, hyG (hWU hyW), sub_self]
  have h0 := diffOp_apply_eq_zero_of_eventuallyEq D hdiff
  rw [map_sub, ContMDiffMap.coe_sub, Pi.sub_apply, sub_eq_zero] at h0
  exact h0

private theorem contMDiff_restrictDiffOpApply [IsManifold (𝓡 n) ∞ M] [T2Space M] (U : Opens M)
    (D : DiffOp n M) (g : SmoothCFun n U) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ (restrictDiffOpApply U D g) := by
  intro x₀
  have hβ₀ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) (c := x₀.1)).mem_iff.mp
    (U.isOpen.mem_nhds x₀.2)
  obtain ⟨W, hWo, hx₀W, hWU, hW⟩ :=
    bumpExtend_eventuallyEq U hβ₀.choose hβ₀.choose_spec.2 g
  let G₀ : SmoothCFun n M := bumpExtend U hβ₀.choose hβ₀.choose_spec.2 g
  have hsmooth : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℂ) ∞ (fun x : U ↦ D.1 G₀ x.1) x₀ :=
    (D.1 G₀).contMDiff.contMDiffAt.comp x₀ contMDiff_subtype_val.contMDiffAt
  refine hsmooth.congr_of_eventuallyEq ?_
  have hnhds : {x : U | x.1 ∈ W} ∈ 𝓝 x₀ :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (hWo.mem_nhds hx₀W)
  filter_upwards [hnhds] with x hxW
  refine restrictDiffOpApply_eq_of_eventuallyEq U D ?_
  filter_upwards [hWo.mem_nhds hxW] with y hyW _
  exact hW y hyW

private noncomputable def restrictDiffOpLinear [IsManifold (𝓡 n) ∞ M] [T2Space M] (U : Opens M)
    (D : DiffOp n M) : Module.End ℂ (SmoothCFun n U) where
  toFun g := ⟨restrictDiffOpApply U D g, contMDiff_restrictDiffOpApply U D g⟩
  map_add' g₁ g₂ := by
    ext x
    have hβ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) (c := x.1)).mem_iff.mp
      (U.isOpen.mem_nhds x.2)
    obtain ⟨W, hWo, hxW, hWU, hW⟩ := bumpExtend_eventuallyEq U hβ.choose hβ.choose_spec.2 g₁
    obtain ⟨W', hW'o, hxW', hW'U, hW'⟩ := bumpExtend_eventuallyEq U hβ.choose hβ.choose_spec.2 g₂
    let G₁ := bumpExtend U hβ.choose hβ.choose_spec.2 g₁
    let G₂ := bumpExtend U hβ.choose hβ.choose_spec.2 g₂
    have heq := restrictDiffOpApply_eq_of_eventuallyEq U D (g := g₁ + g₂) (G := G₁ + G₂) (x := x)
      (by
        filter_upwards [hWo.mem_nhds hxW, hW'o.mem_nhds hxW'] with y hyW hyW' _
        rw [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.coe_add, Pi.add_apply,
          hW y hyW, hW' y hyW'])
    change restrictDiffOpApply U D (g₁ + g₂) x =
      restrictDiffOpApply U D g₁ x + restrictDiffOpApply U D g₂ x
    rw [heq, map_add, ContMDiffMap.coe_add, Pi.add_apply]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact (restrictDiffOpApply_eq_of_eventuallyEq U D
        (by filter_upwards [hWo.mem_nhds hxW] with y hyW _; exact hW y hyW)).symm
    · exact (restrictDiffOpApply_eq_of_eventuallyEq U D
        (by filter_upwards [hW'o.mem_nhds hxW'] with y hyW' _; exact hW' y hyW')).symm
  map_smul' c g := by
    ext x
    have hβ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) (c := x.1)).mem_iff.mp
      (U.isOpen.mem_nhds x.2)
    obtain ⟨W, hWo, hxW, hWU, hW⟩ := bumpExtend_eventuallyEq U hβ.choose hβ.choose_spec.2 g
    let G := bumpExtend U hβ.choose hβ.choose_spec.2 g
    have heq := restrictDiffOpApply_eq_of_eventuallyEq U D (g := c • g) (G := c • G) (x := x)
      (by
        filter_upwards [hWo.mem_nhds hxW] with y hyW _
        rw [Algebra.smul_def, ContMDiffMap.coe_mul, Pi.mul_apply,
          TauCeti.algebraMap_eq_complexSmoothConstants, TauCeti.complexSmoothConstants_apply,
          Algebra.smul_def, ContMDiffMap.coe_mul, Pi.mul_apply,
          TauCeti.algebraMap_eq_complexSmoothConstants, TauCeti.complexSmoothConstants_apply,
          hW y hyW])
    have h1 := restrictDiffOpApply_eq_of_eventuallyEq U D (g := g) (G := G) (x := x)
      (by filter_upwards [hWo.mem_nhds hxW] with y hyW _; exact hW y hyW)
    rw [RingHom.id_apply, ContMDiffMap.complex_smul_apply
      (f := (⟨restrictDiffOpApply U D g, contMDiff_restrictDiffOpApply U D g⟩ : SmoothCFun n U))]
    change restrictDiffOpApply U D (c • g) x = c * restrictDiffOpApply U D g x
    rw [heq, map_smul, Algebra.smul_def, ContMDiffMap.coe_mul, Pi.mul_apply,
      TauCeti.algebraMap_eq_complexSmoothConstants, TauCeti.complexSmoothConstants_apply, h1]

private def IsLocalEndo (U : Opens M) (Q : Module.End ℂ (SmoothCFun n U)) : Prop :=
  ∀ (g : SmoothCFun n U) (x : U), (g : U → ℂ) =ᶠ[𝓝 x] 0 → Q g x = 0

private theorem isLocalEndo_smulCommutator {U : Opens M} (b : SmoothCFun n U)
    {Q : Module.End ℂ (SmoothCFun n U)} (hQ : IsLocalEndo U Q) :
    IsLocalEndo U (TauCeti.smulCommutator ℂ b Q) := by
  intro g x hg
  simp only [TauCeti.smulCommutator_apply_apply, ContMDiffMap.coe_sub, Pi.sub_apply, smul_eq_mul]
  have hbg : ((b * g : SmoothCFun n U) : U → ℂ) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hg] with y hy
    simp [hy]
  change Q (b * g) x - (b * Q g) x = 0
  rw [hQ (b * g) x hbg, ContMDiffMap.coe_mul, Pi.mul_apply, hQ g x hg, mul_zero, sub_zero]

private theorem isLocalEndo_list_prod {U : Opens M} (L : List (SmoothCFun n U))
    {Q : Module.End ℂ (SmoothCFun n U)} (hQ : IsLocalEndo U Q) :
    IsLocalEndo U ((L.map (TauCeti.smulCommutator ℂ)).prod Q) := by
  induction L with
  | nil => simpa using hQ
  | cons b L ih =>
    simpa [List.prod_cons, mul_apply_eq_comp] using isLocalEndo_smulCommutator b ih

private theorem isLocalEndo_restrictDiffOpLinear [IsManifold (𝓡 n) ∞ M] [T2Space M] (U : Opens M)
    (D : DiffOp n M) : IsLocalEndo U (restrictDiffOpLinear U D) := by
  intro g x hg
  change restrictDiffOpApply U D g x = 0
  refine (restrictDiffOpApply_eq_of_eventuallyEq U D (G := 0) ?_).trans (by simp)
  obtain ⟨V, hVg, hVo, hxV⟩ := _root_.eventually_nhds_iff.1 hg
  obtain ⟨W, hWo, hWU⟩ := isOpen_induced_iff.mp hVo
  have hxW : x.1 ∈ W := by
    have : x ∈ Subtype.val ⁻¹' W := hWU.symm ▸ hxV
    exact this
  filter_upwards [hWo.mem_nhds hxW] with y hyW hyU
  have hyV : (⟨y, hyU⟩ : U) ∈ V := by
    have : (⟨y, hyU⟩ : U) ∈ Subtype.val ⁻¹' W := hyW
    rwa [hWU] at this
  exact (hVg ⟨y, hyU⟩ hyV).symm

/-- Restriction of a differential operator `D : DiffOp n M` to an open submanifold `U : Opens M`. -/
noncomputable def restrictDiffOp [IsManifold (𝓡 n) ∞ M] [T2Space M] (U : Opens M) (D : DiffOp n M) :
    DiffOp n U where
  val := restrictDiffOpLinear U D
  property := by
    obtain ⟨d, hd⟩ := D.2
    refine ⟨d, ?_⟩
    have hcomm : ∀ (k : ℕ) (P : DiffOp n M),
        P.1 ∈ TauCeti.differentialOperators ℂ
          (SmoothCFun n M) (SmoothCFun n M) (SmoothCFun n M) k →
        ∀ a : Fin (k + 1) → SmoothCFun n U,
          (List.ofFn fun i ↦ TauCeti.smulCommutator ℂ (a i)).prod
            (restrictDiffOpLinear U P) = 0 := by
      intro k
      induction k with
      | zero =>
        intro P hP a
        ext g x
        simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
          TauCeti.smulCommutator_apply_apply, LinearMap.zero_apply, ContMDiffMap.coe_zero,
          Pi.zero_apply]
        change restrictDiffOpApply U P (a 0 • g) x - (a 0 • restrictDiffOpLinear U P g) x = 0
        have hβ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) (c := x.1)).mem_iff.mp
          (U.isOpen.mem_nhds x.2)
        obtain ⟨W₁, hW₁o, hxW₁, hW₁U, hW₁⟩ :=
          bumpExtend_eventuallyEq U hβ.choose hβ.choose_spec.2 (a 0)
        obtain ⟨W₂, hW₂o, hxW₂, hW₂U, hW₂⟩ :=
          bumpExtend_eventuallyEq U hβ.choose hβ.choose_spec.2 g
        let A₀ := bumpExtend U hβ.choose hβ.choose_spec.2 (a 0)
        let G₀ := bumpExtend U hβ.choose hβ.choose_spec.2 g
        have h1 := restrictDiffOpApply_eq_of_eventuallyEq U P (g := a 0 • g) (G := A₀ * G₀) (x := x)
          (by
            filter_upwards [hW₁o.mem_nhds hxW₁, hW₂o.mem_nhds hxW₂] with y hy₁ hy₂ _
            change A₀ y * G₀ y = a 0 ⟨y, hW₁U hy₁⟩ * g ⟨y, hW₁U hy₁⟩
            rw [hW₁ y hy₁, hW₂ y hy₂])
        have h2 : restrictDiffOpLinear U P g x = P.1 G₀ x.1 :=
          restrictDiffOpApply_eq_of_eventuallyEq U P (g := g) (G := G₀) (x := x)
            (by filter_upwards [hW₂o.mem_nhds hxW₂] with y hy₂ _; exact hW₂ y hy₂)
        change restrictDiffOpApply U P (a 0 • g) x - a 0 x * restrictDiffOpLinear U P g x = 0
        have hP0 : P.1 (A₀ * G₀) = A₀ * P.1 G₀ := by
          simpa [smul_eq_mul] using TauCeti.mem_differentialOperators_zero_iff.mp hP A₀ G₀
        rw [h1, h2, hP0, ContMDiffMap.coe_mul, Pi.mul_apply, hW₁ x.1 hxW₁, sub_self]
      | succ k ih =>
        intro P hP a
        ext g x
        obtain ⟨β, -, hβ⟩ :=
          (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) (c := x.1)).mem_iff.mp
            (U.isOpen.mem_nhds x.2)
        obtain ⟨W, hWo, hxW, hWU, hW⟩ := bumpExtend_eventuallyEq U β hβ (a (Fin.last (k + 1)))
        let A_last := bumpExtend U β hβ (a (Fin.last (k + 1)))
        let P_comm : DiffOp n M :=
          ⟨TauCeti.smulCommutator ℂ A_last P.1,
            ⟨k, TauCeti.smulCommutator_mem_differentialOperators hP A_last⟩⟩
        have hih := DFunLike.congr_fun
          (DFunLike.congr_fun
            (ih P_comm (TauCeti.smulCommutator_mem_differentialOperators (R := ℂ) hP A_last)
              (fun i ↦ a i.castSucc)) g) x
        have hev_base : ∀ u : SmoothCFun n U,
            ((TauCeti.smulCommutator ℂ (a (Fin.last (k + 1))) (restrictDiffOpLinear U P) u :
              SmoothCFun n U) : U → ℂ) =ᶠ[𝓝 x]
            ((restrictDiffOpLinear U P_comm u : SmoothCFun n U) : U → ℂ) := by
          intro u
          have hnhds : {z : U | z.1 ∈ W} ∈ 𝓝 x :=
            continuous_subtype_val.continuousAt.preimage_mem_nhds (hWo.mem_nhds hxW)
          filter_upwards [hnhds] with z hzW
          simp only [TauCeti.smulCommutator_apply_apply, ContMDiffMap.coe_sub, Pi.sub_apply,
            smul_eq_mul]
          change restrictDiffOpApply U P (a (Fin.last (k + 1)) * u) z -
            a (Fin.last (k + 1)) z * restrictDiffOpApply U P u z =
            restrictDiffOpApply U P_comm u z
          obtain ⟨βz, -, hβz⟩ :=
            (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) (c := z.1)).mem_iff.mp
              (U.isOpen.mem_nhds z.2)
          obtain ⟨Wz, hWzo, hzWz, hWzU, hWz⟩ := bumpExtend_eventuallyEq U βz hβz u
          let Gz := bumpExtend U βz hβz u
          have h1 := restrictDiffOpApply_eq_of_eventuallyEq U P
            (g := a (Fin.last (k + 1)) * u) (G := A_last * Gz) (x := z)
            (by
              filter_upwards [hWo.mem_nhds hzW, hWzo.mem_nhds hzWz] with y hyW hyWz _
              rw [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
                hW y hyW, hWz y hyWz])
          have h2 := restrictDiffOpApply_eq_of_eventuallyEq U P (g := u) (G := Gz) (x := z)
            (by filter_upwards [hWzo.mem_nhds hzWz] with y hyWz _; exact hWz y hyWz)
          have h3 := restrictDiffOpApply_eq_of_eventuallyEq U P_comm (g := u) (G := Gz) (x := z)
            (by filter_upwards [hWzo.mem_nhds hzWz] with y hyWz _; exact hWz y hyWz)
          rw [h1, h2, h3]
          dsimp only [P_comm, A_last]
          simp [TauCeti.smulCommutator_apply_apply, hW z.1 hzW]
        have hev_list : ∀ L : List (SmoothCFun n U), ∀ u : SmoothCFun n U,
            (((L.map (TauCeti.smulCommutator ℂ)).prod
              (TauCeti.smulCommutator ℂ (a (Fin.last (k + 1))) (restrictDiffOpLinear U P)) u :
              SmoothCFun n U) : U → ℂ) =ᶠ[𝓝 x]
            (((L.map (TauCeti.smulCommutator ℂ)).prod
              (restrictDiffOpLinear U P_comm) u : SmoothCFun n U) : U → ℂ) := by
          intro L
          induction L with
          | nil =>
            intro u
            simpa only [List.map_nil, List.prod_nil, one_apply_eq_self] using hev_base u
          | cons b L ihL =>
            intro u
            rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, mul_apply_eq_comp]
            filter_upwards [ihL (b * u), ihL u] with z hz1 hz2
            simp only [TauCeti.smulCommutator_apply_apply, ContMDiffMap.coe_sub, Pi.sub_apply,
              ContMDiffMap.coe_mul, Pi.mul_apply, smul_eq_mul] at hz1 hz2 ⊢
            rw [hz1, hz2]
        have heq_x :=
          (hev_list (List.ofFn fun i : Fin (k + 1) ↦ a i.castSucc) g).self_of_nhds
        let φ : SmoothCFun n U → Module.End ℂ (Module.End ℂ (SmoothCFun n U)) :=
          fun b ↦ TauCeti.smulCommutator ℂ b
        have hlist : (List.ofFn fun i : Fin (k + 1) ↦ a i.castSucc).map φ =
            List.ofFn fun i : Fin (k + 1) ↦ φ (a i.castSucc) :=
          List.map_ofFn
        have hcons : (List.ofFn fun i : Fin (k + 2) ↦ φ (a i)).prod =
            (List.ofFn fun i : Fin (k + 1) ↦ φ (a i.castSucc)).prod *
              φ (a (Fin.last (k + 1))) := by
          rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
        dsimp only [φ] at hcons
        rw [hcons, mul_apply_eq_comp]
        change ((List.ofFn fun i : Fin (k + 1) ↦ φ (a i.castSucc)).prod
          (TauCeti.smulCommutator ℂ (a (Fin.last (k + 1))) (restrictDiffOpLinear U P)) g) x =
          ((0 : Module.End ℂ (SmoothCFun n U)) g) x
        rw [← hlist, heq_x, hlist]
        dsimp only [φ]
        exact hih
    exact (TauCeti.mem_differentialOperators_iff_forall_list_prod).mpr (hcomm d ⟨D.1, ⟨d, hd⟩⟩ hd)

/-- Evaluation of `restrictDiffOp U D` on the restriction `restrictFun U f` of a global smooth
function `f` agrees pointwise with `D f` on `U`. -/
@[simp]
theorem restrictDiffOp_restrictFun_apply [IsManifold (𝓡 n) ∞ M] [T2Space M] (U : Opens M)
    (D : DiffOp n M) (f : SmoothCFun n M) (x : U) :
    (restrictDiffOp U D).1 (restrictFun U f) x = D.1 f x.1 := by
  dsimp only [restrictDiffOp, restrictDiffOpLinear]
  refine restrictDiffOpApply_eq_of_eventuallyEq U D ?_
  filter_upwards with y hy
  rw [restrictFun_apply]

/-- **Definition 3 (Generation of a differential operator).** A differential operator `L`
*generates* `D` if there exist a nonempty open set `U : Opens M`, a natural number `m : ℕ`, and
smooth functions `f₀, …, fₘ ∈ C^∞(U, ℂ)` such that `D|_U = ∑_{i=0}^m fᵢ · (L|_U)^i`. -/
@[expose] def GeneratesOp [IsManifold (𝓡 n) ∞ M] [T2Space M] (L D : DiffOp n M) : Prop :=
  ∃ (U : Opens M) (_ : (U : Set M).Nonempty) (m : ℕ) (f : Fin (m + 1) → SmoothCFun n U),
    restrictDiffOp U D = ∑ i : Fin (m + 1), smulDiffOp (f i) ((restrictDiffOp U L) ^ (i : ℕ))

end LocalityAndRestriction

/-! ### 4. Local Chart Coordinates, Multi-Indices, and Uniqueness -/

section ChartCoordinates

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- The open domain `e.source` of a chart `e` as a `TopologicalSpace.Opens M`. -/
@[expose] def chartOpens (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) : Opens M :=
  ⟨e.source, e.open_source⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] in
@[simp]
theorem mem_chartOpens_iff (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (x : M) :
    x ∈ chartOpens e ↔ x ∈ e.source :=
  Iff.rfl

/-- The `i`-th complexified coordinate function `x^i : U → ℂ` of a smooth chart `e` on
`U = chartOpens e`. -/
@[expose] noncomputable def coordFun
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (i : Fin n) :
    SmoothCFun n (chartOpens e) :=
  (⟨fun x ↦ ((EuclideanSpace.proj i (e x.1) : ℝ) : ℂ), by
    have hchart : ContMDiff (𝓡 n) (𝓡 n) ∞ (e.toDiffeomorphSourceTarget he) :=
      (e.toDiffeomorphSourceTarget he).contMDiff
    have hcoord : ContDiff ℝ ∞
        (fun z : EuclideanSpace ℝ (Fin n) ↦ ((EuclideanSpace.proj i z : ℝ) : ℂ)) :=
      (Complex.ofRealCLM.comp (EuclideanSpace.proj i)).contDiff
    have hcomp := (hcoord.contMDiff.comp contMDiff_subtype_val).comp hchart
    refine hcomp.congr fun x ↦ ?_
    simp [OpenPartialHomeomorph.toDiffeomorphSourceTarget_apply_coe]⟩ :
    SmoothCFun n (chartOpens e))

@[simp, grind =]
theorem coordFun_apply
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (i : Fin n) (x : chartOpens e) :
    coordFun e he i x = ((EuclideanSpace.proj i (e x.1) : ℝ) : ℂ) := rfl

private noncomputable def chartTargetOpens
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) :
    Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨e.target, e.open_target⟩

private noncomputable def chartPullbackSymm
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (f : SmoothCFun n (chartOpens e)) : SmoothCFun n (chartTargetOpens e) :=
  (⟨fun z ↦ f ⟨e.symm z.1, e.map_target z.2⟩, by
    have hcomp := f.contMDiff.comp (e.toDiffeomorphSourceTarget he).symm.contMDiff
    refine hcomp.congr fun z ↦ ?_
    congr 1
    exact Subtype.ext (e.toDiffeomorphSourceTarget_symm_apply_coe he z).symm⟩ :
    SmoothCFun n (chartTargetOpens e))

@[simp]
private theorem chartPullbackSymm_apply
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (f : SmoothCFun n (chartOpens e)) (z : chartTargetOpens e) :
    chartPullbackSymm e he f z = f ⟨e.symm z.1, e.map_target z.2⟩ := rfl

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] in
private theorem extend_contDiffOn_target (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (g : SmoothCFun n (chartTargetOpens e)) :
    ContDiffOn ℝ ∞ (Function.extend Subtype.val g 0) e.target :=
  (ContMDiffMap.contMDiffOn_extend (chartTargetOpens e) g 0).contDiffOn

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] in
private theorem extend_differentiableAt_target
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (g : SmoothCFun n (chartTargetOpens e))
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ e.target) :
    DifferentiableAt ℝ (Function.extend Subtype.val g 0) z :=
  ((extend_contDiffOn_target e g).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)

private theorem contMDiff_coordPartial
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (i : Fin n)
    (f : SmoothCFun n (chartOpens e)) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞
      (fun x : chartOpens e ↦
        fderiv ℝ (Function.extend Subtype.val (chartPullbackSymm e he f) 0) (e x.1)
          (EuclideanSpace.single i 1)) := by
  have hchart : ContMDiff (𝓡 n) (𝓡 n) ∞ (e.toDiffeomorphSourceTarget he) :=
    (e.toDiffeomorphSourceTarget he).contMDiff
  have hfderiv : ContDiffOn ℝ ∞
      (fun w : EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (Function.extend Subtype.val (chartPullbackSymm e he f) 0) w
          (EuclideanSpace.single i 1))
      e.target :=
    ((extend_contDiffOn_target e (chartPullbackSymm e he f)).fderiv_of_isOpen
      e.open_target (by simp)).clm_apply contDiffOn_const
  have hcomp := (hfderiv.contMDiffOn.comp_contMDiff contMDiff_subtype_val fun z ↦ z.2).comp hchart
  refine hcomp.congr fun x ↦ ?_
  simp [OpenPartialHomeomorph.toDiffeomorphSourceTarget_apply_coe]

/-- The `i`-th coordinate partial derivative `∂_{x^i}` on `chartOpens e` as a `ℂ`-derivation of
`C^∞(chartOpens e, ℂ)`. -/
noncomputable def coordPartial
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (i : Fin n) :
    Derivation ℂ (SmoothCFun n (chartOpens e)) (SmoothCFun n (chartOpens e)) :=
  Derivation.mk'
    { toFun := fun f ↦
        (⟨fun x ↦ fderiv ℝ (Function.extend Subtype.val (chartPullbackSymm e he f) 0) (e x.1)
            (EuclideanSpace.single i 1),
          contMDiff_coordPartial e he i f⟩ : SmoothCFun n (chartOpens e))
      map_add' := fun f₁ f₂ ↦ by
        ext x
        have hx_tgt : e x.1 ∈ e.target := e.map_source x.2
        have hg₁ := extend_differentiableAt_target e (chartPullbackSymm e he f₁) hx_tgt
        have hg₂ := extend_differentiableAt_target e (chartPullbackSymm e he f₂) hx_tgt
        have hext : Function.extend Subtype.val (chartPullbackSymm e he (f₁ + f₂)) 0 =ᶠ[
            𝓝 (e x.1)]
            Function.extend Subtype.val (chartPullbackSymm e he f₁) 0 +
              Function.extend Subtype.val (chartPullbackSymm e he f₂) 0 := by
          filter_upwards [e.open_target.mem_nhds hx_tgt] with w hw
          rw [Subtype.val_injective.extend_apply (chartPullbackSymm e he (f₁ + f₂)) 0 ⟨w, hw⟩,
            Pi.add_apply,
            Subtype.val_injective.extend_apply (chartPullbackSymm e he f₁) 0 ⟨w, hw⟩,
            Subtype.val_injective.extend_apply (chartPullbackSymm e he f₂) 0 ⟨w, hw⟩]
          rfl
        change fderiv ℝ (Function.extend Subtype.val (chartPullbackSymm e he (f₁ + f₂)) 0) (e x.1)
            (EuclideanSpace.single i 1) =
          fderiv ℝ (Function.extend Subtype.val (chartPullbackSymm e he f₁) 0) (e x.1)
            (EuclideanSpace.single i 1) +
          fderiv ℝ (Function.extend Subtype.val (chartPullbackSymm e he f₂) 0) (e x.1)
            (EuclideanSpace.single i 1)
        rw [hext.fderiv_eq, fderiv_add hg₁ hg₂, add_apply]
      map_smul' := fun c f ↦ by
        ext x
        have hx_tgt : e x.1 ∈ e.target := e.map_source x.2
        have hg := extend_differentiableAt_target e (chartPullbackSymm e he f) hx_tgt
        have hext : Function.extend Subtype.val (chartPullbackSymm e he (c • f)) 0 =ᶠ[
            𝓝 (e x.1)]
            c • Function.extend Subtype.val (chartPullbackSymm e he f) 0 := by
          filter_upwards [e.open_target.mem_nhds hx_tgt] with w hw
          rw [Subtype.val_injective.extend_apply (chartPullbackSymm e he (c • f)) 0 ⟨w, hw⟩,
            Pi.smul_apply,
            Subtype.val_injective.extend_apply (chartPullbackSymm e he f) 0 ⟨w, hw⟩]
          simp [chartPullbackSymm_apply]
        rw [RingHom.id_apply, ContMDiffMap.complex_smul_apply
          (f := (⟨fun y ↦ fderiv ℝ (Function.extend Subtype.val (chartPullbackSymm e he f) 0)
            (e y.1) (EuclideanSpace.single i 1),
            contMDiff_coordPartial e he i f⟩ : SmoothCFun n (chartOpens e)))]
        change fderiv ℝ (Function.extend Subtype.val (chartPullbackSymm e he (c • f)) 0) (e x.1)
            (EuclideanSpace.single i 1) =
          c * fderiv ℝ (Function.extend Subtype.val (chartPullbackSymm e he f) 0) (e x.1)
            (EuclideanSpace.single i 1)
        rw [hext.fderiv_eq, fderiv_const_smul hg, smul_apply, smul_eq_mul] }
    fun f₁ f₂ ↦ by
      ext x
      have hx_tgt : e x.1 ∈ e.target := e.map_source x.2
      have hg₁ := extend_differentiableAt_target e (chartPullbackSymm e he f₁) hx_tgt
      have hg₂ := extend_differentiableAt_target e (chartPullbackSymm e he f₂) hx_tgt
      have hext : Function.extend Subtype.val (chartPullbackSymm e he (f₁ * f₂)) 0 =ᶠ[
          𝓝 (e x.1)]
          (Function.extend Subtype.val (chartPullbackSymm e he f₁) 0 *
            Function.extend Subtype.val (chartPullbackSymm e he f₂) 0) := by
        filter_upwards [e.open_target.mem_nhds hx_tgt] with w hw
        rw [Subtype.val_injective.extend_apply (chartPullbackSymm e he (f₁ * f₂)) 0 ⟨w, hw⟩,
          Pi.mul_apply,
          Subtype.val_injective.extend_apply (chartPullbackSymm e he f₁) 0 ⟨w, hw⟩,
          Subtype.val_injective.extend_apply (chartPullbackSymm e he f₂) 0 ⟨w, hw⟩]
        rfl
      change fderiv ℝ (Function.extend Subtype.val (chartPullbackSymm e he (f₁ * f₂)) 0) (e x.1)
          (EuclideanSpace.single i 1) =
        f₁ x * fderiv ℝ (Function.extend Subtype.val (chartPullbackSymm e he f₂) 0) (e x.1)
          (EuclideanSpace.single i 1) +
        f₂ x * fderiv ℝ (Function.extend Subtype.val (chartPullbackSymm e he f₁) 0) (e x.1)
          (EuclideanSpace.single i 1)
      rw [hext.fderiv_eq, fderiv_mul hg₁ hg₂]
      simp only [add_apply, smul_apply, smul_eq_mul,
        Subtype.val_injective.extend_apply (chartPullbackSymm e he f₁) 0 ⟨e x.1, hx_tgt⟩,
        Subtype.val_injective.extend_apply (chartPullbackSymm e he f₂) 0 ⟨e x.1, hx_tgt⟩,
        chartPullbackSymm_apply, e.left_inv x.2]

private theorem coordPartial_apply_aux
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (i : Fin n)
    (f : SmoothCFun n (chartOpens e)) (x : chartOpens e) :
    coordPartial e he i f x =
      fderiv ℝ (Function.extend Subtype.val (chartPullbackSymm e he f) 0) (e x.1)
        (EuclideanSpace.single i 1) := rfl

/-- Pointwise evaluation formula for `coordPartial e he i f` in chart coordinates. -/
theorem coordPartial_apply
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (i : Fin n)
    (f : SmoothCFun n (chartOpens e)) (x : chartOpens e) :
    coordPartial e he i f x =
      fderiv ℝ
        (Function.extend Subtype.val
          (fun z : e.target ↦ f ⟨e.symm z.1, e.map_target z.2⟩) 0)
        (e x.1) (EuclideanSpace.single i 1) :=
  coordPartial_apply_aux e he i f x

/-- Duality `∂_{x^i} (x^j) = δ_{ij}` on a chart domain. -/
theorem coordPartial_coordFun
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (i j : Fin n) :
    coordPartial e he i (coordFun e he j) = if j = i then 1 else 0 := by
  ext x
  rw [coordPartial_apply_aux]
  have hx_tgt : e x.1 ∈ e.target := e.map_source x.2
  have hext : Function.extend Subtype.val (chartPullbackSymm e he (coordFun e he j)) 0 =ᶠ[𝓝 (e x.1)]
      fun z : EuclideanSpace ℝ (Fin n) ↦ ((EuclideanSpace.proj j z : ℝ) : ℂ) := by
    filter_upwards [e.open_target.mem_nhds hx_tgt] with z hz
    rw [Subtype.val_injective.extend_apply (chartPullbackSymm e he (coordFun e he j)) 0 ⟨z, hz⟩,
      chartPullbackSymm_apply, coordFun_apply, e.right_inv hz]
  rw [hext.fderiv_eq]
  have hlin : (fun z : EuclideanSpace ℝ (Fin n) ↦ ((EuclideanSpace.proj j z : ℝ) : ℂ)) =
      (Complex.ofRealCLM.comp (EuclideanSpace.proj j)) := rfl
  rw [hlin, ContinuousLinearMap.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, EuclideanSpace.single, eq_comm]
  split_ifs with h <;> simp [h]

/-- Coordinate partial derivatives `∂_{x^i}` and `∂_{x^j}` commute on any chart domain. -/
theorem commute_coordPartial
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (i j : Fin n) :
    Commute (coordPartial e he i).toLinearMap (coordPartial e he j).toLinearMap := by
  ext f x
  simp only [mul_apply_eq_comp, Derivation.coeFn_coe]
  let G : EuclideanSpace ℝ (Fin n) → ℂ :=
    Function.extend Subtype.val (chartPullbackSymm e he f) 0
  have hG_smooth : ContDiffOn ℝ ∞ G e.target :=
    extend_contDiffOn_target e (chartPullbackSymm e he f)
  have hx_tgt : e x.1 ∈ e.target := e.map_source x.2
  have hev_j : Function.extend Subtype.val (chartPullbackSymm e he (coordPartial e he j f)) 0 =ᶠ[
      𝓝 (e x.1)] fun z ↦ fderiv ℝ G z (EuclideanSpace.single j 1) := by
    filter_upwards [e.open_target.mem_nhds hx_tgt] with z hz
    rw [Subtype.val_injective.extend_apply
        (chartPullbackSymm e he (coordPartial e he j f)) 0 ⟨z, hz⟩,
      chartPullbackSymm_apply, coordPartial_apply_aux, e.right_inv hz]
  have hev_i : Function.extend Subtype.val (chartPullbackSymm e he (coordPartial e he i f)) 0 =ᶠ[
      𝓝 (e x.1)] fun z ↦ fderiv ℝ G z (EuclideanSpace.single i 1) := by
    filter_upwards [e.open_target.mem_nhds hx_tgt] with z hz
    rw [Subtype.val_injective.extend_apply
        (chartPullbackSymm e he (coordPartial e he i f)) 0 ⟨z, hz⟩,
      chartPullbackSymm_apply, coordPartial_apply_aux, e.right_inv hz]
  change coordPartial e he i (coordPartial e he j f) x =
    coordPartial e he j (coordPartial e he i f) x
  rw [coordPartial_apply_aux e he i (coordPartial e he j f) x, hev_j.fderiv_eq,
    coordPartial_apply_aux e he j (coordPartial e he i f) x, hev_i.fderiv_eq]
  have hG_at : ContDiffAt ℝ 2 G (e x.1) :=
    (hG_smooth.contDiffAt (e.open_target.mem_nhds hx_tgt)).of_le (by simp)
  have hsym := hG_at.isSymmSndFDerivAt (by simp)
  have h1 : fderiv ℝ (fun z ↦ fderiv ℝ G z (EuclideanSpace.single j 1)) (e x.1)
      (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ G) (e x.1) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    have hd : DifferentiableAt ℝ (fderiv ℝ G) (e x.1) :=
      (hG_at.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  have h2 : fderiv ℝ (fun z ↦ fderiv ℝ G z (EuclideanSpace.single i 1)) (e x.1)
      (EuclideanSpace.single j 1) =
      fderiv ℝ (fderiv ℝ G) (e x.1) (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
    have hd : DifferentiableAt ℝ (fderiv ℝ G) (e x.1) :=
      (hG_at.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h1, h2, hsym.eq]

/-- Coordinate differential operator `∑_{|I| ≤ d} c I • ∂_I` on `chartOpens e` in ordered
coordinates `∂_{x^0}^{I 0} ⋯ ∂_{x^{n-1}}^{I (n-1)}`. -/
noncomputable def coordDiffOp
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (d : ℕ)
    (c : (Fin n → ℕ) → SmoothCFun n (chartOpens e)) :
    DiffOp n (chartOpens e) where
  val := TauCeti.coordinateOperator (coordPartial e he) (commute_coordPartial e he) d c
  property := ⟨d, TauCeti.coordinateOperator_mem_differentialOperators
    (coordPartial e he) (commute_coordPartial e he) d c⟩

@[simp, grind =]
theorem coordDiffOp_apply
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (d : ℕ)
    (c : (Fin n → ℕ) → SmoothCFun n (chartOpens e)) (f : SmoothCFun n (chartOpens e)) :
    (coordDiffOp e he d c).1 f =
      ∑ k ∈ Finset.range (d + 1), ∑ I ∈ piAntidiag univ k,
        (TauCeti.multiIndexDeriv (R := ℂ) (A := SmoothCFun n (chartOpens e))
          (coordPartial e he) (commute_coordPartial e he) I) f * c I := by
  simp [coordDiffOp, TauCeti.coordinateOperator_apply]

/-- **Uniqueness of local coordinate coefficients (`main.tex`, lines 130–131).** A local
coordinate operator `∑_{|I| ≤ d} c I • ∂_I` vanishes on `chartOpens e` if and only if every
coefficient `c I` with `|I| ≤ d` vanishes identically on `chartOpens e`. -/
theorem coordDiffOp_eq_zero_iff
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) {d : ℕ}
    {c : (Fin n → ℕ) → SmoothCFun n (chartOpens e)} :
    coordDiffOp e he d c = 0 ↔ ∀ I : Fin n → ℕ, ∑ j, I j ≤ d → c I = 0 := by
  rw [Subtype.ext_iff]
  exact TauCeti.coordinateOperator_eq_zero_iff (coordPartial e he) (commute_coordPartial e he)
    (coordPartial_coordFun e he) evalCAlgHom
    fun y hy ↦ by
      ext x
      have hx := hy x
      rw [smul_eq_mul, Ideal.mul_top, RingHom.mem_ker, evalCAlgHom_apply] at hx
      exact hx

/-- **Commutator of `∂_{x^i}` with a coordinate differential operator (`main.tex`, line 368).**
Since coordinate partial derivatives commute, `[∂_{x^i}, ∑_{|I| ≤ d} f^I ∂_I] =
∑_{|I| ≤ d} (∂_{x^i} f^I) ∂_I`. -/
theorem comm_coordPartial_coordDiffOp
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (i : Fin n) (d : ℕ)
    (c : (Fin n → ℕ) → SmoothCFun n (chartOpens e)) :
    (coordPartial e he i).toLinearMap ∘ₗ (coordDiffOp e he d c).1 -
      (coordDiffOp e he d c).1 ∘ₗ (coordPartial e he i).toLinearMap =
      (coordDiffOp e he d fun I ↦ coordPartial e he i (c I)).1 := by
  ext f x
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, Derivation.coeFn_coe, coordDiffOp_apply,
    map_sum, Derivation.leibniz, smul_eq_mul, ContMDiffMap.coe_sub, ContMDiffMap.coe_sum,
    ContMDiffMap.coe_add, Finset.sum_apply, Pi.sub_apply, Pi.add_apply]
  simp_rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun I _ ↦ ?_
  have hcomm_I : coordPartial e he i
      ((TauCeti.multiIndexDeriv (R := ℂ) (A := SmoothCFun n (chartOpens e))
        (coordPartial e he) (commute_coordPartial e he) I) f) =
      (TauCeti.multiIndexDeriv (R := ℂ) (A := SmoothCFun n (chartOpens e))
        (coordPartial e he) (commute_coordPartial e he) I)
        (coordPartial e he i f) := by
    have h1 := DFunLike.congr_fun
      (TauCeti.multiIndexDeriv_add (coordPartial e he) (commute_coordPartial e he)
        (Pi.single i 1) I) f
    have h2 := DFunLike.congr_fun
      (TauCeti.multiIndexDeriv_add (coordPartial e he) (commute_coordPartial e he)
        I (Pi.single i 1)) f
    rw [add_comm (Pi.single i 1) I] at h1
    rw [h1, TauCeti.multiIndexDeriv_single, pow_one, mul_apply_eq_comp, mul_apply_eq_comp,
      Derivation.coeFn_coe] at h2
    exact h2
  rw [hcomm_I]
  simp only [ContMDiffMap.coe_mul, Pi.mul_apply]
  ring

end ChartCoordinates

end

end Papers.arxiv_2112_09945
