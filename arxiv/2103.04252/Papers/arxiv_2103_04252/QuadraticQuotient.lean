module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, Chengyuan Wu, "Weighted
   Simplicial Complexes and Weighted Analytic Torsions", arXiv:2103.04252,
   https://arxiv.org/abs/2103.04252. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.PiTensorProduct.OrthogonalProjection
public import PaperLib.LinearAlgebra.SesquilinearForm.PosDef
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Quotient Inner Products and Induced Positive-Semidefinite Forms

Formalization of Section 2 (`Preliminaries`, ``) of Shiquan Ren and Chengyuan Wu,
*Weighted Simplicial Complexes and Weighted Analytic Torsions* (`arXiv:2103.04252v2`), proved
under standard Lean axioms.

Given a real vector space `W` equipped with a symmetric positive-semidefinite bilinear form `B`,
we study its null subspace `nullSubspace B = {v ∈ W | B v v = 0} = ker B`, construct the induced
inner product on `W ⧸ nullSubspace B`, construct for any finite-dimensional `W` and any subspace
`U ≤ W` the canonically inherited symmetric positive-semidefinite form on `W ⧸ U` (verifying its
agreement with orthogonal decompositions `W = W₁ ⊕ N`, `U = U₁ ⊕ (U ∩ N)`, `W₁ = U₁ᗮ ⊕ U₁` and
characterizing when it is strictly positive-definite), and show that form-preserving linear
isomorphisms induce form-preserving quotient linear isomorphisms.

## Main declarations

- `Papers.arxiv_2103_04252.nullSubspace`: the null subspace `ker B` of `B`.
- `Papers.arxiv_2103_04252.WithFormInner`: type copy equipping a real module carrying a
  symmetric positive-definite bilinear form with its induced `InnerProductSpace ℝ` structure.
- `Papers.arxiv_2103_04252.quotientNullForm`,
  `Papers.arxiv_2103_04252.isPosDef_quotientNullForm`,
  `Papers.arxiv_2103_04252.QuotientNullInnerSpace`: inherited inner product on `W ⧸ N`.
- `Papers.arxiv_2103_04252.quotientSubspaceForm`,
  `Papers.arxiv_2103_04252.isPosSemidef_quotientSubspaceForm`,
  `Papers.arxiv_2103_04252.isPosDef_quotientSubspaceForm_iff`,
  `Papers.arxiv_2103_04252.exists_orthogonal_subspace_decomposition`: inherited symmetric
  positive-semidefinite form on `W ⧸ U` and positive-definiteness criterion `N ≤ U`.
- `Papers.arxiv_2103_04252.quotientSubspaceForm_equiv`,
  `Papers.arxiv_2103_04252.quotientSubspaceInnerEquiv`: preservation of quotient forms and
  inner products under form-preserving linear isomorphisms.

## Source correspondence

- `main.tex`, `\section{Preliminaries}` (``,
  lines 184–299):
  - Null subspace identity (lines 190–192): `nullSubspace`, `mem_nullSubspace_iff_self_eq_zero`.
  - `` and `` (lines 195–217): `quotientNullForm`,
    `quotientNullForm_mk`, `isPosDef_quotientNullForm`, `QuotientNullInnerSpace`.
  - `` and ``–`` (lines 221–279):
    `quotientSubspaceForm`, `isPosSemidef_quotientSubspaceForm`,
    `isPosDef_quotientSubspaceForm_iff`, `quotientSubspaceForm_eq_of_decomp`,
    `exists_orthogonal_subspace_decomposition`.
  - `` (lines 283–299): `quotientSubspaceForm_equiv`,
    `quotientSubspaceInnerEquiv`.

## Formalization Notes

None in this section.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_04252

open scoped InnerProductSpace

universe u v

private theorem bilinform_isPosDef_iff {M : Type*} [AddCommGroup M] [Module ℝ M]
    {B : LinearMap.BilinForm ℝ M} :
    B.IsPosDef ↔ B.IsPosSemidef ∧ ∀ x : M, B x x = 0 → x = 0 := by
  rw [LinearMap.isPosDef_iff_isPosSemidef_and_eq_zero, LinearMap.BilinForm.isPosSemidef_iff]

/-! ### 1. Null subspace and `InnerProductSpace` wrapper for positive-definite forms -/

section NullSubspace

variable {W : Type u} [AddCommGroup W] [Module ℝ W]

/-- The null subspace `N = {v ∈ W | ∀ u ∈ W, B v u = 0}` of a bilinear form `B` on `W`. -/
def nullSubspace (B : LinearMap.BilinForm ℝ W) : Submodule ℝ W :=
  LinearMap.ker B

theorem nullSubspace_def (B : LinearMap.BilinForm ℝ W) :
    nullSubspace B = LinearMap.ker B := by
  rw [nullSubspace]

@[simp, grind =]
theorem mem_nullSubspace_iff {B : LinearMap.BilinForm ℝ W} {v : W} :
    v ∈ nullSubspace B ↔ ∀ u : W, B v u = 0 := by
  rw [nullSubspace_def, LinearMap.mem_ker, LinearMap.ext_iff]
  rfl

/-- For a symmetric positive-semidefinite bilinear form `B`, the null subspace `nullSubspace B`
coincides with `{v ∈ W | B v v = 0}` by the Cauchy-Schwarz inequality. -/
theorem mem_nullSubspace_iff_self_eq_zero {B : LinearMap.BilinForm ℝ W} (hB : B.IsPosSemidef)
    (v : W) : v ∈ nullSubspace B ↔ B v v = 0 := by
  rw [nullSubspace_def]
  exact hB.mem_ker_iff_self_eq_zero v

/-- Set-level equality `{v ∈ W | B v v = 0} = {v ∈ W | ∀ u, B v u = 0}` for symmetric
positive-semidefinite `B`. -/
theorem setOf_self_eq_zero_eq_nullSubspace {B : LinearMap.BilinForm ℝ W} (hB : B.IsPosSemidef) :
    {v : W | B v v = 0} = (nullSubspace B : Set W) := by
  ext v
  exact (mem_nullSubspace_iff_self_eq_zero hB v).symm

end NullSubspace

section WithFormInner

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- Type copy of `E` equipped with the `NormedAddCommGroup` and `InnerProductSpace ℝ` structure
induced by a symmetric positive-definite bilinear form `B : LinearMap.BilinForm ℝ E`. -/
def WithFormInner (B : LinearMap.BilinForm ℝ E) (_hB : B.IsPosDef) : Type u :=
  E

/-- Additive group structure on `WithFormInner B hB` inherited from `E`. -/
instance instAddCommGroupWithFormInner (B : LinearMap.BilinForm ℝ E) (hB : B.IsPosDef) :
    AddCommGroup (WithFormInner B hB) :=
  inferInstanceAs (AddCommGroup E)

/-- Real vector space structure on `WithFormInner B hB` inherited from `E`. -/
instance instModuleWithFormInner (B : LinearMap.BilinForm ℝ E) (hB : B.IsPosDef) :
    Module ℝ (WithFormInner B hB) :=
  inferInstanceAs (Module ℝ E)

/-- Finite-dimensionality of `WithFormInner B hB` inherited from `E`. -/
instance instFiniteDimensionalWithFormInner [FiniteDimensional ℝ E]
    (B : LinearMap.BilinForm ℝ E) (hB : B.IsPosDef) :
    FiniteDimensional ℝ (WithFormInner B hB) :=
  inferInstanceAs (FiniteDimensional ℝ E)

/-- Canonical `ℝ`-linear equivalence between `WithFormInner B hB` and the underlying module `E`. -/
def WithFormInner.toLinear (B : LinearMap.BilinForm ℝ E) (hB : B.IsPosDef) :
    WithFormInner B hB ≃ₗ[ℝ] E :=
  LinearEquiv.refl ℝ E

/-- `InnerProductSpace.Core` structure on `WithFormInner B hB` induced by `B`. -/
@[instance_reducible]
def withFormInnerCore (B : LinearMap.BilinForm ℝ E) (hB : B.IsPosDef) :
    InnerProductSpace.Core ℝ (WithFormInner B hB) where
  inner x y := B (WithFormInner.toLinear B hB x) (WithFormInner.toLinear B hB y)
  conj_inner_symm x y := by
    simpa using hB.isSymm.eq (WithFormInner.toLinear B hB y) (WithFormInner.toLinear B hB x)
  re_inner_nonneg x := by
    simpa using hB.isNonneg.nonneg (WithFormInner.toLinear B hB x)
  add_left x y z := by
    simp
  smul_left x y r := by
    simp
  definite x hx :=
    (WithFormInner.toLinear B hB).injective (hB.apply_self_eq_zero_iff.mp hx)

/-- Normed additive group structure on `WithFormInner B hB` induced by `B`. -/
instance instNormedAddCommGroupWithFormInner (B : LinearMap.BilinForm ℝ E) (hB : B.IsPosDef) :
    NormedAddCommGroup (WithFormInner B hB) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (WithFormInner B hB) _ _ _
    (withFormInnerCore B hB)

/-- Real inner product space structure on `WithFormInner B hB` induced by `B`. -/
instance instInnerProductSpaceWithFormInner (B : LinearMap.BilinForm ℝ E) (hB : B.IsPosDef) :
    InnerProductSpace ℝ (WithFormInner B hB) :=
  InnerProductSpace.ofCore (withFormInnerCore B hB).toCore

@[simp, grind =]
theorem inner_withFormInner (B : LinearMap.BilinForm ℝ E) (hB : B.IsPosDef)
    (x y : WithFormInner B hB) :
    ⟪x, y⟫_ℝ = B (WithFormInner.toLinear B hB x) (WithFormInner.toLinear B hB y) := by
  rfl

/-- Squared norm identity on `WithFormInner B hB`. -/
theorem norm_sq_withFormInner (B : LinearMap.BilinForm ℝ E) (hB : B.IsPosDef)
    (x : WithFormInner B hB) :
    ‖x‖ ^ 2 = B (WithFormInner.toLinear B hB x) (WithFormInner.toLinear B hB x) := by
  rw [← real_inner_self_eq_norm_sq, inner_withFormInner]

/-- A linear isomorphism preserving positive-definite bilinear forms induces a linear isometry
equivalence between the associated `WithFormInner` Euclidean spaces. -/
def WithFormInner.linearIsometryEquivOfFormEq {F : Type v} [AddCommGroup F] [Module ℝ F]
    {B₁ : LinearMap.BilinForm ℝ E} (hB₁ : B₁.IsPosDef)
    {B₂ : LinearMap.BilinForm ℝ F} (hB₂ : B₂.IsPosDef)
    (e : E ≃ₗ[ℝ] F) (he : ∀ x y : E, B₂ (e x) (e y) = B₁ x y) :
    WithFormInner B₁ hB₁ ≃ₗᵢ[ℝ] WithFormInner B₂ hB₂ where
  toLinearEquiv :=
    (WithFormInner.toLinear B₁ hB₁).trans (e.trans (WithFormInner.toLinear B₂ hB₂).symm)
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_withFormInner, norm_sq_withFormInner]
    simp [he]

@[simp, grind =]
theorem WithFormInner.toLinear_linearIsometryEquivOfFormEq_apply
    {F : Type v} [AddCommGroup F] [Module ℝ F]
    {B₁ : LinearMap.BilinForm ℝ E} (hB₁ : B₁.IsPosDef)
    {B₂ : LinearMap.BilinForm ℝ F} (hB₂ : B₂.IsPosDef)
    (e : E ≃ₗ[ℝ] F) (he : ∀ x y : E, B₂ (e x) (e y) = B₁ x y)
    (x : WithFormInner B₁ hB₁) :
    WithFormInner.toLinear B₂ hB₂ (WithFormInner.linearIsometryEquivOfFormEq hB₁ hB₂ e he x) =
      e (WithFormInner.toLinear B₁ hB₁ x) := by
  rfl

@[simp, grind =]
theorem WithFormInner.toLinear_linearIsometryEquivOfFormEq_symm_apply
    {F : Type v} [AddCommGroup F] [Module ℝ F]
    {B₁ : LinearMap.BilinForm ℝ E} (hB₁ : B₁.IsPosDef)
    {B₂ : LinearMap.BilinForm ℝ F} (hB₂ : B₂.IsPosDef)
    (e : E ≃ₗ[ℝ] F) (he : ∀ x y : E, B₂ (e x) (e y) = B₁ x y)
    (y : WithFormInner B₂ hB₂) :
    WithFormInner.toLinear B₁ hB₁
      ((WithFormInner.linearIsometryEquivOfFormEq hB₁ hB₂ e he).symm y) =
      e.symm (WithFormInner.toLinear B₂ hB₂ y) := by
  rfl

end WithFormInner

/-! ### 2. Quotient by the null subspace (``) -/

section QuotientNull

variable {W : Type u} [AddCommGroup W] [Module ℝ W]

private def liftBilinForm {U : Submodule ℝ W} (F : LinearMap.BilinForm ℝ W)
    (hL : U ≤ LinearMap.ker F) (hR : ∀ w : W, U ≤ LinearMap.ker (F w)) :
    LinearMap.BilinForm ℝ (W ⧸ U) :=
  U.liftQ
    { toFun := fun w ↦ U.liftQ (F w) (hR w)
      map_add' := fun w₁ w₂ ↦ LinearMap.ext fun z ↦
        Submodule.Quotient.induction_on _ z fun v ↦ by simp
      map_smul' := fun r w ↦ LinearMap.ext fun z ↦
        Submodule.Quotient.induction_on _ z fun v ↦ by simp }
    fun u hu ↦ LinearMap.ext fun z ↦
      Submodule.Quotient.induction_on _ z fun v ↦ by
        have hu0 : F u = 0 := hL hu
        simp [hu0]

private theorem liftBilinForm_mk {U : Submodule ℝ W} (F : LinearMap.BilinForm ℝ W)
    (hL : U ≤ LinearMap.ker F) (hR : ∀ w : W, U ≤ LinearMap.ker (F w)) (v₁ v₂ : W) :
    liftBilinForm F hL hR (Submodule.Quotient.mk v₁) (Submodule.Quotient.mk v₂) = F v₁ v₂ :=
  rfl

/-- The symmetric bilinear form inherited on `W ⧸ nullSubspace B` by
`⟨v₁ + N, v₂ + N⟩ = B v₁ v₂`. -/
def quotientNullForm (B : LinearMap.BilinForm ℝ W) (hB : B.IsPosSemidef) :
    LinearMap.BilinForm ℝ (W ⧸ nullSubspace B) :=
  liftBilinForm B le_rfl fun w u hu ↦ by
    rw [LinearMap.mem_ker, hB.isSymm.eq w u]
    exact mem_nullSubspace_iff.mp hu w

@[simp, grind =]
theorem quotientNullForm_mk (B : LinearMap.BilinForm ℝ W) (hB : B.IsPosSemidef) (v₁ v₂ : W) :
    quotientNullForm B hB (Submodule.Quotient.mk v₁) (Submodule.Quotient.mk v₂) = B v₁ v₂ := by
  rfl

/-- The quotient bilinear form `quotientNullForm B hB` on `W ⧸ nullSubspace B` is symmetric and
strictly positive-definite, hence defines an inner product on `W ⧸ nullSubspace B`. -/
theorem isPosDef_quotientNullForm (B : LinearMap.BilinForm ℝ W) (hB : B.IsPosSemidef) :
    (quotientNullForm B hB).IsPosDef := by
  rw [bilinform_isPosDef_iff]
  refine ⟨⟨⟨fun x y ↦ ?_⟩, ⟨fun x ↦ ?_⟩⟩, fun x hx ↦ ?_⟩
  · obtain ⟨v₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨v₂, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact hB.isSymm.eq v₁ v₂
  · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact hB.isNonneg.nonneg v
  · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [quotientNullForm_mk, ← mem_nullSubspace_iff_self_eq_zero hB] at hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr hx

/-- The quotient space `W ⧸ nullSubspace B` equipped with its inherited `InnerProductSpace ℝ`
structure. -/
abbrev QuotientNullInnerSpace (B : LinearMap.BilinForm ℝ W) (hB : B.IsPosSemidef) : Type u :=
  WithFormInner (quotientNullForm B hB) (isPosDef_quotientNullForm B hB)

end QuotientNull

/-! ### 3. Inherited quadratic form on an arbitrary quotient `W ⧸ U` (``) -/

section QuotientSubspace

variable {W : Type u} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

private theorem sub_subspaceProj_mem_ker_of_mem {B : LinearMap.BilinForm ℝ W}
    (hB : B.IsPosSemidef) {U : Submodule ℝ W} {u : W} (hu : u ∈ U) :
    u - hB.subspaceProj U u ∈ nullSubspace B := by
  rw [mem_nullSubspace_iff_self_eq_zero hB]
  have hmem : u - hB.subspaceProj U u ∈ U := Submodule.sub_mem U hu (hB.subspaceProj_mem U u)
  exact (hB.isSubspaceProj_subspaceProj U).sub_apply_eq_zero u hmem

/-- The symmetric positive-semidefinite bilinear form inherited on `W ⧸ U` from `B` via the
`B`-orthogonal projection onto `U`. -/
def quotientSubspaceForm (B : LinearMap.BilinForm ℝ W) (hB : B.IsPosSemidef)
    (U : Submodule ℝ W) : LinearMap.BilinForm ℝ (W ⧸ U) :=
  let P := hB.subspaceProj U
  let F := B.comp (LinearMap.id - P) (LinearMap.id - P)
  liftBilinForm F
    (fun u hu ↦ LinearMap.ext fun z ↦ by
      have hker := sub_subspaceProj_mem_ker_of_mem hB hu
      exact mem_nullSubspace_iff.mp hker (z - P z))
    (fun w u hu ↦ by
      rw [LinearMap.mem_ker]
      change B (w - P w) (u - P u) = 0
      rw [hB.isSymm.eq]
      exact mem_nullSubspace_iff.mp (sub_subspaceProj_mem_ker_of_mem hB hu) (w - P w))

@[simp]
theorem quotientSubspaceForm_mk (B : LinearMap.BilinForm ℝ W) (hB : B.IsPosSemidef)
    (U : Submodule ℝ W) (v v' : W) :
    quotientSubspaceForm B hB U (Submodule.Quotient.mk v) (Submodule.Quotient.mk v') =
      B (v - hB.subspaceProj U v) (v' - hB.subspaceProj U v') := by
  rfl

/-- If `v = u + v₂ + n` and `v' = u' + v'₂ + n'` with `u, u' ∈ U`, `v₂, v'₂ ∈ B.orthogonal U`,
and `n, n' ∈ nullSubspace B`, then `quotientSubspaceForm B hB U (mk v) (mk v') = B v₂ v'₂`. In
particular, the quotient form agrees with the three-way subspace decomposition formula and is
independent of the chosen complements `U₁` and `W₁`. -/
theorem quotientSubspaceForm_eq_of_decomp {B : LinearMap.BilinForm ℝ W} (hB : B.IsPosSemidef)
    (U : Submodule ℝ W) {v u v₂ n v' u' v'₂ n' : W}
    (hv : v = u + v₂ + n) (hu : u ∈ U) (hv₂ : v₂ ∈ B.orthogonal U) (hn : n ∈ nullSubspace B)
    (hv' : v' = u' + v'₂ + n') (hu' : u' ∈ U) (hv'₂ : v'₂ ∈ B.orthogonal U)
    (hn' : n' ∈ nullSubspace B) :
    quotientSubspaceForm B hB U (Submodule.Quotient.mk v) (Submodule.Quotient.mk v') =
      B v₂ v'₂ := by
  have hdiff : ∀ (x ux x₂ nx : W), x = ux + x₂ + nx → ux ∈ U → x₂ ∈ B.orthogonal U →
      nx ∈ nullSubspace B → (x - hB.subspaceProj U x) - (x₂ + nx) ∈ nullSubspace B := by
    intro x ux x₂ nx hx hux hx₂ hnx
    have heq : (x - hB.subspaceProj U x) - (x₂ + nx) = ux - hB.subspaceProj U x := by
      rw [hx]
      abel
    rw [heq, mem_nullSubspace_iff_self_eq_zero hB]
    have hmem : ux - hB.subspaceProj U x ∈ U := Submodule.sub_mem U hux (hB.subspaceProj_mem U x)
    have horth : ∀ w ∈ U, B (ux - hB.subspaceProj U x) w = 0 := by
      intro w hw
      have h1 : B (x - hB.subspaceProj U x) w = 0 :=
        (hB.isSubspaceProj_subspaceProj U).sub_apply_eq_zero x hw
      have h2' : B x₂ w = 0 := by
        rw [hB.isSymm.eq]
        exact hx₂ w hw
      have h3 : B nx w = 0 := mem_nullSubspace_iff.mp hnx w
      have hsub : ux - hB.subspaceProj U x = (x - hB.subspaceProj U x) - x₂ - nx := by
        rw [hx]; abel
      rw [hsub, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, h1, h2', h3,
        sub_zero, sub_zero]
    exact horth _ hmem
  have hd₁ := hdiff v u v₂ n hv hu hv₂ hn
  have hd₂ := hdiff v' u' v'₂ n' hv' hu' hv'₂ hn'
  rw [quotientSubspaceForm_mk]
  have hstep₁ : B (v - hB.subspaceProj U v) (v' - hB.subspaceProj U v') =
      B (v₂ + n) (v' - hB.subspaceProj U v') := by
    have h0 := mem_nullSubspace_iff.mp hd₁ (v' - hB.subspaceProj U v')
    rw [B.map_sub, LinearMap.sub_apply, sub_eq_zero] at h0
    exact h0
  have hstep₂ : B (v₂ + n) (v' - hB.subspaceProj U v') = B (v₂ + n) (v'₂ + n') := by
    rw [hB.isSymm.eq (v₂ + n), hB.isSymm.eq (v₂ + n)]
    have h0 := mem_nullSubspace_iff.mp hd₂ (v₂ + n)
    rw [B.map_sub, LinearMap.sub_apply, sub_eq_zero] at h0
    exact h0
  rw [hstep₁, hstep₂]
  have hn1 : B n v'₂ = 0 := mem_nullSubspace_iff.mp hn v'₂
  have hn2 : B n n' = 0 := mem_nullSubspace_iff.mp hn n'
  have hn3 : B v₂ n' = 0 := by
    rw [hB.isSymm.eq]
    exact mem_nullSubspace_iff.mp hn' v₂
  simp [hn1, hn2, hn3]

/-- Existence of the three-way subspace decomposition `U = U₁ ⊕ (U ∩ N)`, `W = W₁ ⊕ N` with
`U₁ ≤ W₁` and `(B.restrict W₁).IsPosDef`, such that every `v ∈ W` decomposes with respect
to `W₁` as `v = v₀ + v₂ + n` (`v₀ ∈ U₁`, `v₂ ∈ W₁ ⊓ B.orthogonal U`, `n ∈ N`) and
`quotientSubspaceForm B hB U (mk v) (mk v') = B v₂ v'₂`. -/
theorem exists_orthogonal_subspace_decomposition (B : LinearMap.BilinForm ℝ W)
    (hB : B.IsPosSemidef) (U : Submodule ℝ W) :
    ∃ (U₁ W₁ : Submodule ℝ W),
      U₁ ≤ U ∧ U₁ ≤ W₁ ∧
      Disjoint U₁ (U ⊓ nullSubspace B) ∧ U₁ ⊔ (U ⊓ nullSubspace B) = U ∧
      IsCompl W₁ (nullSubspace B) ∧
      (B.restrict W₁).IsPosDef ∧
      ∀ v v' : W, ∃ v₀ ∈ U₁, ∃ v₂ ∈ W₁ ⊓ B.orthogonal U, ∃ n ∈ nullSubspace B,
        ∃ v'₀ ∈ U₁, ∃ v'₂ ∈ W₁ ⊓ B.orthogonal U, ∃ n' ∈ nullSubspace B,
          v = v₀ + v₂ + n ∧ v' = v'₀ + v'₂ + n' ∧
          quotientSubspaceForm B hB U (Submodule.Quotient.mk v) (Submodule.Quotient.mk v') =
            B v₂ v'₂ := by
  let UN : Submodule ℝ U := (nullSubspace B).comap U.subtype
  obtain ⟨U₁', hU₁'⟩ := Submodule.exists_isCompl UN
  let U₁ : Submodule ℝ W := U₁'.map U.subtype
  have hU₁_le_U : U₁ ≤ U := Submodule.map_subtype_le U U₁'
  have hU₁_disj_N : Disjoint U₁ (nullSubspace B) := by
    rw [Submodule.disjoint_def]
    intro x hxU₁ hxN
    obtain ⟨y, hyU₁', rfl⟩ := Submodule.mem_map.mp hxU₁
    have hyUN : y ∈ UN := hxN
    have hy0 : y = 0 := Submodule.disjoint_def.mp hU₁'.symm.disjoint y hyU₁' hyUN
    simp [hy0]
  have hU₁_disj_UN : Disjoint U₁ (U ⊓ nullSubspace B) :=
    hU₁_disj_N.mono_right inf_le_right
  have hU₁_sup : U₁ ⊔ (U ⊓ nullSubspace B) = U := by
    refine le_antisymm (sup_le hU₁_le_U inf_le_left) fun u hu ↦ ?_
    have htop : (⟨u, hu⟩ : U) ∈ U₁' ⊔ UN := by
      rw [hU₁'.symm.sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp htop
    refine Submodule.mem_sup.mpr ⟨a.1, Submodule.mem_map.mpr ⟨a, ha, rfl⟩, b.1, ⟨b.2, hb⟩, ?_⟩
    exact congrArg Subtype.val hab
  let qN := (nullSubspace B).mkQ
  let U₁q : Submodule ℝ (W ⧸ nullSubspace B) := U₁.map qN
  obtain ⟨Cq, hCq⟩ := Submodule.exists_isCompl U₁q
  obtain ⟨sQ, hsQ⟩ := qN.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (nullSubspace B).mkQ_surjective)
  have hsQ_apply : ∀ c : W ⧸ nullSubspace B, qN (sQ c) = c :=
    fun c ↦ LinearMap.congr_fun hsQ c
  let W₁ : Submodule ℝ W := U₁ ⊔ Cq.map sQ
  have hW₁_compl : IsCompl W₁ (nullSubspace B) := by
    refine IsCompl.of_eq ?_ ?_
    · rw [eq_bot_iff]
      intro x ⟨hxW₁, hxN⟩
      obtain ⟨u₁, hu₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hxW₁
      obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.mp hw₂
      have hq0 : qN (u₁ + sQ c) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hxN
      rw [map_add, hsQ_apply c] at hq0
      have hc0 : c ∈ U₁q ⊓ Cq := by
        refine ⟨?_, hc⟩
        have hqu : qN u₁ = -c := eq_neg_of_add_eq_zero_left hq0
        have hmem : -c ∈ U₁q := hqu ▸ Submodule.mem_map_of_mem hu₁
        exact (Submodule.neg_mem_iff _).mp hmem
      rw [hCq.inf_eq_bot, Submodule.mem_bot] at hc0
      subst hc0
      simp only [map_zero, add_zero] at hxN ⊢
      exact Submodule.disjoint_def.mp hU₁_disj_N u₁ hu₁ hxN
    · rw [eq_top_iff]
      intro x _
      have hqx : qN x ∈ U₁q ⊔ Cq := by
        rw [hCq.sup_eq_top]; trivial
      obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.mp hqx
      obtain ⟨u₁, hu₁, rfl⟩ := Submodule.mem_map.mp ha
      let w := u₁ + sQ c
      have hw : w ∈ W₁ :=
        Submodule.add_mem_sup hu₁ (Submodule.mem_map_of_mem hc)
      have hn : x - w ∈ nullSubspace B := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change qN (x - (u₁ + sQ c)) = 0
        rw [map_sub, map_add, hsQ_apply c, ← hac, sub_self]
      have hsplit : w + (x - w) = x := add_sub_cancel w x
      exact hsplit ▸ Submodule.add_mem_sup hw hn
  have hW₁_pd : (B.restrict W₁).IsPosDef := by
    rw [bilinform_isPosDef_iff]
    refine ⟨hB.restrict W₁, fun ⟨w, hw⟩ hw0 ↦ Subtype.ext ?_⟩
    have hwN : w ∈ nullSubspace B := (mem_nullSubspace_iff_self_eq_zero hB w).mpr hw0
    exact Submodule.disjoint_def.mp hW₁_compl.disjoint w hw hwN
  refine ⟨U₁, W₁, hU₁_le_U, le_sup_left, hU₁_disj_UN, hU₁_sup, hW₁_compl, hW₁_pd, fun v v' ↦ ?_⟩
  have decomp : ∀ x : W, ∃ x₀ ∈ U₁, ∃ x₂ ∈ W₁ ⊓ B.orthogonal U, ∃ nx ∈ nullSubspace B,
      x = x₀ + x₂ + nx := by
    intro x
    let Px := hB.subspaceProj U x
    have hPxU : Px ∈ U := hB.subspaceProj_mem U x
    rw [← hU₁_sup] at hPxU
    obtain ⟨x₀, hx₀, m, hm, hPxeq⟩ := Submodule.mem_sup.mp hPxU
    have hy_top : x - Px ∈ W₁ ⊔ nullSubspace B := by
      rw [hW₁_compl.sup_eq_top]; trivial
    obtain ⟨x₂, hx₂W₁, ny, hny, hyeq⟩ := Submodule.mem_sup.mp hy_top
    have hx₂_orth : x₂ ∈ B.orthogonal U := by
      intro u hu
      have h1 : B (x - Px) u = 0 := (hB.isSubspaceProj_subspaceProj U).sub_apply_eq_zero x hu
      have h2 : B ny u = 0 := mem_nullSubspace_iff.mp hny u
      rw [hB.isSymm.eq u x₂]
      have hx₂eq : x₂ = (x - Px) - ny := eq_sub_of_add_eq hyeq
      rw [hx₂eq, map_sub, LinearMap.sub_apply, h1, h2, sub_zero]
    refine ⟨x₀, hx₀, x₂, ⟨hx₂W₁, hx₂_orth⟩, m + ny, Submodule.add_mem _ hm.2 hny, ?_⟩
    calc
      x = Px + (x - Px) := (add_sub_cancel Px x).symm
      _ = (x₀ + m) + (x₂ + ny) := by rw [hPxeq, hyeq]
      _ = x₀ + x₂ + (m + ny) := by abel
  obtain ⟨v₀, hv₀, v₂, hv₂, n, hn, hv⟩ := decomp v
  obtain ⟨v'₀, hv'₀, v'₂, hv'₂, n', hn', hv'⟩ := decomp v'
  refine ⟨v₀, hv₀, v₂, hv₂, n, hn, v'₀, hv'₀, v'₂, hv'₂, n', hn', hv, hv', ?_⟩
  exact quotientSubspaceForm_eq_of_decomp hB U hv (hU₁_le_U hv₀) hv₂.2 hn
    hv' (hU₁_le_U hv'₀) hv'₂.2 hn'

/-- For any subspace `U ≤ W` of a finite-dimensional real vector space `W` with symmetric
positive-semidefinite form `B`, the quotient space `W ⧸ U` inherits a symmetric
positive-semidefinite form `quotientSubspaceForm B hB U`. -/
theorem isPosSemidef_quotientSubspaceForm (B : LinearMap.BilinForm ℝ W) (hB : B.IsPosSemidef)
    (U : Submodule ℝ W) : (quotientSubspaceForm B hB U).IsPosSemidef := by
  refine ⟨⟨fun x y ↦ ?_⟩, ⟨fun x ↦ ?_⟩⟩
  · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨v', rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact hB.isSymm.eq _ _
  · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact hB.isNonneg.nonneg _

/-- The inherited symmetric positive-semidefinite form `quotientSubspaceForm B hB U` on `W ⧸ U` is
strictly positive-definite (an inner product) if and only if `nullSubspace B ≤ U`. -/
theorem isPosDef_quotientSubspaceForm_iff (B : LinearMap.BilinForm ℝ W) (hB : B.IsPosSemidef)
    (U : Submodule ℝ W) :
    (quotientSubspaceForm B hB U).IsPosDef ↔ nullSubspace B ≤ U := by
  rw [bilinform_isPosDef_iff]
  constructor
  · rintro ⟨_, hzero⟩ n hn
    have hPn_orth : ∀ u ∈ U, B (hB.subspaceProj U n) u = 0 := by
      intro u hu
      rw [← (hB.isSubspaceProj_subspaceProj U).apply_eq n hu]
      exact mem_nullSubspace_iff.mp hn u
    have hPn_ker : hB.subspaceProj U n ∈ nullSubspace B := by
      rw [mem_nullSubspace_iff_self_eq_zero hB]
      exact hPn_orth _ (hB.subspaceProj_mem U n)
    have hsub_ker : n - hB.subspaceProj U n ∈ nullSubspace B :=
      Submodule.sub_mem _ hn hPn_ker
    have hq0 : quotientSubspaceForm B hB U (Submodule.Quotient.mk n) (Submodule.Quotient.mk n) =
        0 := by
      rw [quotientSubspaceForm_mk, ← mem_nullSubspace_iff_self_eq_zero hB]
      exact hsub_ker
    exact (Submodule.Quotient.mk_eq_zero U).mp (hzero _ hq0)
  · intro hNU
    refine ⟨isPosSemidef_quotientSubspaceForm B hB U, fun x hx ↦ ?_⟩
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [quotientSubspaceForm_mk, ← mem_nullSubspace_iff_self_eq_zero hB] at hx
    rw [Submodule.Quotient.mk_eq_zero]
    have hvU : v - hB.subspaceProj U v ∈ U := hNU hx
    have hPvU : hB.subspaceProj U v ∈ U := hB.subspaceProj_mem U v
    simpa using Submodule.add_mem U hvU hPvU

end QuotientSubspace

/-! ### 4. Preservation under form-preserving linear isomorphisms (``) -/

section QuotientIsomorphism

variable {W : Type u} {W' : Type v}
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
  [AddCommGroup W'] [Module ℝ W'] [FiniteDimensional ℝ W']

/-- A linear isomorphism `φ : W ≃ₗ[ℝ] W'` preserving symmetric positive-semidefinite forms `B` and
`B'` and mapping a subspace `U ≤ W` onto `U' ≤ W'` induces a linear isomorphism
`Submodule.Quotient.equiv U U' φ hU : W ⧸ U ≃ₗ[ℝ] W' ⧸ U'` preserving the inherited quotient
forms. -/
theorem quotientSubspaceForm_equiv {B : LinearMap.BilinForm ℝ W} (hB : B.IsPosSemidef)
    {B' : LinearMap.BilinForm ℝ W'} (hB' : B'.IsPosSemidef)
    (φ : W ≃ₗ[ℝ] W') (hφ : ∀ a b : W, B' (φ a) (φ b) = B a b)
    (U : Submodule ℝ W) (U' : Submodule ℝ W') (hU : U.map φ.toLinearMap = U')
    (x y : W ⧸ U) :
    quotientSubspaceForm B' hB' U'
      (Submodule.Quotient.equiv U U' φ hU x) (Submodule.Quotient.equiv U U' φ hU y) =
      quotientSubspaceForm B hB U x y := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  simp only [Submodule.Quotient.equiv_apply, Submodule.mapQ_apply, LinearEquiv.coe_coe,
    quotientSubspaceForm_mk]
  have hdiff : ∀ z : W,
      (φ z - hB'.subspaceProj U' (φ z)) - φ (z - hB.subspaceProj U z) ∈ nullSubspace B' := by
    intro z
    have hmem : (φ z - hB'.subspaceProj U' (φ z)) - φ (z - hB.subspaceProj U z) ∈ U' := by
      have heq : (φ z - hB'.subspaceProj U' (φ z)) - φ (z - hB.subspaceProj U z) =
          φ (hB.subspaceProj U z) - hB'.subspaceProj U' (φ z) := by
        rw [map_sub]
        abel
      rw [heq]
      refine Submodule.sub_mem U' ?_ (hB'.subspaceProj_mem U' (φ z))
      rw [← hU]
      exact Submodule.mem_map_of_mem (hB.subspaceProj_mem U z)
    rw [mem_nullSubspace_iff_self_eq_zero hB']
    have horth : ∀ u' ∈ U',
        B' ((φ z - hB'.subspaceProj U' (φ z)) - φ (z - hB.subspaceProj U z)) u' = 0 := by
      intro u' hu'
      have h1 : B' (φ z - hB'.subspaceProj U' (φ z)) u' = 0 :=
        (hB'.isSubspaceProj_subspaceProj U').sub_apply_eq_zero (φ z) hu'
      rw [← hU] at hu'
      obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hu'
      have h1' : B' (φ z - hB'.subspaceProj U' (φ z)) (φ u) = 0 := by
        simpa only [LinearEquiv.coe_coe] using h1
      have h2 : B' (φ (z - hB.subspaceProj U z)) (φ u) = 0 := by
        rw [hφ]
        exact (hB.isSubspaceProj_subspaceProj U).sub_apply_eq_zero z hu
      change B' ((φ z - hB'.subspaceProj U' (φ z)) - φ (z - hB.subspaceProj U z)) (φ u) = 0
      rw [B'.map_sub, LinearMap.sub_apply, h1', h2, sub_zero]
    exact horth _ hmem
  have hv := hdiff v
  have hw := hdiff w
  have hstep₁ : B' (φ v - hB'.subspaceProj U' (φ v)) (φ w - hB'.subspaceProj U' (φ w)) =
      B' (φ (v - hB.subspaceProj U v)) (φ w - hB'.subspaceProj U' (φ w)) := by
    have h0 := mem_nullSubspace_iff.mp hv (φ w - hB'.subspaceProj U' (φ w))
    rw [B'.map_sub, LinearMap.sub_apply, sub_eq_zero] at h0
    exact h0
  have hstep₂ : B' (φ (v - hB.subspaceProj U v)) (φ w - hB'.subspaceProj U' (φ w)) =
      B' (φ (v - hB.subspaceProj U v)) (φ (w - hB.subspaceProj U w)) := by
    rw [hB'.isSymm.eq (φ (v - hB.subspaceProj U v)),
      hB'.isSymm.eq (φ (v - hB.subspaceProj U v))]
    have h0 := mem_nullSubspace_iff.mp hw (φ (v - hB.subspaceProj U v))
    rw [B'.map_sub, LinearMap.sub_apply, sub_eq_zero] at h0
    exact h0
  rw [hstep₁, hstep₂, hφ]

/-- When `nullSubspace B ≤ U`, a form-preserving linear isomorphism `φ : W ≃ₗ[ℝ] W'` mapping `U`
onto `U'` also implies `nullSubspace B' ≤ U'` and induces a linear isometry equivalence between the
quotient inner product spaces `W ⧸ U` and `W' ⧸ U'`. -/
def quotientSubspaceInnerEquiv {B : LinearMap.BilinForm ℝ W} (hB : B.IsPosSemidef)
    {B' : LinearMap.BilinForm ℝ W'} (hB' : B'.IsPosSemidef)
    (φ : W ≃ₗ[ℝ] W') (hφ : ∀ a b : W, B' (φ a) (φ b) = B a b)
    (U : Submodule ℝ W) (U' : Submodule ℝ W') (hU : U.map φ.toLinearMap = U')
    (hPD : (quotientSubspaceForm B hB U).IsPosDef) :
    have hPD' : (quotientSubspaceForm B' hB' U').IsPosDef := by
      rw [bilinform_isPosDef_iff]
      refine ⟨isPosSemidef_quotientSubspaceForm B' hB' U', fun y hy ↦ ?_⟩
      let e := Submodule.Quotient.equiv U U' φ hU
      have hx : quotientSubspaceForm B hB U (e.symm y) (e.symm y) = 0 := by
        rw [← quotientSubspaceForm_equiv hB hB' φ hφ U U' hU, e.apply_symm_apply, hy]
      have hx0 : e.symm y = 0 := hPD.apply_self_eq_zero_iff.mp hx
      exact ((LinearEquiv.symm_apply_eq e).mp hx0).trans (map_zero e)
    WithFormInner (quotientSubspaceForm B hB U) hPD ≃ₗᵢ[ℝ]
      WithFormInner (quotientSubspaceForm B' hB' U') hPD' :=
  WithFormInner.linearIsometryEquivOfFormEq hPD _
    (Submodule.Quotient.equiv U U' φ hU)
    (quotientSubspaceForm_equiv hB hB' φ hφ U U' hU)

end QuotientIsomorphism

end Papers.arxiv_2103_04252
