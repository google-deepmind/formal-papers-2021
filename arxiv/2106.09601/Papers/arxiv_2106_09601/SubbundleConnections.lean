module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Boffo, P. Schupp, "A gravitational
   action with stringy $Q$ and $R$ fluxes via deformed differential graded Poisson algebras",
   arXiv:2106.09601 (v1), https://arxiv.org/abs/2106.09601, DOI:
   https://doi.org/10.1007/JHEP12(2021)143. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.CourantAlgebroid.Dorfman
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import Papers.arxiv_2106_09601.CoordinateFluxes
public import Papers.arxiv_2106_09601.Defs
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence

import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Subbundle Connections, Flux Decompositions, and Generalized Curvature

This module formalizes Section 4.2 and Section 4.3 of `arXiv:2106.09601v1` (E. Boffo and
P. Schupp) under standard Lean axioms:

1. **Dual short exact sequence and splittings**: global embeddings `tangentSplitting` and
   `cotangentSplitting` into `TauCeti.GeneralizedTangentSection I M`, their Courant isotropy and
   Dorfman involutivity, and the fiberwise dual sequence `0 → TM →^Δ E →^{Δ*} T*M → 0` with
   induced pairings `-2g` and `2G⁻¹`.
2. **Global `H`-twisted tangent connection**: `hTwistedConnection g H` on any finite-dimensional
   pseudo-Riemannian manifold, its smoothness, metric compatibility, lowered torsion `-H`, and
   derivation from the `B`-shifted Dorfman bracket via Koszul's formula.
3. **Contravariant cotangent connection and `R, Q, 𝒴, 𝒳` decomposition**: `cotangentAnchorVec`,
   coordinate derivation of `contravariantConnSymbol`, symmetry/trace/metricity of
   `contravariantChristoffel` and `bivectorMetricShift`, skew-symmetry and zero trace of
   `qTorsionPart` (contrasted with `qTorsionPartPrinted`), the master connection decomposition, and
   the anchor-cyclic identity and total skew-symmetry of `contravariantTorsionCoord`.
4. **Generalized Riemann tensoriality and subbundle Ricci tensors**: first/second-slot
   `C^∞(M)`-linearity and skew-symmetry of `generalizedRiemann`, the exact third-slot
   anchor-commutator defect, tangent specialization, and `contravariantRicciCoord` /
   `contravariantSymRicciCoord`.

## Source correspondence
- `gradedPA_non-geom-fluxes2.tex` (`arXiv:2106.09601v1`):
  Section 4.2,
  Section 4.3, and Section 5.1 (lines 669, 682).

## Formalization Notes
1. In Section 4.3, third-slot `C^∞(M)`-linearity of `Riem(U, V, W)` has the exact
   anchor-commutator defect `(ρ(U)(ρ(V) f) - ρ(V)(ρ(U) f) - ρ(⟦U, V⟧) f) • W`
   (`generalizedRiemann_smul_right_sub`), vanishing under anchor-bracket compatibility.
2. In Section 4.2, `qTorsionPart` (`+1/2 Q^{ki}_j`) satisfies
   `∑_k 𝒳^{ki}_k = 0` and the master decomposition, whereas `qTorsionPartPrinted` (`-1/2 Q^{ki}_j`)
   has trace `-∑_k Q^{ki}_k`; see `README.md#formalization-notes`.
-/

public section
noncomputable section
namespace Papers.arxiv_2106_09601

open Bundle CovariantDerivative FiberBundle Manifold Matrix TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Matrix Topology

/-! ### 1. Dual short exact sequence and splittings `s, r` (Section 4.2, Eqs. (4.11)–(4.13)) -/
section SubbundleSplittings
variable {E Hm M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Hm]
  {I : ModelWithCorners ℝ E Hm} [TopologicalSpace M] [ChartedSpace Hm M]

section SmoothnessOne
variable [IsManifold I 1 M]

/-- Trivial `C^∞(M)`-linear tangent splitting `s : 𝔛(M) →ₗ[C^∞(M)] Γ(𝕋M)`
sending `X` to `(X, 0)`. -/
def tangentSplitting :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ →ₗ[C^∞⟮I, M; ℝ⟯]
      GeneralizedTangentSection I M :=
  LinearMap.inl C^∞⟮I, M; ℝ⟯ _ _

/-- Evaluation formula `s(X) = (X, 0)` for `tangentSplitting`. -/
@[simp] theorem tangentSplitting_apply (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    tangentSplitting X = (X, 0) := by rfl

/-- Trivial `C^∞(M)`-linear cotangent embedding `r : Ω¹(M) →ₗ[C^∞(M)] Γ(𝕋M)`
sending `σ` to `(0, σ)`. -/
def cotangentSplitting :
    SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] GeneralizedTangentSection I M :=
  LinearMap.inr C^∞⟮I, M; ℝ⟯ _ _

/-- Evaluation formula `r(σ) = (0, σ)` for `cotangentSplitting`. -/
@[simp] theorem cotangentSplitting_apply (σ : SmoothForm I M ℝ 1) :
    cotangentSplitting σ = (0, σ) := by rfl

/-- The canonical Courant anchor splits `tangentSplitting`: `ρ(s(X)) = X`. -/
theorem courantAnchor_tangentSplitting (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    courantAnchor (tangentSplitting X) = X := by simp

/-- Isotropy of `tangentSplitting` under the canonical neutral pairing `courantPairing`. -/
theorem courantPairing_tangentSplitting (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    courantPairing (tangentSplitting X) (tangentSplitting Y) = 0 := by ext x; simp

/-- Isotropy of `cotangentSplitting` under the canonical neutral pairing `courantPairing`. -/
theorem courantPairing_cotangentSplitting (σ ζ : SmoothForm I M ℝ 1) :
    courantPairing (cotangentSplitting σ) (cotangentSplitting ζ) = 0 := by
  ext x; rw [courantPairing_apply, cotangentSplitting_apply, cotangentSplitting_apply,
    ContMDiffSection.coe_zero, Pi.zero_apply, (σ.1 x).map_coord_zero 0 (by simp),
    (ζ.1 x).map_coord_zero 0 (by simp), add_zero]; rfl

end SmoothnessOne

section SmoothnessInfty
variable [IsManifold I ∞ M] [FiniteDimensional ℝ E]

/-- Involutivity of `tangentSplitting` under the Dorfman bracket: `⟦s(X), s(Y)⟧ = s([X, Y])`. -/
theorem dorfmanBracket_tangentSplitting (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    dorfmanBracket (tangentSplitting X) (tangentSplitting Y) =
      tangentSplitting ((LieAlgebroid.tangent I M).bracket X Y) := Prod.ext (by simp) (by simp)

/-- Abelian involutivity of `cotangentSplitting` under the Dorfman bracket: `⟦r(σ), r(ζ)⟧ = 0`. -/
theorem dorfmanBracket_cotangentSplitting (σ ζ : SmoothForm I M ℝ 1) :
    dorfmanBracket (cotangentSplitting σ) (cotangentSplitting ζ) = 0 := Prod.ext (by simp) (by simp)

/-- The image of `tangentSplitting` is a Dirac subalgebra for the canonical Courant structure. -/
theorem isDiracSubalgebra_range_tangentSplitting :
    IsDiracSubalgebra (LinearMap.range (tangentSplitting (I := I) (M := M))) := by
  rw [isDiracSubalgebra_iff]
  exact ⟨by rintro _ ⟨X, rfl⟩ _ ⟨Y, rfl⟩; exact courantPairing_tangentSplitting X Y,
    by rintro _ ⟨X, rfl⟩ _ ⟨Y, rfl⟩; exact ⟨_, (dorfmanBracket_tangentSplitting X Y).symm⟩⟩

/-- The image of `cotangentSplitting` is a Dirac subalgebra for the canonical Courant structure. -/
theorem isDiracSubalgebra_range_cotangentSplitting :
    IsDiracSubalgebra (LinearMap.range (cotangentSplitting (I := I) (M := M))) := by
  rw [isDiracSubalgebra_iff]
  exact ⟨by rintro _ ⟨σ, rfl⟩ _ ⟨ζ, rfl⟩; exact courantPairing_cotangentSplitting σ ζ,
    by rintro _ ⟨σ, rfl⟩ _ ⟨ζ, rfl⟩; rw [dorfmanBracket_cotangentSplitting]; exact zero_mem _⟩

end SmoothnessInfty

section FiberDualSequence
variable {d : ℕ}

/-- Fiberwise trivial tangent embedding `s(X) = (X, 0)` on `(Fin d ⊕ Fin d) → ℝ`. -/
def tangentSplittingFiber (d : ℕ) : (Fin d → ℝ) →ₗ[ℝ] (Fin d ⊕ Fin d → ℝ) where
  toFun X := Sum.elim X (0 : Fin d → ℝ)
  map_add' _ _ := by ext (_ | _) <;> simp
  map_smul' _ _ := by ext (_ | _) <;> simp

/-- Evaluation formula `tangentSplittingFiber d X = Sum.elim X 0`. -/
@[simp] theorem tangentSplittingFiber_apply (X : Fin d → ℝ) :
    tangentSplittingFiber d X = Sum.elim X (0 : Fin d → ℝ) := by rfl

/-- Fiberwise trivial cotangent embedding `r(σ) = (0, σ)` on `(Fin d ⊕ Fin d) → ℝ`. -/
def cotangentSplittingFiber (d : ℕ) : (Fin d → ℝ) →ₗ[ℝ] (Fin d ⊕ Fin d → ℝ) where
  toFun σ := Sum.elim (0 : Fin d → ℝ) σ
  map_add' _ _ := by ext (_ | _) <;> simp
  map_smul' _ _ := by ext (_ | _) <;> simp

/-- Evaluation formula `cotangentSplittingFiber d σ = Sum.elim 0 σ`. -/
@[simp] theorem cotangentSplittingFiber_apply (σ : Fin d → ℝ) :
    cotangentSplittingFiber d σ = Sum.elim (0 : Fin d → ℝ) σ := by rfl

/-- Fiberwise deformed anchor `ρ(X, σ) = X + (g - B)⁻¹ σ`. -/
def deformedAnchorFiber (g B : Matrix (Fin d) (Fin d) ℝ) :
    (Fin d ⊕ Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun U := (U ∘ Sum.inl) + (g - B)⁻¹ *ᵥ (U ∘ Sum.inr)
  map_add' U V := by
    change (U ∘ Sum.inl + V ∘ Sum.inl) + (g - B)⁻¹ *ᵥ (U ∘ Sum.inr + V ∘ Sum.inr) = _
    rw [mulVec_add]; abel
  map_smul' c U := by
    change c • (U ∘ Sum.inl) + (g - B)⁻¹ *ᵥ (c • (U ∘ Sum.inr)) = _
    rw [mulVec_smul, RingHom.id_apply, smul_add]

/-- Evaluation formula for `deformedAnchorFiber`. -/
@[simp] theorem deformedAnchorFiber_apply (g B : Matrix (Fin d) (Fin d) ℝ) (U : Fin d ⊕ Fin d → ℝ) :
    deformedAnchorFiber g B U = (U ∘ Sum.inl) + (g - B)⁻¹ *ᵥ (U ∘ Sum.inr) := by rfl

/-- Fiberwise dual cotangent projection `Δ*(X, σ) = σ - (g + B) X`. -/
def dualCotangentProj (g B : Matrix (Fin d) (Fin d) ℝ) :
    (Fin d ⊕ Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun U := (U ∘ Sum.inr) - (g + B) *ᵥ (U ∘ Sum.inl)
  map_add' U V := by
    change (U ∘ Sum.inr + V ∘ Sum.inr) - (g + B) *ᵥ (U ∘ Sum.inl + V ∘ Sum.inl) = _
    rw [mulVec_add]; abel
  map_smul' c U := by
    change c • (U ∘ Sum.inr) - (g + B) *ᵥ (c • (U ∘ Sum.inl)) = _
    rw [mulVec_smul, RingHom.id_apply, smul_sub]

/-- Evaluation formula for `dualCotangentProj`. -/
@[simp] theorem dualCotangentProj_apply (g B : Matrix (Fin d) (Fin d) ℝ) (U : Fin d ⊕ Fin d → ℝ) :
    dualCotangentProj g B U = (U ∘ Sum.inr) - (g + B) *ᵥ (U ∘ Sum.inl) := by rfl

/-- Unnormalized graph inclusion `X ↦ (X, (g - B)ᵀ X)` into `ker Δ*`. -/
def dualTangentGraph (g B : Matrix (Fin d) (Fin d) ℝ) : (Fin d → ℝ) →ₗ[ℝ] (Fin d ⊕ Fin d → ℝ) where
  toFun X := Sum.elim X ((g - B)ᵀ *ᵥ X)
  map_add' _ _ := by ext (_ | _) <;> simp [mulVec_add]
  map_smul' _ _ := by ext (_ | _) <;> simp [mulVec_smul]

/-- Evaluation formula for `dualTangentGraph`. -/
@[simp] theorem dualTangentGraph_apply (g B : Matrix (Fin d) (Fin d) ℝ) (X : Fin d → ℝ) :
    dualTangentGraph g B X = Sum.elim X ((g - B)ᵀ *ᵥ X) := by rfl

/-- Anchor-normalized dual tangent inclusion `Δ(X) = ℰ⁻¹ (X, 0)`. -/
def dualTangentIncl (g B : Matrix (Fin d) (Fin d) ℝ) : (Fin d → ℝ) →ₗ[ℝ] (Fin d ⊕ Fin d → ℝ) :=
  (Matrix.mulVecLin (deformationFrameInv g B)).comp (tangentSplittingFiber d)

/-- Definitional formula `dualTangentIncl g B X = deformationFrameInv g B *ᵥ Sum.elim X 0`. -/
theorem dualTangentIncl_def (g B : Matrix (Fin d) (Fin d) ℝ) (X : Fin d → ℝ) :
    dualTangentIncl g B X = deformationFrameInv g B *ᵥ Sum.elim X (0 : Fin d → ℝ) := by rfl

/-- The deformation frame `ℰ` decomposes any fiber element `U` into `(ρ(U), Δ*(U))`. -/
theorem deformationFrame_mulVec_eq_anchor_dualProj (g B : Matrix (Fin d) (Fin d) ℝ)
    (U : Fin d ⊕ Fin d → ℝ) :
    deformationFrame g B *ᵥ U = Sum.elim (deformedAnchorFiber g B U) (dualCotangentProj g B U) := by
  have hU : U = Sum.elim (U ∘ Sum.inl) (U ∘ Sum.inr) := by ext (_ | _) <;> rfl
  conv_lhs => rw [hU]
  rw [deformationFrame_def, fromBlocks_mulVec, one_mulVec, one_mulVec, neg_mulVec, neg_add_eq_sub,
    ← deformedAnchorFiber_apply, ← dualCotangentProj_apply, ← hU]

/-- Vanishing `Δ*(X, (g - B)ᵀ X) = 0` on `dualTangentGraph` for symmetric `g` and skew `B`. -/
theorem dualCotangentProj_dualTangentGraph {g B : Matrix (Fin d) (Fin d) ℝ}
    (hg : g.IsSymm) (hB : Bᵀ = -B) (X : Fin d → ℝ) :
    dualCotangentProj g B (dualTangentGraph g B X) = 0 := by
  have htr : (g - B)ᵀ = g + B := by rw [transpose_sub, hg.eq, hB, sub_neg_eq_add]
  simp [htr]

/-- Composition identity `Δ* ∘ Δ = 0` for the dual short exact sequence. -/
theorem dualCotangentProj_dualTangentIncl {g B : Matrix (Fin d) (Fin d) ℝ}
    (hg : IsUnit g.det) (hgm : IsUnit (g - B).det) (X : Fin d → ℝ) :
    dualCotangentProj g B (dualTangentIncl g B X) = 0 := by
  have h := congrArg (· ∘ Sum.inr)
    (deformationFrame_mulVec_eq_anchor_dualProj g B (dualTangentIncl g B X))
  rw [dualTangentIncl_def, mulVec_mulVec, deformationFrame_mul_inv hg hgm, one_mulVec] at h
  exact h.symm

/-- Anchor normalization `ρ ∘ Δ = id` for `dualTangentIncl`. -/
theorem deformedAnchorFiber_dualTangentIncl {g B : Matrix (Fin d) (Fin d) ℝ}
    (hg : IsUnit g.det) (hgm : IsUnit (g - B).det) (X : Fin d → ℝ) :
    deformedAnchorFiber g B (dualTangentIncl g B X) = X := by
  have h := congrArg (· ∘ Sum.inl)
    (deformationFrame_mulVec_eq_anchor_dualProj g B (dualTangentIncl g B X))
  rw [dualTangentIncl_def, mulVec_mulVec, deformationFrame_mul_inv hg hgm, one_mulVec] at h
  exact h.symm

/-- Exactness `range Δ = ker Δ*` of the fiberwise dual short exact sequence. -/
theorem range_dualTangentIncl_eq_ker_dualCotangentProj {g B : Matrix (Fin d) (Fin d) ℝ}
    (hg : IsUnit g.det) (hgm : IsUnit (g - B).det) :
    LinearMap.range (dualTangentIncl g B) = LinearMap.ker (dualCotangentProj g B) := by
  ext U; rw [LinearMap.mem_range, LinearMap.mem_ker]
  refine ⟨by rintro ⟨X, rfl⟩; exact dualCotangentProj_dualTangentIncl hg hgm X,
    fun hU ↦ ⟨deformedAnchorFiber g B U, ?_⟩⟩
  calc dualTangentIncl g B (deformedAnchorFiber g B U)
      = deformationFrameInv g B *ᵥ Sum.elim (deformedAnchorFiber g B U)
          (dualCotangentProj g B U) := by rw [hU]; rfl
    _ = deformationFrameInv g B *ᵥ (deformationFrame g B *ᵥ U) := by
          rw [deformationFrame_mulVec_eq_anchor_dualProj]
    _ = U := by rw [mulVec_mulVec, deformationFrameInv_mul_self hg hgm, one_mulVec]

/-- Cotangent splitting identity `Δ* ∘ r = id`. -/
theorem dualCotangentProj_cotangentSplittingFiber (g B : Matrix (Fin d) (Fin d) ℝ) (σ : Fin d → ℝ) :
    dualCotangentProj g B (cotangentSplittingFiber d σ) = σ := by simp

/-- Tangent splitting identity `ρ ∘ s = id`. -/
theorem deformedAnchorFiber_tangentSplittingFiber (g B : Matrix (Fin d) (Fin d) ℝ) (X : Fin d → ℝ) :
    deformedAnchorFiber g B (tangentSplittingFiber d X) = X := by simp

private lemma sum_elim_dotProduct (a₁ b₁ a₂ b₂ : Fin d → ℝ) :
    Sum.elim a₁ b₁ ⬝ᵥ Sum.elim a₂ b₂ = a₁ ⬝ᵥ a₂ + b₁ ⬝ᵥ b₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- Induced deformed pairing on `s(TM)`: `⟨s(X), s(Y)⟩' = -2 g(X, Y)`. -/
theorem deformedPairing_tangentSplittingFiber (g B : Matrix (Fin d) (Fin d) ℝ) (X Y : Fin d → ℝ) :
    tangentSplittingFiber d X ⬝ᵥ (deformedPairingMatrix g B *ᵥ tangentSplittingFiber d Y) =
      -2 * (X ⬝ᵥ (g *ᵥ Y)) := by
  simp only [tangentSplittingFiber_apply, deformedPairingMatrix_def, fromBlocks_mulVec, zero_mulVec,
    add_zero, zero_add, sum_elim_dotProduct, zero_dotProduct, smul_mulVec, dotProduct_smul,
    smul_eq_mul]
  change -2 * (X ⬝ᵥ (g *ᵥ (Sum.elim Y 0 ∘ Sum.inl))) + 2 * 0 = _
  have hL : Sum.elim Y (0 : Fin d → ℝ) ∘ Sum.inl = Y := rfl
  rw [hL, mul_zero, add_zero]

/-- Induced deformed pairing on `r(T*M)`: `⟨r(σ), r(ζ)⟩' = 2 G⁻¹(σ, ζ)`. -/
theorem deformedPairing_cotangentSplittingFiber (g B : Matrix (Fin d) (Fin d) ℝ) (σ ζ : Fin d → ℝ) :
    cotangentSplittingFiber d σ ⬝ᵥ (deformedPairingMatrix g B *ᵥ cotangentSplittingFiber d ζ) =
      2 * (σ ⬝ᵥ (openMetricInv g B *ᵥ ζ)) := by
  simp only [cotangentSplittingFiber_apply, deformedPairingMatrix_def, fromBlocks_mulVec,
    zero_mulVec, add_zero, zero_add, sum_elim_dotProduct, zero_dotProduct, smul_mulVec,
    dotProduct_smul, smul_eq_mul]
  change -2 * 0 + 2 * (σ ⬝ᵥ (openMetricInv g B *ᵥ (Sum.elim 0 ζ ∘ Sum.inr))) = _
  have hR : Sum.elim (0 : Fin d → ℝ) ζ ∘ Sum.inr = ζ := rfl
  rw [hR, mul_zero, zero_add]

end FiberDualSequence
end SubbundleSplittings

/-! ### 2. Global tangent-bundle connection with `H`-torsion (Section 4.2, Eqs. (4.14)–(4.15)) -/
section HTwistedTangentConnection
variable {E Hm M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Hm]
  {I : ModelWithCorners ℝ E Hm} [TopologicalSpace M] [ChartedSpace Hm M] [IsManifold I ∞ M]

/-- Musical flat map `X ↦ g(X, ·)` sending a smooth vector field to a smooth 1-form. -/
def gFlatOneForm (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ →ₗ[C^∞⟮I, M; ℝ⟯]
      SmoothForm I M ℝ 1 where
  toFun X := SmoothForm.degreeOneEquiv.symm
    ⟨fun x ↦ g x (X x), g.contMDiff.clm_bundle_apply X.contMDiff⟩
  map_add' X Y := SmoothForm.degreeOneEquiv.injective (by ext x v; simp)
  map_smul' f X := SmoothForm.degreeOneEquiv.injective
    (by ext x v; simp [SmoothForm.degreeOneEquiv_smul_contMDiffMap])

/-- Pointwise evaluation `(gFlatOneForm g X)_x(v) = g_x(X(x), v)`. -/
@[simp] theorem gFlatOneForm_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v : Fin 1 → TangentSpace I x) :
    (gFlatOneForm g X).1 x v = g x (X x) (v 0) := by simp [gFlatOneForm]

/-- Canonical lift `sCanonicalLift g B X = e^B (X, -g(X)) = (X, -g(X) + ι_X B)` of `s(X)`. -/
def sCanonicalLift (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (B : SmoothForm I M ℝ 2) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ →ₗ[C^∞⟮I, M; ℝ⟯]
      GeneralizedTangentSection I M where
  toFun X := bFieldGauge B (X, -gFlatOneForm g X)
  map_add' _ _ := by
    simp only [map_add, neg_add_rev]; rw [← map_add]; congr 1; ext <;> simp [add_comm]
  map_smul' _ _ := by rw [RingHom.id_apply, ← map_smul]; congr 1; ext <;> simp

/-- Definitional formula `sCanonicalLift g B X = bFieldGauge B (X, -gFlatOneForm g X)`. -/
theorem sCanonicalLift_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (B : SmoothForm I M ℝ 2) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    sCanonicalLift g B X = bFieldGauge B (X, -gFlatOneForm g X) := by rfl

section FiniteDimTangent
variable [FiniteDimensional ℝ E]

private lemma ofSubsingleton_symm_add {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (ψ₁ ψ₂ : V [⋀^Fin 1]→L[ℝ] ℝ) :
    (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ 0).symm (ψ₁ + ψ₂) =
      (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ 0).symm ψ₁ +
        (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ 0).symm ψ₂ := by
  ext w; simp [ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply]

private lemma ofSubsingleton_symm_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (c : ℝ) (ψ : V [⋀^Fin 1]→L[ℝ] ℝ) :
    (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ 0).symm (c • ψ) =
      c • (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ 0).symm ψ := by
  ext w; simp [ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply]

private def threeFormContorsionAux {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [FiniteDimensional ℝ V] [T2Space V]
    (invG : (V →L[ℝ] ℝ) →L[ℝ] V) (η : V [⋀^Fin 3]→L[ℝ] ℝ) : V →L[ℝ] V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun u := LinearMap.toContinuousLinearMap
        { toFun v := -(2⁻¹ : ℝ) • invG ((ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ 0).symm
              ((η.curryLeftTopological v).curryLeftTopological u))
          map_add' v₁ v₂ := by
            have hadd :
                ((η.curryLeftTopological (v₁ + v₂)).curryLeftTopological u) =
                  (η.curryLeftTopological v₁).curryLeftTopological u +
                    (η.curryLeftTopological v₂).curryLeftTopological u := by
              ext w; simp [ContinuousAlternatingMap.curryLeftTopological_apply_apply]
            rw [hadd, ofSubsingleton_symm_add, map_add, smul_add]
          map_smul' c v := by
            have hsm : ((η.curryLeftTopological (c • v)).curryLeftTopological u) =
                c • ((η.curryLeftTopological v).curryLeftTopological u) := by
              ext w; simp [ContinuousAlternatingMap.curryLeftTopological_apply_apply]
            rw [hsm, RingHom.id_apply, ofSubsingleton_symm_smul, map_smul, smul_comm] }
      map_add' u₁ u₂ := by
        ext v
        have hadd : ((η.curryLeftTopological v).curryLeftTopological (u₁ + u₂)) =
            (η.curryLeftTopological v).curryLeftTopological u₁ +
              (η.curryLeftTopological v).curryLeftTopological u₂ := by
          ext w; simp [ContinuousAlternatingMap.curryLeftTopological_apply_apply]
        dsimp
        rw [hadd, ofSubsingleton_symm_add, map_add, smul_add]
        rfl
      map_smul' c u := by
        ext v
        have hsm : ((η.curryLeftTopological v).curryLeftTopological (c • u)) =
            c • ((η.curryLeftTopological v).curryLeftTopological u) := by
          ext w; simp [ContinuousAlternatingMap.curryLeftTopological_apply_apply]
        rw [RingHom.id_apply]
        dsimp
        rw [hsm, ofSubsingleton_symm_smul, map_smul, smul_comm]
        rfl }

/-- Contorsion endomorphism-valued one-form `A_x(u, v) = -1/2 g_x⁻¹(H_x(v, u, ·))`. -/
def hContorsionOneForm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (H : SmoothForm I M ℝ 3) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  threeFormContorsionAux (g x).inverse (H.1 x)

/-- Metric pairing characterization `g_x(hContorsionOneForm g H x u v, w) = -1/2 H_x(v, u, w)`. -/
@[simp] theorem apply_hContorsionOneForm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (H : SmoothForm I M ℝ 3) (x : M) (u v w : TangentSpace I x) :
    g x (hContorsionOneForm g H x u v) w = -(2⁻¹ : ℝ) * H.1 x ![v, u, w] := by
  have hv : Matrix.vecCons v (Matrix.vecCons u fun _ : Fin 1 ↦ w) = ![v, u, w] := by
    ext i; fin_cases i <;> rfl
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  change g x (-(2⁻¹ : ℝ) • (g x).inverse
      ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ 0).symm
        (((H.1 x).curryLeftTopological v).curryLeftTopological u))) w = _
  rw [neg_smul, map_neg, map_smul, neg_apply, smul_apply, (g.isInvertible x).self_apply_inverse]
  simp [ContinuousAlternatingMap.curryLeftTopological_apply_apply, hv, smul_eq_mul]

/-- Global `H`-twisted tangent connection `∇̃_Z X = ∇^{LC}_Z X - 1/2 g⁻¹(H(Z, X, ·))`. -/
def hTwistedConnection (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (H : SmoothForm I M ℝ 3) : CovariantDerivative I E (TangentSpace I : M → Type _) :=
  g.leviCivitaConnection.addOneForm (hContorsionOneForm g H)

/-- Definitional expansion of `hTwistedConnection` via `CovariantDerivative.addOneForm`. -/
theorem hTwistedConnection_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (H : SmoothForm I M ℝ 3) :
    hTwistedConnection g H = g.leviCivitaConnection.addOneForm (hContorsionOneForm g H) := by rfl

/-- Pointwise decomposition `∇̃_v X(x) = ∇^{LC}_v X(x) + hContorsionOneForm g H x (X x) v`. -/
theorem hTwistedConnection_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (H : SmoothForm I M ℝ 3) (X : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    hTwistedConnection g H X x v =
      g.leviCivitaConnection X x v + hContorsionOneForm g H x (X x) v := by rfl

/-- Metric pairing formula `g_x(∇̃_Z X(x), Y(x)) = g_x(∇^{LC}_Z X(x), Y(x)) - 1/2 H_x(Z, X, Y)`. -/
theorem apply_hTwistedConnection (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (H : SmoothForm I M ℝ 3) (Z X Y : Π x : M, TangentSpace I x) (x : M) :
    g x (hTwistedConnection g H X x (Z x)) (Y x) =
      g x (g.leviCivitaConnection X x (Z x)) (Y x) - (2⁻¹ : ℝ) * H.1 x ![Z x, X x, Y x] := by
  rw [hTwistedConnection_apply, map_add, add_apply, apply_hContorsionOneForm]; ring

private lemma contMDiffOn_hContorsionOneForm_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (H : SmoothForm I M ℝ 3) {u : Set M}
    (hu : IsOpen u) {X Z : Π x : M, TangentSpace I x}
    (hX : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun y ↦ TotalSpace.mk' E y (X y)) u)
    (hZ : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun y ↦ TotalSpace.mk' E y (Z y)) u) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun y ↦ TotalSpace.mk' E y (hContorsionOneForm g H y (X y) (Z y))) u := by
  let HR : RoughForm I M ℝ 3 := H.1
  have hH (y : M) : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 3]→L[ℝ] ℝ)) ∞
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin 3]→L[ℝ] ℝ) z (HR z)) y := by
    simpa only [SmoothForm.toContMDiffSection_apply] using H.toContMDiffSection.contMDiff y
  have hint2 (y : M) (hy : y ∈ u) : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) z ((HR.interior Z).interior X z)) y :=
    RoughForm.contMDiffAt_interior ((hX y hy).contMDiffAt (hu.mem_nhds hy))
      (RoughForm.contMDiffAt_interior ((hZ y hy).contMDiffAt (hu.mem_nhds hy)) (hH y))
  let Φ : (y : M) → TangentSpace I y →L[ℝ] ℝ := fun y ↦ -(2⁻¹ : ℝ) •
    (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ 0).symm
      (((HR.interior Z).interior X) y)
  have hΦ : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (Φ y)) u :=
    contMDiffOn_const.smul_section fun y hy ↦
      (contMDiffAt_ofSubsingleton_iff.mp (by simpa using hint2 y hy)).contMDiffWithinAt
  refine (g.contMDiffOn_sharp le_rfl hΦ).congr fun y _ ↦ congrArg (TotalSpace.mk' E y) ?_
  refine (g.eq_sharp_iff y _ (Φ y)).2 fun w ↦ ?_
  have htuple : Matrix.vecCons (Z y) (Matrix.vecCons (X y) fun _ : Fin 1 ↦ w) =
      ![Z y, X y, w] := by ext i; fin_cases i <;> rfl
  rw [apply_hContorsionOneForm]; simp [Φ, HR, RoughForm.interior_apply, htuple]

/-- Smoothness (`C^∞`) of `hTwistedConnection g H`, enabling curvature and Ricci contractions. -/
instance instContMDiffCovariantDerivativeHTwistedConnection
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (H : SmoothForm I M ℝ 3) :
    ContMDiffCovariantDerivative (hTwistedConnection g H) (∞ : ℕ∞ω) where
  contMDiff := by
    have hLC :=
      (g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl).contMDiff
    refine ⟨fun {X} hX ↦ (hLC.contMDiff hX).add_section fun x _ ↦ ?_⟩
    have hX_top : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
        (fun y ↦ TotalSpace.mk' E y (X y)) Set.univ := by simpa using hX
    let s := (chartAt Hm x).source; have hs : IsOpen s := (chartAt Hm x).open_source
    let e := trivializationAt E (TangentSpace I) x
    let b := Module.finBasis ℝ E
    have hdir (j : Fin (Module.finrank ℝ E)) :=
      contMDiffOn_hContorsionOneForm_apply g H hs (hX_top.mono (Set.subset_univ s))
        ((e.contMDiffOn_localFrame_baseSet (n := ∞) b j).mono
          (by rw [TangentBundle.trivializationAt_baseSet]))
    have hhom := contMDiffOn_hom_of_localFrame (I := I) (e := e) (e' := e) b
      (u := s) contMDiffOn_id
      (fun y hy ↦ by rw [TangentBundle.trivializationAt_baseSet, Set.inter_self]; exact hy)
      (A := fun y ↦ hContorsionOneForm g H y (X y)) hdir
    exact (hhom.contMDiffAt (hs.mem_nhds (mem_chart_source Hm x))).contMDiffWithinAt

/-- Metric compatibility of `hTwistedConnection g H` with respect to `g`. -/
theorem isMetricCompatible_hTwistedConnection
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (H : SmoothForm I M ℝ 3) :
    g.IsMetricCompatible (hTwistedConnection g H) := by
  rw [g.isMetricCompatible_def]; intro x Y Z hY hZ v
  have hLC := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq hY hZ v
  have hswap : H.1 x ![v, Z x, Y x] = -H.1 x ![v, Y x, Z x] := by
    have h := (H.1 x).map_swap ![v, Y x, Z x] (i := 1) (j := 2) (by decide)
    rwa [show ![v, Y x, Z x] ∘ Equiv.swap (1 : Fin 3) 2 = ![v, Z x, Y x] by
      ext i; fin_cases i <;> rfl] at h
  rw [hLC, hTwistedConnection_apply, hTwistedConnection_apply, map_add, add_apply, map_add,
    g.apply_comm x (Y x) (hContorsionOneForm g H x (Z x) v), apply_hContorsionOneForm,
    apply_hContorsionOneForm, hswap]
  ring

/-- Lowered torsion tensor of `hTwistedConnection g H`: `g_x(T(u, v), w) = -H_x(u, v, w)`. -/
theorem apply_torsion_hTwistedConnection (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (H : SmoothForm I M ℝ 3) (x : M) (u v w : TangentSpace I x) :
    g x ((hTwistedConnection g H).torsion x u v) w = -H.1 x ![u, v, w] := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hLC_tor : g.leviCivitaConnection.torsion x u v = 0 := by
    rw [g.isLeviCivitaConnection_leviCivitaConnection.torsion]; rfl
  rw [CovariantDerivative.torsion_apply_eq_extend, hTwistedConnection_apply,
    hTwistedConnection_apply, extend_apply_self, extend_apply_self]
  have hdiff : (g.leviCivitaConnection (extend E v) x u + hContorsionOneForm g H x v u) -
      (g.leviCivitaConnection (extend E u) x v + hContorsionOneForm g H x u v) -
      mlieBracket I (extend E u) (extend E v) x =
      g.leviCivitaConnection.torsion x u v + hContorsionOneForm g H x v u -
        hContorsionOneForm g H x u v := by
    rw [CovariantDerivative.torsion_apply_eq_extend, extend_apply_self, extend_apply_self]; abel
  have hswap : H.1 x ![v, u, w] = -H.1 x ![u, v, w] := by
    have h := (H.1 x).map_swap ![u, v, w] (i := 0) (j := 1) (by decide)
    rwa [show ![u, v, w] ∘ Equiv.swap (0 : Fin 3) 1 = ![v, u, w] by
      ext i; fin_cases i <;> rfl] at h
  rw [hdiff, hLC_tor, zero_add, map_sub, sub_apply, apply_hContorsionOneForm,
    apply_hContorsionOneForm, hswap]
  ring

/-- Lowered torsion of `hTwistedConnection g H` evaluated on differentiable vector fields
`Z, X, Y`. -/
theorem apply_torsion_vectorFields_hTwistedConnection
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (H : SmoothForm I M ℝ 3)
    {Z X : Π x : M, TangentSpace I x} {x : M} (hZ : MDiffAt (T% Z) x) (hX : MDiffAt (T% X) x)
    (Y : Π x : M, TangentSpace I x) :
    g x (hTwistedConnection g H X x (Z x) - hTwistedConnection g H Z x (X x) -
      mlieBracket I Z X x) (Y x) = -H.1 x ![Z x, X x, Y x] := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  rw [← (hTwistedConnection g H).torsion_apply hZ hX, apply_torsion_hTwistedConnection]

/-- Expanded Cartan-calculus form of the deformed Dorfman pairing on `s(TM)`. -/
theorem neg_courantPairing_dorfmanBracket_sCanonicalLift
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (B : SmoothForm I M ℝ 2)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    -courantPairing (dorfmanBracket (sCanonicalLift g B X) (sCanonicalLift g B Y))
        (sCanonicalLift g B Z) x =
      (g x (mlieBracket I X Y x) (Z x) + B.1 x ![mlieBracket I X Y x, Z x]) +
        (SmoothForm.lieDeriv X (gFlatOneForm g Y - B.interior Y) -
          (mextDerivₗ I 1 (gFlatOneForm g X - B.interior X)).interior Y).1 x ![Z x] := by
  have hfst (W) : (sCanonicalLift g B W).1 = W := by simp [sCanonicalLift_def]
  have hsnd (W) : (sCanonicalLift g B W).2 = -(gFlatOneForm g W - B.interior W) := by
    simp [sCanonicalLift_def, sub_eq_add_neg, add_comm]
  have hBswap : B.1 x ![Z x, mlieBracket I X Y x] = -B.1 x ![mlieBracket I X Y x, Z x] := by
    simpa using (B.1 x).map_swap ![mlieBracket I X Y x, Z x] Fin.zero_ne_one
  rw [courantPairing_apply, dorfmanBracket_fst, dorfmanBracket_snd, hfst X, hfst Y, hfst Z,
    hsnd X, hsnd Y, hsnd Z, LieAlgebroid.tangent_bracket_apply, map_neg, map_neg,
    SmoothForm.interior_neg]
  simp only [Submodule.coe_sub, Submodule.coe_neg, Pi.sub_apply, Pi.neg_apply,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.neg_apply,
    SmoothForm.interior_apply, gFlatOneForm_apply, Matrix.cons_val_zero]
  rw [g.apply_comm x (Z x) (mlieBracket I X Y x), hBswap]; ring

/-- Global derivation of `hTwistedConnection g (dB)` from the `B`-shifted Dorfman bracket via
Koszul's formula: `-⟨⟦e(X), e(Y)⟧, e(Z)⟩ - 2 g([X, Y], Z) = 2 g(∇̃_Z X, Y)`. -/
theorem dorfmanBracket_sCanonicalLift_eq_two_apply_hTwistedConnection
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (B : SmoothForm I M ℝ 2)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    -courantPairing (dorfmanBracket (sCanonicalLift g B X) (sCanonicalLift g B Y))
        (sCanonicalLift g B Z) x - 2 * g x (mlieBracket I X Y x) (Z x) =
      2 * g x (hTwistedConnection g (mextDerivₗ I 2 B) X x (Z x)) (Y x) := by
  have hXd : MDiffAt (T% (X : Π y : M, TangentSpace I y)) x :=
    X.contMDiff.mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% (Y : Π y : M, TangentSpace I y)) x :=
    Y.contMDiff.mdifferentiableAt (by simp)
  have hZd : MDiffAt (T% (Z : Π y : M, TangentSpace I y)) x :=
    Z.contMDiff.mdifferentiableAt (by simp)
  rw [sCanonicalLift_def, sCanonicalLift_def, sCanonicalLift_def, dorfmanBracket_bFieldGauge,
    courantPairing_bFieldGauge, courantPairing_apply, twistedDorfmanBracket_fst,
    twistedDorfmanBracket_snd, LieAlgebroid.tangent_bracket_apply]
  simp only [SmoothForm.add_toRoughForm, Submodule.coe_sub, Submodule.coe_neg, Pi.add_apply,
    Pi.sub_apply, Pi.neg_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.neg_apply,
    SmoothForm.interior_apply, map_neg, SmoothForm.interior_neg, gFlatOneForm_apply,
    Matrix.cons_val_zero]
  rw [SmoothForm.lieDeriv_apply_one X Z (gFlatOneForm g Y) x, mextDerivₗ_apply,
    SmoothForm.mextDeriv_apply_one hYd hZd]
  simp only [gFlatOneForm_apply, Matrix.cons_val_zero]
  have htuple : Matrix.vecCons (X x) (Matrix.vecCons (Y x) ![Z x]) = ![X x, Y x, Z x] := by
    ext i; fin_cases i <;> rfl
  have hH_cyc : (mextDerivₗ I 2 B).1 x ![X x, Y x, Z x] =
      (mextDerivₗ I 2 B).1 x ![Z x, X x, Y x] := by
    have h1 := ((mextDerivₗ I 2 B).1 x).map_swap ![Z x, X x, Y x] (i := 0) (j := 1) (by decide)
    have h2 := ((mextDerivₗ I 2 B).1 x).map_swap ![X x, Z x, Y x] (i := 1) (j := 2) (by decide)
    rw [show ![Z x, X x, Y x] ∘ Equiv.swap (0 : Fin 3) 1 = ![X x, Z x, Y x] by
      ext i; fin_cases i <;> rfl] at h1
    rw [show ![X x, Z x, Y x] ∘ Equiv.swap (1 : Fin 3) 2 = ![X x, Y x, Z x] by
      ext i; fin_cases i <;> rfl] at h2
    dsimp at h1 h2; linarith
  have hXZ : mlieBracket I X Z x = -mlieBracket I Z X x := by rw [mlieBracket_swap]; rfl
  have hYZ : mlieBracket I Y Z x = -mlieBracket I Z Y x := by rw [mlieBracket_swap]; rfl
  have hkos := g.two_apply_leviCivitaConnection_eq_koszul hZd hXd hYd
  have hcomm2 : (fun y ↦ g y (X y) (Z y)) = fun y ↦ g y (Z y) (X y) :=
    funext fun y ↦ g.apply_comm y (X y) (Z y)
  rw [g.koszul_apply, ← hcomm2] at hkos
  rw [htuple, hH_cyc, apply_hTwistedConnection, hXZ, hYZ, map_neg, map_neg]
  simp only [g.apply_comm x (Z x) (mlieBracket I X Y x),
    g.apply_comm x (Y x) (mlieBracket I Z X x), g.apply_comm x (X x) (mlieBracket I Z Y x)]
  linarith

end FiniteDimTangent
end HTwistedTangentConnection

/-! ### 3. Contravariant cotangent connection and `R, Q, 𝒴, 𝒳` decomposition (Eqs. (4.16)–(4.21)) -/
section ContravariantCotangentConnection
variable {d : ℕ}

/-- Coordinate anchor map `ρ(r(σ))^m = ∑_k σ_k (G⁻¹ + Π)^{km}` sending a covector `σ` to
a vector. -/
def cotangentAnchorVec (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (σ : Fin d → ℝ) : Fin d → ℝ :=
  fun m ↦ ∑ k : Fin d, σ k * (Ginv x + Pi x) k m

/-- Unapplied definitional formula for `cotangentAnchorVec`. -/
theorem cotangentAnchorVec_def (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (σ : Fin d → ℝ) :
    cotangentAnchorVec Ginv Pi x σ = fun m ↦ ∑ k : Fin d, σ k * (Ginv x + Pi x) k m := by rfl

/-- Componentwise evaluation of `cotangentAnchorVec`. -/
@[simp] theorem cotangentAnchorVec_apply
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (σ : Fin d → ℝ) (m : Fin d) :
    cotangentAnchorVec Ginv Pi x σ m = ∑ k : Fin d, σ k * (Ginv x + Pi x) k m := by rfl

/-- Matrix-vector characterization `cotangentAnchorVec Ginv Pi x σ = (Ginv x + Pi x)ᵀ *ᵥ σ`. -/
theorem cotangentAnchorVec_eq_transpose_mulVec
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (σ : Fin d → ℝ) :
    cotangentAnchorVec Ginv Pi x σ = (Ginv x + Pi x)ᵀ *ᵥ σ := by
  ext m; simp [cotangentAnchorVec_apply, mulVec, dotProduct, mul_comm]

/-- Anchor-lowering identity `2 G⁻¹(α, ζ) = 2 g(ρ(r(α)), ρ(r(ζ)))`. -/
theorem two_openMetricInv_pairing_eq_anchor_pairing
    {g B : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hg_symm : (g x).IsSymm) (hB : (B x)ᵀ = -B x)
    (hgp : IsUnit (g x + B x).det) (α ζ : Fin d → ℝ) :
    2 * (α ⬝ᵥ (openMetricInv (g x) (B x) *ᵥ ζ)) =
      2 * (cotangentAnchorVec (fun y ↦ openMetricInv (g y) (B y))
            (fun y ↦ openBivector (g y) (B y)) x α ⬝ᵥ
          (g x *ᵥ cotangentAnchorVec (fun y ↦ openMetricInv (g y) (B y))
            (fun y ↦ openBivector (g y) (B y)) x ζ)) := by
  have htr : (openMetricInv (g x) (B x) + openBivector (g x) (B x))ᵀ = (g x - B x)⁻¹ := by
    rw [← add_inv_eq_openMetricInv_add_openBivector hg_symm hB hgp, transpose_nonsing_inv,
      transpose_add, hg_symm.eq, hB, sub_eq_add_neg]
  have htr_inv : ((g x - B x)⁻¹)ᵀ = (g x + B x)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_sub, hg_symm.eq, hB, sub_neg_eq_add]
  rw [cotangentAnchorVec_eq_transpose_mulVec, cotangentAnchorVec_eq_transpose_mulVec, htr]
  congr 1
  calc α ⬝ᵥ (openMetricInv (g x) (B x) *ᵥ ζ)
      = α ⬝ᵥ ((g x + B x)⁻¹ *ᵥ (g x *ᵥ ((g x - B x)⁻¹ *ᵥ ζ))) := by
          simp only [openMetricInv_def, mul_assoc, mulVec_mulVec]
    _ = (α ᵥ* ((g x - B x)⁻¹)ᵀ) ⬝ᵥ (g x *ᵥ ((g x - B x)⁻¹ *ᵥ ζ)) := by
          rw [dotProduct_mulVec, htr_inv]
    _ = ((g x - B x)⁻¹ *ᵥ α) ⬝ᵥ (g x *ᵥ ((g x - B x)⁻¹ *ᵥ ζ)) := by
          rw [vecMul_transpose]

/-- Duality identity `v ⬝ᵥ ζ = (G v) ⬝ᵥ (G⁻¹ ζ)` rewriting interior evaluation via `G` and
`G⁻¹`. -/
theorem dotProduct_eq_openMetric_dotProduct_openMetricInv {g B : Matrix (Fin d) (Fin d) ℝ}
    (hg_symm : g.IsSymm) (hB : Bᵀ = -B) (hg : IsUnit g.det) (hgp : IsUnit (g + B).det)
    (hgm : IsUnit (g - B).det) (v ζ : Fin d → ℝ) :
    v ⬝ᵥ ζ = (openMetric g B *ᵥ v) ⬝ᵥ (openMetricInv g B *ᵥ ζ) := by
  conv_rhs => rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
    (isSymm_openMetric hg_symm hB).eq, mulVec_mulVec, openMetric_mul_openMetricInv hg hgp hgm,
    one_mulVec, dotProduct_comm]

/-- Smooth coordinate basis 1-form `dx^i` on `EuclideanSpace ℝ (Fin d)`. -/
def coordBasisOneForm (i : Fin d) :
    SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) ℝ 1 :=
  let projMap : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)), EuclideanSpace ℝ (Fin d); ℝ⟯ :=
    ⟨EuclideanSpace.proj (𝕜 := ℝ) i, (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff⟩
  mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 0 (SmoothForm.ofFunction projMap)

/-- Pointwise evaluation `(dx^i)_x(v) = v_i` of `coordBasisOneForm i`. -/
@[simp] theorem coordBasisOneForm_apply (i : Fin d) (x : EuclideanSpace ℝ (Fin d))
    (v : Fin 1 → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
    (coordBasisOneForm i).1 x v =
      EuclideanSpace.proj (𝕜 := ℝ) i (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (v 0)) := by
  let projMap : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)), EuclideanSpace ℝ (Fin d); ℝ⟯ :=
    ⟨EuclideanSpace.proj (𝕜 := ℝ) i, (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff⟩
  have hv : v = ![v 0] := funext fun r ↦ by fin_cases r; rfl
  have hc : coordBasisOneForm i =
      mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 0 (SmoothForm.ofFunction projMap) := rfl
  rw [hv, hc, ← SmoothForm.degreeOneEquiv_apply_apply_vec,
    SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, mvfderiv_eq_fderiv_apply,
    NormedSpace.fromTangentSpace_apply]
  exact congrArg (· (v 0)) (EuclideanSpace.proj (𝕜 := ℝ) i).fderiv

/-- Coordinate basis 1-forms `dx^i` are closed: `d(dx^i) = 0`. -/
@[simp] theorem mextDeriv_coordBasisOneForm (i : Fin d) :
    mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 1 (coordBasisOneForm i) = 0 := by
  rw [coordBasisOneForm]
  exact LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 0) _

/-- Smooth anchored vector field `ρ(r(σ))` on `EuclideanSpace ℝ (Fin d)`. -/
def cotangentAnchorField {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hG : ∀ a b, ContDiff ℝ ∞ (fun y ↦ Ginv y a b))
    (hPi : ∀ a b, ContDiff ℝ ∞ (fun y ↦ Pi y a b))
    (σ : SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) ℝ 1) :
    Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)); EuclideanSpace ℝ (Fin d),
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) → Type _)⟯ where
  toFun x := ∑ m : Fin d,
    cotangentAnchorVec Ginv Pi x (fun k ↦ σ.1 x ![EuclideanSpace.single k 1]) m •
      EuclideanSpace.single m 1
  contMDiff_toFun := by
    refine (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 ?_
    have hcoeff (k : Fin d) : ContDiff ℝ ∞
        (fun x : EuclideanSpace ℝ (Fin d) ↦ σ.1 x ![EuclideanSpace.single k 1]) := by
      let cField : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)); EuclideanSpace ℝ (Fin d),
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) → Type _)⟯ :=
        ⟨fun _ ↦ EuclideanSpace.single k 1,
          (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const⟩
      have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ σ.1 x ![EuclideanSpace.single k 1]) =
          ⇑(SmoothForm.evalVectorField σ cField) := funext fun x ↦ by
        simp [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec]
        rfl
      rw [heq]
      exact contMDiff_iff_contDiff.mp (SmoothForm.evalVectorField σ cField).contMDiff
    exact ContDiff.sum fun m _ ↦ (ContDiff.sum fun k _ ↦
      (hcoeff k).mul (by simpa [Matrix.add_apply] using (hG k m).add (hPi k m))).smul contDiff_const

/-- Coordinate evaluation `(ρ(r(dx^i)))^m(x) = (Ginv x + Pi x) i m`. -/
theorem cotangentAnchorField_coordBasisOneForm_apply
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hG : ∀ a b, ContDiff ℝ ∞ (fun y ↦ Ginv y a b))
    (hPi : ∀ a b, ContDiff ℝ ∞ (fun y ↦ Pi y a b))
    (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) (m : Fin d) :
    EuclideanSpace.proj (𝕜 := ℝ) m (NormedSpace.fromTangentSpace (𝕜 := ℝ) x
        (cotangentAnchorField hG hPi (coordBasisOneForm i) x)) =
      (Ginv x + Pi x) i m := by
  have hval : NormedSpace.fromTangentSpace (𝕜 := ℝ) x
      (cotangentAnchorField hG hPi (coordBasisOneForm i) x) =
      ∑ p : Fin d, cotangentAnchorVec Ginv Pi x
        (fun k ↦ (coordBasisOneForm i).1 x ![EuclideanSpace.single k 1]) p •
          EuclideanSpace.single p 1 := rfl
  rw [hval]
  have hbase (k : Fin d) :
      EuclideanSpace.proj (𝕜 := ℝ) i
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (EuclideanSpace.single k 1)) =
      if i = k then (1 : ℝ) else 0 := by
    change (EuclideanSpace.single (𝕜 := ℝ) k (1 : ℝ)) i = _
    simp [PiLp.single_apply]
  simp [map_sum, map_smul, EuclideanSpace.proj, PiLp.single_apply, hbase]

private lemma mvfderiv_euclidean_eq_sum_coordDeriv {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) f x v =
      ∑ m : Fin d, EuclideanSpace.proj (𝕜 := ℝ) m (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v) *
        coordDeriv m f x := by
  let v₀ : EuclideanSpace ℝ (Fin d) := NormedSpace.fromTangentSpace (𝕜 := ℝ) x v
  have hv : v₀ = ∑ m : Fin d, EuclideanSpace.proj (𝕜 := ℝ) m v₀ • EuclideanSpace.single m 1 := by
    ext m
    change v₀.ofLp m = (∑ m' : Fin d, v₀.ofLp m' • EuclideanSpace.single (𝕜 := ℝ) m' (1 : ℝ)).ofLp m
    simp [Pi.single_apply]
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply]
  change (fderiv ℝ f x) v₀ = ∑ m : Fin d, EuclideanSpace.proj (𝕜 := ℝ) m v₀ * coordDeriv m f x
  conv_lhs => rw [hv]
  rw [map_sum]; exact Finset.sum_congr rfl fun m _ ↦ by rw [map_smul, smul_eq_mul, coordDeriv_def]

/-- Evaluation of the global cotangent connection RHS on coordinate basis 1-forms
`dx^i, dx^l, dx^k`. -/
theorem cotangent_connection_rhs_coordBasis
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hG : ∀ a b, ContDiff ℝ ∞ (fun y ↦ Ginv y a b))
    (hPi : ∀ a b, ContDiff ℝ ∞ (fun y ↦ Pi y a b))
    (x : EuclideanSpace ℝ (Fin d)) (i l k : Fin d) :
    let ρr := cotangentAnchorField hG hPi
    let EMod := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
    ((coordBasisOneForm k).interior
        ((LieAlgebroid.tangent EMod (EuclideanSpace ℝ (Fin d))).bracket
          (ρr (coordBasisOneForm i)) (ρr (coordBasisOneForm l)))).1 x ![] +
      ((SmoothForm.lieDeriv (ρr (coordBasisOneForm i)) (coordBasisOneForm l) -
        (mextDerivₗ EMod 1 (coordBasisOneForm i)).interior (ρr (coordBasisOneForm l))).interior
          (ρr (coordBasisOneForm k))).1 x ![] =
      ∑ m : Fin d, ((Ginv x + Pi x) i m * coordDeriv m (fun y ↦ Ginv y l k + Pi y l k) x -
        (Ginv x + Pi x) l m * coordDeriv m (fun y ↦ Ginv y i k + Pi y i k) x +
        (Ginv x + Pi x) k m * coordDeriv m (fun y ↦ Ginv y i l + Pi y i l) x) := by
  intro ρr EMod
  have hvec0 (u : TangentSpace EMod x) :
      Matrix.vecCons u (![] : Fin 0 → TangentSpace EMod x) = ![u] :=
    funext fun r ↦ by fin_cases r; rfl
  have hbr_eval (a b c : Fin d) :
      EuclideanSpace.proj (𝕜 := ℝ) c (NormedSpace.fromTangentSpace (𝕜 := ℝ) x
        (mlieBracket EMod (ρr (coordBasisOneForm a)) (ρr (coordBasisOneForm b)) x)) =
      mvfderiv EMod (fun y ↦ Ginv y b c + Pi y b c) x (ρr (coordBasisOneForm a) x) -
      mvfderiv EMod (fun y ↦ Ginv y a c + Pi y a c) x (ρr (coordBasisOneForm b) x) := by
    have hd := SmoothForm.mextDeriv_apply_one (φ := coordBasisOneForm c) (x := x)
      ((ρr (coordBasisOneForm a)).contMDiff.mdifferentiableAt (by simp))
      ((ρr (coordBasisOneForm b)).contMDiff.mdifferentiableAt (by simp))
    have hd0 : mextDeriv (coordBasisOneForm c).1 x
        ![ρr (coordBasisOneForm a) x, ρr (coordBasisOneForm b) x] = 0 := by
      rw [← mextDerivₗ_apply, mextDeriv_coordBasisOneForm c]; rfl
    rw [hd0] at hd
    have hfn (p : Fin d) :
        (fun y ↦ (coordBasisOneForm c).1 y ![ρr (coordBasisOneForm p) y]) =
          fun y ↦ Ginv y p c + Pi y p c := funext fun y ↦ by
      rw [coordBasisOneForm_apply, Matrix.cons_val_zero,
        cotangentAnchorField_coordBasisOneForm_apply, Matrix.add_apply]
    rw [hfn b, hfn a, coordBasisOneForm_apply, Matrix.cons_val_zero] at hd
    linarith
  rw [SmoothForm.interior_apply, LieAlgebroid.tangent_bracket_apply, hvec0,
    coordBasisOneForm_apply, Matrix.cons_val_zero, hbr_eval i l k, mextDeriv_coordBasisOneForm i,
    SmoothForm.interior_zero, sub_zero, SmoothForm.interior_apply, hvec0,
    SmoothForm.lieDeriv_apply_one (ρr (coordBasisOneForm i)) (ρr (coordBasisOneForm k))
      (coordBasisOneForm l) x]
  have hfnl : (fun y ↦ (coordBasisOneForm l).1 y ![ρr (coordBasisOneForm k) y]) =
      fun y ↦ Ginv y k l + Pi y k l := funext fun y ↦ by
    rw [coordBasisOneForm_apply, Matrix.cons_val_zero,
      cotangentAnchorField_coordBasisOneForm_apply, Matrix.add_apply]
  rw [hfnl, coordBasisOneForm_apply, Matrix.cons_val_zero, hbr_eval i k l,
    mvfderiv_euclidean_eq_sum_coordDeriv, mvfderiv_euclidean_eq_sum_coordDeriv,
    mvfderiv_euclidean_eq_sum_coordDeriv, mvfderiv_euclidean_eq_sum_coordDeriv]
  dsimp only [ρr]
  simp only [cotangentAnchorField_coordBasisOneForm_apply, Matrix.add_apply]
  simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Coordinate derivation of `contravariantConnSymbol` from the global cotangent pairing
formula. -/
theorem contravariantConnSymbol_eq_coord_rhs
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hG : ∀ a b, ContDiff ℝ ∞ (fun y ↦ Ginv y a b))
    (hPi : ∀ a b, ContDiff ℝ ∞ (fun y ↦ Pi y a b))
    (x : EuclideanSpace ℝ (Fin d)) (k i j : Fin d) :
    let ρr := cotangentAnchorField hG hPi
    let EMod := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
    contravariantConnSymbol Ginv Pi x k i j =
      (2⁻¹ : ℝ) * ∑ l : Fin d, (Ginv x)⁻¹ j l *
        (((coordBasisOneForm k).interior
            ((LieAlgebroid.tangent EMod (EuclideanSpace ℝ (Fin d))).bracket
              (ρr (coordBasisOneForm i)) (ρr (coordBasisOneForm l)))).1 x ![] +
          ((SmoothForm.lieDeriv (ρr (coordBasisOneForm i)) (coordBasisOneForm l) -
            (mextDerivₗ EMod 1 (coordBasisOneForm i)).interior
              (ρr (coordBasisOneForm l))).interior
            (ρr (coordBasisOneForm k))).1 x ![]) := by
  intro ρr EMod; rw [contravariantConnSymbol_def]; congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [cotangent_connection_rhs_coordBasis hG hPi x i l k]; simp only [Matrix.add_apply]

private lemma inv_apply_comm {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (a b : Fin d) :
    A⁻¹ a b = A⁻¹ b a :=
  congr_fun (congr_fun (by rw [transpose_nonsing_inv, hA.eq] : (A⁻¹)ᵀ = A⁻¹) b) a

private lemma sum_inv_mul_eq_ite {A : Matrix (Fin d) (Fin d) ℝ} (hdet : IsUnit A.det)
    (a b : Fin d) : (∑ p : Fin d, A⁻¹ a p * A p b) = if a = b then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using
    congr_fun (congr_fun (nonsing_inv_mul A hdet) a) b

private lemma sum_mul_inv_eq_ite {A : Matrix (Fin d) (Fin d) ℝ} (hdet : IsUnit A.det)
    (a b : Fin d) : (∑ p : Fin d, A a p * A⁻¹ p b) = if a = b then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using
    congr_fun (congr_fun (mul_nonsing_inv A hdet) a) b

private lemma sum_inv_mul_right {A : Matrix (Fin d) (Fin d) ℝ} (hdet : IsUnit A.det)
    (b : Fin d) (f : Fin d → ℝ) :
    (∑ p : Fin d, (∑ m : Fin d, A⁻¹ m p * f m) * A p b) = f b := by
  simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
  have h (m : Fin d) : (∑ p, A⁻¹ m p * (f m * A p b)) = (∑ p, A⁻¹ m p * A p b) * f m := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [h, sum_inv_mul_eq_ite hdet]; simp

private lemma sum_inv_mul_left {A : Matrix (Fin d) (Fin d) ℝ} (hdet : IsUnit A.det)
    (j : Fin d) (f : Fin d → ℝ) :
    (∑ l : Fin d, A⁻¹ j l * ∑ m : Fin d, A l m * f m) = f j := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  have h (m : Fin d) : (∑ l, A⁻¹ j l * (A l m * f m)) = (∑ l, A⁻¹ j l * A l m) * f m := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [h, sum_inv_mul_eq_ite hdet]; simp

private lemma sum_mul_inv_left {A : Matrix (Fin d) (Fin d) ℝ} (hdet : IsUnit A.det)
    (k : Fin d) (f : Fin d → ℝ) :
    (∑ p : Fin d, A k p * ∑ l : Fin d, A⁻¹ p l * f l) = f k := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  have h (l : Fin d) : (∑ p, A k p * (A⁻¹ p l * f l)) = (∑ p, A k p * A⁻¹ p l) * f l := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [h, sum_mul_inv_eq_ite hdet]; simp

/-- Symmetry `Γ_G^{ki}_j = Γ_G^{ik}_j` of `contravariantChristoffel` for symmetric `Ginv`. -/
theorem contravariantChristoffel_symm {Ginv : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hG : ∀ y, (Ginv y).IsSymm) (x : EuclideanSpace ℝ (Fin d)) (k i j : Fin d) :
    contravariantChristoffel Ginv x k i j = contravariantChristoffel Ginv x i k j := by
  have h1 (a b : Fin d) : (fun y ↦ Ginv y a b) = fun y ↦ Ginv y b a :=
    funext fun y ↦ ((hG y).apply a b).symm
  rw [contravariantChristoffel_def, contravariantChristoffel_def]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ congrArg _ (Finset.sum_congr rfl fun _ _ ↦ ?_)
  rw [h1 l k, h1 l i, h1 k i]; ring

/-- Symmetry `𝒴^{ki}_j = 𝒴^{ik}_j` of `bivectorMetricShift` for symmetric `Ginv`. -/
theorem bivectorMetricShift_symm {Ginv : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hG : ∀ y, (Ginv y).IsSymm) (x : EuclideanSpace ℝ (Fin d)) (k i j : Fin d) :
    bivectorMetricShift Ginv Pi x k i j = bivectorMetricShift Ginv Pi x i k j := by
  have h1 (a b : Fin d) : (fun y ↦ Ginv y a b) = fun y ↦ Ginv y b a :=
    funext fun y ↦ ((hG y).apply a b).symm
  rw [bivectorMetricShift_def, bivectorMetricShift_def]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ congrArg _ (Finset.sum_congr rfl fun _ _ ↦ ?_)
  rw [h1 l k, h1 l i, h1 k i]; ring

/-- Symmetry `S^{ki}_j = S^{ik}_j` of `contravariantSymConn` for symmetric `Ginv`. -/
theorem contravariantSymConn_symm {Ginv : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hG : ∀ y, (Ginv y).IsSymm) (x : EuclideanSpace ℝ (Fin d)) (k i j : Fin d) :
    contravariantSymConn Ginv Pi x k i j = contravariantSymConn Ginv Pi x i k j := by
  rw [contravariantSymConn_def, contravariantSymConn_def, contravariantChristoffel_symm hG,
    bivectorMetricShift_symm Pi hG]

/-- Trace identity `∑_k 𝒴^{ki}_k = 1/2 ∑_{l,m} G_{lm} ∑_p Π^{ip} ∂_p G^{lm}`. -/
theorem sum_bivectorMetricShift_trace {Ginv : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hGx : (Ginv x).IsSymm) (i : Fin d) :
    ∑ k : Fin d, bivectorMetricShift Ginv Pi x k i k =
      (2⁻¹ : ℝ) * ∑ l : Fin d, ∑ m : Fin d, (Ginv x)⁻¹ l m *
        ∑ p : Fin d, Pi x i p * coordDeriv p (fun y ↦ Ginv y l m) x := by
  simp only [bivectorMetricShift_def, ← Finset.mul_sum]; congr 1
  simp_rw [Finset.mul_sum, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hcancel :
      (∑ k, ∑ l, ∑ m, (Ginv x)⁻¹ k l * (Pi x k m * coordDeriv m (fun y ↦ Ginv y i l) x)) =
      ∑ k, ∑ l, ∑ m, (Ginv x)⁻¹ k l * (Pi x l m * coordDeriv m (fun y ↦ Ginv y i k) x) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by rw [inv_apply_comm hGx k l]
  have hmid :
      (∑ k, ∑ l, ∑ m, (Ginv x)⁻¹ k l * (Pi x i m * coordDeriv m (fun y ↦ Ginv y l k) x)) =
      ∑ l, ∑ k, ∑ p, (Ginv x)⁻¹ l k * (Pi x i p * coordDeriv p (fun y ↦ Ginv y l k) x) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by rw [inv_apply_comm hGx k l]
  rw [hcancel, hmid]; ring

/-- Prominent-anchor formula for `contravariantSymConn = Γ_G + 𝒴`. -/
theorem contravariantSymConn_eq_anchor {Ginv : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hGx : (Ginv x).IsSymm) (k i j : Fin d) :
    contravariantSymConn Ginv Pi x k i j =
      (2⁻¹ : ℝ) * ∑ m : Fin d, (Ginv x)⁻¹ m j * ∑ l : Fin d,
        ((Ginv x + Pi x) k l * coordDeriv l (fun y ↦ Ginv y i m) x +
          (Ginv x + Pi x) i l * coordDeriv l (fun y ↦ Ginv y m k) x -
          (Ginv x + Pi x) m l * coordDeriv l (fun y ↦ Ginv y i k) x) := by
  rw [contravariantSymConn_def, contravariantChristoffel_def, bivectorMetricShift_def, ← mul_add,
    ← Finset.sum_add_distrib]; congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← mul_add, inv_apply_comm hGx j m, ← Finset.sum_add_distrib]; congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp only [Matrix.add_apply]; ring

/-- Metric compatibility of `contravariantSymConn = Γ_G + 𝒴` with respect to `G⁻¹`
along `G⁻¹ + Π`. -/
theorem contravariantSymConn_metric_compat
    {Ginv : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hG : ∀ y, (Ginv y).IsSymm) (hdet : IsUnit (Ginv x).det)
    (k i j : Fin d) :
    ∑ m : Fin d, (Ginv x + Pi x) k m * coordDeriv m (fun y ↦ Ginv y i j) x =
      ∑ p : Fin d, (contravariantSymConn Ginv Pi x k i p * Ginv x p j +
        contravariantSymConn Ginv Pi x k j p * Ginv x i p) := by
  have hterm (a b : Fin d) : ∑ p : Fin d, contravariantSymConn Ginv Pi x k a p * Ginv x p b =
      (2⁻¹ : ℝ) * ∑ l : Fin d, ((Ginv x + Pi x) k l * coordDeriv l (fun y ↦ Ginv y a b) x +
        (Ginv x + Pi x) a l * coordDeriv l (fun y ↦ Ginv y b k) x -
        (Ginv x + Pi x) b l * coordDeriv l (fun y ↦ Ginv y a k) x) := by
    have hrew (p : Fin d) : contravariantSymConn Ginv Pi x k a p * Ginv x p b =
        (2⁻¹ : ℝ) * ((∑ m : Fin d, (Ginv x)⁻¹ m p * ∑ l : Fin d,
          ((Ginv x + Pi x) k l * coordDeriv l (fun y ↦ Ginv y a m) x +
            (Ginv x + Pi x) a l * coordDeriv l (fun y ↦ Ginv y m k) x -
            (Ginv x + Pi x) m l * coordDeriv l (fun y ↦ Ginv y a k) x)) * Ginv x p b) := by
      rw [contravariantSymConn_eq_anchor Pi (hG x), mul_assoc]
    simp_rw [hrew, ← Finset.mul_sum]; rw [sum_inv_mul_right hdet b]
  have hsym_fn : (fun y ↦ Ginv y j i) = fun y ↦ Ginv y i j :=
    funext fun y ↦ ((hG y).apply j i).symm
  have hxp (p : Fin d) : Ginv x i p = Ginv x p i := ((hG x).apply i p).symm
  simp_rw [hxp, Finset.sum_add_distrib, hterm i j, hterm j i, ← mul_add, ← Finset.sum_add_distrib,
    hsym_fn]
  have h2 (l : Fin d) :
      ((Ginv x + Pi x) k l * coordDeriv l (fun y ↦ Ginv y i j) x +
        (Ginv x + Pi x) i l * coordDeriv l (fun y ↦ Ginv y j k) x -
        (Ginv x + Pi x) j l * coordDeriv l (fun y ↦ Ginv y i k) x) +
      ((Ginv x + Pi x) k l * coordDeriv l (fun y ↦ Ginv y i j) x +
        (Ginv x + Pi x) j l * coordDeriv l (fun y ↦ Ginv y i k) x -
        (Ginv x + Pi x) i l * coordDeriv l (fun y ↦ Ginv y j k) x) =
      2 * ((Ginv x + Pi x) k l * coordDeriv l (fun y ↦ Ginv y i j) x) := by ring
  simp_rw [h2, ← Finset.mul_sum]; ring

private lemma qFluxCoord_swap {Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hPi : ∀ y, (Pi y)ᵀ = -Pi y) (x : EuclideanSpace ℝ (Fin d)) (i j k : Fin d) :
    qFluxCoord Pi x j i k = -qFluxCoord Pi x i j k := by
  have hfn : (fun y ↦ Pi y j i) = fun y ↦ -Pi y i j := funext fun y ↦ by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hPi y) i) j
  rw [qFluxCoord_def, qFluxCoord_def, hfn, coordDeriv_neg]

private lemma rFluxCoord_swap_first_two {Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hPi : ∀ y, (Pi y)ᵀ = -Pi y) (x : EuclideanSpace ℝ (Fin d)) (i j k : Fin d) :
    rFluxCoord Pi x j i k = -rFluxCoord Pi x i j k := by
  rw [rFluxCoord_def, rFluxCoord_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [← qFluxCoord_def]
  rw [qFluxCoord_swap hPi x k i l, qFluxCoord_swap hPi x j k l, qFluxCoord_swap hPi x i j l]; ring

/-- Skew-symmetry `𝒳^{ki}_j = -𝒳^{ik}_j` of `qTorsionPart` for skew-symmetric `Pi`. -/
theorem qTorsionPart_skew (Ginv : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hPi : ∀ y, (Pi y)ᵀ = -Pi y) (x : EuclideanSpace ℝ (Fin d)) (k i j : Fin d) :
    qTorsionPart Ginv Pi x k i j = -qTorsionPart Ginv Pi x i k j := by
  rw [qTorsionPart_def, qTorsionPart_def, qFluxCoord_swap hPi x k i j]
  have hsum : (∑ l, (Ginv x)⁻¹ j l * ∑ m, (Ginv x k m * qFluxCoord Pi x i l m -
      Ginv x i m * qFluxCoord Pi x k l m)) =
    -∑ l, (Ginv x)⁻¹ j l * ∑ m, (Ginv x i m * qFluxCoord Pi x k l m -
      Ginv x k m * qFluxCoord Pi x i l m) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← mul_neg, ← Finset.sum_neg_distrib]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

/-- Zero trace `∑_k 𝒳^{ki}_k = 0` of the repaired `Q`-torsion tensor `qTorsionPart`. -/
theorem sum_qTorsionPart_trace_eq_zero
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hGx : (Ginv x).IsSymm) (hdet : IsUnit (Ginv x).det)
    (hPi : ∀ y, (Pi y)ᵀ = -Pi y) (i : Fin d) :
    ∑ k : Fin d, qTorsionPart Ginv Pi x k i k = 0 := by
  have hskew_sum (m : Fin d) : (∑ k, ∑ l, (Ginv x)⁻¹ k l * qFluxCoord Pi x k l m) = 0 := by
    have hswap : (∑ k, ∑ l, (Ginv x)⁻¹ k l * qFluxCoord Pi x k l m) =
        -∑ k, ∑ l, (Ginv x)⁻¹ k l * qFluxCoord Pi x k l m := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [inv_apply_comm hGx l k, qFluxCoord_swap hPi x k l m, mul_neg]
    linarith
  have hfac (k : Fin d) : qTorsionPart Ginv Pi x k i k = (2⁻¹ : ℝ) * (qFluxCoord Pi x k i k +
      ∑ l, (Ginv x)⁻¹ k l * ∑ m, (Ginv x k m * qFluxCoord Pi x i l m -
        Ginv x i m * qFluxCoord Pi x k l m)) := by rw [qTorsionPart_def, ← mul_add]
  simp_rw [hfac, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.mul_sum, mul_sub,
    Finset.sum_sub_distrib]
  have hA : (∑ k, ∑ l, ∑ m, (Ginv x)⁻¹ k l * (Ginv x k m * qFluxCoord Pi x i l m)) =
      -∑ k, qFluxCoord Pi x k i k := by
    have h1 : (∑ k, ∑ l, ∑ m, (Ginv x)⁻¹ k l * (Ginv x k m * qFluxCoord Pi x i l m)) =
        ∑ m, (∑ k, (∑ l, (Ginv x)⁻¹ l k * qFluxCoord Pi x i l m) * Ginv x k m) := by
      conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ by rw [inv_apply_comm hGx k l]; ring
    rw [h1]; simp_rw [sum_inv_mul_right hdet]; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ qFluxCoord_swap hPi x k i k
  have hB : (∑ k, ∑ l, ∑ m, (Ginv x)⁻¹ k l * (Ginv x i m * qFluxCoord Pi x k l m)) = 0 := by
    have h1 : (∑ k, ∑ l, ∑ m, (Ginv x)⁻¹ k l * (Ginv x i m * qFluxCoord Pi x k l m)) =
        ∑ m, Ginv x i m * ∑ k, ∑ l, (Ginv x)⁻¹ k l * qFluxCoord Pi x k l m := by
      conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1]; simp [hskew_sum]
  rw [hA, hB]; ring

/-- Non-vanishing trace formula `∑_k (𝒳_printed)^{ki}_k = -∑_k Q^{ki}_k` for
`qTorsionPartPrinted`. -/
theorem sum_qTorsionPartPrinted_trace
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hGx : (Ginv x).IsSymm) (hdet : IsUnit (Ginv x).det)
    (hPi : ∀ y, (Pi y)ᵀ = -Pi y) (i : Fin d) :
    ∑ k : Fin d, qTorsionPartPrinted Ginv Pi x k i k = -∑ k : Fin d, qFluxCoord Pi x k i k := by
  have hdiff (k : Fin d) : qTorsionPartPrinted Ginv Pi x k i k =
      qTorsionPart Ginv Pi x k i k - qFluxCoord Pi x k i k := by
    rw [qTorsionPartPrinted_def, qTorsionPart_def]; ring
  simp_rw [hdiff, Finset.sum_sub_distrib, sum_qTorsionPart_trace_eq_zero hGx hdet hPi i, zero_sub]

/-- Master contravariant connection decomposition into `Γ_G + 𝒴 + 1/2 G⁻¹ R + 𝒳`. -/
theorem contravariantConnSymbol_eq_flux_decomp
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hPi : ∀ y, (Pi y)ᵀ = -Pi y) (hdet : IsUnit (Ginv x).det)
    (hG_diff : ∀ a b, DifferentiableAt ℝ (fun y ↦ Ginv y a b) x)
    (hPi_diff : ∀ a b, DifferentiableAt ℝ (fun y ↦ Pi y a b) x) (k i j : Fin d) :
    contravariantConnSymbol Ginv Pi x k i j =
      contravariantChristoffel Ginv x k i j + bivectorMetricShift Ginv Pi x k i j +
        (2⁻¹ : ℝ) * ∑ l : Fin d, (Ginv x)⁻¹ j l * rFluxCoord Pi x k i l +
        qTorsionPart Ginv Pi x k i j := by
  have hd_add (m a b : Fin d) : coordDeriv m (fun y ↦ Ginv y a b + Pi y a b) x =
      coordDeriv m (fun y ↦ Ginv y a b) x + coordDeriv m (fun y ↦ Pi y a b) x :=
    coordDeriv_add m (hG_diff a b) (hPi_diff a b)
  have hmid_Q : (2⁻¹ : ℝ) * qFluxCoord Pi x k i j =
      (2⁻¹ : ℝ) * ∑ l : Fin d, (Ginv x)⁻¹ j l *
        ∑ m : Fin d, (-Ginv x l m * coordDeriv m (fun y ↦ Pi y i k) x) := by
    have hrw (l : Fin d) : (∑ m, -Ginv x l m * coordDeriv m (fun y ↦ Pi y i k) x) =
        ∑ m, Ginv x l m * (-coordDeriv m (fun y ↦ Pi y i k) x) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hrw]; rw [sum_inv_mul_left hdet j]
    have hq := qFluxCoord_swap hPi x k i j; simp only [qFluxCoord_def] at hq ⊢; rw [hq, neg_neg]
  rw [contravariantConnSymbol_def, contravariantChristoffel_def, bivectorMetricShift_def,
    qTorsionPart_def, hmid_Q]
  simp_rw [rFluxCoord_def, hd_add]
  have hcomb (a b c u v : ℝ) :
      (2⁻¹ : ℝ) * a + (2⁻¹ : ℝ) * b + (2⁻¹ : ℝ) * c + ((2⁻¹ : ℝ) * u + (2⁻¹ : ℝ) * v) =
        (2⁻¹ : ℝ) * (a + b + c + u + v) := by ring
  rw [hcomb]; congr 1; simp_rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp_rw [← mul_add, ← Finset.sum_add_distrib]; congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hlk := qFluxCoord_swap hPi x k l m; have hik := qFluxCoord_swap hPi x k i m
  simp only [qFluxCoord_def] at hlk hik ⊢; rw [hlk, hik]; ring

/-- Antisymmetrizing `contravariantConnSymbol` and raising the third index with `2 G⁻¹`
yields `T`. -/
theorem two_mul_contravariantConnSymbol_sub_swap_eq_torsion
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hG : ∀ y, (Ginv y).IsSymm) (hPi : ∀ y, (Pi y)ᵀ = -Pi y)
    (hdet : IsUnit (Ginv x).det) (hG_diff : ∀ a b, DifferentiableAt ℝ (fun y ↦ Ginv y a b) x)
    (hPi_diff : ∀ a b, DifferentiableAt ℝ (fun y ↦ Pi y a b) x) (i j k : Fin d) :
    2 * ∑ p : Fin d, Ginv x k p *
        (contravariantConnSymbol Ginv Pi x i j p - contravariantConnSymbol Ginv Pi x j i p) =
      contravariantTorsionCoord Ginv Pi x i j k := by
  have hdiff (p : Fin d) :
      contravariantConnSymbol Ginv Pi x i j p - contravariantConnSymbol Ginv Pi x j i p =
        (∑ l, (Ginv x)⁻¹ p l * rFluxCoord Pi x i j l) + 2 * qTorsionPart Ginv Pi x i j p := by
    rw [contravariantConnSymbol_eq_flux_decomp hPi hdet hG_diff hPi_diff i j p,
      contravariantConnSymbol_eq_flux_decomp hPi hdet hG_diff hPi_diff j i p,
      contravariantChristoffel_symm hG x i j p, bivectorMetricShift_symm Pi hG x i j p,
      qTorsionPart_skew Ginv hPi x j i p]
    have hr : (∑ l, (Ginv x)⁻¹ p l * rFluxCoord Pi x j i l) =
        -∑ l, (Ginv x)⁻¹ p l * rFluxCoord Pi x i j l := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [rFluxCoord_swap_first_two hPi x i j l, mul_neg]
    rw [hr]; ring
  simp_rw [hdiff, mul_add, Finset.sum_add_distrib]
  rw [sum_mul_inv_left hdet k, contravariantTorsionCoord_def]
  have h4 (p : Fin d) : Ginv x k p * (2 * qTorsionPart Ginv Pi x i j p) =
      2 * (Ginv x k p * qTorsionPart Ginv Pi x i j p) := by ring
  simp_rw [h4, ← Finset.mul_sum]; ring

/-- Anchor-cyclic formula for `contravariantTorsionCoord`. -/
theorem contravariantTorsionCoord_eq_anchor_cyclic
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hPi : ∀ y, (Pi y)ᵀ = -Pi y) (hdet : IsUnit (Ginv x).det)
    (i j k : Fin d) :
    contravariantTorsionCoord Ginv Pi x i j k =
      2 * ∑ m : Fin d, ((Ginv x + Pi x) i m * coordDeriv m (fun y ↦ Pi y j k) x +
        (Ginv x + Pi x) j m * coordDeriv m (fun y ↦ Pi y k i) x +
        (Ginv x + Pi x) k m * coordDeriv m (fun y ↦ Pi y i j) x) := by
  have hq_col : 4 * ∑ p : Fin d, Ginv x k p * qTorsionPart Ginv Pi x i j p =
      2 * ∑ m : Fin d, (Ginv x k m * coordDeriv m (fun y ↦ Pi y i j) x +
        Ginv x i m * coordDeriv m (fun y ↦ Pi y j k) x +
        Ginv x j m * coordDeriv m (fun y ↦ Pi y k i) x) := by
    simp_rw [qTorsionPart_def, mul_add, Finset.sum_add_distrib]
    have h1 : (∑ p : Fin d, Ginv x k p * ((2⁻¹ : ℝ) * qFluxCoord Pi x i j p)) =
        (2⁻¹ : ℝ) * ∑ m : Fin d, Ginv x k m * qFluxCoord Pi x i j m := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : (∑ p : Fin d, Ginv x k p * ((2⁻¹ : ℝ) * ∑ l : Fin d, (Ginv x)⁻¹ p l *
          ∑ m : Fin d, (Ginv x i m * qFluxCoord Pi x j l m - Ginv x j m * qFluxCoord Pi x i l m))) =
        (2⁻¹ : ℝ) * ∑ m : Fin d,
          (Ginv x i m * qFluxCoord Pi x j k m - Ginv x j m * qFluxCoord Pi x i k m) := by
      simp_rw [mul_left_comm (Ginv x k _) (2⁻¹ : ℝ), ← Finset.mul_sum]
      rw [sum_mul_inv_left hdet k]
    have hcomb (a b : ℝ) : (4 : ℝ) * ((2⁻¹ : ℝ) * a + (2⁻¹ : ℝ) * b) = 2 * (a + b) := by ring
    rw [h1, h2, hcomb, ← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib]
    refine congrArg ((2 : ℝ) * ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
    rw [qFluxCoord_swap hPi x k i m]; simp only [qFluxCoord_def]; ring
  rw [contravariantTorsionCoord_def, rFluxCoord_def, hq_col, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp only [Matrix.add_apply]; ring

/-- Skew-symmetry `T^{jik} = -T^{ijk}` of `contravariantTorsionCoord` in its first two indices. -/
theorem contravariantTorsionCoord_swap_first_two
    (Ginv : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hPi : ∀ y, (Pi y)ᵀ = -Pi y) (x : EuclideanSpace ℝ (Fin d)) (i j k : Fin d) :
    contravariantTorsionCoord Ginv Pi x j i k = -contravariantTorsionCoord Ginv Pi x i j k := by
  rw [contravariantTorsionCoord_def, contravariantTorsionCoord_def,
    rFluxCoord_swap_first_two hPi x i j k]
  have hq : (∑ p, Ginv x k p * qTorsionPart Ginv Pi x j i p) =
      -∑ p, Ginv x k p * qTorsionPart Ginv Pi x i j p := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [qTorsionPart_skew Ginv hPi x j i p, mul_neg]
  rw [hq]; ring

/-- Cyclic invariance `T^{jki} = T^{ijk}` of `contravariantTorsionCoord`. -/
theorem contravariantTorsionCoord_cyclic
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hPi : ∀ y, (Pi y)ᵀ = -Pi y) (hdet : IsUnit (Ginv x).det)
    (i j k : Fin d) :
    contravariantTorsionCoord Ginv Pi x j k i = contravariantTorsionCoord Ginv Pi x i j k := by
  rw [contravariantTorsionCoord_eq_anchor_cyclic hPi hdet j k i,
    contravariantTorsionCoord_eq_anchor_cyclic hPi hdet i j k]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Skew-symmetry `T^{ikj} = -T^{ijk}` of `contravariantTorsionCoord` in its last two indices. -/
theorem contravariantTorsionCoord_swap_last_two
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hPi : ∀ y, (Pi y)ᵀ = -Pi y) (hdet : IsUnit (Ginv x).det)
    (i j k : Fin d) :
    contravariantTorsionCoord Ginv Pi x i k j = -contravariantTorsionCoord Ginv Pi x i j k := by
  rw [contravariantTorsionCoord_cyclic hPi hdet j i k,
    contravariantTorsionCoord_swap_first_two Ginv hPi x i j k]

/-- Skew-symmetry `T^{kji} = -T^{ijk}` of `contravariantTorsionCoord` in its outer two indices. -/
theorem contravariantTorsionCoord_swap_first_last
    {Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hPi : ∀ y, (Pi y)ᵀ = -Pi y) (hdet : IsUnit (Ginv x).det)
    (i j k : Fin d) :
    contravariantTorsionCoord Ginv Pi x k j i = -contravariantTorsionCoord Ginv Pi x i j k := by
  rw [← contravariantTorsionCoord_cyclic hPi hdet k j i,
    contravariantTorsionCoord_swap_first_two Ginv hPi x i j k]

end ContravariantCotangentConnection

/-! ### 4. Generalized Riemann tensoriality and subbundle curvatures
(Section 4.3, Eqs. (4.22)–(4.24)) -/
section GeneralizedCurvature
variable {E Hm M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Hm]
  {I : ModelWithCorners ℝ E Hm} [TopologicalSpace M] [ChartedSpace Hm M] [IsManifold I ∞ M]

section GeneralModule
variable {Γ : Type*} [AddCommGroup Γ] [Module ℝ Γ] [Module C^∞⟮I, M; ℝ⟯ Γ]
  [SMulCommClass ℝ C^∞⟮I, M; ℝ⟯ Γ]
  {anchor : Γ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}

/-- Skew-symmetry `Riem(U, V, W) = -Riem(V, U, W)` of `generalizedRiemann`. -/
theorem generalizedRiemann_skew (conn : AnchoredConnection anchor)
    (genLie : GeneralizedLieBracket anchor) (U V W : Γ) :
    generalizedRiemann conn genLie U V W = -generalizedRiemann conn genLie V U W := by
  rw [generalizedRiemann_apply conn genLie, generalizedRiemann_apply conn genLie,
    genLie.skew U V, map_neg, LinearMap.neg_apply]; abel

/-- Unconditional `C^∞(M)`-linearity of `generalizedRiemann` in its second argument. -/
theorem generalizedRiemann_smul_middle (conn : AnchoredConnection anchor)
    (genLie : GeneralizedLieBracket anchor) (f : C^∞⟮I, M; ℝ⟯) (U V W : Γ) :
    generalizedRiemann conn genLie U (f • V) W = f • generalizedRiemann conn genLie U V W := by
  rw [generalizedRiemann_apply, generalizedRiemann_apply, map_smul, LinearMap.smul_apply,
    conn.leibniz U (conn.covDeriv V W) f, genLie.leibniz_right U V f, map_add, map_smul, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_sub, smul_sub]; abel

/-- Unconditional `C^∞(M)`-linearity of `generalizedRiemann` in its first argument. -/
theorem generalizedRiemann_smul_left (conn : AnchoredConnection anchor)
    (genLie : GeneralizedLieBracket anchor) (f : C^∞⟮I, M; ℝ⟯) (U V W : Γ) :
    generalizedRiemann conn genLie (f • U) V W = f • generalizedRiemann conn genLie U V W := by
  rw [generalizedRiemann_skew conn genLie, generalizedRiemann_smul_middle conn genLie, ← smul_neg,
    ← generalizedRiemann_skew conn genLie]

/-- Exact third-slot function-linearity defect of `generalizedRiemann`. -/
theorem generalizedRiemann_smul_right_sub (conn : AnchoredConnection anchor)
    (genLie : GeneralizedLieBracket anchor) (f : C^∞⟮I, M; ℝ⟯) (U V W : Γ) :
    generalizedRiemann conn genLie U V (f • W) - f • generalizedRiemann conn genLie U V W =
      (anchorDeriv anchor U (anchorDeriv anchor V f) -
        anchorDeriv anchor V (anchorDeriv anchor U f) -
        anchorDeriv anchor (genLie.bracket U V) f) • W := by
  rw [generalizedRiemann_apply, generalizedRiemann_apply, conn.leibniz V W f, conn.leibniz U W f,
    conn.leibniz (genLie.bracket U V) W f, map_add, map_add, conn.leibniz U W _, conn.leibniz V W _,
    conn.leibniz U (conn.covDeriv V W) f, conn.leibniz V (conn.covDeriv U W) f,
    smul_sub, smul_sub, sub_smul, sub_smul]; abel

/-- Third-slot `C^∞(M)`-linearity of `generalizedRiemann` under anchor-derivation commutation. -/
theorem generalizedRiemann_smul_right_of_anchorDeriv_comm (conn : AnchoredConnection anchor)
    (genLie : GeneralizedLieBracket anchor) {U V : Γ}
    (hcomm : ∀ g : C^∞⟮I, M; ℝ⟯, anchorDeriv anchor (genLie.bracket U V) g =
      anchorDeriv anchor U (anchorDeriv anchor V g) -
        anchorDeriv anchor V (anchorDeriv anchor U g)) (f : C^∞⟮I, M; ℝ⟯) (W : Γ) :
    generalizedRiemann conn genLie U V (f • W) = f • generalizedRiemann conn genLie U V W :=
  sub_eq_zero.mp
    (by rw [generalizedRiemann_smul_right_sub conn genLie, hcomm f, sub_self, zero_smul])

/-- Third-slot `C^∞(M)`-linearity of `generalizedRiemann` when `ρ(⟦U, V⟧) = [ρ(U), ρ(V)]`. -/
theorem generalizedRiemann_smul_right_of_anchor_bracket [FiniteDimensional ℝ E]
    (conn : AnchoredConnection anchor) (genLie : GeneralizedLieBracket anchor) {U V : Γ}
    (hmorph : anchor (genLie.bracket U V) =
      (LieAlgebroid.tangent I M).bracket (anchor U) (anchor V)) (f : C^∞⟮I, M; ℝ⟯) (W : Γ) :
    generalizedRiemann conn genLie U V (f • W) = f • generalizedRiemann conn genLie U V W := by
  refine generalizedRiemann_smul_right_of_anchorDeriv_comm conn genLie (fun g ↦ ?_) f W; ext x
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hcomm := mvfderiv_mlieBracket (g.contMDiff.contMDiffAt (x := x)) (by simp)
    ((anchor U).contMDiff.mdifferentiableAt (x := x) (by simp))
    ((anchor V).contMDiff.mdifferentiableAt (x := x) (by simp))
  have hVg : ⇑(anchorDeriv anchor V g) = fun y ↦ mvfderiv I g y (anchor V y) :=
    funext (anchorDeriv_apply_point anchor V g)
  have hUg : ⇑(anchorDeriv anchor U g) = fun y ↦ mvfderiv I g y (anchor U y) :=
    funext (anchorDeriv_apply_point anchor U g)
  rw [anchorDeriv_apply_point, hmorph, LieAlgebroid.tangent_bracket_apply, ContMDiffMap.coe_sub,
    Pi.sub_apply, anchorDeriv_apply_point, anchorDeriv_apply_point, hVg, hUg]; exact hcomm

end GeneralModule

section TangentSubbundleCurvature
variable [FiniteDimensional ℝ E]

/-- `AnchoredConnection` on `𝔛(M)` induced by any smooth `CovariantDerivative` `cov`. -/
def tangentAnchoredConnection (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov (∞ : ℕ∞ω)] :
    AnchoredConnection (LinearMap.id : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ →ₗ[C^∞⟮I, M; ℝ⟯]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) where
  covDeriv :=
    { toFun W :=
        { toFun U := ⟨fun x ↦ cov U x (W x), cov.contMDiff_apply W.contMDiff U.contMDiff⟩
          map_add' U₁ U₂ := by
            ext x; exact congrArg (· (W x)) (cov.isCovariantDerivativeOnUniv.add
              (U₁.contMDiff.mdifferentiableAt (x := x) (by simp))
              (U₂.contMDiff.mdifferentiableAt (x := x) (by simp)) (Set.mem_univ x))
          map_smul' c U := by
            ext x
            have hcU : ⇑(c • U) = (fun _ : M ↦ c) • ⇑U := funext fun _ ↦ by simp
            have h := congrArg (· (W x)) (cov.isCovariantDerivativeOnUniv.leibniz
              (g := fun _ : M ↦ c) (U.contMDiff.mdifferentiableAt (x := x) (by simp))
              (mdifferentiableAt_const (c := c)) (Set.mem_univ x))
            have h0 : mvfderiv I (fun _ : M ↦ c) x (W x) = 0 := by
              rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_const]; rfl
            simpa [hcU, h0] using h }
      map_add' _ _ := by ext U x; simp [map_add]
      map_smul' _ _ := by ext U x; simp [map_smul] }
  leibniz W U f := by
    ext x; have hfU : ⇑(f • U) = ⇑f • ⇑U := funext (ContMDiffSection.smul_apply f U)
    simpa [hfU, anchorDeriv_apply_point, add_comm] using congrArg (· (W x))
      (cov.isCovariantDerivativeOnUniv.leibniz (U.contMDiff.mdifferentiableAt (x := x) (by simp))
        (f.contMDiff.mdifferentiableAt (x := x) (by simp)) (Set.mem_univ x))

/-- Canonical `GeneralizedLieBracket` on `𝔛(M)` given by the Lie bracket of vector fields. -/
def tangentGeneralizedLie :
    GeneralizedLieBracket (LinearMap.id : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ →ₗ[C^∞⟮I, M; ℝ⟯]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) where
  bracket := (LieAlgebroid.tangent I M).bracket
  skew X Y := by
    ext x; rw [LieAlgebroid.tangent_bracket_apply, ContMDiffSection.coe_neg, Pi.neg_apply,
      LieAlgebroid.tangent_bracket_apply, mlieBracket_swap]; rfl
  leibniz_right X Y f := by
    ext x; simp [add_comm]

/-- Specializing `generalizedRiemann` to `tangentAnchoredConnection cov` recovers
`curvatureOperator`. -/
theorem generalizedRiemann_tangent_eq_curvatureOperator
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov (∞ : ℕ∞ω)]
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    generalizedRiemann (tangentAnchoredConnection cov) tangentGeneralizedLie X Y Z x =
      cov.curvatureOperator X Y Z x := by
  simp [generalizedRiemann_apply, tangentAnchoredConnection, tangentGeneralizedLie,
    curvatureOperator_apply]

/-- Canonical dual-basis contraction formula `Ric_{TM}(u, v) = ∑_i ⟨Riem_{TM}(e_i, u, v), e^i⟩`. -/
theorem ricciTensor_eq_sum_dualBasis_pairing [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov (∞ : ℕ∞ω)] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    cov.ricciTensor x u v = ∑ i : ι, b.dualBasis i (cov.curvatureTensor x (b i) u v) := by
  rw [cov.ricciTensor_eq_sum x b u v]
  exact Finset.sum_congr rfl fun i _ ↦ (b.dualBasis_apply i _).symm

end TangentSubbundleCurvature
end GeneralizedCurvature

/-! ### 5. Coordinate cotangent Ricci tensors (Section 5.1, Eq. 5.2 & line 682) -/
section CoordinateCotangentRicci
variable {d : ℕ}

/-- Coordinate cotangent Ricci tensor `Ric_{T*M}^{jk}` built from `contravariantConnSymbol`. -/
def contravariantRicciCoord (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j k : Fin d) : ℝ :=
  ∑ l : Fin d, (∑ m : Fin d,
      ((Ginv x + Pi x) l m * coordDeriv m (fun y ↦ contravariantConnSymbol Ginv Pi y j k l) x -
        (Ginv x + Pi x) j m * coordDeriv m (fun y ↦ contravariantConnSymbol Ginv Pi y l k l) x) +
    ∑ m : Fin d,
      (contravariantConnSymbol Ginv Pi x l m l * contravariantConnSymbol Ginv Pi x j k m -
        contravariantConnSymbol Ginv Pi x j m l * contravariantConnSymbol Ginv Pi x l k m))

/-- Definitional expansion of `contravariantRicciCoord`. -/
theorem contravariantRicciCoord_def (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j k : Fin d) :
    contravariantRicciCoord Ginv Pi x j k =
      ∑ l : Fin d, (∑ m : Fin d,
          ((Ginv x + Pi x) l m *
              coordDeriv m (fun y ↦ contravariantConnSymbol Ginv Pi y j k l) x -
            (Ginv x + Pi x) j m *
              coordDeriv m (fun y ↦ contravariantConnSymbol Ginv Pi y l k l) x) +
        ∑ m : Fin d,
          (contravariantConnSymbol Ginv Pi x l m l * contravariantConnSymbol Ginv Pi x j k m -
            contravariantConnSymbol Ginv Pi x j m l *
              contravariantConnSymbol Ginv Pi x l k m)) := by
  rfl

/-- Coordinate cotangent Ricci tensor `Ric_G^{jk}` built from `contravariantSymConn`. -/
def contravariantSymRicciCoord (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j k : Fin d) : ℝ :=
  ∑ l : Fin d, (∑ m : Fin d,
      ((Ginv x + Pi x) l m * coordDeriv m (fun y ↦ contravariantSymConn Ginv Pi y j k l) x -
        (Ginv x + Pi x) j m * coordDeriv m (fun y ↦ contravariantSymConn Ginv Pi y l k l) x) +
    ∑ m : Fin d,
      (contravariantSymConn Ginv Pi x l m l * contravariantSymConn Ginv Pi x j k m -
        contravariantSymConn Ginv Pi x j m l * contravariantSymConn Ginv Pi x l k m))

/-- Definitional expansion of `contravariantSymRicciCoord`. -/
theorem contravariantSymRicciCoord_def
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j k : Fin d) :
    contravariantSymRicciCoord Ginv Pi x j k =
      ∑ l : Fin d, (∑ m : Fin d,
          ((Ginv x + Pi x) l m * coordDeriv m (fun y ↦ contravariantSymConn Ginv Pi y j k l) x -
            (Ginv x + Pi x) j m * coordDeriv m (fun y ↦ contravariantSymConn Ginv Pi y l k l) x) +
        ∑ m : Fin d,
          (contravariantSymConn Ginv Pi x l m l * contravariantSymConn Ginv Pi x j k m -
            contravariantSymConn Ginv Pi x j m l * contravariantSymConn Ginv Pi x l k m)) := by
  rfl

end CoordinateCotangentRicci
end Papers.arxiv_2106_09601
