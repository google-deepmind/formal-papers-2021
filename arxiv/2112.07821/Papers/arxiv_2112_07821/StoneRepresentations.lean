module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hussain Rashed, "The Stone's Representation Theorems and compactifications of a discrete space",
arXiv:2112.07821 (v1, 2021-12-14), https://arxiv.org/abs/2112.07821. Original paper copyright (c)
2021 Hussain Rashed, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Order.BooleanAlgebra.StoneDuality

/-!
# Stone's Representation Theorems for Boolean Algebras and Stone Spaces

This module formalizes Section 4 of Hussain Rashed's paper *"The Stone's Representation Theorems
and compactifications of a discrete space"* (`arXiv:2112.07821v2`) on top of
`PaperLib.Order.BooleanAlgebra.StoneDuality`: every Boolean algebra `B` is order-isomorphic to
the clopen Boolean algebra `TopologicalSpace.Clopens (StoneSpectrum B)` of its ultrafilter Stone
space, and every compact Hausdorff totally disconnected space `X` is homeomorphic to the
ultrafilter space `StoneSpectrum (TopologicalSpace.Clopens X)` via point evaluation.

## Main declarations

- `Papers.arxiv_2112_07821.stoneRepresentationBooleanAlgebra`: order isomorphism
  `B ≃o TopologicalSpace.Clopens (StoneSpectrum B)` realizing Stone's representation theorem for
  Boolean algebras.
- `Papers.arxiv_2112_07821.clopenPointUltrafilter`,
  `Papers.arxiv_2112_07821.isUltrafilter_clopenPointFilter`,
  `Papers.arxiv_2112_07821.sInter_clopenUltrafilter_eq_singleton`,
  `Papers.arxiv_2112_07821.eq_of_sInter_clopenUltrafilter`: clopen point ultrafilters
  and singleton intersection characterization of ultrafilters in `TopologicalSpace.Clopens X`.
- `Papers.arxiv_2112_07821.stoneRepresentationStoneSpace`: homeomorphism
  `X ≃ₜ StoneSpectrum (TopologicalSpace.Clopens X)` realizing Stone's representation theorem for
  compact Hausdorff totally disconnected spaces.
- `Papers.arxiv_2112_07821.nonempty_orderIso_iff_nonempty_stoneSpectrum_homeomorph`,
  `Papers.arxiv_2112_07821.nonempty_homeomorph_iff_nonempty_clopens_orderIso`:
  equivalence between Boolean algebra isomorphisms and homeomorphisms of Stone spaces.
- `Papers.arxiv_2112_07821.stoneRepresentationBooleanAlgebra_boolProd_witness`,
  `Papers.arxiv_2112_07821.stoneRepresentationStoneSpace_cantor_witness`: concrete
  nontrivial witnesses on the four-element Boolean algebra `Bool × Bool` and the Cantor space
  `ℕ → Bool`.

## Source correspondence

- `main.tex` (`arXiv:2112.07821v2`, Section 4, lines 500–534):
  - `StoneRepThOfBooleanAlg` (lines 502–507):
    `Papers.arxiv_2112_07821.stoneRepresentationBooleanAlgebra`.
  - `UltrafiltersOfTheClopenBoolean` (lines 509–517):
    `Papers.arxiv_2112_07821.clopenPointUltrafilter`,
    `Papers.arxiv_2112_07821.clopenPointUltrafilter_def`,
    `Papers.arxiv_2112_07821.isUltrafilter_clopenPointFilter`,
    `Papers.arxiv_2112_07821.sInter_clopenUltrafilter_eq_singleton`,
    `Papers.arxiv_2112_07821.eq_of_sInter_clopenUltrafilter`.
  - `StoneRepThOfStoneSpace` (lines 518–526):
    `Papers.arxiv_2112_07821.stoneRepresentationStoneSpace`,
    `Papers.arxiv_2112_07821.preimage_basicSet_stoneRepresentationStoneSpace`.
  - `IsoAndHomeo` (lines 527–534):
    `Papers.arxiv_2112_07821.nonempty_orderIso_iff_nonempty_stoneSpectrum_homeomorph`,
    `Papers.arxiv_2112_07821.nonempty_homeomorph_iff_nonempty_clopens_orderIso`.
- Concrete intended-domain non-vacuity witnesses:
  `Papers.arxiv_2112_07821.stoneRepresentationBooleanAlgebra_boolProd_witness`,
  `Papers.arxiv_2112_07821.stoneRepresentationStoneSpace_cantor_witness`.

## Formalization Notes

None (the obvious typographical repetition `$B_1$ and $B_1$` for `$B_1$ and $B_2$` in Corollary
4.4(a) is formalized for arbitrary `B₁` and `B₂`).
-/

@[expose] public section

namespace Papers.arxiv_2112_07821

/-! ### Stone's representation theorem for Boolean algebras -/

section BooleanAlgebraRepresentation

variable (B : Type*) [BooleanAlgebra B]

/-- Stone's representation theorem for Boolean algebras: every Boolean algebra `B` is
order-isomorphic (hence Boolean-isomorphic) to the clopen Boolean algebra
`TopologicalSpace.Clopens (StoneSpectrum B)` of its ultrafilter Stone space, via the map sending
`a : B` to `StoneSpectrum.basicClopen a`. -/
noncomputable def stoneRepresentationBooleanAlgebra :
    B ≃o TopologicalSpace.Clopens (StoneSpectrum B) :=
  StoneSpectrum.clopensOrderIso B

@[simp, grind =] lemma stoneRepresentationBooleanAlgebra_apply (a : B) :
    stoneRepresentationBooleanAlgebra B a = StoneSpectrum.basicClopen a := rfl

@[simp, grind =] lemma coe_stoneRepresentationBooleanAlgebra_apply (a : B) :
    (stoneRepresentationBooleanAlgebra B a : Set (StoneSpectrum B)) =
      StoneSpectrum.basicSet a := rfl

end BooleanAlgebraRepresentation

/-! ### Ultrafilters of the clopen Boolean algebra -/

section ClopenUltrafilters

section PointFilter

variable {X : Type*} [TopologicalSpace X]

/-- The clopen point ultrafilter $F^x = \{U \in \mathrm{Clop}(X) \mid x \in U\}$ associated with a
point `x` of a topological space `X`, viewed as a point of
`StoneSpectrum (TopologicalSpace.Clopens X)`. -/
def clopenPointUltrafilter (x : X) : StoneSpectrum (TopologicalSpace.Clopens X) :=
  StoneSpectrum.evalPoint X x

/-- Definitional carrier characterization of `clopenPointUltrafilter`. -/
lemma clopenPointUltrafilter_def (x : X) :
    ((clopenPointUltrafilter x : StoneSpectrum (TopologicalSpace.Clopens X)) :
      Set (TopologicalSpace.Clopens X)) = {U | x ∈ U} := rfl

@[simp, grind =] lemma mem_clopenPointUltrafilter_iff {x : X}
    {U : TopologicalSpace.Clopens X} :
    U ∈ clopenPointUltrafilter x ↔ x ∈ U := Iff.rfl

/-- For any point `x` in any topological space `X`, the underlying order filter of
`clopenPointUltrafilter x` is an ultrafilter of `TopologicalSpace.Clopens X`. -/
theorem isUltrafilter_clopenPointFilter (x : X) :
    (clopenPointUltrafilter x).toPFilter.IsUltrafilter :=
  (clopenPointUltrafilter x).isPrime.isUltrafilter

/-- Characterization of a clopen ultrafilter `F` whose intersection equals a singleton `{x}`:
on any topological space `X`, if `(⋂ U ∈ F, (U : Set X)) = {x}`, then
`clopenPointUltrafilter x = F`. -/
theorem eq_of_sInter_clopenUltrafilter
    {F : StoneSpectrum (TopologicalSpace.Clopens X)} {x : X}
    (hx : (⋂ U ∈ F, (U : Set X)) = {x}) :
    clopenPointUltrafilter x = F := by
  apply StoneSpectrum.ext
  refine (Order.PFilter.eq_of_le_of_isPrime F.isPrime
    (clopenPointUltrafilter x).isPrime.isProper fun U hU ↦ ?_).symm
  have hxmem : x ∈ ⋂ V ∈ F, (V : Set X) := by rw [hx]; exact Set.mem_singleton x
  exact Set.mem_iInter₂.mp hxmem U hU

end PointFilter

section StoneSpaceIntersection

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TotallyDisconnectedSpace X]

/-- Every ultrafilter `F` of the clopen Boolean algebra of a compact Hausdorff totally disconnected
space `X` intersects to a unique singleton `{x}` in `X`. -/
theorem sInter_clopenUltrafilter_eq_singleton
    (F : StoneSpectrum (TopologicalSpace.Clopens X)) :
    ∃ x : X, (⋂ U ∈ F, (U : Set X)) = {x} := by
  obtain ⟨x, hx⟩ := StoneSpectrum.evalPoint_surjective F
  refine ⟨x, Set.Subset.antisymm ?_ ?_⟩
  · intro y hy
    rw [Set.mem_singleton_iff]
    by_contra hne
    obtain ⟨U, hUcl, hxU, hyU⟩ := exists_isClopen_of_totally_separated (Ne.symm hne)
    let V : TopologicalSpace.Clopens X := ⟨U, hUcl⟩
    have hVF : V ∈ F := by
      rw [← hx]
      exact hxU
    exact hyU (Set.mem_iInter₂.mp hy V hVF)
  · intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    refine Set.mem_iInter₂.mpr fun U hU ↦ ?_
    rw [← hx] at hU
    exact hU

end StoneSpaceIntersection

end ClopenUltrafilters

/-! ### Stone's representation theorem for Stone spaces -/

section StoneSpaceRepresentation

variable (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TotallyDisconnectedSpace X]

/-- Stone's representation theorem for Stone spaces: every compact Hausdorff totally disconnected
space `X` is homeomorphic to the ultrafilter space `StoneSpectrum (TopologicalSpace.Clopens X)` via
the map sending `x : X` to `clopenPointUltrafilter x`. -/
noncomputable def stoneRepresentationStoneSpace :
    X ≃ₜ StoneSpectrum (TopologicalSpace.Clopens X) :=
  StoneSpectrum.evalHomeomorph X

@[simp, grind =] lemma stoneRepresentationStoneSpace_apply (x : X) :
    stoneRepresentationStoneSpace X x = clopenPointUltrafilter x := rfl

/-- The preimage of a basic clopen set `StoneSpectrum.basicSet C` under
`stoneRepresentationStoneSpace X` is the underlying clopen subset `C` of `X`. -/
theorem preimage_basicSet_stoneRepresentationStoneSpace (C : TopologicalSpace.Clopens X) :
    stoneRepresentationStoneSpace X ⁻¹' StoneSpectrum.basicSet C = (C : Set X) := rfl

end StoneSpaceRepresentation

/-! ### Equivalence of isomorphisms and homeomorphisms -/

section IsoAndHomeo

private def clopensOrderIsoOfHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) : TopologicalSpace.Clopens X ≃o TopologicalSpace.Clopens Y where
  toFun U := TopologicalSpace.Clopens.comap (h.symm : C(Y, X)) U
  invFun V := TopologicalSpace.Clopens.comap (h : C(X, Y)) V
  left_inv U := by
    ext x
    simp
  right_inv V := by
    ext y
    simp
  map_rel_iff' {U₁ U₂} := by
    refine ⟨fun hle x hx ↦ ?_, fun hle y hy ↦ hle hy⟩
    have hmem : h x ∈ TopologicalSpace.Clopens.comap (h.symm : C(Y, X)) U₁ := by
      simpa using hx
    simpa using hle hmem

private def stoneSpectrumHomeomorphOfOrderIso {B₁ B₂ : Type*} [BooleanAlgebra B₁]
    [BooleanAlgebra B₂] (e : B₁ ≃o B₂) : StoneSpectrum B₁ ≃ₜ StoneSpectrum B₂ where
  toFun U := StoneSpectrum.comap (e.symm : BoundedLatticeHom B₂ B₁) U
  invFun V := StoneSpectrum.comap (e : BoundedLatticeHom B₁ B₂) V
  left_inv U := by
    apply SetLike.ext
    intro a
    simp
  right_inv V := by
    apply SetLike.ext
    intro b
    simp
  continuous_toFun := (StoneSpectrum.comap (e.symm : BoundedLatticeHom B₂ B₁)).continuous
  continuous_invFun := (StoneSpectrum.comap (e : BoundedLatticeHom B₁ B₂)).continuous

/-- Two Boolean algebras `B₁` and `B₂` are order-isomorphic if and only if their Stone spaces
`StoneSpectrum B₁` and `StoneSpectrum B₂` are homeomorphic. -/
theorem nonempty_orderIso_iff_nonempty_stoneSpectrum_homeomorph {B₁ B₂ : Type*}
    [BooleanAlgebra B₁] [BooleanAlgebra B₂] :
    Nonempty (B₁ ≃o B₂) ↔ Nonempty (StoneSpectrum B₁ ≃ₜ StoneSpectrum B₂) := by
  refine ⟨fun ⟨e⟩ ↦ ⟨stoneSpectrumHomeomorphOfOrderIso e⟩, fun ⟨h⟩ ↦ ?_⟩
  exact ⟨(stoneRepresentationBooleanAlgebra B₁).trans
    ((clopensOrderIsoOfHomeomorph h).trans (stoneRepresentationBooleanAlgebra B₂).symm)⟩

/-- Two compact Hausdorff totally disconnected spaces `X` and `Y` are homeomorphic if and only if
their clopen Boolean algebras `TopologicalSpace.Clopens X` and `TopologicalSpace.Clopens Y` are
order-isomorphic. -/
theorem nonempty_homeomorph_iff_nonempty_clopens_orderIso {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y] :
    Nonempty (X ≃ₜ Y) ↔ Nonempty (TopologicalSpace.Clopens X ≃o TopologicalSpace.Clopens Y) := by
  refine ⟨fun ⟨h⟩ ↦ ⟨clopensOrderIsoOfHomeomorph h⟩, fun ⟨e⟩ ↦ ?_⟩
  exact ⟨(stoneRepresentationStoneSpace X).trans
    ((stoneSpectrumHomeomorphOfOrderIso e).trans (stoneRepresentationStoneSpace Y).symm)⟩

end IsoAndHomeo

/-! ### Concrete nontrivial witnesses -/

section Witnesses

/-- Concrete nontrivial witness for `stoneRepresentationBooleanAlgebra` on the four-element Boolean
algebra `Bool × Bool`: `(true, false)` and `(false, true)` are distinct proper nontrivial elements
whose images under `stoneRepresentationBooleanAlgebra (Bool × Bool)` are distinct non-empty proper
clopen subsets of `StoneSpectrum (Bool × Bool)`, and every element round-trips under the inverse
isomorphism. -/
theorem stoneRepresentationBooleanAlgebra_boolProd_witness :
    let e := stoneRepresentationBooleanAlgebra (Bool × Bool)
    e (true, false) ≠ e (false, true) ∧
      e (true, false) ≠ ⊥ ∧
      e (true, false) ≠ ⊤ ∧
      ∀ a : Bool × Bool, e.symm (e a) = a := by
  intro e
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun a ↦ e.symm_apply_apply a⟩
  · have hEq : ((true, false) : Bool × Bool) = (false, true) := e.injective h
    exact Bool.false_ne_true (congrArg Prod.fst hEq).symm
  · have hEq : ((true, false) : Bool × Bool) = ⊥ := e.injective (h.trans (map_bot e).symm)
    exact Bool.false_ne_true (congrArg Prod.fst hEq).symm
  · have hEq : ((true, false) : Bool × Bool) = ⊤ := e.injective (h.trans (map_top e).symm)
    exact Bool.false_ne_true (congrArg Prod.snd hEq)

/-- Concrete nontrivial witness for `stoneRepresentationStoneSpace` on the infinite Cantor space
`ℕ → Bool`: the constant points `fun _ ↦ false` and `fun _ ↦ true` have distinct clopen point
ultrafilters whose intersections recover their respective singletons, and every point round-trips
under the inverse homeomorphism. -/
theorem stoneRepresentationStoneSpace_cantor_witness :
    let ψ := stoneRepresentationStoneSpace (ℕ → Bool)
    let x₀ : ℕ → Bool := fun _ ↦ false
    let x₁ : ℕ → Bool := fun _ ↦ true
    ψ x₀ ≠ ψ x₁ ∧
      (⋂ U ∈ ψ x₀, (U : Set (ℕ → Bool))) = {x₀} ∧
      ∀ x : ℕ → Bool, ψ.symm (ψ x) = x := by
  intro ψ x₀ x₁
  refine ⟨fun h ↦ ?_, ?_, fun x ↦ ψ.symm_apply_apply x⟩
  · have hEq : x₀ = x₁ := ψ.injective h
    exact Bool.false_ne_true (congrFun hEq 0)
  · obtain ⟨y, hy⟩ := sInter_clopenUltrafilter_eq_singleton (ψ x₀)
    have hxy : x₀ = y := ψ.injective (eq_of_sInter_clopenUltrafilter hy).symm
    exact hy.trans (by rw [hxy])

end Witnesses

end Papers.arxiv_2112_07821
