module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkadiusz Jadczyk, "On the bundle of
   Clifford algebras over the space of quadratic forms", arXiv:2103.09767 (v4),
   https://arxiv.org/abs/2103.09767, DOI: https://doi.org/10.1007/s00006-022-01251-x. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_09767.ChevalleyHom
public import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Basic

import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# Exterior Algebra Representations and Split Signature `(2,2)` Reducibility

This module formalizes Section 3.2.2 (`\label{sec:reps}`) and the signature-`(2,2)` reducibility
result from the Introduction of Arkadiusz Jadczyk, *On the bundle of Clifford algebras over the
space of quadratic forms* (`arXiv:2103.09767v4`, `main.tex`,
lines 126–130 and 727–744), under standard Lean axioms:

1. **Exterior algebra representations and equivalence (`\label{sec:reps}`, lines 727–744)**:
   the faithful exterior representations `CliffordAlgebra.exteriorRep` and
   `CliffordAlgebra.exteriorRepOfEq` (`ρ_F = Λ̄_F` at `Q = 0`), showing that any two bilinear forms
   `F, F'` with the same diagonal quadratic form `Q` differ by an alternating form `A = F' - F`
   and yield equivalent representations `ρ_{F'}(a) = λ̄_A ∘ ρ_F(a) ∘ λ̄_A⁻¹`, together with
   invariant-subspace transport and identification of `CliffordAlgebra.bourbakiEquiv` for
   `QuadraticMap.associated Q` with `CliffordAlgebra.equivExterior Q`.
2. **Signature-`(2,2)` reducibility benchmark (Introduction, line 129, and Section 3.2.2)**:
   realization of `Cl(2,2)` on `Fin 4 → ℝ` via `CliffordAlgebra.splitTwoTwoForm` (isometric to
   `TauCeti.realCliffordForm 2 2`), a nontrivial alternating twist `CliffordAlgebra.splitTwoTwoAlt`
   with `bourbakiAltEquiv ≠ LinearEquiv.refl`, and explicit idempotent splitting of an
   `8`-dimensional invariant subspace of `ExteriorAlgebra ℝ (Fin 4 → ℝ)` for the twisted
   representation `exteriorRepOfEq` into two `4`-dimensional invariant subspaces.

## Main declarations

- `CliffordAlgebra.exteriorRep`, `CliffordAlgebra.exteriorRepOfEq`,
  `CliffordAlgebra.exteriorRep_injective`, `CliffordAlgebra.exteriorRepOfEq_injective`,
  `CliffordAlgebra.isAlt_sub_of_toQuadraticMap_eq`,
  `CliffordAlgebra.bourbakiAltMap_comp_exteriorRepOfEq`,
  `CliffordAlgebra.exteriorRepOfEq_eq_conj_bourbakiAltEquiv`,
  `CliffordAlgebra.invariant_map_bourbakiAltEquiv_of_invariant`,
  `CliffordAlgebra.bourbakiEquiv_associated_eq_equivExterior`.
- `CliffordAlgebra.splitTwoTwoForm`,
  `CliffordAlgebra.splitTwoTwoForm_equivalent_realCliffordForm`,
  `CliffordAlgebra.splitTwoTwoAlt`, `CliffordAlgebra.splitTwoTwo_invariant_subspace_transport`,
  `CliffordAlgebra.splitTwoTwo_twisted_rep_reducible`.

## Source correspondence

- `\label{sec:reps}` (lines 727–744): `CliffordAlgebra.exteriorRep`,
  `CliffordAlgebra.exteriorRepOfEq`, `CliffordAlgebra.exteriorRep_injective`,
  `CliffordAlgebra.exteriorRepOfEq_injective`, `CliffordAlgebra.isAlt_sub_of_toQuadraticMap_eq`,
  `CliffordAlgebra.bourbakiAltMap_comp_exteriorRepOfEq`,
  `CliffordAlgebra.exteriorRepOfEq_eq_conj_bourbakiAltEquiv`.
- Introduction (line 129) and Section 3.2.2: `CliffordAlgebra.splitTwoTwoForm`,
  `CliffordAlgebra.splitTwoTwo_invariant_subspace_transport`,
  `CliffordAlgebra.splitTwoTwo_twisted_rep_reducible`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_09767

open _root_.LinearMap (BilinForm)
open scoped Papers.arxiv_2103_09767.TensorAlgebra
open scoped Papers.arxiv_2103_09767.QuadraticForm
open scoped Papers.arxiv_2103_09767.LinearMap.BilinForm
open scoped Papers.arxiv_2103_09767.CliffordAlgebra

namespace CliffordAlgebra

open _root_.CliffordAlgebra

/-! ### 6. Exterior representations and Proposition 3.7 (Section 3.2.2) -/

section ExteriorRepresentations

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Faithful representation `ρ_F : CliffordAlgebra F.toQuadraticMap →ₐ[R] Module.End R (⋀ M)` of
the Clifford algebra of `F.toQuadraticMap` on the exterior algebra `ExteriorAlgebra R M`. -/
def exteriorRep (F : BilinForm R M) :
    CliffordAlgebra F.toQuadraticMap →ₐ[R] Module.End R (ExteriorAlgebra R M) :=
  chevalleyHom (Q := 0) (Q' := F.toQuadraticMap) (F := F) (zero_add _).symm

/-- Definitional unfolding of `CliffordAlgebra.exteriorRep`. -/
theorem exteriorRep_def (F : BilinForm R M) :
    exteriorRep F = chevalleyHom (Q := 0) (Q' := F.toQuadraticMap) (F := F) (zero_add _).symm := by
  rfl

/-- Evaluating `CliffordAlgebra.exteriorRep F` on a generator `ι F.toQuadraticMap x` yields
`chevalleyGen 0 F x`. -/
@[simp, grind =]
theorem exteriorRep_ι (F : BilinForm R M) (x : M) :
    exteriorRep F (CliffordAlgebra.ι F.toQuadraticMap x) = chevalleyGen 0 F x := by
  rw [exteriorRep_def, chevalleyHom_ι]

/-- Pointwise action `exteriorRep F (ι F.toQuadraticMap x) w = ExteriorAlgebra.ι R x * w +
contractLeft (F x) w`. -/
theorem exteriorRep_ι_apply (F : BilinForm R M) (x : M) (w : ExteriorAlgebra R M) :
    exteriorRep F (CliffordAlgebra.ι F.toQuadraticMap x) w =
      ExteriorAlgebra.ι R x * w + CliffordAlgebra.contractLeft (F x) w := by
  rw [exteriorRep_ι, chevalleyGen_apply_apply]

/-- Cast-free specialization `ρ_F : CliffordAlgebra Q →ₐ[R] Module.End R (ExteriorAlgebra R M)`
for an explicit proof `h : Q = F.toQuadraticMap`. -/
def exteriorRepOfEq {Q : QuadraticForm R M} {F : BilinForm R M} (h : Q = F.toQuadraticMap) :
    CliffordAlgebra Q →ₐ[R] Module.End R (ExteriorAlgebra R M) :=
  chevalleyHom (Q := 0) (Q' := Q) (F := F) (h.trans (zero_add _).symm)

/-- Definitional unfolding of `CliffordAlgebra.exteriorRepOfEq`. -/
theorem exteriorRepOfEq_def {Q : QuadraticForm R M} {F : BilinForm R M}
    (h : Q = F.toQuadraticMap) :
    exteriorRepOfEq h = chevalleyHom (Q := 0) (Q' := Q) (F := F) (h.trans (zero_add _).symm) := by
  rfl

/-- Evaluating `CliffordAlgebra.exteriorRepOfEq h` on a generator `ι Q x` yields
`chevalleyGen 0 F x`. -/
@[simp, grind =]
theorem exteriorRepOfEq_ι {Q : QuadraticForm R M} {F : BilinForm R M}
    (h : Q = F.toQuadraticMap) (x : M) :
    exteriorRepOfEq h (CliffordAlgebra.ι Q x) = chevalleyGen 0 F x := by
  rw [exteriorRepOfEq_def, chevalleyHom_ι]

/-- Pointwise action `exteriorRepOfEq h (ι Q x) w = ExteriorAlgebra.ι R x * w +
contractLeft (F x) w`. -/
theorem exteriorRepOfEq_ι_apply {Q : QuadraticForm R M} {F : BilinForm R M}
    (h : Q = F.toQuadraticMap) (x : M) (w : ExteriorAlgebra R M) :
    exteriorRepOfEq h (CliffordAlgebra.ι Q x) w =
      ExteriorAlgebra.ι R x * w + CliffordAlgebra.contractLeft (F x) w := by
  rw [exteriorRepOfEq_ι, chevalleyGen_apply_apply]

/-- Agreement of `exteriorRepOfEq h` with `exteriorRep F` when `Q = F.toQuadraticMap`. -/
theorem exteriorRepOfEq_self (F : BilinForm R M) (h : F.toQuadraticMap = F.toQuadraticMap) :
    exteriorRepOfEq h = exteriorRep F := by
  rfl

/-- Faithfulness of `CliffordAlgebra.exteriorRep F`. -/
theorem exteriorRep_injective (F : BilinForm R M) : Function.Injective (exteriorRep F) :=
  chevalleyHom_injective _

/-- Faithfulness of `CliffordAlgebra.exteriorRepOfEq h`. -/
theorem exteriorRepOfEq_injective {Q : QuadraticForm R M} {F : BilinForm R M}
    (h : Q = F.toQuadraticMap) : Function.Injective (exteriorRepOfEq h) :=
  chevalleyHom_injective _

/-- `exteriorRep F` maps `evenOdd F.toQuadraticMap k` into `gradedEndSubmodule 0 k`. -/
theorem exteriorRep_mem_gradedEndSubmodule (F : BilinForm R M) (k : ZMod 2)
    {u : CliffordAlgebra F.toQuadraticMap} (hu : u ∈ evenOdd F.toQuadraticMap k) :
    exteriorRep F u ∈ gradedEndSubmodule (0 : QuadraticForm R M) k :=
  chevalleyHom_mem_gradedEndSubmodule _ k hu

/-- `exteriorRepOfEq h` maps `evenOdd Q k` into `gradedEndSubmodule 0 k`. -/
theorem exteriorRepOfEq_mem_gradedEndSubmodule {Q : QuadraticForm R M} {F : BilinForm R M}
    (h : Q = F.toQuadraticMap) (k : ZMod 2) {u : CliffordAlgebra Q} (hu : u ∈ evenOdd Q k) :
    exteriorRepOfEq h u ∈ gradedEndSubmodule (0 : QuadraticForm R M) k :=
  chevalleyHom_mem_gradedEndSubmodule _ k hu

/-- If `Q = F.toQuadraticMap` and `Q = F'.toQuadraticMap`, then `F' - F` is alternating. -/
theorem isAlt_sub_of_toQuadraticMap_eq {Q : QuadraticForm R M} {F F' : BilinForm R M}
    (hF : Q = F.toQuadraticMap) (hF' : Q = F'.toQuadraticMap) : (F' - F).IsAlt := by
  intro x
  simp only [LinearMap.sub_apply]
  have h1 : F x x = Q x := by rw [hF]; rfl
  have h2 : F' x x = Q x := by rw [hF']; rfl
  rw [h2, h1, sub_self]

/-- Additive decomposition `F' = F + (F' - F)` of bilinear forms. -/
theorem eq_add_sub_of_bilin (F F' : BilinForm R M) : F' = F + (F' - F) :=
  (add_sub_cancel F F').symm

private theorem exteriorRepOfEq_congr_form {Q : QuadraticForm R M} {G₁ G₂ : BilinForm R M}
    (h₁ : Q = G₁.toQuadraticMap) (h₂ : Q = G₂.toQuadraticMap) (hG : G₁ = G₂)
    (a : CliffordAlgebra Q) :
    exteriorRepOfEq h₁ a = exteriorRepOfEq h₂ a := by
  subst hG
  rfl

/-- Intertwining of exterior representations: if `Q = F.toQuadraticMap` and
`Q = F'.toQuadraticMap` with
alternating difference `A = F' - F`, then `λ̄_A ∘ₗ ρ_F(a) = ρ_{F'}(a) ∘ₗ λ̄_A` for all
`a : CliffordAlgebra Q`. -/
theorem bourbakiAltMap_comp_exteriorRepOfEq {Q : QuadraticForm R M} {F F' : BilinForm R M}
    (hF : Q = F.toQuadraticMap) (hF' : Q = F'.toQuadraticMap) (a : CliffordAlgebra Q)
    (hA : (F' - F).IsAlt := isAlt_sub_of_toQuadraticMap_eq hF hF') :
    bourbakiAltMap (0 : QuadraticForm R M) hA ∘ₗ exteriorRepOfEq hF a =
      exteriorRepOfEq hF' a ∘ₗ bourbakiAltMap (0 : QuadraticForm R M) hA := by
  have hsum : (F' - F) + F = F' := sub_add_cancel F' F
  have hF'_sum : Q = ((F' - F) + F).toQuadraticMap := by
    rw [hsum]
    exact hF'
  have hFG0 : Q = (0 : QuadraticForm R M) + ((F' - F) + F).toQuadraticMap :=
    hF'_sum.trans (zero_add _).symm
  refine LinearMap.ext fun w ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, bourbakiAltMap_def, exteriorRepOfEq_def,
    exteriorRepOfEq_def,
    ← chevalleyHom_apply_one (bourbakiAltMap.alt_proof (0 : QuadraticForm R M) hA),
    chevalleyHom_apply_chevalleyHom_of_mem_rightRadical
      (bourbakiAltMap.alt_proof (0 : QuadraticForm R M) hA)
      (hF.trans (zero_add _).symm) hFG0 a w (one_mem _),
    chevalleyHom_apply_one (bourbakiAltMap.alt_proof (0 : QuadraticForm R M) hA)]
  exact LinearMap.congr_fun (exteriorRepOfEq_congr_form hF'_sum hF' hsum a) _

/-- Equivalence of exterior representations: for `Q = F.toQuadraticMap` and
`Q = F'.toQuadraticMap` with alternating difference `A = F' - F`,
`ρ_{F'}(a) = λ̄_A ∘ₗ ρ_F(a) ∘ₗ λ̄_A⁻¹` for every `a : CliffordAlgebra Q`. -/
theorem exteriorRepOfEq_eq_conj_bourbakiAltEquiv {Q : QuadraticForm R M} {F F' : BilinForm R M}
    (hF : Q = F.toQuadraticMap) (hF' : Q = F'.toQuadraticMap) (a : CliffordAlgebra Q)
    (hA : (F' - F).IsAlt := isAlt_sub_of_toQuadraticMap_eq hF hF') :
    exteriorRepOfEq hF' a =
      (bourbakiAltEquiv (0 : QuadraticForm R M) hA).toLinearMap ∘ₗ
        exteriorRepOfEq hF a ∘ₗ
        (bourbakiAltEquiv (0 : QuadraticForm R M) hA).symm.toLinearMap := by
  refine LinearMap.ext fun w ↦ ?_
  have hcomm := LinearMap.congr_fun
    (bourbakiAltMap_comp_exteriorRepOfEq hF hF' a hA)
    ((bourbakiAltEquiv (0 : QuadraticForm R M) hA).symm w)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hcomm ⊢
  conv_lhs =>
    rw [← (bourbakiAltEquiv (0 : QuadraticForm R M) hA).apply_symm_apply w, bourbakiAltEquiv_apply]
  rw [← hcomm, bourbakiAltEquiv_apply]

/-- Invariant-subspace transport under `bourbakiAltEquiv 0 hA`: if `W` is `exteriorRepOfEq hF`-
invariant, then `W.map (bourbakiAltEquiv 0 hA).toLinearMap` is `exteriorRepOfEq hF'`-invariant
(and has identical `Module.finrank` over any field). -/
theorem invariant_map_bourbakiAltEquiv_of_invariant {Q : QuadraticForm R M} {F F' : BilinForm R M}
    (hF : Q = F.toQuadraticMap) (hF' : Q = F'.toQuadraticMap)
    (hA : (F' - F).IsAlt := isAlt_sub_of_toQuadraticMap_eq hF hF')
    (W : Submodule R (ExteriorAlgebra R M))
    (hW : ∀ (a : CliffordAlgebra Q) {w : ExteriorAlgebra R M}, w ∈ W → exteriorRepOfEq hF a w ∈ W) :
    ∀ (a : CliffordAlgebra Q) {w : ExteriorAlgebra R M},
      w ∈ W.map (bourbakiAltEquiv (0 : QuadraticForm R M) hA).toLinearMap →
        exteriorRepOfEq hF' a w ∈
          W.map (bourbakiAltEquiv (0 : QuadraticForm R M) hA).toLinearMap := by
  rintro a _ ⟨w, hw, rfl⟩
  refine ⟨exteriorRepOfEq hF a w, hW a hw, ?_⟩
  have hcomm := LinearMap.congr_fun (bourbakiAltMap_comp_exteriorRepOfEq hF hF' a hA) w
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, bourbakiAltEquiv_apply] using hcomm

/-- When `2` is invertible in `R`, `CliffordAlgebra.bourbakiEquiv` for the symmetric associated
form `QuadraticMap.associated Q` coincides with `CliffordAlgebra.equivExterior Q`. -/
theorem bourbakiEquiv_associated_eq_equivExterior [Invertible (2 : R)] (Q : QuadraticForm R M)
    (h0 : Q = 0 + (QuadraticMap.associated (R := R) Q).toQuadraticMap :=
      (zero_add _).trans (QuadraticMap.toQuadraticMap_associated R Q) |>.symm) :
    bourbakiEquiv h0 = equivExterior Q := by
  refine LinearEquiv.ext fun u ↦ ?_
  rw [bourbakiEquiv_apply]
  have huniq : (equivExterior Q).toLinearMap = bourbakiMap h0 := by
    refine bourbakiMap_unique h0 ?_ fun x w ↦ ?_
    · simp [equivExterior]
    · simp only [LinearEquiv.coe_coe, equivExterior_ι_mul]
      have hneg : QuadraticMap.associated (R := R) (-Q) x =
          -QuadraticMap.associated (R := R) Q x := by
        refine LinearMap.ext fun y ↦ ?_
        simp [QuadraticMap.associated_apply]
      rw [hneg, map_neg, LinearMap.neg_apply, sub_neg_eq_add, add_comm, contractBilin_apply]
  exact (LinearMap.congr_fun huniq u).symm

/-- Explicit regular-action description of `exteriorRepOfEq` for `QuadraticMap.associated Q`:
`ρ_g(a)(w) = equivExterior Q (a * (equivExterior Q).symm w)`. -/
theorem exteriorRepOfEq_associated_apply [Invertible (2 : R)] (Q : QuadraticForm R M)
    (hg : Q = (QuadraticMap.associated (R := R) Q).toQuadraticMap :=
      (QuadraticMap.toQuadraticMap_associated R Q).symm)
    (a : CliffordAlgebra Q) (w : ExteriorAlgebra R M) :
    exteriorRepOfEq hg a w = equivExterior Q (a * (equivExterior Q).symm w) := by
  have h0 : Q = (0 : QuadraticForm R M) + (QuadraticMap.associated (R := R) Q).toQuadraticMap :=
    hg.trans (zero_add _).symm
  have heq := bourbakiEquiv_associated_eq_equivExterior Q h0
  rw [exteriorRepOfEq_def, chevalleyHom_apply_eq_bourbakiMap_mul h0 a w, ← bourbakiEquiv_apply h0,
    heq]

/-- Any left-multiplication-invariant submodule `I` of `CliffordAlgebra Q` transports along
`CliffordAlgebra.equivExterior Q` to an `exteriorRepOfEq`-invariant submodule of
`ExteriorAlgebra R M`. -/
theorem invariant_map_equivExterior_of_leftIdeal [Invertible (2 : R)] (Q : QuadraticForm R M)
    (hg : Q = (QuadraticMap.associated (R := R) Q).toQuadraticMap :=
      (QuadraticMap.toQuadraticMap_associated R Q).symm)
    (I : Submodule R (CliffordAlgebra Q))
    (hI : ∀ (a : CliffordAlgebra Q) {y : CliffordAlgebra Q}, y ∈ I → a * y ∈ I) :
    ∀ (a : CliffordAlgebra Q) {w : ExteriorAlgebra R M},
      w ∈ I.map (equivExterior Q).toLinearMap →
        exteriorRepOfEq hg a w ∈ I.map (equivExterior Q).toLinearMap := by
  rintro a _ ⟨y, hy, rfl⟩
  refine ⟨a * y, hI a hy, ?_⟩
  simp only [LinearEquiv.coe_coe, exteriorRepOfEq_associated_apply Q hg,
    LinearEquiv.symm_apply_apply]

end ExteriorRepresentations

/-! ### 7. Concrete signature-`(2,2)` reducibility benchmark (Introduction line 129) -/

section SplitTwoTwoBenchmark

/-- The split signature-`(2,2)` diagonal quadratic form `Q(x) = x₀² - x₁² + x₂² - x₃²` on
`Fin 4 → ℝ`. -/
@[expose] def splitTwoTwoForm : QuadraticForm ℝ (Fin 4 → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ ![1, -1, 1, -1]

/-- Definitional unfolding of `CliffordAlgebra.splitTwoTwoForm`. -/
theorem splitTwoTwoForm_def :
    splitTwoTwoForm = QuadraticMap.weightedSumSquares ℝ ![1, -1, 1, -1] := rfl

/-- Evaluation formula `splitTwoTwoForm x = x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 - x 3 ^ 2`. -/
@[simp, grind =]
theorem splitTwoTwoForm_apply (x : Fin 4 → ℝ) :
    splitTwoTwoForm x = x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 - x 3 ^ 2 := by
  rw [splitTwoTwoForm_def, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four]
  simp [sq]
  ring

/-- `CliffordAlgebra.splitTwoTwoForm` is isometric to `TauCeti.realCliffordForm 2 2`. -/
theorem splitTwoTwoForm_equivalent_realCliffordForm :
    splitTwoTwoForm.Equivalent (TauCeti.realCliffordForm 2 2) := by
  refine ⟨{ LinearEquiv.funCongrLeft ℝ ℝ (Equiv.swap (1 : Fin 4) 2) with
    map_app' := fun x ↦ ?_ }⟩
  change TauCeti.realCliffordForm 2 2 (x ∘ Equiv.swap (1 : Fin 4) 2) = splitTwoTwoForm x
  rw [TauCeti.realCliffordForm_apply, Fin.sum_univ_four, splitTwoTwoForm_apply]
  have hw0 : TauCeti.realCliffordWeight 2 2 0 = 1 :=
    TauCeti.realCliffordWeight_of_lt (by decide)
  have hw1 : TauCeti.realCliffordWeight 2 2 1 = 1 :=
    TauCeti.realCliffordWeight_of_lt (by decide)
  have hw2 : TauCeti.realCliffordWeight 2 2 2 = -1 :=
    TauCeti.realCliffordWeight_of_le (by decide)
  have hw3 : TauCeti.realCliffordWeight 2 2 3 = -1 :=
    TauCeti.realCliffordWeight_of_le (by decide)
  rw [hw0, hw1, hw2, hw3]
  simp [Equiv.swap_apply_def]
  ring

/-- The symmetric associated bilinear form `g = QuadraticMap.associated splitTwoTwoForm` on
`Fin 4 → ℝ`. -/
@[expose] noncomputable def splitTwoTwoBilin : BilinForm ℝ (Fin 4 → ℝ) :=
  QuadraticMap.associated splitTwoTwoForm

/-- Definitional unfolding of `CliffordAlgebra.splitTwoTwoBilin`. -/
theorem splitTwoTwoBilin_def :
    splitTwoTwoBilin = QuadraticMap.associated splitTwoTwoForm := rfl

/-- An explicit nonzero alternating bilinear form `A(x, y) = x₀ y₁ - x₁ y₀` on `Fin 4 → ℝ`. -/
@[expose] def splitTwoTwoAlt : BilinForm ℝ (Fin 4 → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y ↦ x 0 * y 1 - x 1 * y 0)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Definitional unfolding of `CliffordAlgebra.splitTwoTwoAlt`. -/
theorem splitTwoTwoAlt_def :
    splitTwoTwoAlt = LinearMap.mk₂ ℝ (fun x y ↦ x 0 * y 1 - x 1 * y 0)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring) := rfl

/-- Evaluation formula `splitTwoTwoAlt x y = x 0 * y 1 - x 1 * y 0`. -/
@[simp, grind =]
theorem splitTwoTwoAlt_apply (x y : Fin 4 → ℝ) :
    splitTwoTwoAlt x y = x 0 * y 1 - x 1 * y 0 := rfl

/-- The twisted bilinear form `F' = g + A` on `Fin 4 → ℝ`. -/
@[expose] noncomputable def splitTwoTwoTwistedBilin : BilinForm ℝ (Fin 4 → ℝ) :=
  splitTwoTwoBilin + splitTwoTwoAlt

/-- Definitional unfolding of `CliffordAlgebra.splitTwoTwoTwistedBilin`. -/
theorem splitTwoTwoTwistedBilin_def :
    splitTwoTwoTwistedBilin = splitTwoTwoBilin + splitTwoTwoAlt := rfl

/-- `splitTwoTwoForm` equals the quadratic form of `splitTwoTwoBilin`. -/
theorem splitTwoTwoForm_eq_bilin : splitTwoTwoForm = splitTwoTwoBilin.toQuadraticMap :=
  (QuadraticMap.toQuadraticMap_associated ℝ splitTwoTwoForm).symm

/-- `CliffordAlgebra.splitTwoTwoAlt` is alternating. -/
theorem isAlt_splitTwoTwoAlt : splitTwoTwoAlt.IsAlt := by
  intro x
  rw [splitTwoTwoAlt_apply, mul_comm (x 1) (x 0), sub_self]

/-- `CliffordAlgebra.splitTwoTwoAlt` is nonzero. -/
theorem splitTwoTwoAlt_ne_zero : splitTwoTwoAlt ≠ 0 := by
  intro h
  have h01 := LinearMap.congr_fun (LinearMap.congr_fun h (Pi.single 0 1)) (Pi.single 1 1)
  simp at h01

/-- `splitTwoTwoForm` equals the quadratic form of `splitTwoTwoTwistedBilin = g + A`. -/
theorem splitTwoTwoForm_eq_twistedBilin :
    splitTwoTwoForm = splitTwoTwoTwistedBilin.toQuadraticMap := by
  ext x
  rw [splitTwoTwoTwistedBilin_def, LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.add_apply,
    LinearMap.add_apply, ← LinearMap.BilinMap.toQuadraticMap_apply splitTwoTwoBilin,
    ← splitTwoTwoForm_eq_bilin, splitTwoTwoAlt_apply]
  ring

/-- The twisting gauge automorphism `bourbakiAltEquiv 0 isAlt_splitTwoTwoAlt` on
`ExteriorAlgebra ℝ (Fin 4 → ℝ)` is nontrivial (`≠ LinearEquiv.refl ℝ _`). -/
theorem bourbakiAltEquiv_splitTwoTwoAlt_ne_refl :
    bourbakiAltEquiv (0 : QuadraticForm ℝ (Fin 4 → ℝ)) isAlt_splitTwoTwoAlt ≠
      LinearEquiv.refl ℝ (ExteriorAlgebra ℝ (Fin 4 → ℝ)) := by
  intro h
  have hv := LinearEquiv.congr_fun h
    (ExteriorAlgebra.ι ℝ (Pi.single 0 (1 : ℝ)) * ExteriorAlgebra.ι ℝ (Pi.single 1 (1 : ℝ)))
  rw [bourbakiAltEquiv_apply, bourbakiAltMap_def, bourbakiMap_ι_mul_ι,
    LinearEquiv.refl_apply, add_eq_right, splitTwoTwoAlt_apply] at hv
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
    Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1), mul_one, mul_zero, sub_zero, map_one] at hv
  exact one_ne_zero hv

private theorem map_bourbakiAltEquiv_congr {Q : QuadraticForm ℝ (Fin 4 → ℝ)}
    {A₁ A₂ : BilinForm ℝ (Fin 4 → ℝ)} (h₁ : A₁.IsAlt) (h₂ : A₂.IsAlt) (hA : A₁ = A₂)
    (W : Submodule ℝ (CliffordAlgebra Q)) :
    W.map (bourbakiAltEquiv Q h₁).toLinearMap =
      W.map (bourbakiAltEquiv Q h₂).toLinearMap := by
  subst hA
  rfl

/-- Invariant-subspace transport in signature `(2,2)`: every
`exteriorRepOfEq splitTwoTwoForm_eq_bilin`-invariant subspace `W` of `ExteriorAlgebra ℝ (Fin 4 → ℝ)`
maps under `bourbakiAltEquiv 0 isAlt_splitTwoTwoAlt` to an
`exteriorRepOfEq splitTwoTwoForm_eq_twistedBilin`-invariant subspace of identical
`Module.finrank`. -/
theorem splitTwoTwo_invariant_subspace_transport
    (W : Submodule ℝ (ExteriorAlgebra ℝ (Fin 4 → ℝ)))
    (hW : ∀ (a : CliffordAlgebra splitTwoTwoForm) {w : ExteriorAlgebra ℝ (Fin 4 → ℝ)},
      w ∈ W → exteriorRepOfEq splitTwoTwoForm_eq_bilin a w ∈ W) :
    (∀ (a : CliffordAlgebra splitTwoTwoForm) {w : ExteriorAlgebra ℝ (Fin 4 → ℝ)},
      w ∈ W.map (bourbakiAltEquiv (0 : QuadraticForm ℝ (Fin 4 → ℝ))
          isAlt_splitTwoTwoAlt).toLinearMap →
        exteriorRepOfEq splitTwoTwoForm_eq_twistedBilin a w ∈
          W.map (bourbakiAltEquiv (0 : QuadraticForm ℝ (Fin 4 → ℝ))
            isAlt_splitTwoTwoAlt).toLinearMap) ∧
      Module.finrank ℝ (W.map (bourbakiAltEquiv (0 : QuadraticForm ℝ (Fin 4 → ℝ))
          isAlt_splitTwoTwoAlt).toLinearMap) = Module.finrank ℝ W := by
  have hA_eq : (splitTwoTwoTwistedBilin - splitTwoTwoBilin).IsAlt :=
    isAlt_sub_of_toQuadraticMap_eq splitTwoTwoForm_eq_bilin splitTwoTwoForm_eq_twistedBilin
  have hA_sub : splitTwoTwoTwistedBilin - splitTwoTwoBilin = splitTwoTwoAlt := by
    rw [splitTwoTwoTwistedBilin_def]
    exact add_sub_cancel_left splitTwoTwoBilin splitTwoTwoAlt
  have htr := invariant_map_bourbakiAltEquiv_of_invariant splitTwoTwoForm_eq_bilin
    splitTwoTwoForm_eq_twistedBilin hA_eq W hW
  rw [map_bourbakiAltEquiv_congr hA_eq isAlt_splitTwoTwoAlt hA_sub W] at htr
  exact ⟨htr, LinearEquiv.finrank_map_eq _ W⟩

private noncomputable def splitLeftIdeal {Q : QuadraticForm ℝ (Fin 4 → ℝ)}
    (p : CliffordAlgebra Q) : Submodule ℝ (CliffordAlgebra Q) :=
  LinearMap.range (LinearMap.mulRight ℝ p)

private theorem mem_splitLeftIdeal_iff {Q : QuadraticForm ℝ (Fin 4 → ℝ)}
    {p y : CliffordAlgebra Q} :
    y ∈ splitLeftIdeal p ↔ ∃ x : CliffordAlgebra Q, x * p = y :=
  Iff.rfl

private theorem mul_mem_splitLeftIdeal {Q : QuadraticForm ℝ (Fin 4 → ℝ)}
    (p : CliffordAlgebra Q) (a : CliffordAlgebra Q) {y : CliffordAlgebra Q}
    (hy : y ∈ splitLeftIdeal p) : a * y ∈ splitLeftIdeal p := by
  obtain ⟨x, rfl⟩ := mem_splitLeftIdeal_iff.mp hy
  exact ⟨a * x, mul_assoc a x p⟩

private theorem splitLeftIdeal_one {Q : QuadraticForm ℝ (Fin 4 → ℝ)} :
    splitLeftIdeal (1 : CliffordAlgebra Q) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  exact ⟨y, mul_one y⟩

private theorem splitLeftIdeal_sup_and_inf {Q : QuadraticForm ℝ (Fin 4 → ℝ)}
    {e e₁ e₂ : CliffordAlgebra Q} (he₁ : e₁ * e₁ = e₁) (he₂ : e₂ * e₂ = e₂)
    (h12 : e₁ * e₂ = 0) (h21 : e₂ * e₁ = 0) (hsum : e₁ + e₂ = e) :
    splitLeftIdeal e₁ ⊔ splitLeftIdeal e₂ = splitLeftIdeal e ∧
      splitLeftIdeal e₁ ⊓ splitLeftIdeal e₂ = ⊥ := by
  have he1_e : e₁ * e = e₁ := by rw [← hsum, mul_add, he₁, h12, add_zero]
  have he2_e : e₂ * e = e₂ := by rw [← hsum, mul_add, h21, he₂, zero_add]
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · rw [sup_le_iff]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨x * e₁, by simp only [LinearMap.mulRight_apply, mul_assoc, he1_e]⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨x * e₂, by simp only [LinearMap.mulRight_apply, mul_assoc, he2_e]⟩
  · rintro _ ⟨x, rfl⟩
    simp only [LinearMap.mulRight_apply, ← hsum, mul_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩)
      (Submodule.mem_sup_right ⟨x, rfl⟩)
  · rw [eq_bot_iff]
    rintro z ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
    change x₁ * e₁ = z at hx₁
    change x₂ * e₂ = z at hx₂
    have hz1 : z * e₁ = z := by rw [← hx₁, mul_assoc, he₁]
    have hz2 : z * e₁ = 0 := by rw [← hx₂, mul_assoc, h21, mul_zero]
    rw [Submodule.mem_bot, ← hz1, hz2]

private theorem two_mul_finrank_splitLeftIdeal {Q : QuadraticForm ℝ (Fin 4 → ℝ)}
    {e e₁ e₂ c : CliffordAlgebra Q} (he₁ : e₁ * e₁ = e₁) (he₂ : e₂ * e₂ = e₂)
    (h12 : e₁ * e₂ = 0) (h21 : e₂ * e₁ = 0) (hsum : e₁ + e₂ = e)
    (hc : c * c = 1) (hc1 : e₁ * c = c * e₂) :
    2 * Module.finrank ℝ (splitLeftIdeal e₁) = Module.finrank ℝ (splitLeftIdeal e) := by
  have hsplit := splitLeftIdeal_sup_and_inf he₁ he₂ h12 h21 hsum
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (splitLeftIdeal e₁) (splitLeftIdeal e₂)
  rw [hsplit.1, hsplit.2, finrank_bot, add_zero] at hdim
  let Rc : CliffordAlgebra Q ≃ₗ[ℝ] CliffordAlgebra Q :=
    LinearEquiv.ofLinearMap (LinearMap.mulRight ℝ c) (LinearMap.mulRight ℝ c)
      (by ext x; simp [mul_assoc, hc]) (by ext x; simp [mul_assoc, hc])
  have hmap : (splitLeftIdeal e₁).map Rc.toLinearMap = splitLeftIdeal e₂ := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨x * c, ?_⟩
      simp only [Rc, LinearEquiv.coe_coe, LinearEquiv.coe_ofLinearMap, LinearMap.mulRight_apply,
        mul_assoc, hc1]
    · rintro _ ⟨x, rfl⟩
      refine ⟨(x * c) * e₁, ⟨x * c, rfl⟩, ?_⟩
      simp only [Rc, LinearEquiv.coe_coe, LinearEquiv.coe_ofLinearMap, LinearMap.mulRight_apply]
      rw [mul_assoc (x * c) e₁ c, hc1, ← mul_assoc (x * c) c e₂, mul_assoc x c c, hc, mul_one]
  have heq_dim : Module.finrank ℝ (splitLeftIdeal e₂) = Module.finrank ℝ (splitLeftIdeal e₁) := by
    rw [← hmap]
    exact LinearEquiv.finrank_map_eq Rc (splitLeftIdeal e₁)
  omega

private theorem idemp_of_sq_one {A : Type*} [Ring A] [Algebra ℝ A] {u : A} (hu : u * u = 1) :
    ((1 / 2 : ℝ) • (1 + u)) * ((1 / 2 : ℝ) • (1 + u)) = (1 / 2 : ℝ) • (1 + u) := by
  simp only [Algebra.smul_def]
  rw [mul_assoc, ← mul_assoc (1 + u) _ _, ← Algebra.commutes (1 / 2 : ℝ) (1 + u), mul_assoc,
    ← mul_assoc (algebraMap ℝ A (1 / 2)), ← map_mul]
  have hsq : (1 + u) * (1 + u) = algebraMap ℝ A 2 * (1 + u) := by
    calc
      (1 + u) * (1 + u) = 1 + u + u + u * u := by noncomm_ring
      _ = 1 + u + u + 1 := by rw [hu]
      _ = algebraMap ℝ A 2 * (1 + u) := by rw [map_ofNat]; noncomm_ring
  rw [hsq, ← mul_assoc, ← map_mul, show (1 / 2 : ℝ) * (1 / 2) * 2 = 1 / 2 by norm_num]

private theorem idemp_mul_anti {A : Type*} [Ring A] [Algebra ℝ A] {u c : A}
    (hcu : u * c = -(c * u)) :
    ((1 / 2 : ℝ) • (1 + u)) * c = c * (1 - (1 / 2 : ℝ) • (1 + u)) := by
  simp only [Algebra.smul_def]
  have hhalf : algebraMap ℝ A (1 / 2) + algebraMap ℝ A (1 / 2) = 1 := by
    rw [← map_add]; norm_num
  have hsub : (1 : A) - algebraMap ℝ A (1 / 2) = algebraMap ℝ A (1 / 2) :=
    sub_eq_of_eq_add hhalf.symm
  have hcomm1 : algebraMap ℝ A (1 / 2) * c = c * algebraMap ℝ A (1 / 2) :=
    Algebra.commutes (1 / 2 : ℝ) c
  have hcomm2 : algebraMap ℝ A (1 / 2) * (c * u) = c * (algebraMap ℝ A (1 / 2) * u) := by
    rw [← mul_assoc, hcomm1, mul_assoc]
  calc
    algebraMap ℝ A (1 / 2) * (1 + u) * c
        = algebraMap ℝ A (1 / 2) * c + algebraMap ℝ A (1 / 2) * (u * c) := by noncomm_ring
    _ = algebraMap ℝ A (1 / 2) * c - algebraMap ℝ A (1 / 2) * (c * u) := by
      rw [hcu]; noncomm_ring
    _ = (1 - algebraMap ℝ A (1 / 2)) * c - c * (algebraMap ℝ A (1 / 2) * u) := by
      rw [hsub, hcomm2]
    _ = c * (1 - algebraMap ℝ A (1 / 2)) - c * (algebraMap ℝ A (1 / 2) * u) := by
      rw [hsub, hcomm1, ← hsub]
    _ = c * (1 - algebraMap ℝ A (1 / 2) * (1 + u)) := by noncomm_ring

private theorem one_sub_idemp {A : Type*} [Ring A] {p : A} (hp : p * p = p) :
    (1 - p) * (1 - p) = 1 - p := by
  calc
    (1 - p) * (1 - p) = 1 - p - p + p * p := by noncomm_ring
    _ = 1 - p := by rw [hp]; abel

private theorem prod_idemp_splitting {A : Type*} [Ring A] {p₁ p₂ : A} (hp1 : p₁ * p₁ = p₁)
    (hp2 : p₂ * p₂ = p₂) (hcomm : Commute p₁ p₂) :
    ((p₁ * p₂) * (p₁ * p₂) = p₁ * p₂) ∧
    ((p₁ * (1 - p₂)) * (p₁ * (1 - p₂)) = p₁ * (1 - p₂)) ∧
    ((p₁ * p₂) * (p₁ * (1 - p₂)) = 0) ∧
    ((p₁ * (1 - p₂)) * (p₁ * p₂) = 0) ∧
    (p₁ * p₂ + p₁ * (1 - p₂) = p₁) := by
  have hcomm' : Commute p₁ (1 - p₂) := (Commute.one_right p₁).sub_right hcomm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_assoc p₁, ← mul_assoc p₂, ← hcomm.eq, mul_assoc, ← mul_assoc p₁, hp1, hp2]
  · rw [mul_assoc p₁, ← mul_assoc (1 - p₂), ← hcomm'.eq, mul_assoc, ← mul_assoc p₁, hp1,
      one_sub_idemp hp2]
  · rw [mul_assoc p₁, ← mul_assoc p₂, ← hcomm.eq, mul_assoc, ← mul_assoc p₁,
      show p₂ * (1 - p₂) = 0 by rw [mul_sub, mul_one, hp2, sub_self], mul_zero]
  · rw [mul_assoc p₁, ← mul_assoc (1 - p₂), ← hcomm'.eq, mul_assoc, ← mul_assoc p₁,
      show (1 - p₂) * p₂ = 0 by rw [sub_mul, one_mul, hp2, sub_self], mul_zero]
  · rw [← mul_add, add_sub_cancel, mul_one]

private noncomputable def splitGamma (i : Fin 4) : CliffordAlgebra splitTwoTwoForm :=
  CliffordAlgebra.ι splitTwoTwoForm (Pi.single i (1 : ℝ))

private theorem splitGamma_sq (i : Fin 4) :
    splitGamma i * splitGamma i =
      algebraMap ℝ (CliffordAlgebra splitTwoTwoForm) (![1, -1, 1, -1] i) := by
  rw [splitGamma, CliffordAlgebra.ι_sq_scalar]
  congr 1
  fin_cases i <;> simp

private theorem splitTwoTwoForm_isOrtho_single {i j : Fin 4} (hij : i ≠ j) :
    splitTwoTwoForm.IsOrtho (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) := by
  rw [QuadraticMap.isOrtho_def]
  simp only [splitTwoTwoForm_apply, Pi.add_apply]
  fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

private theorem splitGamma_mul_comm_of_ne {i j : Fin 4} (hij : i ≠ j) :
    splitGamma i * splitGamma j = -(splitGamma j * splitGamma i) :=
  CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (splitTwoTwoForm_isOrtho_single hij)

private noncomputable def splitIdemp₁ : CliffordAlgebra splitTwoTwoForm :=
  (1 / 2 : ℝ) • (1 + splitGamma 0 * splitGamma 1)

private noncomputable def splitIdemp₂ : CliffordAlgebra splitTwoTwoForm :=
  (1 / 2 : ℝ) • (1 + splitGamma 2 * splitGamma 3)

private theorem splitGamma_pair_sq {a b : Fin 4} (hab : a ≠ b)
    (ha : splitGamma a * splitGamma a = 1) (hb : splitGamma b * splitGamma b = -1) :
    (splitGamma a * splitGamma b) * (splitGamma a * splitGamma b) = 1 := by
  have hba := splitGamma_mul_comm_of_ne hab.symm
  calc
    (splitGamma a * splitGamma b) * (splitGamma a * splitGamma b)
        = splitGamma a * (splitGamma b * splitGamma a) * splitGamma b := by
      simp only [mul_assoc]
    _ = splitGamma a * -(splitGamma a * splitGamma b) * splitGamma b := by rw [hba]
    _ = -((splitGamma a * splitGamma a) * (splitGamma b * splitGamma b)) := by noncomm_ring
    _ = -(1 * (-1)) := by rw [ha, hb]
    _ = 1 := by norm_num

private theorem splitU1_sq :
    (splitGamma 0 * splitGamma 1) * (splitGamma 0 * splitGamma 1) = 1 :=
  splitGamma_pair_sq (by decide) (by simpa using splitGamma_sq 0) (by simpa using splitGamma_sq 1)

private theorem splitU2_sq :
    (splitGamma 2 * splitGamma 3) * (splitGamma 2 * splitGamma 3) = 1 :=
  splitGamma_pair_sq (by decide) (by simpa using splitGamma_sq 2) (by simpa using splitGamma_sq 3)

private theorem splitIdemp₁_sq : splitIdemp₁ * splitIdemp₁ = splitIdemp₁ :=
  idemp_of_sq_one splitU1_sq

private theorem splitIdemp₂_sq : splitIdemp₂ * splitIdemp₂ = splitIdemp₂ :=
  idemp_of_sq_one splitU2_sq

private theorem splitGamma_comm_u (i a b : Fin 4) (hia : i ≠ a) (hib : i ≠ b) :
    splitGamma i * (splitGamma a * splitGamma b) =
      (splitGamma a * splitGamma b) * splitGamma i := by
  have ha := splitGamma_mul_comm_of_ne hia
  have hb := splitGamma_mul_comm_of_ne hib
  calc
    splitGamma i * (splitGamma a * splitGamma b)
        = (splitGamma i * splitGamma a) * splitGamma b := by rw [← mul_assoc]
    _ = -(splitGamma a * splitGamma i) * splitGamma b := by rw [ha]
    _ = -(splitGamma a * (splitGamma i * splitGamma b)) := by rw [neg_mul, mul_assoc]
    _ = -(splitGamma a * -(splitGamma b * splitGamma i)) := by rw [hb]
    _ = (splitGamma a * splitGamma b) * splitGamma i := by noncomm_ring

private theorem splitIdemp₁_comm_splitIdemp₂ : Commute splitIdemp₁ splitIdemp₂ := by
  have hc0 := splitGamma_comm_u 0 2 3 (by decide) (by decide)
  have hc1 := splitGamma_comm_u 1 2 3 (by decide) (by decide)
  have hu : (splitGamma 0 * splitGamma 1) * (splitGamma 2 * splitGamma 3) =
      (splitGamma 2 * splitGamma 3) * (splitGamma 0 * splitGamma 1) := by
    rw [mul_assoc (splitGamma 0), hc1, ← mul_assoc (splitGamma 0), hc0, mul_assoc]
  rw [Commute, SemiconjBy, splitIdemp₁, splitIdemp₂, smul_mul_smul_comm, smul_mul_smul_comm,
    mul_comm (1 / 2 : ℝ) (1 / 2 : ℝ)]
  congr 1
  simp only [add_mul, mul_add, one_mul, mul_one, hu]
  abel_nf

private theorem splitIdemp₁_mul_gamma0 :
    splitIdemp₁ * splitGamma 0 = splitGamma 0 * (1 - splitIdemp₁) := by
  refine idemp_mul_anti ?_
  have h10 := splitGamma_mul_comm_of_ne (by decide : (1 : Fin 4) ≠ 0)
  rw [mul_assoc, h10, mul_neg, ← mul_assoc]

private theorem splitIdemp₂_mul_gamma2 :
    splitIdemp₂ * splitGamma 2 = splitGamma 2 * (1 - splitIdemp₂) := by
  refine idemp_mul_anti ?_
  have h32 := splitGamma_mul_comm_of_ne (by decide : (3 : Fin 4) ≠ 2)
  rw [mul_assoc, h32, mul_neg, ← mul_assoc]

private theorem splitIdemp₁_mul_gamma2 :
    splitIdemp₁ * splitGamma 2 = splitGamma 2 * splitIdemp₁ := by
  have hc2 := splitGamma_comm_u 2 0 1 (by decide) (by decide)
  rw [splitIdemp₁, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hc2]

private theorem finrank_splitLeftIdeal_p1 :
    Module.finrank ℝ (splitLeftIdeal splitIdemp₁) = 8 := by
  have h16 : Module.finrank ℝ (splitLeftIdeal (1 : CliffordAlgebra splitTwoTwoForm)) = 16 := by
    rw [splitLeftIdeal_one, finrank_top, CliffordAlgebra.finrank_eq_two_pow, Module.finrank_pi,
      Fintype.card_fin]
    norm_num
  have h00 : splitGamma 0 * splitGamma 0 = 1 := by simpa using splitGamma_sq 0
  have h2 := two_mul_finrank_splitLeftIdeal (e := 1) (e₁ := splitIdemp₁) (e₂ := 1 - splitIdemp₁)
    splitIdemp₁_sq (one_sub_idemp splitIdemp₁_sq)
    (by rw [mul_sub, mul_one, splitIdemp₁_sq, sub_self])
    (by rw [sub_mul, one_mul, splitIdemp₁_sq, sub_self])
    (add_sub_cancel _ _) h00 splitIdemp₁_mul_gamma0
  omega

private theorem finrank_splitLeftIdeal_p1_p2 :
    Module.finrank ℝ (splitLeftIdeal (splitIdemp₁ * splitIdemp₂)) = 4 ∧
      Module.finrank ℝ (splitLeftIdeal (splitIdemp₁ * (1 - splitIdemp₂))) = 4 := by
  obtain ⟨he₁, he₂, h12, h21, hsum⟩ :=
    prod_idemp_splitting splitIdemp₁_sq splitIdemp₂_sq splitIdemp₁_comm_splitIdemp₂
  have hsplit := splitLeftIdeal_sup_and_inf he₁ he₂ h12 h21 hsum
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (splitLeftIdeal (splitIdemp₁ * splitIdemp₂))
    (splitLeftIdeal (splitIdemp₁ * (1 - splitIdemp₂)))
  rw [hsplit.1, hsplit.2, finrank_bot, add_zero, finrank_splitLeftIdeal_p1] at hdim
  have h22 : splitGamma 2 * splitGamma 2 = 1 := by simpa using splitGamma_sq 2
  have hc1 : (splitIdemp₁ * splitIdemp₂) * splitGamma 2 =
      splitGamma 2 * (splitIdemp₁ * (1 - splitIdemp₂)) := by
    rw [mul_assoc, splitIdemp₂_mul_gamma2, ← mul_assoc, splitIdemp₁_mul_gamma2, mul_assoc]
  have htwo := two_mul_finrank_splitLeftIdeal he₁ he₂ h12 h21 hsum h22 hc1
  rw [finrank_splitLeftIdeal_p1] at htwo
  exact ⟨by omega, by omega⟩

private noncomputable def splitTwoTwoTransportEquiv :
    CliffordAlgebra splitTwoTwoForm ≃ₗ[ℝ] ExteriorAlgebra ℝ (Fin 4 → ℝ) :=
  (equivExterior splitTwoTwoForm).trans
    (bourbakiAltEquiv (0 : QuadraticForm ℝ (Fin 4 → ℝ)) isAlt_splitTwoTwoAlt)

/-- The explicit `8`-dimensional invariant subspace of `ExteriorAlgebra ℝ (Fin 4 → ℝ)` for the
twisted `(2,2)` representation `exteriorRepOfEq splitTwoTwoForm_eq_twistedBilin`, obtained by
transporting the left ideal `Cl(2,2) * P₁` along `equivExterior` and `bourbakiAltEquiv`. -/
noncomputable def splitTwoTwoExteriorEight : Submodule ℝ (ExteriorAlgebra ℝ (Fin 4 → ℝ)) :=
  (splitLeftIdeal splitIdemp₁).map splitTwoTwoTransportEquiv.toLinearMap

/-- First explicit `4`-dimensional invariant subspace `Cl(2,2) * (P₁ * P₂)` transported into
`ExteriorAlgebra ℝ (Fin 4 → ℝ)`. -/
noncomputable def splitTwoTwoExteriorFour : Submodule ℝ (ExteriorAlgebra ℝ (Fin 4 → ℝ)) :=
  (splitLeftIdeal (splitIdemp₁ * splitIdemp₂)).map splitTwoTwoTransportEquiv.toLinearMap

/-- Second explicit `4`-dimensional invariant subspace `Cl(2,2) * (P₁ * (1 - P₂))` transported into
`ExteriorAlgebra ℝ (Fin 4 → ℝ)`. -/
noncomputable def splitTwoTwoExteriorFourAlt : Submodule ℝ (ExteriorAlgebra ℝ (Fin 4 → ℝ)) :=
  (splitLeftIdeal (splitIdemp₁ * (1 - splitIdemp₂))).map splitTwoTwoTransportEquiv.toLinearMap

/-- Reducibility benchmark in signature `(2,2)` (Introduction, line 129): the twisted
`8`-dimensional representation `splitTwoTwoExteriorEight` of `CliffordAlgebra splitTwoTwoForm` on
`ExteriorAlgebra ℝ (Fin 4 → ℝ)` (under `exteriorRepOfEq splitTwoTwoForm_eq_twistedBilin`) is
reducible, decomposing as a direct sum `splitTwoTwoExteriorFour ⊔ splitTwoTwoExteriorFourAlt` of
two nontrivial proper `4`-dimensional invariant subspaces. -/
theorem splitTwoTwo_twisted_rep_reducible :
    (∀ (a : CliffordAlgebra splitTwoTwoForm) {w : ExteriorAlgebra ℝ (Fin 4 → ℝ)},
      w ∈ splitTwoTwoExteriorEight →
        exteriorRepOfEq splitTwoTwoForm_eq_twistedBilin a w ∈ splitTwoTwoExteriorEight) ∧
    (∀ (a : CliffordAlgebra splitTwoTwoForm) {w : ExteriorAlgebra ℝ (Fin 4 → ℝ)},
      w ∈ splitTwoTwoExteriorFour →
        exteriorRepOfEq splitTwoTwoForm_eq_twistedBilin a w ∈ splitTwoTwoExteriorFour) ∧
    (∀ (a : CliffordAlgebra splitTwoTwoForm) {w : ExteriorAlgebra ℝ (Fin 4 → ℝ)},
      w ∈ splitTwoTwoExteriorFourAlt →
        exteriorRepOfEq splitTwoTwoForm_eq_twistedBilin a w ∈ splitTwoTwoExteriorFourAlt) ∧
    Module.finrank ℝ splitTwoTwoExteriorEight = 8 ∧
    Module.finrank ℝ splitTwoTwoExteriorFour = 4 ∧
    Module.finrank ℝ splitTwoTwoExteriorFourAlt = 4 ∧
    splitTwoTwoExteriorFour ≠ ⊥ ∧
    splitTwoTwoExteriorFour < splitTwoTwoExteriorEight ∧
    splitTwoTwoExteriorFour ⊔ splitTwoTwoExteriorFourAlt = splitTwoTwoExteriorEight ∧
    Disjoint splitTwoTwoExteriorFour splitTwoTwoExteriorFourAlt := by
  have htr : ∀ (I : Submodule ℝ (CliffordAlgebra splitTwoTwoForm)),
      (∀ (a : CliffordAlgebra splitTwoTwoForm) {y : CliffordAlgebra splitTwoTwoForm},
        y ∈ I → a * y ∈ I) →
      ∀ (a : CliffordAlgebra splitTwoTwoForm) {w : ExteriorAlgebra ℝ (Fin 4 → ℝ)},
        w ∈ I.map splitTwoTwoTransportEquiv.toLinearMap →
          exteriorRepOfEq splitTwoTwoForm_eq_twistedBilin a w ∈
            I.map splitTwoTwoTransportEquiv.toLinearMap := by
    intro I hI a w hw
    have hW := invariant_map_equivExterior_of_leftIdeal splitTwoTwoForm
      splitTwoTwoForm_eq_bilin I hI
    have htrans := (splitTwoTwo_invariant_subspace_transport
      (I.map (equivExterior splitTwoTwoForm).toLinearMap) hW).1
    have hcomp :
        I.map splitTwoTwoTransportEquiv.toLinearMap =
          (I.map (equivExterior splitTwoTwoForm).toLinearMap).map
            (bourbakiAltEquiv (0 : QuadraticForm ℝ (Fin 4 → ℝ))
              isAlt_splitTwoTwoAlt).toLinearMap := by
      rw [← Submodule.map_comp]
      rfl
    rw [hcomp] at hw ⊢
    exact htrans a hw
  obtain ⟨he₁, he₂, h12, h21, hsum⟩ :=
    prod_idemp_splitting splitIdemp₁_sq splitIdemp₂_sq splitIdemp₁_comm_splitIdemp₂
  have hsplit := splitLeftIdeal_sup_and_inf he₁ he₂ h12 h21 hsum
  have hle : splitLeftIdeal (splitIdemp₁ * splitIdemp₂) ≤ splitLeftIdeal splitIdemp₁ := by
    rw [← hsplit.1]
    exact le_sup_left
  have hdim8 : Module.finrank ℝ splitTwoTwoExteriorEight = 8 := by
    rw [splitTwoTwoExteriorEight, LinearEquiv.finrank_map_eq, finrank_splitLeftIdeal_p1]
  have hdim4 : Module.finrank ℝ splitTwoTwoExteriorFour = 4 := by
    rw [splitTwoTwoExteriorFour, LinearEquiv.finrank_map_eq, finrank_splitLeftIdeal_p1_p2.1]
  have hdim4' : Module.finrank ℝ splitTwoTwoExteriorFourAlt = 4 := by
    rw [splitTwoTwoExteriorFourAlt, LinearEquiv.finrank_map_eq, finrank_splitLeftIdeal_p1_p2.2]
  have hne_bot : splitTwoTwoExteriorFour ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hdim4
    omega
  have hlt : splitTwoTwoExteriorFour < splitTwoTwoExteriorEight := by
    refine lt_of_le_of_ne (Submodule.map_mono hle) ?_
    intro heq
    rw [heq, hdim8] at hdim4
    omega
  have hsup : splitTwoTwoExteriorFour ⊔ splitTwoTwoExteriorFourAlt = splitTwoTwoExteriorEight := by
    rw [splitTwoTwoExteriorFour, splitTwoTwoExteriorFourAlt, splitTwoTwoExteriorEight,
      ← Submodule.map_sup, hsplit.1]
  have hdisj : Disjoint splitTwoTwoExteriorFour splitTwoTwoExteriorFourAlt := by
    rw [disjoint_iff, splitTwoTwoExteriorFour, splitTwoTwoExteriorFourAlt,
      ← Submodule.map_inf _ splitTwoTwoTransportEquiv.injective, hsplit.2, Submodule.map_bot]
  exact ⟨htr _ (mul_mem_splitLeftIdeal _),
    htr _ (mul_mem_splitLeftIdeal _),
    htr _ (mul_mem_splitLeftIdeal _),
    hdim8, hdim4, hdim4', hne_bot, hlt, hsup, hdisj⟩

end SplitTwoTwoBenchmark

end CliffordAlgebra

end Papers.arxiv_2103_09767
