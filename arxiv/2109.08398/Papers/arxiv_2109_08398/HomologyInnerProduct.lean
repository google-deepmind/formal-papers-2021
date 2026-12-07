module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Reinhard Diestel, Christian Elbracht, Joshua Erde, and Maximilian Teegen,
"Duality and tangles of set separations", arXiv:2109.08398 (arXiv:2109.08398v2),
https://arxiv.org/abs/2109.08398. Original paper copyright (c) 2021 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SeparationSystem.Basic
public import PaperLib.Combinatorics.SeparationSystem.SetSeparation
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Homological View of Duality and Inner Product (`arXiv:2109.08398v2`, Section 5)

Formalizes Section 5 (`Hom`, Subsections 5.1–5.2) of Diestel, Elbracht, Erde, and Teegen
(*Duality and tangles of set separations*, `arXiv:2109.08398v2`) under standard Lean axioms:

- **Chains, cochains, and algebraic duality (Subsection 5.1, `sec:chains`)**:
  Antisymmetric sets of oriented set separations (`IsAntisymSepSet`), free `ℤ`-modules of
  chains (`ZeroChain`, `OneChain`, `TwoChain`) and cochains (`ZeroCochain`, `OneCochain`,
  `TwoCochain`), boundary maps (`boundaryOne`, `boundaryTwo`), coboundary maps
  (`coboundaryZero`, `coboundaryOne`), chain-to-cochain identifications (`gammaZero`, `gammaOne`),
  and Proposition `vs` (`boundaryOne_coeff_eq_coboundary_coeff`).
- **Inner product and norm on set separations (Subsection 5.2, `sec:innerproduct`)**:
  The boundary bilinear form `sepBilinForm` (`⟨x, y⟩_∂`), symmetry and dot-product expansion
  (`lem:symmetry`: `sepBilinForm_eq_sum`, `sepBilinForm_symm`), descent to a positive-definite
  symmetric bilinear form `sepQuotBilin` on `QuotOneChain = C₁ / Ker ∂₁` (`lem:innerproduct`),
  a genuine real `InnerProductSpace ℝ` carrier `RealQuotOneChain` on `C₁(ℝ) / Ker ∂₁`, the
  induced separation norm `sepNorm` (`‖s‖ = √(|V| - |A ∩ B|)`), structural submodularity of
  sublevel systems `sublevel S sepNorm k` (Proposition at line 986), non-submodularity of
  `sepNorm` itself, and a concrete `Fin 3` witness.

## Main declarations

- `Papers.arxiv_2109_08398.IsAntisymSepSet`, `Papers.arxiv_2109_08398.ZeroChain`,
  `Papers.arxiv_2109_08398.OneChain`, `Papers.arxiv_2109_08398.TwoChain`,
  `Papers.arxiv_2109_08398.ZeroCochain`, `Papers.arxiv_2109_08398.OneCochain`,
  `Papers.arxiv_2109_08398.TwoCochain`.
- `Papers.arxiv_2109_08398.boundaryOne`, `Papers.arxiv_2109_08398.boundaryTwo`,
  `Papers.arxiv_2109_08398.coboundaryZero`, `Papers.arxiv_2109_08398.coboundaryOne`,
  `Papers.arxiv_2109_08398.gammaZero`, `Papers.arxiv_2109_08398.gammaOne`,
  `Papers.arxiv_2109_08398.boundaryOne_coeff_eq_coboundary_coeff` (Proposition `vs`).
- `Papers.arxiv_2109_08398.sepBilinForm`, `Papers.arxiv_2109_08398.sepBilinForm_eq_sum`,
  `Papers.arxiv_2109_08398.sepBilinForm_symm` (Lemma `symmetry`).
- `Papers.arxiv_2109_08398.QuotOneChain`, `Papers.arxiv_2109_08398.sepQuotBilin`,
  `Papers.arxiv_2109_08398.sepQuotBilin_self_eq_zero_iff` (Lemma `lem:innerproduct`),
  `Papers.arxiv_2109_08398.RealQuotOneChain`,
  `Papers.arxiv_2109_08398.instInnerProductSpaceRealQuotOneChain`.
- `Papers.arxiv_2109_08398.sepNormSq`, `Papers.arxiv_2109_08398.sepNorm`,
  `Papers.arxiv_2109_08398.sepNorm_sq_eq_card_sub_sepSet`,
  `Papers.arxiv_2109_08398.isStructurallySubmodular_sublevel_sepNorm` (Proposition, line 986),
  `Papers.arxiv_2109_08398.not_isSubmodular_sepNorm_fin2`,
  `Papers.arxiv_2109_08398.fin3AntisymSepSet`,
  `Papers.arxiv_2109_08398.isStructurallySubmodular_fin3Sublevel`.

## Source correspondence

- `DualityASS.tex` (`arXiv:2109.08398v2`, Section 5):
  - Section 5 setup: `IsAntisymSepSet`, `isAntisymSepSet_iff_isPartialOrientation`.
  - Subsection 5.1 (``): `ZeroChain`, `OneChain`, `TwoChain`, `ZeroCochain`,
    `OneCochain`, `TwoCochain`, `boundaryOne`, `boundaryTwo`, `coboundaryZero`,
    `coboundaryOne`, `gammaZero`, `gammaOne`, ``
    (`boundaryOne_coeff_eq_coboundary_coeff`).
  - Subsection 5.2 (``): `sepBilinForm`, ``
    (`sepBilinForm_eq_sum`, `sepBilinForm_symm`), `` (`QuotOneChain`,
    `sepQuotBilin`, `RealQuotOneChain`), `sepNorm`, Proposition (line 986,
    `isStructurallySubmodular_sublevel_sepNorm`).

## Formalization Notes

None in Section 5.
-/

@[expose] public section

namespace Papers.arxiv_2109_08398

open Combinatorics

/-! ### 1. Antisymmetric Separation Sets and Chain/Cochain Complexes (Section 5.1) -/

section Setup

/-- A set `S` of oriented set separations is *antisymmetric* if it never contains both `s` and
its orientation reverse `SeparationOrder.rev s`. -/
def IsAntisymSepSet {V : Type*} (S : Set (SetSeparation V)) : Prop :=
  ∀ ⦃s : SetSeparation V⦄, s ∈ S → SeparationOrder.rev s ∉ S

/-- Definitional expansion of `IsAntisymSepSet`. -/
theorem isAntisymSepSet_def {V : Type*} (S : Set (SetSeparation V)) :
    IsAntisymSepSet S ↔ ∀ ⦃s : SetSeparation V⦄, s ∈ S → SeparationOrder.rev s ∉ S := Iff.rfl

/-- `IsAntisymSepSet` coincides with `Combinatorics.IsPartialOrientation` on
`SetSeparation V`. -/
theorem isAntisymSepSet_iff_isPartialOrientation {V : Type*} (S : Set (SetSeparation V)) :
    IsAntisymSepSet S ↔ IsPartialOrientation S := Iff.rfl

/-- No separation in an antisymmetric set equals its own reverse. -/
theorem IsAntisymSepSet.ne_rev_of_mem {V : Type*} {S : Set (SetSeparation V)}
    (hS : IsAntisymSepSet S) {s : SetSeparation V} (hs : s ∈ S) :
    s ≠ SeparationOrder.rev s :=
  (isAntisymSepSet_iff_isPartialOrientation S |>.mp hS).ne_rev_of_mem hs

/-- Two elements of an antisymmetric separation set with the same unoriented separation are
equal. -/
theorem IsAntisymSepSet.eq_of_unoriented_eq {V : Type*} {S : Set (SetSeparation V)}
    (hS : IsAntisymSepSet S) {r s : SetSeparation V} (hr : r ∈ S) (hs : s ∈ S)
    (hun : SeparationOrder.unoriented r = SeparationOrder.unoriented s) : r = s := by
  rw [SeparationOrder.unoriented_eq_iff] at hun
  rcases hun with rfl | hrev
  · rfl
  · exact absurd (hrev ▸ hr) (hS hs)

/-- `SetSeparation V` is finite whenever `V` is finite. -/
theorem finite_setSeparation (V : Type*) [Finite V] : Finite (SetSeparation V) :=
  Finite.of_injective (fun s : SetSeparation V ↦ (s.fst, s.snd)) fun _ _ h ↦
    SetSeparation.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

end Setup

section ChainsAndCochains

/-- The free `ℤ`-module `C₀` of `0`-chains with basis `V`. -/
abbrev ZeroChain (V : Type*) : Type _ := V →₀ ℤ

/-- The free `ℤ`-module `C₁` of `1`-chains with basis `S`. -/
abbrev OneChain {V : Type*} (S : Set (SetSeparation V)) : Type _ := S →₀ ℤ

/-- The trivial `ℤ`-module `C₂ = {0}` of `2`-chains with empty basis. -/
abbrev TwoChain : Type := Empty →₀ ℤ

/-- The `ℤ`-module `C⁰ = Hom(C₀, ℤ)` of `0`-cochains. -/
abbrev ZeroCochain (V : Type*) : Type _ := ZeroChain V →ₗ[ℤ] ℤ

/-- The `ℤ`-module `C¹ = Hom(C₁, ℤ)` of `1`-cochains. -/
abbrev OneCochain {V : Type*} (S : Set (SetSeparation V)) : Type _ := OneChain S →ₗ[ℤ] ℤ

/-- The trivial `ℤ`-module `C² = Hom(C₂, ℤ)` of `2`-cochains. -/
abbrev TwoCochain : Type := TwoChain →ₗ[ℤ] ℤ

/-- `C₂` consists solely of `0`. -/
theorem subsingleton_twoChain : Subsingleton TwoChain := by
  refine ⟨fun x y ↦ ?_⟩
  ext e
  exact e.elim

/-- `C²` consists solely of `0`. -/
theorem subsingleton_twoCochain : Subsingleton TwoCochain := by
  refine ⟨fun φ ψ ↦ ?_⟩
  ext e
  exact e.elim

/-- The `2`-boundary homomorphism `∂₂ : C₂ → C₁`, which is identically `0`. -/
noncomputable def boundaryTwo {V : Type*} (S : Set (SetSeparation V)) :
    TwoChain →ₗ[ℤ] OneChain S := 0

/-- Definitional expansion of `boundaryTwo`. -/
theorem boundaryTwo_def {V : Type*} (S : Set (SetSeparation V)) :
    boundaryTwo S = (0 : TwoChain →ₗ[ℤ] OneChain S) := rfl

@[simp]
theorem boundaryTwo_apply {V : Type*} (S : Set (SetSeparation V)) (x : TwoChain) :
    boundaryTwo S x = 0 := rfl

/-- Boundary `0`-chain `∑_{v ∈ B \ A} v - ∑_{v ∈ A \ B} v` of a single separation `s = (A, B)`. -/
noncomputable def sepBoundaryVec (V : Type*) [Fintype V] (s : SetSeparation V) : ZeroChain V :=
  ∑ v : V,
    ((s.snd \ s.fst).indicator (fun v ↦ Finsupp.single v (1 : ℤ)) v -
     (s.fst \ s.snd).indicator (fun v ↦ Finsupp.single v (1 : ℤ)) v)

/-- Pointwise value of `sepBoundaryVec V s` at `v : V`. -/
theorem sepBoundaryVec_apply (V : Type*) [Fintype V] (s : SetSeparation V) (v : V) :
    sepBoundaryVec V s v =
      (s.snd \ s.fst).indicator (fun _ ↦ (1 : ℤ)) v -
      (s.fst \ s.snd).indicator (fun _ ↦ (1 : ℤ)) v := by
  rw [sepBoundaryVec, Finset.sum_apply']
  rw [Finset.sum_eq_single v]
  · simp only [Finsupp.coe_sub, Pi.sub_apply]
    by_cases h1 : v ∈ s.snd \ s.fst <;> by_cases h2 : v ∈ s.fst \ s.snd <;>
      simp [h1, h2]
  · intro w _ hne
    simp only [Finsupp.coe_sub, Pi.sub_apply]
    by_cases h1 : w ∈ s.snd \ s.fst <;> by_cases h2 : w ∈ s.fst \ s.snd <;>
      simp [h1, h2, Finsupp.single_eq_of_ne hne.symm]
  · intro hv
    exact absurd (Finset.mem_univ v) hv

/-- Orientation reversal negates the boundary vector: `∂₁(s*) = -∂₁(s)`. -/
theorem sepBoundaryVec_rev (V : Type*) [Fintype V] (s : SetSeparation V) :
    sepBoundaryVec V (SeparationOrder.rev s) = -sepBoundaryVec V s := by
  ext v
  simp only [Finsupp.coe_neg, Pi.neg_apply, sepBoundaryVec_apply,
    SetSeparation.rev_fst, SetSeparation.rev_snd]
  ring

/-- The `1`-boundary homomorphism `∂₁ : C₁ → C₀`, sending every oriented separation
`s = (A, B) ∈ S` to `∑_{v ∈ B \ A} v - ∑_{v ∈ A \ B} v`. -/
noncomputable def boundaryOne (V : Type*) [Fintype V] (S : Set (SetSeparation V)) :
    OneChain S →ₗ[ℤ] ZeroChain V :=
  Finsupp.lsum ℤ fun s : S ↦ LinearMap.toSpanSingleton ℤ (ZeroChain V) (sepBoundaryVec V s.1)

/-- Definitional expansion of `boundaryOne`. -/
theorem boundaryOne_def (V : Type*) [Fintype V] (S : Set (SetSeparation V)) :
    boundaryOne V S =
      Finsupp.lsum ℤ fun s : S ↦
        LinearMap.toSpanSingleton ℤ (ZeroChain V) (sepBoundaryVec V s.1) := rfl

@[simp]
theorem boundaryOne_single (V : Type*) [Fintype V] (S : Set (SetSeparation V))
    (s : S) (c : ℤ) :
    boundaryOne V S (Finsupp.single s c) = c • sepBoundaryVec V s.1 := by
  rw [boundaryOne_def, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]

/-- Explicit coefficient formula for `∂₁(s)` at `v : V`. -/
theorem boundaryOne_single_apply (V : Type*) [Fintype V] (S : Set (SetSeparation V))
    (s : S) (v : V) :
    (boundaryOne V S (Finsupp.single s 1)) v =
      (s.1.snd \ s.1.fst).indicator (fun _ ↦ (1 : ℤ)) v -
      (s.1.fst \ s.1.snd).indicator (fun _ ↦ (1 : ℤ)) v := by
  rw [boundaryOne_single, one_smul, sepBoundaryVec_apply]

/-- The three-case coefficient formula for `∂₁(A, B)`: `-1` on `A \ B`, `0` on `A ∩ B`, and
`+1` on `B \ A`. -/
theorem boundaryOne_single_coeff (V : Type*) [Fintype V] (S : Set (SetSeparation V))
    (s : S) (v : V) :
    (v ∈ s.1.fst \ s.1.snd → (boundaryOne V S (Finsupp.single s 1)) v = -1) ∧
    (v ∈ s.1.fst ∩ s.1.snd → (boundaryOne V S (Finsupp.single s 1)) v = 0) ∧
    (v ∈ s.1.snd \ s.1.fst → (boundaryOne V S (Finsupp.single s 1)) v = 1) := by
  rw [boundaryOne_single_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hn : v ∉ s.1.snd \ s.1.fst := fun h' ↦ h'.2 h.1
    simp [hn, h]
  · have hn1 : v ∉ s.1.snd \ s.1.fst := fun h' ↦ h'.2 h.1
    have hn2 : v ∉ s.1.fst \ s.1.snd := fun h' ↦ h'.2 h.2
    simp [hn1, hn2]
  · have hn : v ∉ s.1.fst \ s.1.snd := fun h' ↦ h'.2 h.1
    simp [h, hn]

/-- On a singleton `s = (A, B)`, `∂₁(s) = ∑_{v ∈ B \ A} v - ∑_{v ∈ A \ B} v`. -/
theorem boundaryOne_single_eq_sum_sub (V : Type*) [Fintype V] (S : Set (SetSeparation V))
    (s : S) :
    boundaryOne V S (Finsupp.single s 1) =
      (∑ v : V, (s.1.snd \ s.1.fst).indicator (fun v ↦ Finsupp.single v (1 : ℤ)) v) -
      (∑ v : V, (s.1.fst \ s.1.snd).indicator (fun v ↦ Finsupp.single v (1 : ℤ)) v) := by
  rw [boundaryOne_single, one_smul, sepBoundaryVec, Finset.sum_sub_distrib]

/-- Chain-complex identity `∂₁ ∘ ∂₂ = 0`. -/
@[simp]
theorem boundaryOne_comp_boundaryTwo (V : Type*) [Fintype V] (S : Set (SetSeparation V)) :
    (boundaryOne V S).comp (boundaryTwo S) = 0 := by
  rw [boundaryTwo_def, LinearMap.comp_zero]

/-- The `0`-coboundary homomorphism `δ⁰ : C⁰ → C¹`, defined as the dual map of `∂₁`. -/
noncomputable def coboundaryZero (V : Type*) [Fintype V] (S : Set (SetSeparation V)) :
    ZeroCochain V →ₗ[ℤ] OneCochain S :=
  LinearMap.dualMap (boundaryOne V S)

/-- Definitional expansion of `coboundaryZero`. -/
theorem coboundaryZero_def (V : Type*) [Fintype V] (S : Set (SetSeparation V)) :
    coboundaryZero V S = LinearMap.dualMap (boundaryOne V S) := rfl

@[simp]
theorem coboundaryZero_apply (V : Type*) [Fintype V] (S : Set (SetSeparation V))
    (φ : ZeroCochain V) (x : OneChain S) :
    coboundaryZero V S φ x = φ (boundaryOne V S x) := rfl

/-- The `1`-coboundary homomorphism `δ¹ : C¹ → C²`, defined as the dual map of `∂₂`. -/
noncomputable def coboundaryOne {V : Type*} (S : Set (SetSeparation V)) :
    OneCochain S →ₗ[ℤ] TwoCochain :=
  LinearMap.dualMap (boundaryTwo S)

/-- Definitional expansion of `coboundaryOne`. -/
theorem coboundaryOne_def {V : Type*} (S : Set (SetSeparation V)) :
    coboundaryOne S = LinearMap.dualMap (boundaryTwo S) := rfl

@[simp]
theorem coboundaryOne_eq_zero {V : Type*} (S : Set (SetSeparation V)) :
    coboundaryOne S = 0 := by
  ext ψ e
  exact e.elim

/-- Cochain-complex identity `δ¹ ∘ δ⁰ = 0`. -/
theorem coboundaryOne_comp_coboundaryZero (V : Type*) [Fintype V]
    (S : Set (SetSeparation V)) :
    (coboundaryOne S).comp (coboundaryZero V S) = 0 := by
  rw [coboundaryOne_eq_zero, LinearMap.zero_comp]

/-- The canonical isomorphism `γ₀ : C₀ ≃ₗ[ℤ] C⁰` sending `v ↦ φ_v`. -/
noncomputable def gammaZero (V : Type*) [Finite V] : ZeroChain V ≃ₗ[ℤ] ZeroCochain V :=
  (Finsupp.linearEquivFunOnFinite ℤ ℤ V).trans (Finsupp.llift ℤ ℤ ℤ V)

/-- Definitional expansion of `gammaZero`. -/
theorem gammaZero_def (V : Type*) [Finite V] :
    gammaZero V = (Finsupp.linearEquivFunOnFinite ℤ ℤ V).trans (Finsupp.llift ℤ ℤ ℤ V) := rfl

@[simp]
theorem gammaZero_apply (V : Type*) [Finite V] (x y : ZeroChain V) :
    gammaZero V x y = y.sum fun v c ↦ c * x v := rfl

@[simp]
theorem gammaZero_symm_apply (V : Type*) [Finite V] (φ : ZeroCochain V) (v : V) :
    (gammaZero V).symm φ v = φ (Finsupp.single v 1) := rfl

theorem gammaZero_single_eval (V : Type*) [Finite V] (v : V) (z : ZeroChain V) :
    gammaZero V (Finsupp.single v 1) z = z v := by
  rw [gammaZero_apply]
  rw [Finsupp.sum_eq_single v]
  · simp
  · intro w _ hne
    rw [Finsupp.single_eq_of_ne hne, mul_zero]
  · intro _
    simp

theorem gammaZero_single_self (V : Type*) [Finite V] (v : V) :
    gammaZero V (Finsupp.single v 1) (Finsupp.single v 1) = 1 := by
  simp

theorem gammaZero_single_of_ne (V : Type*) [Finite V] {v w : V} (h : v ≠ w) :
    gammaZero V (Finsupp.single v 1) (Finsupp.single w 1) = 0 := by
  simp [Finsupp.single_eq_of_ne h.symm]

theorem gammaZero_single_single (V : Type*) [Finite V] [DecidableEq V] (v w : V) :
    gammaZero V (Finsupp.single v 1) (Finsupp.single w 1) = if v = w then 1 else 0 := by
  split_ifs with h
  · subst h; simp
  · exact gammaZero_single_of_ne V h

/-- Sum formula for `gammaZero V x y` over a `Fintype V`. -/
theorem gammaZero_apply_eq_sum (V : Type*) [Fintype V] (x y : ZeroChain V) :
    gammaZero V x y = ∑ v : V, x v * y v := by
  rw [gammaZero_apply, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
  refine Finset.sum_congr rfl fun v _ ↦ mul_comm _ _

/-- The canonical isomorphism `γ₁ : C₁ ≃ₗ[ℤ] C¹` sending `s ↦ ψ_s`. -/
noncomputable def gammaOne {V : Type*} [Finite V] (S : Set (SetSeparation V)) :
    OneChain S ≃ₗ[ℤ] OneCochain S :=
  have : Finite (SetSeparation V) := finite_setSeparation V
  have : Finite S := Subtype.finite
  (Finsupp.linearEquivFunOnFinite ℤ ℤ S).trans (Finsupp.llift ℤ ℤ ℤ S)

@[simp]
theorem gammaOne_apply {V : Type*} [Finite V] (S : Set (SetSeparation V))
    (x y : OneChain S) :
    gammaOne S x y = y.sum fun s c ↦ c * x s := rfl

@[simp]
theorem gammaOne_symm_apply {V : Type*} [Finite V] (S : Set (SetSeparation V))
    (ψ : OneCochain S) (s : S) :
    (gammaOne S).symm ψ s = ψ (Finsupp.single s 1) := rfl

theorem gammaOne_single_eval {V : Type*} [Finite V] (S : Set (SetSeparation V))
    (s : S) (x : OneChain S) :
    gammaOne S (Finsupp.single s 1) x = x s := by
  rw [gammaOne_apply]
  rw [Finsupp.sum_eq_single s]
  · simp
  · intro t _ hne
    rw [Finsupp.single_eq_of_ne hne, mul_zero]
  · intro _
    simp

theorem gammaOne_single_self {V : Type*} [Finite V] (S : Set (SetSeparation V)) (s : S) :
    gammaOne S (Finsupp.single s 1) (Finsupp.single s 1) = 1 := by
  simp

theorem gammaOne_single_of_ne {V : Type*} [Finite V] (S : Set (SetSeparation V))
    {s t : S} (h : s ≠ t) :
    gammaOne S (Finsupp.single s 1) (Finsupp.single t 1) = 0 := by
  simp [Finsupp.single_eq_of_ne h.symm]

theorem gammaOne_single_single {V : Type*} [Finite V] (S : Set (SetSeparation V))
    [DecidableEq S] (s t : S) :
    gammaOne S (Finsupp.single s 1) (Finsupp.single t 1) = if s = t then 1 else 0 := by
  split_ifs with h
  · subst h; simp
  · exact gammaOne_single_of_ne S h

/-- The `0`-cochain `φ_{∂x} := (γ₀ ∘ ∂₁)(x)`. -/
noncomputable def cochainOfBoundary (V : Type*) [Fintype V] (S : Set (SetSeparation V)) :
    OneChain S →ₗ[ℤ] ZeroCochain V :=
  (gammaZero V).toLinearMap.comp (boundaryOne V S)

/-- Definitional expansion of `cochainOfBoundary`. -/
theorem cochainOfBoundary_def (V : Type*) [Fintype V] (S : Set (SetSeparation V)) :
    cochainOfBoundary V S = (gammaZero V).toLinearMap.comp (boundaryOne V S) := rfl

@[simp]
theorem cochainOfBoundary_apply (V : Type*) [Fintype V] (S : Set (SetSeparation V))
    (x : OneChain S) :
    cochainOfBoundary V S x = gammaZero V (boundaryOne V S x) := rfl

/-- The `1`-cochain `ψ_{∂x} := (δ⁰ ∘ γ₀ ∘ ∂₁)(x)`. -/
noncomputable def coboundaryOfBoundary (V : Type*) [Fintype V] (S : Set (SetSeparation V)) :
    OneChain S →ₗ[ℤ] OneCochain S :=
  (coboundaryZero V S).comp (cochainOfBoundary V S)

/-- Definitional expansion of `coboundaryOfBoundary`. -/
theorem coboundaryOfBoundary_def (V : Type*) [Fintype V] (S : Set (SetSeparation V)) :
    coboundaryOfBoundary V S = (coboundaryZero V S).comp (cochainOfBoundary V S) := rfl

@[simp]
theorem coboundaryOfBoundary_apply (V : Type*) [Fintype V] (S : Set (SetSeparation V))
    (x : OneChain S) :
    coboundaryOfBoundary V S x = coboundaryZero V S (cochainOfBoundary V S x) := rfl

/-- Compatibility of `φ_{∂x}` with `φ_v` when `∂₁ x = v`. -/
theorem cochainOfBoundary_eq_basis_of_boundaryOne_eq_single (V : Type*) [Fintype V]
    (S : Set (SetSeparation V)) {x : OneChain S} {v : V}
    (hx : boundaryOne V S x = Finsupp.single v 1) :
    cochainOfBoundary V S x = gammaZero V (Finsupp.single v 1) := by
  rw [cochainOfBoundary_apply, hx]

/-- Proposition (``): for every `v : V` and `s : S`, the coefficient of `v` in
`∂₁(s)` equals the coefficient of `s` in `(γ₁⁻¹ ∘ δ⁰ ∘ γ₀)(v)`. -/
theorem boundaryOne_coeff_eq_coboundary_coeff (V : Type*) [Fintype V]
    (S : Set (SetSeparation V)) (v : V) (s : S) :
    (boundaryOne V S (Finsupp.single s 1)) v =
      ((gammaOne S).symm (coboundaryZero V S (gammaZero V (Finsupp.single v 1)))) s := by
  rw [gammaOne_symm_apply, coboundaryZero_apply, gammaZero_single_eval]

end ChainsAndCochains

/-! ### 2. The Boundary Bilinear Form and Quotient Inner Product (Section 5.2) -/

section BilinearFormAndQuotient

/-- The boundary bilinear form `⟨x, y⟩_∂ := ψ_{∂x}(y) = (δ⁰(γ₀(∂₁ x)))(y)` on `C₁`. -/
noncomputable def sepBilinForm (V : Type*) [Fintype V] (S : Set (SetSeparation V)) :
    LinearMap.BilinForm ℤ (OneChain S) :=
  (coboundaryZero V S).comp ((gammaZero V).toLinearMap.comp (boundaryOne V S))

/-- Definitional expansion of `sepBilinForm`. -/
theorem sepBilinForm_def (V : Type*) [Fintype V] (S : Set (SetSeparation V)) :
    sepBilinForm V S =
      (coboundaryZero V S).comp ((gammaZero V).toLinearMap.comp (boundaryOne V S)) := rfl

@[simp]
theorem sepBilinForm_apply (V : Type*) [Fintype V] (S : Set (SetSeparation V))
    (x y : OneChain S) :
    sepBilinForm V S x y = coboundaryZero V S (gammaZero V (boundaryOne V S x)) y := rfl

/-- Lemma (``), dot-product expansion:
`⟨x, y⟩_∂ = ∑_{v ∈ V} (∂₁ x)(v) * (∂₁ y)(v)`. -/
theorem sepBilinForm_eq_sum (V : Type*) [Fintype V] (S : Set (SetSeparation V))
    (x y : OneChain S) :
    sepBilinForm V S x y = ∑ v : V, (boundaryOne V S x) v * (boundaryOne V S y) v := by
  rw [sepBilinForm_apply, coboundaryZero_apply, gammaZero_apply_eq_sum]

/-- Lemma (``), symmetry: `⟨x, y⟩_∂ = ⟨y, x⟩_∂`. -/
theorem sepBilinForm_symm (V : Type*) [Fintype V] (S : Set (SetSeparation V))
    (x y : OneChain S) :
    sepBilinForm V S x y = sepBilinForm V S y x := by
  rw [sepBilinForm_eq_sum, sepBilinForm_eq_sum]
  refine Finset.sum_congr rfl fun v _ ↦ mul_comm _ _

/-- `sepBilinForm V S` is symmetric as a `LinearMap.BilinForm`. -/
theorem sepBilinForm_isSymm (V : Type*) [Fintype V] (S : Set (SetSeparation V)) :
    (sepBilinForm V S).IsSymm :=
  ⟨sepBilinForm_symm V S⟩

/-- `sepBilinForm V S` is nonnegative on the diagonal. -/
theorem sepBilinForm_nonneg (V : Type*) [Fintype V] (S : Set (SetSeparation V))
    (x : OneChain S) :
    0 ≤ sepBilinForm V S x x := by
  rw [sepBilinForm_eq_sum]
  exact Finset.sum_nonneg fun v _ ↦ mul_self_nonneg _

/-- `sepBilinForm V S` is positive semidefinite. -/
theorem sepBilinForm_isPosSemidef (V : Type*) [Fintype V] (S : Set (SetSeparation V)) :
    (sepBilinForm V S).IsPosSemidef :=
  ⟨sepBilinForm_isSymm V S, ⟨sepBilinForm_nonneg V S⟩⟩

/-- The diagonal form `⟨x, x⟩_∂` vanishes if and only if `x ∈ Ker ∂₁`. -/
theorem sepBilinForm_self_eq_zero_iff (V : Type*) [Fintype V] (S : Set (SetSeparation V))
    (x : OneChain S) :
    sepBilinForm V S x x = 0 ↔ x ∈ LinearMap.ker (boundaryOne V S) := by
  rw [sepBilinForm_eq_sum, LinearMap.mem_ker]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun v _ ↦ mul_self_nonneg _)]
  constructor
  · intro h
    ext v
    exact mul_self_eq_zero.mp (h v (Finset.mem_univ v))
  · intro h v _
    simp [h]

/-- The quotient `1`-chain module `C₁ / Ker ∂₁`. -/
abbrev QuotOneChain (V : Type*) [Fintype V] (S : Set (SetSeparation V)) : Type _ :=
  OneChain S ⧸ LinearMap.ker (boundaryOne V S)

/-- Descent of `∂₁` to an injective linear map `C₁ / Ker ∂₁ →ₗ[ℤ] C₀`. -/
noncomputable def quotBoundaryOne (V : Type*) [Fintype V] (S : Set (SetSeparation V)) :
    QuotOneChain V S →ₗ[ℤ] ZeroChain V :=
  (LinearMap.ker (boundaryOne V S)).liftQ (boundaryOne V S) le_rfl

/-- Definitional expansion of `quotBoundaryOne`. -/
theorem quotBoundaryOne_def (V : Type*) [Fintype V] (S : Set (SetSeparation V)) :
    quotBoundaryOne V S =
      (LinearMap.ker (boundaryOne V S)).liftQ (boundaryOne V S) le_rfl := rfl

@[simp]
theorem quotBoundaryOne_mk (V : Type*) [Fintype V] (S : Set (SetSeparation V))
    (x : OneChain S) :
    quotBoundaryOne V S (Submodule.Quotient.mk x) = boundaryOne V S x := rfl

/-- `quotBoundaryOne V S` is injective on `C₁ / Ker ∂₁`. -/
theorem quotBoundaryOne_injective (V : Type*) [Fintype V] (S : Set (SetSeparation V)) :
    Function.Injective (quotBoundaryOne V S) := by
  rw [← LinearMap.ker_eq_bot, quotBoundaryOne_def, Submodule.ker_liftQ]
  simp

/-- The bilinear form `⟨[x], [y]⟩_∂` descended onto `C₁ / Ker ∂₁`. -/
noncomputable def sepQuotBilin (V : Type*) [Fintype V] (S : Set (SetSeparation V)) :
    LinearMap.BilinForm ℤ (QuotOneChain V S) :=
  ((LinearMap.llcomp ℤ (QuotOneChain V S) (ZeroChain V) ℤ).flip (quotBoundaryOne V S)).comp
    ((gammaZero V).toLinearMap.comp (quotBoundaryOne V S))

/-- Definitional expansion of `sepQuotBilin`. -/
theorem sepQuotBilin_def (V : Type*) [Fintype V] (S : Set (SetSeparation V)) :
    sepQuotBilin V S =
      ((LinearMap.llcomp ℤ (QuotOneChain V S) (ZeroChain V) ℤ).flip (quotBoundaryOne V S)).comp
        ((gammaZero V).toLinearMap.comp (quotBoundaryOne V S)) := rfl

@[simp]
theorem sepQuotBilin_mk (V : Type*) [Fintype V] (S : Set (SetSeparation V))
    (x y : OneChain S) :
    sepQuotBilin V S (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      sepBilinForm V S x y := rfl

/-- Dot-product expansion of `sepQuotBilin` on `C₁ / Ker ∂₁`. -/
theorem sepQuotBilin_eq_sum (V : Type*) [Fintype V] (S : Set (SetSeparation V))
    (q₁ q₂ : QuotOneChain V S) :
    sepQuotBilin V S q₁ q₂ =
      ∑ v : V, quotBoundaryOne V S q₁ v * quotBoundaryOne V S q₂ v := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
  exact sepBilinForm_eq_sum V S x y

/-- Lemma (``), symmetry on `C₁ / Ker ∂₁`. -/
theorem sepQuotBilin_symm (V : Type*) [Fintype V] (S : Set (SetSeparation V))
    (q₁ q₂ : QuotOneChain V S) :
    sepQuotBilin V S q₁ q₂ = sepQuotBilin V S q₂ q₁ := by
  rw [sepQuotBilin_eq_sum, sepQuotBilin_eq_sum]
  refine Finset.sum_congr rfl fun v _ ↦ mul_comm _ _

/-- `sepQuotBilin V S` is symmetric as a `LinearMap.BilinForm`. -/
theorem sepQuotBilin_isSymm (V : Type*) [Fintype V] (S : Set (SetSeparation V)) :
    (sepQuotBilin V S).IsSymm :=
  ⟨sepQuotBilin_symm V S⟩

/-- Lemma (``), nonnegativity on `C₁ / Ker ∂₁`. -/
theorem sepQuotBilin_nonneg (V : Type*) [Fintype V] (S : Set (SetSeparation V))
    (q : QuotOneChain V S) :
    0 ≤ sepQuotBilin V S q q := by
  rw [sepQuotBilin_eq_sum]
  exact Finset.sum_nonneg fun v _ ↦ mul_self_nonneg _

/-- `sepQuotBilin V S` is positive semidefinite. -/
theorem sepQuotBilin_isPosSemidef (V : Type*) [Fintype V] (S : Set (SetSeparation V)) :
    (sepQuotBilin V S).IsPosSemidef :=
  ⟨sepQuotBilin_isSymm V S, ⟨sepQuotBilin_nonneg V S⟩⟩

/-- Lemma (``), positive definiteness on `C₁ / Ker ∂₁`:
`⟨q, q⟩_∂ = 0 ↔ q = 0`. -/
theorem sepQuotBilin_self_eq_zero_iff (V : Type*) [Fintype V] (S : Set (SetSeparation V))
    (q : QuotOneChain V S) :
    sepQuotBilin V S q q = 0 ↔ q = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [sepQuotBilin_mk, sepBilinForm_self_eq_zero_iff, Submodule.Quotient.mk_eq_zero]

/-- Strict positivity `0 < ⟨q, q⟩_∂` for every nonzero `q : C₁ / Ker ∂₁`. -/
theorem sepQuotBilin_self_pos (V : Type*) [Fintype V] (S : Set (SetSeparation V))
    {q : QuotOneChain V S} (hq : q ≠ 0) :
    0 < sepQuotBilin V S q q :=
  lt_of_le_of_ne (sepQuotBilin_nonneg V S q)
    (fun h ↦ hq ((sepQuotBilin_self_eq_zero_iff V S q).mp h.symm))

end BilinearFormAndQuotient

/-! ### 3. Real Inner Product Space Carrier on `C₁(ℝ) / Ker ∂₁` -/

section RealInnerProductCarrier

/-- Real `1`-chains `C₁(S; ℝ) := S →₀ ℝ`. -/
abbrev RealOneChain {V : Type*} (S : Set (SetSeparation V)) : Type _ := S →₀ ℝ

/-- Real boundary `0`-chain for a single separation `s = (A, B)`. -/
noncomputable def realSepBoundaryVec (V : Type*) [Fintype V] (s : SetSeparation V) :
    V →₀ ℝ :=
  ∑ v : V,
    ((s.snd \ s.fst).indicator (fun v ↦ Finsupp.single v (1 : ℝ)) v -
     (s.fst \ s.snd).indicator (fun v ↦ Finsupp.single v (1 : ℝ)) v)

/-- Pointwise value of `realSepBoundaryVec V s` at `v : V`. -/
theorem realSepBoundaryVec_apply (V : Type*) [Fintype V] (s : SetSeparation V) (v : V) :
    realSepBoundaryVec V s v =
      (s.snd \ s.fst).indicator (fun _ ↦ (1 : ℝ)) v -
      (s.fst \ s.snd).indicator (fun _ ↦ (1 : ℝ)) v := by
  rw [realSepBoundaryVec, Finset.sum_apply']
  rw [Finset.sum_eq_single v]
  · simp only [Finsupp.coe_sub, Pi.sub_apply]
    by_cases h1 : v ∈ s.snd \ s.fst <;> by_cases h2 : v ∈ s.fst \ s.snd <;>
      simp [h1, h2]
  · intro w _ hne
    simp only [Finsupp.coe_sub, Pi.sub_apply]
    by_cases h1 : w ∈ s.snd \ s.fst <;> by_cases h2 : w ∈ s.fst \ s.snd <;>
      simp [h1, h2, Finsupp.single_eq_of_ne hne.symm]
  · intro hv
    exact absurd (Finset.mem_univ v) hv

/-- The real `1`-boundary map `∂₁ : C₁(S; ℝ) →ₗ[ℝ] (V →₀ ℝ)`. -/
noncomputable def realBoundaryOne (V : Type*) [Fintype V] (S : Set (SetSeparation V)) :
    RealOneChain S →ₗ[ℝ] (V →₀ ℝ) :=
  Finsupp.lsum ℝ fun s : S ↦ LinearMap.toSpanSingleton ℝ (V →₀ ℝ) (realSepBoundaryVec V s.1)

/-- Definitional expansion of `realBoundaryOne`. -/
theorem realBoundaryOne_def (V : Type*) [Fintype V] (S : Set (SetSeparation V)) :
    realBoundaryOne V S =
      Finsupp.lsum ℝ fun s : S ↦
        LinearMap.toSpanSingleton ℝ (V →₀ ℝ) (realSepBoundaryVec V s.1) := rfl

@[simp]
theorem realBoundaryOne_single (V : Type*) [Fintype V] (S : Set (SetSeparation V))
    (s : S) (c : ℝ) :
    realBoundaryOne V S (Finsupp.single s c) = c • realSepBoundaryVec V s.1 := by
  rw [realBoundaryOne_def, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]

theorem realBoundaryOne_single_apply (V : Type*) [Fintype V] (S : Set (SetSeparation V))
    (s : S) (v : V) :
    (realBoundaryOne V S (Finsupp.single s 1)) v =
      (s.1.snd \ s.1.fst).indicator (fun _ ↦ (1 : ℝ)) v -
      (s.1.fst \ s.1.snd).indicator (fun _ ↦ (1 : ℝ)) v := by
  rw [realBoundaryOne_single, one_smul, realSepBoundaryVec_apply]

theorem realSepBoundaryVec_eq_mapRange (V : Type*) [Fintype V] (s : SetSeparation V) :
    realSepBoundaryVec V s = (sepBoundaryVec V s).mapRange Int.cast Int.cast_zero := by
  ext v
  rw [Finsupp.mapRange_apply, sepBoundaryVec_apply, realSepBoundaryVec_apply]
  by_cases h1 : v ∈ s.snd \ s.fst <;> by_cases h2 : v ∈ s.fst \ s.snd <;>
    simp [h1, h2]

/-- Base change from integer `1`-chains to real `1`-chains commutes with `∂₁`. -/
theorem realBoundaryOne_mapRange_intCast (V : Type*) [Fintype V]
    (S : Set (SetSeparation V)) (x : OneChain S) :
    realBoundaryOne V S (x.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero) =
      (boundaryOne V S x).mapRange (Int.cast : ℤ → ℝ) Int.cast_zero := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    have hf' : (f + g).mapRange (Int.cast : ℤ → ℝ) Int.cast_zero =
        f.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero +
          g.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero := by
      ext s; simp
    have hb' : (boundaryOne V S f + boundaryOne V S g).mapRange (Int.cast : ℤ → ℝ) Int.cast_zero =
        (boundaryOne V S f).mapRange (Int.cast : ℤ → ℝ) Int.cast_zero +
          (boundaryOne V S g).mapRange (Int.cast : ℤ → ℝ) Int.cast_zero := by
      ext v; simp
    rw [hf', map_add, hf, hg, map_add, hb']
  | single s c =>
    have hs : (Finsupp.single s c).mapRange (Int.cast : ℤ → ℝ) Int.cast_zero =
        Finsupp.single s (c : ℝ) := by
      ext t; simp
    rw [hs, realBoundaryOne_single, boundaryOne_single, realSepBoundaryVec_eq_mapRange]
    ext v
    simp

/-- Wrapper carrier for the real quotient `1`-chain space `C₁(S; ℝ) / Ker ∂₁`, equipped with a
canonical `InnerProductSpace ℝ` instance. -/
structure RealQuotOneChain (V : Type*) [Fintype V] (S : Set (SetSeparation V)) where
  /-- Underlying equivalence class in `(S →₀ ℝ) ⧸ LinearMap.ker (realBoundaryOne V S)`. -/
  toQuot : RealOneChain S ⧸ LinearMap.ker (realBoundaryOne V S)

theorem RealQuotOneChain.ext {V : Type*} [Fintype V] {S : Set (SetSeparation V)}
    {x y : RealQuotOneChain V S} (h : x.toQuot = y.toQuot) : x = y := by
  cases x; cases y; cases h; rfl

/-- Canonical quotient map `C₁(S; ℝ) → RealQuotOneChain V S`. -/
noncomputable def RealQuotOneChain.mkQ {V : Type*} [Fintype V] {S : Set (SetSeparation V)}
    (x : RealOneChain S) : RealQuotOneChain V S :=
  ⟨Submodule.Quotient.mk x⟩

/-- Definitional expansion of `RealQuotOneChain.mkQ`. -/
theorem RealQuotOneChain.mkQ_def {V : Type*} [Fintype V] {S : Set (SetSeparation V)}
    (x : RealOneChain S) :
    RealQuotOneChain.mkQ (V := V) (S := S) x = ⟨Submodule.Quotient.mk x⟩ := rfl

@[simp]
theorem RealQuotOneChain.toQuot_mkQ {V : Type*} [Fintype V] {S : Set (SetSeparation V)}
    (x : RealOneChain S) :
    (RealQuotOneChain.mkQ (V := V) (S := S) x).toQuot = Submodule.Quotient.mk x := rfl

theorem RealQuotOneChain.mkQ_surjective (V : Type*) [Fintype V] (S : Set (SetSeparation V)) :
    Function.Surjective (RealQuotOneChain.mkQ (V := V) (S := S)) := by
  rintro ⟨q⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact ⟨x, rfl⟩

noncomputable instance instAddCommGroupRealQuotOneChain (V : Type*) [Fintype V]
    (S : Set (SetSeparation V)) : AddCommGroup (RealQuotOneChain V S) :=
  let e : RealQuotOneChain V S ≃ (RealOneChain S ⧸ LinearMap.ker (realBoundaryOne V S)) :=
    { toFun := RealQuotOneChain.toQuot
      invFun := RealQuotOneChain.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  e.addCommGroup

noncomputable instance instModuleRealQuotOneChain (V : Type*) [Fintype V]
    (S : Set (SetSeparation V)) : Module ℝ (RealQuotOneChain V S) where
  smul r x := ⟨r • x.toQuot⟩
  one_smul _ := RealQuotOneChain.ext (one_smul ℝ _)
  mul_smul _ _ _ := RealQuotOneChain.ext (mul_smul _ _ _)
  smul_zero _ := RealQuotOneChain.ext (smul_zero _)
  smul_add _ _ _ := RealQuotOneChain.ext (smul_add _ _ _)
  add_smul _ _ _ := RealQuotOneChain.ext (add_smul _ _ _)
  zero_smul x := RealQuotOneChain.ext (zero_smul ℝ x.toQuot)

/-- Linear equivalence between `RealQuotOneChain V S` and
`RealOneChain S ⧸ LinearMap.ker (realBoundaryOne V S)`. -/
noncomputable def RealQuotOneChain.quotEquiv (V : Type*) [Fintype V]
    (S : Set (SetSeparation V)) :
    RealQuotOneChain V S ≃ₗ[ℝ]
      (RealOneChain S ⧸ LinearMap.ker (realBoundaryOne V S)) where
  toFun := RealQuotOneChain.toQuot
  invFun q := ⟨q⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Descent of `realBoundaryOne` to an injective linear map
`RealQuotOneChain V S →ₗ[ℝ] (V →₀ ℝ)`. -/
noncomputable def realQuotBoundaryOne (V : Type*) [Fintype V] (S : Set (SetSeparation V)) :
    RealQuotOneChain V S →ₗ[ℝ] (V →₀ ℝ) :=
  ((LinearMap.ker (realBoundaryOne V S)).liftQ (realBoundaryOne V S) le_rfl).comp
    (RealQuotOneChain.quotEquiv V S).toLinearMap

/-- Definitional expansion of `realQuotBoundaryOne`. -/
theorem realQuotBoundaryOne_def (V : Type*) [Fintype V] (S : Set (SetSeparation V)) :
    realQuotBoundaryOne V S =
      ((LinearMap.ker (realBoundaryOne V S)).liftQ (realBoundaryOne V S) le_rfl).comp
        (RealQuotOneChain.quotEquiv V S).toLinearMap := rfl

@[simp]
theorem realQuotBoundaryOne_mkQ (V : Type*) [Fintype V] (S : Set (SetSeparation V))
    (x : RealOneChain S) :
    realQuotBoundaryOne V S (RealQuotOneChain.mkQ x) = realBoundaryOne V S x := rfl

/-- `realQuotBoundaryOne V S` is injective. -/
theorem realQuotBoundaryOne_injective (V : Type*) [Fintype V] (S : Set (SetSeparation V)) :
    Function.Injective (realQuotBoundaryOne V S) := by
  rw [realQuotBoundaryOne_def, LinearMap.coe_comp, LinearEquiv.coe_coe]
  refine Function.Injective.comp ?_ (RealQuotOneChain.quotEquiv V S).injective
  rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ]
  simp

noncomputable instance instInnerRealQuotOneChain (V : Type*) [Fintype V]
    (S : Set (SetSeparation V)) : Inner ℝ (RealQuotOneChain V S) where
  inner x y := ∑ v : V, realQuotBoundaryOne V S x v * realQuotBoundaryOne V S y v

/-- `InnerProductSpace.Core` witnessing symmetry, nonnegativity, bilinearity, and positive
definiteness of the separation inner product on `RealQuotOneChain V S`. -/
@[instance_reducible]
noncomputable def realQuotOneChainCore (V : Type*) [Fintype V]
    (S : Set (SetSeparation V)) :
    InnerProductSpace.Core ℝ (RealQuotOneChain V S) where
  toInner := instInnerRealQuotOneChain V S
  conj_inner_symm x y := by
    change ∑ v : V, realQuotBoundaryOne V S y v * realQuotBoundaryOne V S x v =
      ∑ v : V, realQuotBoundaryOne V S x v * realQuotBoundaryOne V S y v
    exact Finset.sum_congr rfl fun v _ ↦ mul_comm _ _
  re_inner_nonneg x := by
    change 0 ≤ ∑ v : V, realQuotBoundaryOne V S x v * realQuotBoundaryOne V S x v
    exact Finset.sum_nonneg fun v _ ↦ mul_self_nonneg _
  add_left x y z := by
    change ∑ v : V, (realQuotBoundaryOne V S (x + y)) v * realQuotBoundaryOne V S z v =
      (∑ v : V, realQuotBoundaryOne V S x v * realQuotBoundaryOne V S z v) +
      (∑ v : V, realQuotBoundaryOne V S y v * realQuotBoundaryOne V S z v)
    simp only [map_add, Finsupp.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  smul_left x y r := by
    change ∑ v : V, (realQuotBoundaryOne V S (r • x)) v * realQuotBoundaryOne V S y v =
      r * ∑ v : V, realQuotBoundaryOne V S x v * realQuotBoundaryOne V S y v
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
      Finset.mul_sum]
  definite x hx := by
    change ∑ v : V, realQuotBoundaryOne V S x v * realQuotBoundaryOne V S x v = 0 at hx
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun v _ ↦ mul_self_nonneg _)] at hx
    apply realQuotBoundaryOne_injective V S
    rw [map_zero]
    ext v
    exact mul_self_eq_zero.mp (hx v (Finset.mem_univ v))

noncomputable instance instNormedAddCommGroupRealQuotOneChain (V : Type*) [Fintype V]
    (S : Set (SetSeparation V)) : NormedAddCommGroup (RealQuotOneChain V S) :=
  (realQuotOneChainCore V S).toNormedAddCommGroup

noncomputable instance instInnerProductSpaceRealQuotOneChain (V : Type*) [Fintype V]
    (S : Set (SetSeparation V)) : InnerProductSpace ℝ (RealQuotOneChain V S) where
  norm_sq_eq_re_inner x := by
    have hnorm : ‖x‖ = Real.sqrt (∑ v : V,
        realQuotBoundaryOne V S x v * realQuotBoundaryOne V S x v) := rfl
    have hnn : 0 ≤ ∑ v : V,
        realQuotBoundaryOne V S x v * realQuotBoundaryOne V S x v :=
      (realQuotOneChainCore V S).re_inner_nonneg x
    rw [hnorm, Real.sq_sqrt hnn]
    rfl
  conj_inner_symm := (realQuotOneChainCore V S).conj_inner_symm
  add_left := (realQuotOneChainCore V S).add_left
  smul_left := (realQuotOneChainCore V S).smul_left
  norm_smul_le r x := by
    have hnorm_rx : ‖r • x‖ = Real.sqrt (∑ v : V,
        realQuotBoundaryOne V S (r • x) v * realQuotBoundaryOne V S (r • x) v) := rfl
    have hnorm_x : ‖x‖ = Real.sqrt (∑ v : V,
        realQuotBoundaryOne V S x v * realQuotBoundaryOne V S x v) := rfl
    have hsum : (∑ v : V,
        realQuotBoundaryOne V S (r • x) v * realQuotBoundaryOne V S (r • x) v) =
        r ^ 2 * ∑ v : V, realQuotBoundaryOne V S x v * realQuotBoundaryOne V S x v := by
      simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      ring
    rw [hnorm_rx, hnorm_x, hsum, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]
    rfl

@[simp]
theorem realQuotOneChain_inner_mkQ (V : Type*) [Fintype V] (S : Set (SetSeparation V))
    (x y : RealOneChain S) :
    @inner ℝ _ _ (RealQuotOneChain.mkQ x) (RealQuotOneChain.mkQ y) =
      ∑ v : V, realBoundaryOne V S x v * realBoundaryOne V S y v := rfl

/-- On integral `1`-chains, the real inner product on `RealQuotOneChain V S` agrees with
`sepBilinForm V S`. -/
theorem realQuotOneChain_inner_intCast (V : Type*) [Fintype V] (S : Set (SetSeparation V))
    (x y : OneChain S) :
    @inner ℝ _ _
        (RealQuotOneChain.mkQ (x.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero))
        (RealQuotOneChain.mkQ (y.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero)) =
      (sepBilinForm V S x y : ℝ) := by
  rw [realQuotOneChain_inner_mkQ, sepBilinForm_eq_sum]
  push_cast
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [realBoundaryOne_mapRange_intCast, realBoundaryOne_mapRange_intCast,
    Finsupp.mapRange_apply, Finsupp.mapRange_apply]

end RealInnerProductCarrier

/-! ### 4. Separation Norm and Structural Submodularity (Section 5.2, Lines 972–991) -/

section SeparationNorm

/-- Squared separation norm `‖s‖² = ⟨s, s⟩_∂` on `SetSeparation V`. -/
noncomputable def sepNormSq {V : Type*} [Fintype V] (s : SetSeparation V) : ℝ :=
  (sepBilinForm V {s} (Finsupp.single ⟨s, Set.mem_singleton s⟩ 1)
    (Finsupp.single ⟨s, Set.mem_singleton s⟩ 1) : ℝ)

/-- Definitional expansion of `sepNormSq`. -/
theorem sepNormSq_def {V : Type*} [Fintype V] (s : SetSeparation V) :
    sepNormSq s =
      (sepBilinForm V {s} (Finsupp.single ⟨s, Set.mem_singleton s⟩ 1)
        (Finsupp.single ⟨s, Set.mem_singleton s⟩ 1) : ℝ) := rfl

/-- The separation norm `‖s‖ = √⟨s, s⟩_∂`. -/
noncomputable def sepNorm {V : Type*} [Fintype V] (s : SetSeparation V) : ℝ :=
  Real.sqrt (sepNormSq s)

/-- Definitional expansion of `sepNorm`. -/
theorem sepNorm_def {V : Type*} [Fintype V] (s : SetSeparation V) :
    sepNorm s = Real.sqrt (sepNormSq s) := rfl

theorem sepNorm_nonneg {V : Type*} [Fintype V] (s : SetSeparation V) : 0 ≤ sepNorm s :=
  Real.sqrt_nonneg _

/-- `‖s‖²` equals `⟨s, s⟩_∂` inside any ambient separation set `S` containing `s`. -/
theorem sepNorm_sq_eq_sepBilinForm {V : Type*} [Fintype V] {S : Set (SetSeparation V)}
    (s : S) :
    (sepNorm s.1) ^ 2 = (sepBilinForm V S (Finsupp.single s 1) (Finsupp.single s 1) : ℝ) := by
  have hnn : 0 ≤ sepNormSq s.1 := by
    rw [sepNormSq_def]
    exact_mod_cast sepBilinForm_nonneg V {s.1} _
  rw [sepNorm_def, Real.sq_sqrt hnn, sepNormSq_def]
  rw [sepBilinForm_eq_sum, sepBilinForm_eq_sum]
  push_cast
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [boundaryOne_single_apply, boundaryOne_single_apply]

/-- `‖s‖²` equals `|V| - |s.fst ∩ s.snd|`. -/
theorem sepNorm_sq_eq_card_sub_sepSet {V : Type*} [Fintype V] (s : SetSeparation V) :
    (sepNorm s) ^ 2 = (Fintype.card V : ℝ) - (s.sepSet.ncard : ℝ) := by
  classical
  have hsq : (sepNorm s) ^ 2 =
      (sepBilinForm V {s} (Finsupp.single ⟨s, Set.mem_singleton s⟩ 1)
        (Finsupp.single ⟨s, Set.mem_singleton s⟩ 1) : ℝ) :=
    sepNorm_sq_eq_sepBilinForm ⟨s, Set.mem_singleton s⟩
  rw [hsq, sepBilinForm_eq_sum]
  push_cast
  have hncard : (s.sepSet.ncard : ℝ) =
      ∑ v : V, if v ∈ s.fst ∩ s.snd then (1 : ℝ) else 0 := by
    have h1 : s.sepSet.ncard = (Finset.univ.filter (fun v ↦ v ∈ s.fst ∩ s.snd)).card := by
      rw [SetSeparation.sepSet_def, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      congr 1
      ext v
      simp
    rw [h1, Finset.card_filter]
    push_cast
    rfl
  have hcard : (Fintype.card V : ℝ) = ∑ _v : V, (1 : ℝ) := by simp
  rw [hncard, hcard, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [boundaryOne_single_apply]
  rcases s.mem_fst_or_snd v with ha | hb
  · by_cases hb : v ∈ s.snd
    · have h1 : v ∉ s.snd \ s.fst := fun h ↦ h.2 ha
      have h2 : v ∉ s.fst \ s.snd := fun h ↦ h.2 hb
      simp [ha, hb, h1, h2]
    · have h1 : v ∉ s.snd \ s.fst := fun h ↦ hb h.1
      have h2 : v ∈ s.fst \ s.snd := ⟨ha, hb⟩
      simp [ha, hb, h1, h2]
  · by_cases ha : v ∈ s.fst
    · have h1 : v ∉ s.snd \ s.fst := fun h ↦ h.2 ha
      have h2 : v ∉ s.fst \ s.snd := fun h ↦ h.2 hb
      simp [ha, hb, h1, h2]
    · have h1 : v ∈ s.snd \ s.fst := ⟨hb, ha⟩
      have h2 : v ∉ s.fst \ s.snd := fun h ↦ ha h.1
      simp [ha, hb, h1, h2]

/-- `sepNormSq s = |V| - |s.fst ∩ s.snd|`. -/
theorem sepNormSq_eq_card_sub_sepSet {V : Type*} [Fintype V] (s : SetSeparation V) :
    sepNormSq s = (Fintype.card V : ℝ) - (s.sepSet.ncard : ℝ) := by
  have hnn : 0 ≤ sepNormSq s := by
    rw [sepNormSq_def]
    exact_mod_cast sepBilinForm_nonneg V {s} _
  rw [← sepNorm_sq_eq_card_sub_sepSet, sepNorm_def, Real.sq_sqrt hnn]

/-- Explicit square-root formula `‖s‖ = √(|V| - |A ∩ B|)`. -/
theorem sepNorm_eq_sqrt_card_sub_sepSet {V : Type*} [Fintype V] (s : SetSeparation V) :
    sepNorm s = Real.sqrt ((Fintype.card V : ℝ) - (s.sepSet.ncard : ℝ)) := by
  rw [sepNorm_def, sepNormSq_eq_card_sub_sepSet]

/-- On a singleton `s ∈ S`, the norm in `RealQuotOneChain V S` equals `sepNorm s.1`. -/
theorem realQuotOneChain_norm_mkQ_single {V : Type*} [Fintype V] (S : Set (SetSeparation V))
    (s : S) :
    ‖RealQuotOneChain.mkQ (V := V) (S := S) (Finsupp.single s (1 : ℝ))‖ = sepNorm s.1 := by
  have hnorm : ‖RealQuotOneChain.mkQ (V := V) (S := S) (Finsupp.single s (1 : ℝ))‖ =
      Real.sqrt (@inner ℝ _ _
        (RealQuotOneChain.mkQ (V := V) (S := S) (Finsupp.single s (1 : ℝ)))
        (RealQuotOneChain.mkQ (V := V) (S := S) (Finsupp.single s (1 : ℝ)))) := rfl
  have hsingle : (Finsupp.single s (1 : ℤ)).mapRange (Int.cast : ℤ → ℝ) Int.cast_zero =
      Finsupp.single s (1 : ℝ) := by
    ext t; simp
  have hin : @inner ℝ _ _
      (RealQuotOneChain.mkQ (V := V) (S := S) (Finsupp.single s (1 : ℝ)))
      (RealQuotOneChain.mkQ (V := V) (S := S) (Finsupp.single s (1 : ℝ))) =
      (sepNorm s.1) ^ 2 := by
    rw [← hsingle, realQuotOneChain_inner_intCast, sepNorm_sq_eq_sepBilinForm]
  rw [hnorm, hin, Real.sqrt_sq (sepNorm_nonneg s.1)]

@[simp, grind =]
theorem sepNormSq_rev {V : Type*} [Fintype V] (s : SetSeparation V) :
    sepNormSq (SeparationOrder.rev s) = sepNormSq s := by
  have hinter : (SeparationOrder.rev s).sepSet = s.sepSet := by
    ext v; simp [SetSeparation.sepSet_def, and_comm]
  rw [sepNormSq_eq_card_sub_sepSet, sepNormSq_eq_card_sub_sepSet, hinter]

@[simp, grind =]
theorem sepNorm_rev {V : Type*} [Fintype V] (s : SetSeparation V) :
    sepNorm (SeparationOrder.rev s) = sepNorm s := by
  simp [sepNorm_def]

/-- `sepNorm` is a genuine order function on `SetSeparation V`. -/
theorem isOrderFunction_sepNorm (V : Type*) [Fintype V] :
    IsOrderFunction (sepNorm (V := V)) :=
  ⟨sepNorm_nonneg, sepNorm_rev⟩

/-- `sepNormSq` is a genuine order function on `SetSeparation V`. -/
theorem isOrderFunction_sepNormSq (V : Type*) [Fintype V] :
    IsOrderFunction (sepNormSq (V := V)) := by
  refine ⟨fun s ↦ ?_, sepNormSq_rev⟩
  rw [sepNormSq_def]
  exact_mod_cast sepBilinForm_nonneg V {s} _

/-- Modularity of separator sizes: `|r ⊓ s| + |r ⊔ s| = |r| + |s|`. -/
theorem sepSet_ncard_inf_add_sup {V : Type*} [Finite V] (r s : SetSeparation V) :
    (r ⊓ s).sepSet.ncard + (r ⊔ s).sepSet.ncard = r.sepSet.ncard + s.sepSet.ncard := by
  classical
  have := Fintype.ofFinite V
  have hcard : ∀ u : SetSeparation V,
      u.sepSet.ncard = ∑ v : V, if v ∈ u.fst ∩ u.snd then 1 else 0 := by
    intro u
    have h1 : u.sepSet.ncard = (Finset.univ.filter (fun v ↦ v ∈ u.fst ∩ u.snd)).card := by
      rw [SetSeparation.sepSet_def, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      congr 1; ext v; simp
    rw [h1, Finset.card_filter]
  rw [hcard, hcard, hcard, hcard, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rcases r.mem_fst_or_snd v with hra | hrb <;> rcases s.mem_fst_or_snd v with hsa | hsb
  · by_cases hrb' : v ∈ r.snd <;> by_cases hsb' : v ∈ s.snd <;>
      simp [hra, hsa, hrb', hsb']
  · by_cases hrb' : v ∈ r.snd <;> by_cases hsa' : v ∈ s.fst <;>
      simp [hra, hsb, hrb', hsa']
  · by_cases hra' : v ∈ r.fst <;> by_cases hsb' : v ∈ s.snd <;>
      simp [hrb, hsa, hra', hsb']
  · by_cases hra' : v ∈ r.fst <;> by_cases hsa' : v ∈ s.fst <;>
      simp [hrb, hsb, hra', hsa']

/-- Modularity identity (line 977): `‖r ⊓ s‖² + ‖r ⊔ s‖² = ‖r‖² + ‖s‖²`. -/
theorem sepNormSq_modular {V : Type*} [Fintype V] (r s : SetSeparation V) :
    sepNormSq (r ⊓ s) + sepNormSq (r ⊔ s) = sepNormSq r + sepNormSq s := by
  rw [sepNormSq_eq_card_sub_sepSet, sepNormSq_eq_card_sub_sepSet,
    sepNormSq_eq_card_sub_sepSet, sepNormSq_eq_card_sub_sepSet]
  have h : ((r ⊓ s).sepSet.ncard : ℝ) + ((r ⊔ s).sepSet.ncard : ℝ) =
      (r.sepSet.ncard : ℝ) + (s.sepSet.ncard : ℝ) := by
    exact_mod_cast sepSet_ncard_inf_add_sup r s
  linarith

/-- `sepNormSq` is submodular on `SetSeparation V`. -/
theorem isSubmodular_sepNormSq (V : Type*) [Fintype V] :
    TauCeti.IsSubmodular (sepNormSq (V := V)) := by
  rw [TauCeti.isSubmodular_def]
  intro r s
  rw [add_comm (sepNormSq (r ⊔ s)) (sepNormSq (r ⊓ s)), sepNormSq_modular r s]

/-- Proposition (line 986): if `S` is closed under `⊓` and `⊔`, then for every threshold
`k : ℝ`, the sublevel separation system `S_{k, ‖·‖} := {s ∈ S | ‖s‖ < k}` is structurally
submodular. -/
theorem isStructurallySubmodular_sublevel_sepNorm {V : Type*} [Fintype V]
    {S : Set (SetSeparation V)}
    (hinf : ∀ ⦃r s : SetSeparation V⦄, r ∈ S → s ∈ S → r ⊓ s ∈ S)
    (hsup : ∀ ⦃r s : SetSeparation V⦄, r ∈ S → s ∈ S → r ⊔ s ∈ S)
    (k : ℝ) :
    IsStructurallySubmodular (sublevel S (sepNorm (V := V)) k) := by
  have heq : sepNorm (V := V) = Real.sqrt ∘ sepNormSq (V := V) := rfl
  rw [heq]
  exact isStructurallySubmodular_sublevel_of_monotone_comp hinf hsup
    (isSubmodular_sepNormSq V) (fun _ _ h ↦ Real.sqrt_le_sqrt h) k

/-- Integer-threshold corollary of `isStructurallySubmodular_sublevel_sepNorm` (line 987). -/
theorem isStructurallySubmodular_sublevel_sepNorm_int {V : Type*} [Fintype V]
    {S : Set (SetSeparation V)}
    (hinf : ∀ ⦃r s : SetSeparation V⦄, r ∈ S → s ∈ S → r ⊓ s ∈ S)
    (hsup : ∀ ⦃r s : SetSeparation V⦄, r ∈ S → s ∈ S → r ⊔ s ∈ S)
    (k : ℤ) :
    IsStructurallySubmodular (sublevel S (sepNorm (V := V)) (k : ℝ)) :=
  isStructurallySubmodular_sublevel_sepNorm hinf hsup (k : ℝ)

/-- Every separation in an antisymmetric set has nonzero boundary and strictly positive norm. -/
theorem IsAntisymSepSet.boundaryOne_single_ne_zero {V : Type*} [Fintype V]
    {S : Set (SetSeparation V)} (hS : IsAntisymSepSet S) (s : S) :
    boundaryOne V S (Finsupp.single s 1) ≠ 0 := by
  intro hzero
  have heq : s.1 = SeparationOrder.rev s.1 := by
    ext v
    · constructor
      · intro hv
        by_contra hnv
        have hc := (boundaryOne_single_coeff V S s v).1 ⟨hv, hnv⟩
        rw [hzero, Finsupp.zero_apply] at hc
        omega
      · intro hv
        by_contra hnv
        have hc := (boundaryOne_single_coeff V S s v).2.2 ⟨hv, hnv⟩
        rw [hzero, Finsupp.zero_apply] at hc
        omega
    · constructor
      · intro hv
        by_contra hnv
        have hc := (boundaryOne_single_coeff V S s v).2.2 ⟨hv, hnv⟩
        rw [hzero, Finsupp.zero_apply] at hc
        omega
      · intro hv
        by_contra hnv
        have hc := (boundaryOne_single_coeff V S s v).1 ⟨hv, hnv⟩
        rw [hzero, Finsupp.zero_apply] at hc
        omega
  exact hS.ne_rev_of_mem s.2 heq

/-- Every separation in an antisymmetric set has strictly positive norm `0 < sepNorm s`. -/
theorem IsAntisymSepSet.sepNorm_pos {V : Type*} [Fintype V]
    {S : Set (SetSeparation V)} (hS : IsAntisymSepSet S) {s : SetSeparation V} (hs : s ∈ S) :
    0 < sepNorm s := by
  have hne : boundaryOne V S (Finsupp.single ⟨s, hs⟩ 1) ≠ 0 :=
    hS.boundaryOne_single_ne_zero ⟨s, hs⟩
  have hq : Submodule.Quotient.mk (p := LinearMap.ker (boundaryOne V S))
      (Finsupp.single ⟨s, hs⟩ 1) ≠ 0 := by
    intro h
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker] at h
    exact hne h
  have hposZ : 0 < sepQuotBilin V S
      (Submodule.Quotient.mk (Finsupp.single ⟨s, hs⟩ 1))
      (Submodule.Quotient.mk (Finsupp.single ⟨s, hs⟩ 1)) :=
    sepQuotBilin_self_pos V S hq
  rw [sepQuotBilin_mk] at hposZ
  have hposR : 0 < (sepNorm s) ^ 2 := by
    rw [sepNorm_sq_eq_sepBilinForm ⟨s, hs⟩]
    exact_mod_cast hposZ
  exact lt_of_le_of_ne (sepNorm_nonneg s) (fun h ↦ by rw [← h] at hposR; norm_num at hposR)

/-- Non-submodularity of `sepNorm` itself (line 980): on `Fin 2`, taking `r = ({0}, {1})`
and `s = (univ, univ)` gives `‖r‖ + ‖s‖ = √2 < 2 = ‖r ⊓ s‖ + ‖r ⊔ s‖`. -/
theorem not_isSubmodular_sepNorm_fin2 : ¬ TauCeti.IsSubmodular (sepNorm (V := Fin 2)) := by
  intro hsub
  let r : SetSeparation (Fin 2) :=
    { fst := {(0 : Fin 2)}
      snd := {(1 : Fin 2)}
      union_eq := by ext x; fin_cases x <;> simp }
  let s : SetSeparation (Fin 2) :=
    { fst := Set.univ
      snd := Set.univ
      union_eq := Set.union_self Set.univ }
  have hr_sep : SetSeparation.sepSet r = ∅ := by
    ext x; fin_cases x <;> simp [SetSeparation.sepSet_def, r]
  have hs_sep : SetSeparation.sepSet s = Set.univ := by
    ext x; simp [SetSeparation.sepSet_def, s]
  have hinf_sep : SetSeparation.sepSet (r ⊓ s) = {(0 : Fin 2)} := by
    ext x; fin_cases x <;> simp [SetSeparation.sepSet_def, r, s]
  have hsup_sep : SetSeparation.sepSet (r ⊔ s) = {(1 : Fin 2)} := by
    ext x; fin_cases x <;> simp [SetSeparation.sepSet_def, r, s]
  have hr_norm : sepNorm r = Real.sqrt 2 := by
    rw [sepNorm_eq_sqrt_card_sub_sepSet, hr_sep]
    norm_num
  have hs_norm : sepNorm s = 0 := by
    rw [sepNorm_eq_sqrt_card_sub_sepSet, hs_sep]
    simp
  have hinf_norm : sepNorm (r ⊓ s) = 1 := by
    rw [sepNorm_eq_sqrt_card_sub_sepSet, hinf_sep]
    norm_num
  have hsup_norm : sepNorm (r ⊔ s) = 1 := by
    rw [sepNorm_eq_sqrt_card_sub_sepSet, hsup_sep]
    norm_num
  have hle := hsub.apply r s
  rw [hr_norm, hs_norm, hinf_norm, hsup_norm] at hle
  have hsq : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  linarith

end SeparationNorm

/-! ### 5. Intended-Domain Witness on `Fin 3` -/

section Fin3Witness

/-- Canonical antisymmetric sublattice of separations of `Fin 3` oriented away from `0`:
`S = {(A, B) | 0 ∉ A ∧ 0 ∈ B}`. -/
def fin3AntisymSepSet : Set (SetSeparation (Fin 3)) :=
  {s : SetSeparation (Fin 3) | (0 : Fin 3) ∉ s.fst ∧ (0 : Fin 3) ∈ s.snd}

/-- Definitional expansion of `fin3AntisymSepSet`. -/
theorem fin3AntisymSepSet_def :
    fin3AntisymSepSet =
      {s : SetSeparation (Fin 3) | (0 : Fin 3) ∉ s.fst ∧ (0 : Fin 3) ∈ s.snd} := rfl

@[simp, grind =]
theorem mem_fin3AntisymSepSet_iff {s : SetSeparation (Fin 3)} :
    s ∈ fin3AntisymSepSet ↔ (0 : Fin 3) ∉ s.fst ∧ (0 : Fin 3) ∈ s.snd := Iff.rfl

/-- `fin3AntisymSepSet` is antisymmetric (`IsAntisymSepSet`). -/
theorem isAntisymSepSet_fin3AntisymSepSet : IsAntisymSepSet fin3AntisymSepSet := by
  intro s hs hrev
  exact hrev.1 hs.2

/-- `fin3AntisymSepSet` is closed under `⊓`. -/
theorem fin3AntisymSepSet_inf_closed :
    ∀ ⦃r s : SetSeparation (Fin 3)⦄,
      r ∈ fin3AntisymSepSet → s ∈ fin3AntisymSepSet → r ⊓ s ∈ fin3AntisymSepSet := by
  intro r s hr hs
  exact ⟨fun h ↦ hr.1 h.1, Or.inl hr.2⟩

/-- `fin3AntisymSepSet` is closed under `⊔`. -/
theorem fin3AntisymSepSet_sup_closed :
    ∀ ⦃r s : SetSeparation (Fin 3)⦄,
      r ∈ fin3AntisymSepSet → s ∈ fin3AntisymSepSet → r ⊔ s ∈ fin3AntisymSepSet := by
  intro r s hr hs
  exact ⟨fun h ↦ h.elim hr.1 hs.1, ⟨hr.2, hs.2⟩⟩

/-- Every sublevel set of `fin3AntisymSepSet` under `sepNorm` is structurally submodular. -/
theorem isStructurallySubmodular_fin3Sublevel (k : ℝ) :
    IsStructurallySubmodular (sublevel fin3AntisymSepSet (sepNorm (V := Fin 3)) k) :=
  isStructurallySubmodular_sublevel_sepNorm
    fin3AntisymSepSet_inf_closed fin3AntisymSepSet_sup_closed k

/-- Concrete separation `({1}, {0, 2})` in `fin3AntisymSepSet`. -/
def fin3WitnessR : SetSeparation (Fin 3) where
  fst := {(1 : Fin 3)}
  snd := {(0 : Fin 3), (2 : Fin 3)}
  union_eq := by ext x; fin_cases x <;> simp

/-- Concrete separation `({1, 2}, {0, 1, 2})` in `fin3AntisymSepSet`. -/
def fin3WitnessS : SetSeparation (Fin 3) where
  fst := {(1 : Fin 3), (2 : Fin 3)}
  snd := Set.univ
  union_eq := Set.union_univ _

theorem fin3WitnessR_mem : fin3WitnessR ∈ fin3AntisymSepSet := by
  simp [fin3WitnessR]

theorem fin3WitnessS_mem : fin3WitnessS ∈ fin3AntisymSepSet := by
  simp [fin3WitnessS]

/-- Both `fin3WitnessR` and `fin3WitnessS` belong to `sublevel fin3AntisymSepSet sepNorm 2`,
have nonzero quotient classes in `QuotOneChain`, and witness `‖r‖ + ‖s‖ < ‖r ⊓ s‖ + ‖r ⊔ s‖`. -/
theorem fin3Witness_nonvacuity_and_norm_nonsubmodular :
    fin3WitnessR ∈ sublevel fin3AntisymSepSet (sepNorm (V := Fin 3)) 2 ∧
    fin3WitnessS ∈ sublevel fin3AntisymSepSet (sepNorm (V := Fin 3)) 2 ∧
    Submodule.Quotient.mk (p := LinearMap.ker (boundaryOne (Fin 3) fin3AntisymSepSet))
      (Finsupp.single ⟨fin3WitnessR, fin3WitnessR_mem⟩ 1) ≠ 0 ∧
    sepNorm fin3WitnessR + sepNorm fin3WitnessS <
      sepNorm (fin3WitnessR ⊓ fin3WitnessS) + sepNorm (fin3WitnessR ⊔ fin3WitnessS) := by
  have hr_sep : SetSeparation.sepSet fin3WitnessR = ∅ := by
    ext x; fin_cases x <;> simp [SetSeparation.sepSet_def, fin3WitnessR]
  have hs_sep : SetSeparation.sepSet fin3WitnessS = {(1 : Fin 3), (2 : Fin 3)} := by
    ext x; fin_cases x <;> simp [SetSeparation.sepSet_def, fin3WitnessS]
  have hinf_sep : SetSeparation.sepSet (fin3WitnessR ⊓ fin3WitnessS) = {(1 : Fin 3)} := by
    ext x; fin_cases x <;> simp [SetSeparation.sepSet_def, fin3WitnessR, fin3WitnessS]
  have hsup_sep : SetSeparation.sepSet (fin3WitnessR ⊔ fin3WitnessS) = {(2 : Fin 3)} := by
    ext x; fin_cases x <;> simp [SetSeparation.sepSet_def, fin3WitnessR, fin3WitnessS]
  have hs_card : fin3WitnessS.sepSet.ncard = 2 := by
    rw [hs_sep, Set.ncard_pair (by decide : (1 : Fin 3) ≠ 2)]
  have hr_norm : sepNorm fin3WitnessR = Real.sqrt 3 := by
    rw [sepNorm_eq_sqrt_card_sub_sepSet, hr_sep]
    norm_num
  have hs_norm : sepNorm fin3WitnessS = 1 := by
    rw [sepNorm_eq_sqrt_card_sub_sepSet, hs_card]
    norm_num
  have hinf_norm : sepNorm (fin3WitnessR ⊓ fin3WitnessS) = Real.sqrt 2 := by
    rw [sepNorm_eq_sqrt_card_sub_sepSet, hinf_sep]
    norm_num
  have hsup_norm : sepNorm (fin3WitnessR ⊔ fin3WitnessS) = Real.sqrt 2 := by
    rw [sepNorm_eq_sqrt_card_sub_sepSet, hsup_sep]
    norm_num
  have hsqrt3_lt_2 : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have h3_lt_2sq2 : Real.sqrt 3 + 1 < Real.sqrt 2 + Real.sqrt 2 := by
    have hposL : 0 ≤ Real.sqrt 3 + 1 := by positivity
    have hposR : 0 ≤ Real.sqrt 2 + Real.sqrt 2 := by positivity
    have hsq : (Real.sqrt 3 + 1) ^ 2 < (Real.sqrt 2 + Real.sqrt 2) ^ 2 := by
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
      nlinarith [hsqrt3_lt_2]
    nlinarith
  refine ⟨⟨fin3WitnessR_mem, ?_⟩, ⟨fin3WitnessS_mem, ?_⟩, ?_, ?_⟩
  · rw [hr_norm]; exact hsqrt3_lt_2
  · rw [hs_norm]; norm_num
  · intro h
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker] at h
    exact isAntisymSepSet_fin3AntisymSepSet.boundaryOne_single_ne_zero
      ⟨fin3WitnessR, fin3WitnessR_mem⟩ h
  · rw [hr_norm, hs_norm, hinf_norm, hsup_norm]
    exact h3_lt_2sq2

end Fin3Witness

end Papers.arxiv_2109_08398
