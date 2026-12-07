module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ceballos, David A. Towers, "Abelian
   subalgebras and ideals of maximal dimension in Leibniz algebras", arXiv:2105.06797 (v1),
   https://arxiv.org/abs/2105.06797. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.Leibniz.Right
public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.Order.Atoms

/-!
# Right Leibniz Subalgebras, Ideals, Quotients, Centralisers, and Frattini Structure

This module develops foundational substructure, ideal, quotient, correspondence, Leibniz-kernel,
Lie-zation, centraliser, idealiser, core, minimal-ideal, chief-factor, Frattini-ideal, and
derived-splitting APIs for right Leibniz algebras under standard Lean axioms, supporting the
formalization of Ceballos and Towers (`arXiv:2105.06797v1`) on abelian subalgebras and ideals of
maximal dimension.

## Main declarations

- `Papers.arxiv_2105_06797.Subalgebra`, `Papers.arxiv_2105_06797.Subalgebra.IsAbelian`,
  `Papers.arxiv_2105_06797.Subalgebra.idealiser`, `Papers.arxiv_2105_06797.Subalgebra.core`:
  right Leibniz subalgebras, abelianness, idealiser, and core ideal.
- `Papers.arxiv_2105_06797.Ideal`, `Papers.arxiv_2105_06797.IsRightIdeal`,
  `Papers.arxiv_2105_06797.Ideal.mkQ`, `Papers.arxiv_2105_06797.leibnizKernel`,
  `Papers.arxiv_2105_06797.Liezation`: two-sided ideals, right ideals, quotient right Leibniz
  algebras, correspondence theorems, Leibniz kernel, and Lie-zation.
- `Papers.arxiv_2105_06797.rightCentraliser`, `Papers.arxiv_2105_06797.centraliser`,
  `Papers.arxiv_2105_06797.centraliserIdeal`, `Papers.arxiv_2105_06797.centerIdeal`,
  `Papers.arxiv_2105_06797.Ideal.IsMinimal`, `Papers.arxiv_2105_06797.IsChiefFactor`,
  `Papers.arxiv_2105_06797.frattiniSubalgebra`, `Papers.arxiv_2105_06797.frattiniIdeal`,
  `Papers.arxiv_2105_06797.SplitsOverDerived`: centralisers, minimal ideals, chief factors,
  Frattini ideal, and splitting over the derived ideal.

## Source correspondence

- `main.tex` (`arXiv:2105.06797v1`), Section 1 (Introduction,
  lines 44--66): right Leibniz subalgebras, ideals, Leibniz kernel and liesation $L/I$, Frattini
  ideal $\phi(L)$, centre $Z(L)$, and right centraliser $C_K^r(H)$.
- `main.tex` (`arXiv:2105.06797v1`), Sections 2--3 (lines 126,
  139, 144, 154--163, 212): chief factors, core $U_L$, and splitting over $L^2$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_06797

universe u v w

/-! ### 1. Right Leibniz subalgebras -/

/-- A subalgebra of a right Leibniz `R`-algebra `L` is an `R`-submodule closed under the right
Leibniz bracket. -/
structure Subalgebra (R : Type u) (L : Type v) [CommRing R] [RightLeibnizRing L]
    [RightLeibnizAlgebra R L] extends Submodule R L where
  /-- Closure under the right Leibniz bracket. -/
  lie_mem' : ∀ {x y : L}, x ∈ carrier → y ∈ carrier → ⁅x, y⁆ ∈ carrier

namespace Subalgebra

section Basic

variable {R : Type u} {L : Type v} [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

/-- `SetLike` instance on `Subalgebra R L`. -/
instance instSetLike : SetLike (Subalgebra R L) L where
  coe S := S.carrier
  coe_injective S₁ S₂ h := by
    rcases S₁ with ⟨⟨⟩⟩; rcases S₂ with ⟨⟨⟩⟩; congr; exact SetLike.coe_injective h

/-- Coercion from a right Leibniz subalgebra to its underlying `R`-submodule. -/
instance (priority := mid) instCoeOutSubmodule : CoeOut (Subalgebra R L) (Submodule R L) :=
  ⟨Subalgebra.toSubmodule⟩

/-- `PartialOrder` on `Subalgebra R L` ordered by set inclusion. -/
instance instPartialOrder : PartialOrder (Subalgebra R L) := .ofSetLike (Subalgebra R L)

/-- `AddSubgroupClass` instance on `Subalgebra R L`. -/
instance instAddSubgroupClass : AddSubgroupClass (Subalgebra R L) L where
  add_mem := Submodule.add_mem _
  zero_mem S := S.zero_mem'
  neg_mem {S} _ hx := by exact Submodule.neg_mem S.toSubmodule hx

/-- `SMulMemClass` instance on `Subalgebra R L`. -/
instance instSMulMemClass : SMulMemClass (Subalgebra R L) R L where
  smul_mem {S} := SMulMemClass.smul_mem (s := S.toSubmodule)

/-- Restricted `RightLeibnizRing` structure on a subalgebra `S`. -/
instance instRightLeibnizRing (S : Subalgebra R L) : RightLeibnizRing ↥S where
  bracket x y := ⟨⁅x.1, y.1⁆, S.lie_mem' x.2 y.2⟩
  add_lie _ _ _ := by exact Subtype.ext (RightLeibnizRing.add_lie _ _ _)
  lie_add _ _ _ := by exact Subtype.ext (RightLeibnizRing.lie_add _ _ _)
  lie_leibniz _ _ _ := by exact Subtype.ext (RightLeibnizRing.lie_leibniz _ _ _)

/-- Restricted `RightLeibnizAlgebra R` structure on a subalgebra `S`. -/
instance instRightLeibnizAlgebra (S : Subalgebra R L) : RightLeibnizAlgebra R ↥S where
  smul_lie _ _ _ := by exact Subtype.ext (RightLeibnizAlgebra.smul_lie _ _ _)
  lie_smul _ _ _ := by exact Subtype.ext (RightLeibnizAlgebra.lie_smul _ _ _)

@[simp, norm_cast] theorem coe_bracket (S : Subalgebra R L) (x y : S) :
    ((⁅x, y⁆ : S) : L) = ⁅(x : L), (y : L)⁆ := rfl
@[simp] theorem mem_toSubmodule (S : Subalgebra R L) {x : L} :
    x ∈ S.toSubmodule ↔ x ∈ S := Iff.rfl
@[simp] theorem mem_mk_iff (p : Submodule R L) (h) {x : L} :
    x ∈ (⟨p, h⟩ : Subalgebra R L) ↔ x ∈ p := Iff.rfl
@[simp] theorem toSubmodule_mk (p : Submodule R L) (h) :
    (⟨p, h⟩ : Subalgebra R L).toSubmodule = p := rfl
@[ext] theorem ext {S₁ S₂ : Subalgebra R L} (h : ∀ x, x ∈ S₁ ↔ x ∈ S₂) : S₁ = S₂ :=
  SetLike.ext h
theorem toSubmodule_injective :
    Function.Injective (toSubmodule : Subalgebra R L → Submodule R L) :=
  fun _ _ h ↦ by ext x; rw [← mem_toSubmodule, ← mem_toSubmodule, h]
@[simp] theorem toSubmodule_inj {S₁ S₂ : Subalgebra R L} :
    S₁.toSubmodule = S₂.toSubmodule ↔ S₁ = S₂ := toSubmodule_injective.eq_iff
theorem le_def {S₁ S₂ : Subalgebra R L} : S₁ ≤ S₂ ↔ (S₁ : Set L) ⊆ S₂ := Iff.rfl
@[simp] theorem toSubmodule_le_toSubmodule {S₁ S₂ : Subalgebra R L} :
    S₁.toSubmodule ≤ S₂.toSubmodule ↔ S₁ ≤ S₂ := Iff.rfl
@[simp] theorem toSubmodule_lt_toSubmodule {S₁ S₂ : Subalgebra R L} :
    S₁.toSubmodule < S₂.toSubmodule ↔ S₁ < S₂ := Iff.rfl
theorem lie_mem (S : Subalgebra R L) {x y : L} (hx : x ∈ S) (hy : y ∈ S) : ⁅x, y⁆ ∈ S :=
  S.lie_mem' hx hy

/-- Bottom subalgebra `{0}`. -/
instance instBot : Bot (Subalgebra R L) where
  bot :=
    { toSubmodule := ⊥
      lie_mem' := by
        intro x _ hx _
        rw [(Submodule.mem_bot R).mp hx, RightLeibnizRing.zero_lie]
        exact Submodule.zero_mem _ }
instance instZero : Zero (Subalgebra R L) := ⟨⊥⟩
instance instInhabited : Inhabited (Subalgebra R L) := ⟨⊥⟩
/-- Top subalgebra `L`. -/
instance instTop : Top (Subalgebra R L) where
  top := { toSubmodule := ⊤, lie_mem' := by intro _ _ _ _; exact Set.mem_univ _ }
/-- Binary infimum `S₁ ⊓ S₂` of right Leibniz subalgebras. -/
instance instMin : Min (Subalgebra R L) where
  min S₁ S₂ :=
    { S₁.toSubmodule ⊓ S₂.toSubmodule with
      lie_mem' := by intro _ _ hx hy; exact ⟨S₁.lie_mem hx.1 hy.1, S₂.lie_mem hx.2 hy.2⟩ }
/-- Arbitrary infimum `sInf S` of right Leibniz subalgebras. -/
instance instInfSet : InfSet (Subalgebra R L) where
  sInf S :=
    { sInf (toSubmodule '' S) with
      lie_mem' := by
        intro x y hx hy
        simp only [Submodule.mem_carrier, Submodule.coe_sInf, Set.mem_iInter, Set.mem_image,
          forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hx hy ⊢
        exact fun K hK ↦ K.lie_mem (hx K hK) (hy K hK) }

@[simp] theorem bot_toSubmodule : (⊥ : Subalgebra R L).toSubmodule = ⊥ := rfl
@[simp] theorem mem_bot {x : L} : x ∈ (⊥ : Subalgebra R L) ↔ x = 0 := Submodule.mem_bot R
@[simp] theorem top_toSubmodule : (⊤ : Subalgebra R L).toSubmodule = ⊤ := rfl
@[simp] theorem mem_top (x : L) : x ∈ (⊤ : Subalgebra R L) := trivial
@[simp] theorem inf_toSubmodule (S₁ S₂ : Subalgebra R L) :
    (S₁ ⊓ S₂).toSubmodule = S₁.toSubmodule ⊓ S₂.toSubmodule := rfl
@[simp] theorem mem_inf {S₁ S₂ : Subalgebra R L} {x : L} :
    x ∈ S₁ ⊓ S₂ ↔ x ∈ S₁ ∧ x ∈ S₂ := Iff.rfl
@[simp] theorem sInf_toSubmodule (S : Set (Subalgebra R L)) :
    (sInf S).toSubmodule = sInf (toSubmodule '' S) := rfl
@[simp] theorem coe_sInf (S : Set (Subalgebra R L)) :
    ((sInf S : Subalgebra R L) : Set L) = ⋂ K ∈ S, (K : Set L) := by
  ext x
  simp only [SetLike.mem_coe, ← mem_toSubmodule, sInf_toSubmodule, Submodule.mem_sInf,
    Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Set.mem_iInter]

theorem sInf_glb (S : Set (Subalgebra R L)) : IsGLB S (sInf S) := by
  have h : ∀ K K' : Subalgebra R L, (K : Set L) ≤ K' ↔ K ≤ K' := fun _ _ ↦ Iff.rfl
  apply IsGLB.of_image @h; simp only [coe_sInf]; exact isGLB_biInf

/-- Complete lattice structure on `Subalgebra R L`. -/
instance instCompleteLattice : CompleteLattice (Subalgebra R L) :=
  { completeLatticeOfInf _ sInf_glb with
    bot := ⊥, bot_le := by intro S x hx; rw [mem_bot.mp hx]; exact zero_mem S
    top := ⊤, le_top := by intro _ _ _; trivial
    inf := (· ⊓ ·), le_inf := by intro _ _ _ h₁ h₂ _ hx; exact ⟨h₁ hx, h₂ hx⟩
    inf_le_left := by intro _ _ _; exact And.left
    inf_le_right := by intro _ _ _; exact And.right }

@[simp] theorem iInf_toSubmodule {ι : Sort*} (f : ι → Subalgebra R L) :
    (⨅ i, f i).toSubmodule = ⨅ i, (f i).toSubmodule := by
  rw [iInf, sInf_toSubmodule]; ext; simp

/-- Canonical inclusion homomorphism `S → L` of a right Leibniz subalgebra. -/
@[expose] def incl (S : Subalgebra R L) : RightLeibnizHom R ↥S L where
  toLinearMap := S.toSubmodule.subtype
  map_lie' := by intro _ _; rfl

@[simp] theorem toLinearMap_incl (S : Subalgebra R L) :
    (S.incl : ↥S →ₗ[R] L) = S.toSubmodule.subtype := rfl
@[simp, grind =] theorem incl_apply (S : Subalgebra R L) (x : S) : S.incl x = x := rfl
@[simp] theorem coe_incl (S : Subalgebra R L) : ⇑S.incl = ((↑) : S → L) := rfl
theorem incl_injective (S : Subalgebra R L) : Function.Injective S.incl := Subtype.coe_injective
theorem incl_range (S : Subalgebra R L) :
    LinearMap.range (S.incl : ↥S →ₗ[R] L) = S.toSubmodule := S.toSubmodule.range_subtype

/-- A right Leibniz subalgebra `S` is abelian if the restricted algebra `↥S` is abelian. -/
@[expose] def IsAbelian (S : Subalgebra R L) : Prop := RightLeibnizAlgebra.IsAbelian R ↥S
theorem isAbelian_def (S : Subalgebra R L) :
    S.IsAbelian = RightLeibnizAlgebra.IsAbelian R ↥S := rfl

@[grind =] theorem isAbelian_iff {S : Subalgebra R L} :
    S.IsAbelian ↔ ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ = 0 := by
  rw [IsAbelian, RightLeibnizAlgebra.isAbelian_iff]
  exact ⟨fun h x hx y hy ↦ congrArg Subtype.val (h ⟨x, hx⟩ ⟨y, hy⟩),
    fun h ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext (h x hx y hy)⟩

theorem isAbelian_iff_bracketSubmodule_eq_bot {S : Subalgebra R L} :
    S.IsAbelian ↔ RightLeibnizAlgebra.bracketSubmodule R L S.toSubmodule S.toSubmodule = ⊥ := by
  rw [isAbelian_iff, eq_bot_iff, RightLeibnizAlgebra.bracketSubmodule_le_iff]
  simp only [mem_toSubmodule, Submodule.mem_bot]

theorem IsAbelian.mono {S₁ S₂ : Subalgebra R L} (h : S₁ ≤ S₂) (h₂ : S₂.IsAbelian) :
    S₁.IsAbelian :=
  isAbelian_iff.mpr fun x hx y hy ↦ isAbelian_iff.mp h₂ x (h hx) y (h hy)

theorem isAbelian_bot : (⊥ : Subalgebra R L).IsAbelian :=
  isAbelian_iff.mpr fun x hx _ _ ↦ by rw [mem_bot.mp hx, RightLeibnizRing.zero_lie]

theorem isAbelian_top_iff :
    (⊤ : Subalgebra R L).IsAbelian ↔ RightLeibnizAlgebra.IsAbelian R L := by
  rw [isAbelian_iff, RightLeibnizAlgebra.isAbelian_iff]; simp

/-- Constructs an abelian right Leibniz subalgebra from an `R`-submodule on which all brackets
vanish. -/
@[expose] def ofSubmoduleOfLieZero (W : Submodule R L) (h : ∀ x ∈ W, ∀ y ∈ W, ⁅x, y⁆ = 0) :
    Subalgebra R L where
  toSubmodule := W
  lie_mem' := by intro x y hx hy; rw [h x hx y hy]; exact W.zero_mem

@[simp] theorem ofSubmoduleOfLieZero_toSubmodule (W : Submodule R L) (h) :
    (ofSubmoduleOfLieZero W h).toSubmodule = W := rfl
@[simp] theorem mem_ofSubmoduleOfLieZero (W : Submodule R L) (h) {x : L} :
    x ∈ ofSubmoduleOfLieZero W h ↔ x ∈ W := Iff.rfl
theorem isAbelian_ofSubmoduleOfLieZero (W : Submodule R L)
    (h : ∀ x ∈ W, ∀ y ∈ W, ⁅x, y⁆ = 0) : (ofSubmoduleOfLieZero W h).IsAbelian :=
  isAbelian_iff.mpr h

end Basic

section Hom

variable {R : Type u} {L : Type v} {L₂ : Type w} [CommRing R]
variable [RightLeibnizRing L] [RightLeibnizAlgebra R L]
variable [RightLeibnizRing L₂] [RightLeibnizAlgebra R L₂]

/-- Preimage of a right Leibniz subalgebra under a `RightLeibnizHom`. -/
@[expose] def comap (f : RightLeibnizHom R L L₂) (S₂ : Subalgebra R L₂) : Subalgebra R L where
  toSubmodule := S₂.toSubmodule.comap f.toLinearMap
  lie_mem' := by
    intro x y hx hy; change f ⁅x, y⁆ ∈ S₂; rw [f.map_lie]; exact S₂.lie_mem hx hy

@[simp] theorem mem_comap (f : RightLeibnizHom R L L₂) (S₂ : Subalgebra R L₂) {x : L} :
    x ∈ S₂.comap f ↔ f x ∈ S₂ := Iff.rfl
@[simp] theorem comap_toSubmodule (f : RightLeibnizHom R L L₂) (S₂ : Subalgebra R L₂) :
    (S₂.comap f).toSubmodule = S₂.toSubmodule.comap f.toLinearMap := rfl

/-- Forward image of a right Leibniz subalgebra under a `RightLeibnizHom`. -/
@[expose] def map (f : RightLeibnizHom R L L₂) (S : Subalgebra R L) : Subalgebra R L₂ where
  toSubmodule := S.toSubmodule.map f.toLinearMap
  lie_mem' := by
    intro x y hx hy; obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', hy', rfl⟩ := hy
    exact ⟨⁅x', y'⁆, S.lie_mem hx' hy', f.map_lie x' y'⟩

theorem mem_map (f : RightLeibnizHom R L L₂) (S : Subalgebra R L) {y : L₂} :
    y ∈ S.map f ↔ ∃ x ∈ S, f x = y := Submodule.mem_map
@[simp] theorem map_toSubmodule (f : RightLeibnizHom R L L₂) (S : Subalgebra R L) :
    (S.map f).toSubmodule = S.toSubmodule.map f.toLinearMap := rfl

theorem IsAbelian.map (f : RightLeibnizHom R L L₂) {S : Subalgebra R L} (hS : S.IsAbelian) :
    (S.map f).IsAbelian := by
  rw [isAbelian_iff]; rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  change ⁅f x, f y⁆ = 0; rw [← f.map_lie, isAbelian_iff.mp hS x hx y hy, map_zero]

end Hom

end Subalgebra

/-! ### 2. Two-sided ideals, right ideals, quotients, correspondence, and Lie-zation -/

/-- A two-sided ideal of a right Leibniz `R`-algebra `L` is an `R`-submodule closed under left and
right brackets with arbitrary elements of `L`. -/
structure Ideal (R : Type u) (L : Type v) [CommRing R] [RightLeibnizRing L]
    [RightLeibnizAlgebra R L] extends Submodule R L where
  /-- Right-multiplication closure: `x ∈ carrier → ⁅x, y⁆ ∈ carrier`. -/
  lie_mem_left' : ∀ {x y : L}, x ∈ carrier → ⁅x, y⁆ ∈ carrier
  /-- Left-multiplication closure: `y ∈ carrier → ⁅x, y⁆ ∈ carrier`. -/
  lie_mem_right' : ∀ {x y : L}, y ∈ carrier → ⁅x, y⁆ ∈ carrier

namespace Ideal

section Basic

variable {R : Type u} {L : Type v} [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

/-- `SetLike` instance on `Ideal R L`. -/
instance instSetLike : SetLike (Ideal R L) L where
  coe J := J.carrier
  coe_injective J₁ J₂ h := by
    rcases J₁ with ⟨⟨⟩⟩; rcases J₂ with ⟨⟨⟩⟩; congr; exact SetLike.coe_injective h
instance (priority := mid) instCoeOutSubmodule : CoeOut (Ideal R L) (Submodule R L) :=
  ⟨Ideal.toSubmodule⟩
/-- Forgetful map viewing a two-sided ideal as a subalgebra. -/
@[expose, coe] def toSubalgebra (J : Ideal R L) : Subalgebra R L where
  toSubmodule := J.toSubmodule
  lie_mem' := by intro _ _ hx _; exact J.lie_mem_left' hx
instance (priority := mid) instCoeOutSubalgebra : CoeOut (Ideal R L) (Subalgebra R L) :=
  ⟨toSubalgebra⟩
instance instPartialOrder : PartialOrder (Ideal R L) := .ofSetLike (Ideal R L)
instance instAddSubgroupClass : AddSubgroupClass (Ideal R L) L where
  add_mem := Submodule.add_mem _
  zero_mem J := J.zero_mem'
  neg_mem {J} _ hx := by exact Submodule.neg_mem J.toSubmodule hx
instance instSMulMemClass : SMulMemClass (Ideal R L) R L where
  smul_mem {J} := SMulMemClass.smul_mem (s := J.toSubmodule)
instance instRightLeibnizRing (J : Ideal R L) : RightLeibnizRing ↥J where
  bracket x y := ⟨⁅x.1, y.1⁆, J.lie_mem_left' x.2⟩
  add_lie _ _ _ := by exact Subtype.ext (RightLeibnizRing.add_lie _ _ _)
  lie_add _ _ _ := by exact Subtype.ext (RightLeibnizRing.lie_add _ _ _)
  lie_leibniz _ _ _ := by exact Subtype.ext (RightLeibnizRing.lie_leibniz _ _ _)
instance instRightLeibnizAlgebra (J : Ideal R L) : RightLeibnizAlgebra R ↥J where
  smul_lie _ _ _ := by exact Subtype.ext (RightLeibnizAlgebra.smul_lie _ _ _)
  lie_smul _ _ _ := by exact Subtype.ext (RightLeibnizAlgebra.lie_smul _ _ _)

@[simp, norm_cast] theorem coe_bracket (J : Ideal R L) (x y : J) :
    ((⁅x, y⁆ : J) : L) = ⁅(x : L), (y : L)⁆ := rfl
@[simp] theorem mem_toSubmodule (J : Ideal R L) {x : L} : x ∈ J.toSubmodule ↔ x ∈ J := by rfl
@[simp] theorem mem_toSubalgebra (J : Ideal R L) {x : L} : x ∈ J.toSubalgebra ↔ x ∈ J := by rfl
@[simp] theorem toSubalgebra_toSubmodule (J : Ideal R L) :
    J.toSubalgebra.toSubmodule = J.toSubmodule := rfl
@[simp] theorem mem_mk_iff (p : Submodule R L) (hl hr) {x : L} :
    x ∈ (⟨p, hl, hr⟩ : Ideal R L) ↔ x ∈ p := Iff.rfl
@[simp] theorem toSubmodule_mk (p : Submodule R L) (hl hr) :
    (⟨p, hl, hr⟩ : Ideal R L).toSubmodule = p := rfl
@[ext] theorem ext {J₁ J₂ : Ideal R L} (h : ∀ x, x ∈ J₁ ↔ x ∈ J₂) : J₁ = J₂ := SetLike.ext h
theorem toSubmodule_injective : Function.Injective (toSubmodule : Ideal R L → Submodule R L) :=
  fun J₁ J₂ (h : Ideal.toSubmodule J₁ = Ideal.toSubmodule J₂) ↦ by
    ext x; rw [← mem_toSubmodule, ← mem_toSubmodule, h]
@[simp] theorem toSubmodule_inj {J₁ J₂ : Ideal R L} :
    J₁.toSubmodule = J₂.toSubmodule ↔ J₁ = J₂ := toSubmodule_injective.eq_iff
@[simp] theorem toSubalgebra_inj {J₁ J₂ : Ideal R L} :
    J₁.toSubalgebra = J₂.toSubalgebra ↔ J₁ = J₂ := by
  rw [← Subalgebra.toSubmodule_inj, toSubalgebra_toSubmodule, toSubalgebra_toSubmodule,
    toSubmodule_inj]
theorem le_def {J₁ J₂ : Ideal R L} : J₁ ≤ J₂ ↔ (J₁ : Set L) ⊆ J₂ := Iff.rfl
@[simp] theorem toSubmodule_le_toSubmodule {J₁ J₂ : Ideal R L} :
    J₁.toSubmodule ≤ J₂.toSubmodule ↔ J₁ ≤ J₂ := Iff.rfl
@[simp] theorem toSubalgebra_le_toSubalgebra {J₁ J₂ : Ideal R L} :
    J₁.toSubalgebra ≤ J₂.toSubalgebra ↔ J₁ ≤ J₂ := Iff.rfl
@[simp] theorem toSubmodule_lt_toSubmodule {J₁ J₂ : Ideal R L} :
    J₁.toSubmodule < J₂.toSubmodule ↔ J₁ < J₂ := Iff.rfl
theorem lie_mem_left (J : Ideal R L) {x y : L} (hx : x ∈ J) : ⁅x, y⁆ ∈ J := J.lie_mem_left' hx
theorem lie_mem_right (J : Ideal R L) {x y : L} (hy : y ∈ J) : ⁅x, y⁆ ∈ J := J.lie_mem_right' hy
theorem lie_mem (J : Ideal R L) {x y : L} (hx : x ∈ J) (_ : y ∈ J) : ⁅x, y⁆ ∈ J :=
  J.lie_mem_left' hx

/-- Bottom ideal `{0}`. -/
instance instBot : Bot (Ideal R L) where
  bot :=
    { toSubmodule := ⊥
      lie_mem_left' := by
        intro x _ hx
        rw [(Submodule.mem_bot R).mp hx, RightLeibnizRing.zero_lie]; exact Submodule.zero_mem _
      lie_mem_right' := by
        intro _ y hy
        rw [(Submodule.mem_bot R).mp hy, RightLeibnizRing.lie_zero]; exact Submodule.zero_mem _ }
instance instZero : Zero (Ideal R L) := ⟨⊥⟩
instance instInhabited : Inhabited (Ideal R L) := ⟨⊥⟩
/-- Top ideal `L`. -/
instance instTop : Top (Ideal R L) where
  top :=
    { toSubmodule := ⊤
      lie_mem_left' := by intro _ _ _; exact Set.mem_univ _
      lie_mem_right' := by intro _ _ _; exact Set.mem_univ _ }
/-- Binary infimum `I₁ ⊓ I₂` of ideals. -/
instance instMin : Min (Ideal R L) where
  min I₁ I₂ :=
    { toSubmodule := I₁.toSubmodule ⊓ I₂.toSubmodule
      lie_mem_left' := by intro _ _ hx; exact ⟨I₁.lie_mem_left hx.1, I₂.lie_mem_left hx.2⟩
      lie_mem_right' := by intro _ _ hy; exact ⟨I₁.lie_mem_right hy.1, I₂.lie_mem_right hy.2⟩ }
/-- Binary supremum `I₁ ⊔ I₂` of ideals. -/
instance instMax : Max (Ideal R L) where
  max I₁ I₂ :=
    { toSubmodule := I₁.toSubmodule ⊔ I₂.toSubmodule
      lie_mem_left' := by
        intro x y hx
        change x ∈ I₁.toSubmodule ⊔ I₂.toSubmodule at hx
        change ⁅x, y⁆ ∈ I₁.toSubmodule ⊔ I₂.toSubmodule
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
        rw [RightLeibnizRing.add_lie]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (I₁.lie_mem_left ha))
          (Submodule.mem_sup_right (I₂.lie_mem_left hb))
      lie_mem_right' := by
        intro x y hy
        change y ∈ I₁.toSubmodule ⊔ I₂.toSubmodule at hy
        change ⁅x, y⁆ ∈ I₁.toSubmodule ⊔ I₂.toSubmodule
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
        rw [RightLeibnizRing.lie_add]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (I₁.lie_mem_right ha))
          (Submodule.mem_sup_right (I₂.lie_mem_right hb)) }
/-- Arbitrary infimum `sInf S` of ideals. -/
instance instInfSet : InfSet (Ideal R L) where
  sInf S :=
    { toSubmodule := sInf (toSubmodule '' S)
      lie_mem_left' := by
        intro x y hx
        simp only [Submodule.mem_carrier, Submodule.coe_sInf, Set.mem_iInter, Set.mem_image,
          forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hx ⊢
        exact fun J hJ ↦ J.lie_mem_left (hx J hJ)
      lie_mem_right' := by
        intro x y hy
        simp only [Submodule.mem_carrier, Submodule.coe_sInf, Set.mem_iInter, Set.mem_image,
          forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hy ⊢
        exact fun J hJ ↦ J.lie_mem_right (hy J hJ) }

private theorem lie_mem_sSup_aux (S : Set (Ideal R L)) {x : L}
    (hx : x ∈ sSup (toSubmodule '' S)) (f : L → L)
    (hf0 : f 0 = 0) (hfadd : ∀ a b, f (a + b) = f a + f b)
    (hmem : ∀ J ∈ S, ∀ a ∈ J, f a ∈ J) : f x ∈ sSup (toSubmodule '' S) := by
  obtain ⟨s, hs, hxs⟩ := Submodule.mem_sSup_iff_exists_finset.mp hx; clear hx
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have hx0 : x = 0 := by simpa using hxs
    rw [hx0, hf0]; exact Submodule.zero_mem _
  | insert q t _ ih =>
    rw [Finset.iSup_insert] at hxs
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hxs
    rw [hfadd]
    refine Submodule.add_mem _ ?_ (ih (Set.Subset.trans (by simp) hs) hb)
    obtain ⟨J, hJ, rfl⟩ : ∃ J ∈ S, J.toSubmodule = q := hs (Finset.mem_insert_self q t)
    exact (le_sSup (Set.mem_image_of_mem toSubmodule hJ) : J.toSubmodule ≤ _) (hmem J hJ a ha)

/-- Arbitrary supremum `sSup S` of ideals. -/
instance instSupSet : SupSet (Ideal R L) where
  sSup S :=
    { toSubmodule := sSup (toSubmodule '' S)
      lie_mem_left' := by
        intro _ y hx
        exact lie_mem_sSup_aux S hx (fun a ↦ ⁅a, y⁆) (RightLeibnizRing.zero_lie y)
          (fun a b ↦ RightLeibnizRing.add_lie a b y) (fun J _ _ ha ↦ J.lie_mem_left ha)
      lie_mem_right' := by
        intro x _ hy
        exact lie_mem_sSup_aux S hy (fun b ↦ ⁅x, b⁆) (RightLeibnizRing.lie_zero x)
          (fun a b ↦ RightLeibnizRing.lie_add x a b) (fun J _ _ ha ↦ J.lie_mem_right ha) }

@[simp] theorem bot_toSubmodule : (⊥ : Ideal R L).toSubmodule = ⊥ := rfl
@[simp] theorem bot_toSubalgebra : (⊥ : Ideal R L).toSubalgebra = ⊥ := rfl
@[simp] theorem mem_bot {x : L} : x ∈ (⊥ : Ideal R L) ↔ x = 0 := Submodule.mem_bot R
@[simp] theorem top_toSubmodule : (⊤ : Ideal R L).toSubmodule = ⊤ := rfl
@[simp] theorem top_toSubalgebra : (⊤ : Ideal R L).toSubalgebra = ⊤ := rfl
@[simp] theorem mem_top (x : L) : x ∈ (⊤ : Ideal R L) := trivial
@[simp] theorem inf_toSubmodule (I₁ I₂ : Ideal R L) :
    (I₁ ⊓ I₂).toSubmodule = I₁.toSubmodule ⊓ I₂.toSubmodule := rfl
@[simp] theorem mem_inf {I₁ I₂ : Ideal R L} {x : L} :
    x ∈ I₁ ⊓ I₂ ↔ x ∈ I₁ ∧ x ∈ I₂ := Iff.rfl
@[simp] theorem sup_toSubmodule (I₁ I₂ : Ideal R L) :
    (I₁ ⊔ I₂).toSubmodule = I₁.toSubmodule ⊔ I₂.toSubmodule := rfl
theorem mem_sup {I₁ I₂ : Ideal R L} {x : L} :
    x ∈ I₁ ⊔ I₂ ↔ ∃ y ∈ I₁, ∃ z ∈ I₂, y + z = x := Submodule.mem_sup
@[simp] theorem sInf_toSubmodule (S : Set (Ideal R L)) :
    (sInf S).toSubmodule = sInf (toSubmodule '' S) := rfl
@[simp] theorem sSup_toSubmodule (S : Set (Ideal R L)) :
    (sSup S).toSubmodule = sSup (toSubmodule '' S) := rfl
theorem sSup_toSubmodule_eq_iSup (S : Set (Ideal R L)) :
    (sSup S).toSubmodule = ⨆ J ∈ S, J.toSubmodule := by rw [sSup_toSubmodule, sSup_image]
theorem sInf_toSubmodule_eq_iInf (S : Set (Ideal R L)) :
    (sInf S).toSubmodule = ⨅ J ∈ S, J.toSubmodule := by rw [sInf_toSubmodule, sInf_image]

/-- Complete lattice structure on `Ideal R L`. -/
instance instCompleteLattice : CompleteLattice (Ideal R L) :=
  toSubmodule_injective.completeLattice toSubmodule .rfl .rfl sup_toSubmodule inf_toSubmodule
    sSup_toSubmodule_eq_iSup sInf_toSubmodule_eq_iInf rfl rfl

@[simp] theorem iInf_toSubmodule {ι : Sort*} (f : ι → Ideal R L) :
    (⨅ i, f i).toSubmodule = ⨅ i, (f i).toSubmodule := by rw [iInf, sInf_toSubmodule]; ext; simp
@[simp] theorem iSup_toSubmodule {ι : Sort*} (f : ι → Ideal R L) :
    (⨆ i, f i).toSubmodule = ⨆ i, (f i).toSubmodule := by
  rw [iSup, sSup_toSubmodule]; ext; simp [Submodule.mem_sSup, Submodule.mem_iSup]

/-- Canonical inclusion homomorphism `J → L` of an ideal. -/
@[expose] def incl (J : Ideal R L) : RightLeibnizHom R ↥J L where
  toLinearMap := J.toSubmodule.subtype
  map_lie' := by intro _ _; rfl

@[simp] theorem toLinearMap_incl (J : Ideal R L) :
    (J.incl : ↥J →ₗ[R] L) = J.toSubmodule.subtype := rfl
@[simp, grind =] theorem incl_apply (J : Ideal R L) (x : J) : J.incl x = x := rfl

/-- An ideal `J` is abelian if `J.toSubalgebra` is abelian. -/
@[expose] def IsAbelian (J : Ideal R L) : Prop := J.toSubalgebra.IsAbelian
theorem isAbelian_def (J : Ideal R L) : J.IsAbelian = J.toSubalgebra.IsAbelian := rfl
@[grind =] theorem isAbelian_iff {J : Ideal R L} :
    J.IsAbelian ↔ ∀ x ∈ J, ∀ y ∈ J, ⁅x, y⁆ = 0 := Subalgebra.isAbelian_iff
theorem IsAbelian.mono {J₁ J₂ : Ideal R L} (h : J₁ ≤ J₂) (h₂ : J₂.IsAbelian) : J₁.IsAbelian :=
  Subalgebra.IsAbelian.mono h h₂
theorem isAbelian_bot : (⊥ : Ideal R L).IsAbelian := Subalgebra.isAbelian_bot

/-- Derived ideal `[J, J]` of a two-sided ideal `J`, which is itself a two-sided ideal of `L`. -/
@[expose] def derived (J : Ideal R L) : Ideal R L where
  toSubmodule := RightLeibnizAlgebra.bracketSubmodule R L J.toSubmodule J.toSubmodule
  lie_mem_left' := by
    intro w z hw
    change w ∈ Submodule.span R _ at hw
    induction hw using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨u, hu, v, hv, rfl⟩ := h
      rw [RightLeibnizRing.lie_right_leibniz]
      exact Submodule.add_mem _
        (RightLeibnizAlgebra.lie_mem_bracketSubmodule (J.lie_mem_left hu) hv)
        (RightLeibnizAlgebra.lie_mem_bracketSubmodule hu (J.lie_mem_left hv))
    | zero => rw [RightLeibnizRing.zero_lie]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [RightLeibnizRing.add_lie]; exact Submodule.add_mem _ ha hb
    | smul r _ _ ha => rw [RightLeibnizAlgebra.smul_lie]; exact Submodule.smul_mem _ r ha
  lie_mem_right' := by
    intro z w hw
    change w ∈ Submodule.span R _ at hw
    induction hw using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨u, hu, v, hv, rfl⟩ := h
      rw [RightLeibnizRing.lie_leibniz]
      exact Submodule.sub_mem _
        (RightLeibnizAlgebra.lie_mem_bracketSubmodule (J.lie_mem_right hu) hv)
        (RightLeibnizAlgebra.lie_mem_bracketSubmodule (J.lie_mem_right hv) hu)
    | zero => rw [RightLeibnizRing.lie_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [RightLeibnizRing.lie_add]; exact Submodule.add_mem _ ha hb
    | smul r _ _ ha => rw [RightLeibnizAlgebra.lie_smul]; exact Submodule.smul_mem _ r ha

@[simp] theorem derived_toSubmodule (J : Ideal R L) :
    J.derived.toSubmodule =
      RightLeibnizAlgebra.bracketSubmodule R L J.toSubmodule J.toSubmodule := rfl
theorem derived_le (J : Ideal R L) : J.derived ≤ J := by
  rw [← toSubmodule_le_toSubmodule, derived_toSubmodule,
    RightLeibnizAlgebra.bracketSubmodule_le_iff]
  exact fun _ hu _ _ ↦ J.lie_mem_left hu
theorem derived_eq_bot_iff {J : Ideal R L} : J.derived = ⊥ ↔ J.IsAbelian := by
  rw [← toSubmodule_inj, derived_toSubmodule, bot_toSubmodule, IsAbelian,
    Subalgebra.isAbelian_iff_bracketSubmodule_eq_bot, toSubalgebra_toSubmodule]

variable (R L) in
/-- Smallest two-sided ideal of `L` containing a subset `s`. -/
def idealSpan (s : Set L) : Ideal R L := sInf {J : Ideal R L | s ⊆ J}
theorem subset_idealSpan {s : Set L} : s ⊆ idealSpan R L s := fun _ hx ↦ by
  rw [idealSpan, SetLike.mem_coe, ← mem_toSubmodule, sInf_toSubmodule, Submodule.mem_sInf]
  rintro _ ⟨J, hJ, rfl⟩; exact hJ hx
theorem idealSpan_le {s : Set L} {J : Ideal R L} : idealSpan R L s ≤ J ↔ s ⊆ J :=
  ⟨fun h ↦ Set.Subset.trans subset_idealSpan h, fun h ↦ by
    rw [idealSpan]; exact sInf_le (s := {K : Ideal R L | s ⊆ K}) h⟩

end Basic

section Hom

variable {R : Type u} {L : Type v} {L₂ : Type w} [CommRing R]
variable [RightLeibnizRing L] [RightLeibnizAlgebra R L]
variable [RightLeibnizRing L₂] [RightLeibnizAlgebra R L₂]

/-- Preimage of an ideal under a `RightLeibnizHom`. -/
@[expose] def comap (f : RightLeibnizHom R L L₂) (J : Ideal R L₂) : Ideal R L where
  toSubmodule := J.toSubmodule.comap f.toLinearMap
  lie_mem_left' := by intro x y hx; change f ⁅x, y⁆ ∈ J; rw [f.map_lie]; exact J.lie_mem_left hx
  lie_mem_right' := by intro x y hy; change f ⁅x, y⁆ ∈ J; rw [f.map_lie]; exact J.lie_mem_right hy

@[simp] theorem mem_comap (f : RightLeibnizHom R L L₂) (J : Ideal R L₂) {x : L} :
    x ∈ J.comap f ↔ f x ∈ J := by rfl
@[simp] theorem comap_toSubmodule (f : RightLeibnizHom R L L₂) (J : Ideal R L₂) :
    (J.comap f).toSubmodule = J.toSubmodule.comap f.toLinearMap := rfl
@[simp] theorem comap_toSubalgebra (f : RightLeibnizHom R L L₂) (J : Ideal R L₂) :
    (J.comap f).toSubalgebra = J.toSubalgebra.comap f := rfl

/-- Pushforward ideal generated by `f '' I`. -/
def map (f : RightLeibnizHom R L L₂) (I : Ideal R L) : Ideal R L₂ :=
  idealSpan R L₂ (f '' I)
theorem map_le_iff_le_comap {f : RightLeibnizHom R L L₂} {I : Ideal R L} {J : Ideal R L₂} :
    I.map f ≤ J ↔ I ≤ J.comap f := by rw [map, idealSpan_le, Set.image_subset_iff]; rfl
theorem mem_map (f : RightLeibnizHom R L L₂) {I : Ideal R L} {x : L} (hx : x ∈ I) :
    f x ∈ I.map f := subset_idealSpan ⟨x, hx, rfl⟩
theorem map_toSubmodule_of_surjective {f : RightLeibnizHom R L L₂} (hf : Function.Surjective f)
    (I : Ideal R L) : (I.map f).toSubmodule = I.toSubmodule.map f.toLinearMap := by
  let J : Ideal R L₂ :=
    { toSubmodule := I.toSubmodule.map f.toLinearMap
      lie_mem_left' := by
        intro x y hx; obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', rfl⟩ := hf y
        exact ⟨⁅x', y'⁆, I.lie_mem_left hx', f.map_lie x' y'⟩
      lie_mem_right' := by
        intro x y hy; obtain ⟨y', hy', rfl⟩ := hy; obtain ⟨x', rfl⟩ := hf x
        exact ⟨⁅x', y'⁆, I.lie_mem_right hy', f.map_lie x' y'⟩ }
  refine le_antisymm (idealSpan_le (J := J) |>.mpr fun _ ⟨x, hx, hfx⟩ ↦ ⟨x, hx, hfx⟩) ?_
  rintro _ ⟨x, hx, rfl⟩; exact mem_map f hx
theorem mem_map_of_surjective {f : RightLeibnizHom R L L₂} (hf : Function.Surjective f)
    {I : Ideal R L} {y : L₂} : y ∈ I.map f ↔ ∃ x ∈ I, f x = y := by
  rw [← mem_toSubmodule, map_toSubmodule_of_surjective hf I, Submodule.mem_map]; rfl

end Hom

end Ideal

section SubalgebraSupIdeal

variable {R : Type u} {L : Type v} [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

/-- The join in `Subalgebra R L` of a subalgebra `S` and an ideal `J` has underlying submodule
`S.toSubmodule ⊔ J.toSubmodule`. -/
@[simp] theorem Subalgebra.sup_ideal_toSubmodule (S : Subalgebra R L) (J : Ideal R L) :
    (S ⊔ J.toSubalgebra).toSubmodule = S.toSubmodule ⊔ J.toSubmodule := by
  let W : Subalgebra R L :=
    { toSubmodule := S.toSubmodule ⊔ J.toSubmodule
      lie_mem' := by
        intro x y hx hy
        change x ∈ S.toSubmodule ⊔ J.toSubmodule at hx
        change y ∈ S.toSubmodule ⊔ J.toSubmodule at hy
        change ⁅x, y⁆ ∈ S.toSubmodule ⊔ J.toSubmodule
        obtain ⟨s₁, hs₁, j₁, hj₁, rfl⟩ := Submodule.mem_sup.mp hx
        obtain ⟨s₂, hs₂, j₂, hj₂, rfl⟩ := Submodule.mem_sup.mp hy
        rw [RightLeibnizRing.add_lie, RightLeibnizRing.lie_add]
        refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
        · exact Submodule.mem_sup_left (S.lie_mem hs₁ hs₂)
        · exact Submodule.mem_sup_right (J.lie_mem_right hj₂)
        · exact Submodule.mem_sup_right (J.lie_mem_left hj₁) }
  refine le_antisymm ?_ (sup_le (Subalgebra.toSubmodule_le_toSubmodule.mpr le_sup_left)
    (Subalgebra.toSubmodule_le_toSubmodule.mpr
      (le_sup_right : J.toSubalgebra ≤ S ⊔ J.toSubalgebra)))
  exact Subalgebra.toSubmodule_le_toSubmodule.mpr
    (sup_le (Subalgebra.toSubmodule_le_toSubmodule.mp le_sup_left : S ≤ W)
      (Subalgebra.toSubmodule_le_toSubmodule.mp le_sup_right : J.toSubalgebra ≤ W))

@[simp] theorem Subalgebra.ideal_sup_toSubmodule (J : Ideal R L) (S : Subalgebra R L) :
    (J.toSubalgebra ⊔ S).toSubmodule = J.toSubmodule ⊔ S.toSubmodule := by
  rw [sup_comm, Subalgebra.sup_ideal_toSubmodule S J, sup_comm]

/-- Kernel of a `RightLeibnizHom` as a two-sided `Ideal`. -/
@[expose] def homKer {L₂ : Type w} [RightLeibnizRing L₂] [RightLeibnizAlgebra R L₂]
    (f : RightLeibnizHom R L L₂) : Ideal R L := Ideal.comap f ⊥

@[simp] theorem homKer_toSubmodule {L₂ : Type w} [RightLeibnizRing L₂] [RightLeibnizAlgebra R L₂]
    (f : RightLeibnizHom R L L₂) : (homKer f).toSubmodule = LinearMap.ker f.toLinearMap := rfl
@[simp, grind =] theorem mem_homKer {L₂ : Type w} [RightLeibnizRing L₂] [RightLeibnizAlgebra R L₂]
    (f : RightLeibnizHom R L L₂) {x : L} : x ∈ homKer f ↔ f x = 0 := Iff.rfl

end SubalgebraSupIdeal

section RightIdeal

/-- An `R`-submodule `J` of `L` is a right ideal if `[J, L] ⊆ J`. -/
@[expose] def IsRightIdeal (R : Type u) (L : Type v) [CommRing R] [RightLeibnizRing L]
    [RightLeibnizAlgebra R L] (J : Submodule R L) : Prop :=
  ∀ x ∈ J, ∀ y : L, ⁅x, y⁆ ∈ J

section
variable {R : Type u} {L : Type v} [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

@[grind =] theorem isRightIdeal_iff {J : Submodule R L} :
    IsRightIdeal R L J ↔ ∀ x ∈ J, ∀ y : L, ⁅x, y⁆ ∈ J := Iff.rfl
theorem Ideal.isRightIdeal (J : Ideal R L) : IsRightIdeal R L J.toSubmodule :=
  fun _ hx _ ↦ J.lie_mem_left hx

/-- Every right ideal of `L` defines a right Leibniz subalgebra of `L`. -/
@[expose] def IsRightIdeal.toSubalgebra {J : Submodule R L} (hJ : IsRightIdeal R L J) :
    Subalgebra R L where
  toSubmodule := J
  lie_mem' := by intro x y hx _; exact hJ x hx y

@[simp] theorem IsRightIdeal.toSubalgebra_toSubmodule {J : Submodule R L}
    (hJ : IsRightIdeal R L J) : hJ.toSubalgebra.toSubmodule = J := rfl
@[simp] theorem IsRightIdeal.mem_toSubalgebra {J : Submodule R L} (hJ : IsRightIdeal R L J)
    {x : L} : x ∈ hJ.toSubalgebra ↔ x ∈ J := Iff.rfl

end

end RightIdeal

/-! #### Quotient right Leibniz algebras and correspondence -/

namespace Ideal

section Quotient

variable {R : Type u} {L : Type v} [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

/-- Quotient `L ⧸ J.toSubmodule` of a right Leibniz algebra by a two-sided ideal `J`. -/
abbrev Quotient (J : Ideal R L) : Type v := L ⧸ J.toSubmodule

/-- Induced bracket on `L ⧸ J.toSubmodule`. -/
instance instBracketQuotient (J : Ideal R L) : Bracket (L ⧸ J.toSubmodule) (L ⧸ J.toSubmodule) where
  bracket x y :=
    _root_.Quotient.liftOn₂' x y (fun a b ↦ (Submodule.Quotient.mk ⁅a, b⁆ : L ⧸ J.toSubmodule))
      (by
        intro x₁ x₂ y₁ y₂ h₁ h₂
        apply (Submodule.Quotient.eq J.toSubmodule).mpr
        rw [Submodule.quotientRel_def] at h₁ h₂
        have hdiff : ⁅x₁, x₂⁆ - ⁅y₁, y₂⁆ = ⁅x₁, x₂ - y₂⁆ + ⁅x₁ - y₁, y₂⁆ := by
          simp only [RightLeibnizRing.lie_sub, RightLeibnizRing.sub_lie]; abel
        rw [hdiff]
        exact Submodule.add_mem _ (J.lie_mem_right h₂) (J.lie_mem_left h₁))

@[simp] theorem mk_bracket (J : Ideal R L) (x y : L) :
    (Submodule.Quotient.mk ⁅x, y⁆ : L ⧸ J.toSubmodule) =
      ⁅(Submodule.Quotient.mk x : L ⧸ J.toSubmodule),
       (Submodule.Quotient.mk y : L ⧸ J.toSubmodule)⁆ := rfl

private theorem quotient_mk_eq (J : Ideal R L) (x : L) :
    _root_.Quotient.mk'' x = (Submodule.Quotient.mk x : L ⧸ J.toSubmodule) := rfl

/-- `RightLeibnizRing` instance on `L ⧸ J.toSubmodule`. -/
instance instRightLeibnizRingQuotient (J : Ideal R L) : RightLeibnizRing (L ⧸ J.toSubmodule) where
  toAddCommGroup := Submodule.Quotient.addCommGroup J.toSubmodule
  toBracket := instBracketQuotient J
  add_lie := by
    intro x y z
    induction x, y, z using _root_.Quotient.inductionOn₃' with | _ a b c =>
    simp only [quotient_mk_eq, ← mk_bracket]
    exact congrArg Submodule.Quotient.mk (RightLeibnizRing.add_lie a b c)
  lie_add := by
    intro x y z
    induction x, y, z using _root_.Quotient.inductionOn₃' with | _ a b c =>
    simp only [quotient_mk_eq, ← mk_bracket]
    exact congrArg Submodule.Quotient.mk (RightLeibnizRing.lie_add a b c)
  lie_leibniz := by
    intro x y z
    induction x, y, z using _root_.Quotient.inductionOn₃' with | _ a b c =>
    simp only [quotient_mk_eq, ← mk_bracket]
    exact congrArg Submodule.Quotient.mk (RightLeibnizRing.lie_leibniz a b c)

/-- `RightLeibnizAlgebra R` instance on `L ⧸ J.toSubmodule`. -/
instance instRightLeibnizAlgebraQuotient (J : Ideal R L) :
    RightLeibnizAlgebra R (L ⧸ J.toSubmodule) where
  toModule := Submodule.Quotient.module J.toSubmodule
  smul_lie := by
    intro r x y
    induction x, y using _root_.Quotient.inductionOn₂' with | _ a b =>
    simp only [quotient_mk_eq, ← mk_bracket]
    exact congrArg Submodule.Quotient.mk (RightLeibnizAlgebra.smul_lie r a b)
  lie_smul := by
    intro r x y
    induction x, y using _root_.Quotient.inductionOn₂' with | _ a b =>
    simp only [quotient_mk_eq, ← mk_bracket]
    exact congrArg Submodule.Quotient.mk (RightLeibnizAlgebra.lie_smul r a b)

/-- Canonical quotient homomorphism `L → L ⧸ J.toSubmodule`. -/
@[expose] def mkQ (J : Ideal R L) : RightLeibnizHom R L (L ⧸ J.toSubmodule) where
  toLinearMap := J.toSubmodule.mkQ
  map_lie' := by intro _ _; rfl

@[simp] theorem toLinearMap_mkQ (J : Ideal R L) :
    (J.mkQ : L →ₗ[R] L ⧸ J.toSubmodule) = J.toSubmodule.mkQ := rfl
@[simp, grind =] theorem mkQ_apply (J : Ideal R L) (x : L) :
    J.mkQ x = (Submodule.Quotient.mk x : L ⧸ J.toSubmodule) := rfl
theorem mkQ_surjective (J : Ideal R L) : Function.Surjective J.mkQ :=
  Submodule.Quotient.mk_surjective J.toSubmodule
@[grind =] theorem mkQ_eq_zero_iff (J : Ideal R L) {x : L} : J.mkQ x = 0 ↔ x ∈ J :=
  Submodule.Quotient.mk_eq_zero J.toSubmodule
@[simp] theorem ker_mkQ (J : Ideal R L) : homKer J.mkQ = J := by
  ext x; change J.mkQ x = 0 ↔ x ∈ J; exact J.mkQ_eq_zero_iff

/-- Universal lift of a `RightLeibnizHom` vanishing on `J` to `L ⧸ J.toSubmodule`. -/
@[expose] def liftQ {L₂ : Type w} [RightLeibnizRing L₂] [RightLeibnizAlgebra R L₂]
    (J : Ideal R L) (f : RightLeibnizHom R L L₂) (h : J ≤ homKer f) :
    RightLeibnizHom R (L ⧸ J.toSubmodule) L₂ where
  toLinearMap := J.toSubmodule.liftQ f.toLinearMap (by rwa [← homKer_toSubmodule])
  map_lie' := by
    intro x y
    induction x, y using _root_.Quotient.inductionOn₂' with | _ a b => exact f.map_lie a b

@[simp, grind =] theorem liftQ_mk {L₂ : Type w} [RightLeibnizRing L₂] [RightLeibnizAlgebra R L₂]
    (J : Ideal R L) (f : RightLeibnizHom R L L₂) (h : J ≤ homKer f) (x : L) :
    J.liftQ f h (Submodule.Quotient.mk x) = f x := rfl

@[grind =] theorem liftQ_apply {L₂ : Type w} [RightLeibnizRing L₂] [RightLeibnizAlgebra R L₂]
    (J : Ideal R L) (f : RightLeibnizHom R L L₂) (h : J ≤ homKer f) (x : L) :
    J.liftQ f h (J.mkQ x) = f x := rfl

/-- Order isomorphism between ideals of `L ⧸ J.toSubmodule` and ideals of `L` containing `J`. -/
def comapMkQRelIso (J : Ideal R L) : Ideal R (L ⧸ J.toSubmodule) ≃o Set.Ici J where
  toFun K := ⟨K.comap J.mkQ, by
    intro x hx; change J.mkQ x ∈ K; rw [(J.mkQ_eq_zero_iff).mpr hx]; exact zero_mem K⟩
  invFun I := I.1.map J.mkQ
  left_inv := by
    intro K; ext q
    induction q using Submodule.Quotient.induction_on with | _ x =>
    rw [mem_map_of_surjective J.mkQ_surjective]
    exact ⟨fun ⟨y, hy, hyq⟩ ↦ hyq ▸ hy, fun hq ↦ ⟨x, hq, rfl⟩⟩
  right_inv := by
    intro I; apply Subtype.ext; ext x
    rw [mem_comap, mem_map_of_surjective J.mkQ_surjective]
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
    have hxy : x - y ∈ J := by rw [← J.mkQ_eq_zero_iff, map_sub, hyx, sub_self]
    exact sub_add_cancel x y ▸ add_mem (I.2 hxy) hy
  map_rel_iff' := by
    intro K₁ K₂; refine ⟨fun h q hq ↦ ?_, fun h x hx ↦ h hx⟩
    obtain ⟨x, rfl⟩ := J.mkQ_surjective q; exact h hq

@[simp] theorem map_mkQ_comap_mkQ (J : Ideal R L) (K : Ideal R (L ⧸ J.toSubmodule)) :
    (K.comap J.mkQ).map J.mkQ = K := (comapMkQRelIso J).symm_apply_apply K

theorem comap_mkQ_map_mkQ {J K : Ideal R L} (hJ : J ≤ K) :
    (K.map J.mkQ).comap J.mkQ = K :=
  congrArg Subtype.val ((comapMkQRelIso J).apply_symm_apply ⟨K, hJ⟩)

@[simp] theorem map_mkQ_eq_bot_iff {J K : Ideal R L} : K.map J.mkQ = ⊥ ↔ K ≤ J := by
  rw [← le_bot_iff, map_le_iff_le_comap]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have hx0 : J.mkQ x ∈ (⊥ : Ideal R (L ⧸ J.toSubmodule)) := h hx
    exact (J.mkQ_eq_zero_iff).mp ((Submodule.mem_bot R).mp hx0)
  · exact ((J.mkQ_eq_zero_iff).mpr (h hx) : J.mkQ x = 0)

theorem map_mkQ_le_map_mkQ_iff {J K₁ K₂ : Ideal R L} (_h₁ : J ≤ K₁) (h₂ : J ≤ K₂) :
    K₁.map J.mkQ ≤ K₂.map J.mkQ ↔ K₁ ≤ K₂ := by
  rw [map_le_iff_le_comap, comap_mkQ_map_mkQ h₂]

end Quotient

end Ideal

namespace Subalgebra

section QuotientCorrespondence

variable {R : Type u} {L : Type v} [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

/-- Order isomorphism between subalgebras of `L ⧸ J.toSubmodule` and subalgebras of `L` containing
`J.toSubalgebra`. -/
def comapMkQRelIso (J : Ideal R L) :
    Subalgebra R (L ⧸ J.toSubmodule) ≃o Set.Ici J.toSubalgebra where
  toFun S := ⟨S.comap J.mkQ, by
    intro x hx; change J.mkQ x ∈ S; rw [(J.mkQ_eq_zero_iff).mpr hx]; exact zero_mem S⟩
  invFun U := U.1.map J.mkQ
  left_inv := by
    intro S; ext q
    induction q using Submodule.Quotient.induction_on with | _ x =>
    rw [mem_map]
    exact ⟨fun ⟨y, hy, hyq⟩ ↦ hyq ▸ hy, fun hq ↦ ⟨x, hq, rfl⟩⟩
  right_inv := by
    intro U; apply Subtype.ext; ext x
    rw [mem_comap, mem_map]
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
    have hxy : x - y ∈ J := by rw [← J.mkQ_eq_zero_iff, map_sub, hyx, sub_self]
    exact sub_add_cancel x y ▸ add_mem (U.2 hxy) hy
  map_rel_iff' := by
    intro S₁ S₂; refine ⟨fun h q hq ↦ ?_, fun h x hx ↦ h hx⟩
    obtain ⟨x, rfl⟩ := J.mkQ_surjective q; exact h hq

@[simp] theorem map_mkQ_comap_mkQ (J : Ideal R L) (S : Subalgebra R (L ⧸ J.toSubmodule)) :
    (S.comap J.mkQ).map J.mkQ = S := (comapMkQRelIso J).symm_apply_apply S

theorem comap_mkQ_map_mkQ {J : Ideal R L} {S : Subalgebra R L}
    (hJ : J.toSubmodule ≤ S.toSubmodule) : (S.map J.mkQ).comap J.mkQ = S :=
  congrArg Subtype.val ((comapMkQRelIso J).apply_symm_apply ⟨S, hJ⟩)

theorem map_mkQ_le_map_mkQ_iff {J : Ideal R L} {S₁ S₂ : Subalgebra R L}
    (h₂ : J.toSubmodule ≤ S₂.toSubmodule) : S₁.map J.mkQ ≤ S₂.map J.mkQ ↔ S₁ ≤ S₂ := by
  rw [← toSubmodule_le_toSubmodule, map_toSubmodule, map_toSubmodule, Submodule.map_le_iff_le_comap]
  change S₁.toSubmodule ≤ ((S₂.map J.mkQ).comap J.mkQ).toSubmodule ↔ S₁ ≤ S₂
  rw [comap_mkQ_map_mkQ h₂, toSubmodule_le_toSubmodule]

@[simp] theorem comap_mkQ_top (J : Ideal R L) :
    (⊤ : Subalgebra R (L ⧸ J.toSubmodule)).comap J.mkQ = ⊤ := rfl

theorem map_mkQ_top (J : Ideal R L) : (⊤ : Subalgebra R L).map J.mkQ = ⊤ := by
  ext q; obtain ⟨x, rfl⟩ := J.mkQ_surjective q
  exact ⟨fun _ ↦ trivial, fun _ ↦ (mem_map J.mkQ ⊤).mpr ⟨x, trivial, rfl⟩⟩

@[simp] theorem map_mkQ_self (J : Ideal R L) : J.toSubalgebra.map J.mkQ = ⊥ := by
  ext q; obtain ⟨x, rfl⟩ := J.mkQ_surjective q
  rw [mem_map, mem_bot, J.mkQ_eq_zero_iff]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hxy : x - y ∈ J := by rw [← J.mkQ_eq_zero_iff, map_sub, hyx, sub_self]
  exact sub_add_cancel x y ▸ J.add_mem hxy hy

/-- Maximal subalgebras of `L ⧸ J.toSubmodule` correspond via `comap J.mkQ` to maximal subalgebras
of `L` containing `J`. -/
theorem isCoatom_comap_mkQ_iff (J : Ideal R L) (M : Subalgebra R (L ⧸ J.toSubmodule)) :
    IsCoatom (M.comap J.mkQ) ↔ IsCoatom M := by
  refine ⟨fun ⟨hne, hmax⟩ ↦ ⟨fun htop ↦ hne (htop ▸ comap_mkQ_top J), fun K hMK ↦ ?_⟩,
    fun ⟨hne, hmax⟩ ↦ ⟨fun htop ↦ hne ?_, fun K hMK ↦ ?_⟩⟩
  · have hlt : M.comap J.mkQ < K.comap J.mkQ :=
      lt_of_le_of_ne ((comapMkQRelIso J).monotone hMK.le)
        (fun heq ↦ hMK.ne' ((comapMkQRelIso J).injective (Subtype.ext heq.symm)))
    rw [← map_mkQ_comap_mkQ J K, hmax _ hlt, map_mkQ_top]
  · rw [← map_mkQ_comap_mkQ J M, htop, map_mkQ_top]
  · have hJK : J.toSubmodule ≤ K.toSubmodule :=
      le_trans ((comapMkQRelIso J M).2) hMK.le
    have hlt : M < K.map J.mkQ := by
      refine lt_of_le_of_ne ?_ (fun heq ↦ hMK.ne ?_)
      · rw [← map_mkQ_comap_mkQ J M]
        exact (map_mkQ_le_map_mkQ_iff hJK).mpr hMK.le
      · rw [← comap_mkQ_map_mkQ hJK, ← heq]
    rw [← comap_mkQ_map_mkQ hJK, hmax _ hlt, comap_mkQ_top]

theorem isCoatom_map_mkQ_iff {J : Ideal R L} {M : Subalgebra R L}
    (hJ : J.toSubmodule ≤ M.toSubmodule) : IsCoatom (M.map J.mkQ) ↔ IsCoatom M := by
  rw [← isCoatom_comap_mkQ_iff J (M.map J.mkQ), comap_mkQ_map_mkQ hJ]

end QuotientCorrespondence

end Subalgebra

/-! #### Leibniz kernel and Lie-zation -/

section LeibnizKernel

variable (R : Type u) (L : Type v) [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

/-- The Leibniz kernel `I = span{⁅x, x⁆ : x ∈ L}` of a right Leibniz `R`-algebra `L`, bundled as a
two-sided ideal. -/
@[expose] def leibnizKernel : Ideal R L where
  toSubmodule := Submodule.span R {w : L | ∃ x : L, ⁅x, x⁆ = w}
  lie_mem_left' := by
    intro w z hw
    change w ∈ Submodule.span R _ at hw
    induction hw using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨x, rfl⟩ := h
      rw [RightLeibnizRing.lie_right_leibniz]
      have hid : ⁅⁅x, z⁆, x⁆ + ⁅x, ⁅x, z⁆⁆ =
          ⁅⁅x, z⁆ + x, ⁅x, z⁆ + x⁆ - ⁅⁅x, z⁆, ⁅x, z⁆⁆ - ⁅x, x⁆ := by
        simp only [RightLeibnizRing.add_lie, RightLeibnizRing.lie_add]; abel
      rw [hid]
      exact Submodule.sub_mem _
        (Submodule.sub_mem _ (Submodule.subset_span ⟨⁅x, z⁆ + x, rfl⟩)
          (Submodule.subset_span ⟨⁅x, z⁆, rfl⟩))
        (Submodule.subset_span ⟨x, rfl⟩)
    | zero => rw [RightLeibnizRing.zero_lie]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [RightLeibnizRing.add_lie]; exact Submodule.add_mem _ ha hb
    | smul r _ _ ha => rw [RightLeibnizAlgebra.smul_lie]; exact Submodule.smul_mem _ r ha
  lie_mem_right' := by
    intro z w hw
    have hle : Submodule.span R {w : L | ∃ x : L, ⁅x, x⁆ = w} ≤
        RightLeibnizAlgebra.rightAnnihilator R L := by
      rw [Submodule.span_le]; rintro _ ⟨x, rfl⟩
      exact RightLeibnizAlgebra.lie_self_mem_rightAnnihilator x
    rw [hle hw z]; exact Submodule.zero_mem _

variable {R L}

theorem leibnizKernel_toSubmodule :
    (leibnizKernel R L).toSubmodule = Submodule.span R {w : L | ∃ x : L, ⁅x, x⁆ = w} := rfl

/-- Every square `⁅x, x⁆` lies in `leibnizKernel R L`. -/
theorem lie_self_mem_leibnizKernel (x : L) : ⁅x, x⁆ ∈ leibnizKernel R L :=
  Submodule.subset_span ⟨x, rfl⟩

/-- Every symmetrized bracket `⁅x, y⁆ + ⁅y, x⁆` lies in `leibnizKernel R L`. -/
theorem lie_add_swap_mem_leibnizKernel (x y : L) : ⁅x, y⁆ + ⁅y, x⁆ ∈ leibnizKernel R L := by
  have h : ⁅x, y⁆ + ⁅y, x⁆ = ⁅x + y, x + y⁆ - ⁅x, x⁆ - ⁅y, y⁆ := by
    simp only [RightLeibnizRing.add_lie, RightLeibnizRing.lie_add]; abel
  rw [h]
  exact (leibnizKernel R L).sub_mem
    ((leibnizKernel R L).sub_mem (lie_self_mem_leibnizKernel (x + y))
      (lie_self_mem_leibnizKernel x))
    (lie_self_mem_leibnizKernel y)

/-- `leibnizKernel R L` is contained in the right annihilator of `L`. -/
theorem leibnizKernel_le_rightAnnihilator :
    (leibnizKernel R L).toSubmodule ≤ RightLeibnizAlgebra.rightAnnihilator R L := by
  rw [leibnizKernel_toSubmodule, Submodule.span_le]
  rintro _ ⟨x, rfl⟩; exact RightLeibnizAlgebra.lie_self_mem_rightAnnihilator x

/-- Elements of `leibnizKernel R L` annihilate `L` from the right. -/
theorem lie_eq_zero_of_mem_leibnizKernel {y : L} (hy : y ∈ leibnizKernel R L) (x : L) :
    ⁅x, y⁆ = 0 :=
  leibnizKernel_le_rightAnnihilator hy x

/-- The Leibniz kernel is an abelian ideal. -/
theorem isAbelian_leibnizKernel : (leibnizKernel R L).IsAbelian :=
  Ideal.isAbelian_iff.mpr fun x _ _ hy ↦ lie_eq_zero_of_mem_leibnizKernel hy x

/-- `leibnizKernel R L ≤ J` iff every diagonal bracket `⁅x, x⁆` lies in `J`. -/
theorem leibnizKernel_le_iff {J : Ideal R L} :
    leibnizKernel R L ≤ J ↔ ∀ x : L, ⁅x, x⁆ ∈ J := by
  rw [← Ideal.toSubmodule_le_toSubmodule, leibnizKernel_toSubmodule, Submodule.span_le]
  exact ⟨fun h x ↦ h ⟨x, rfl⟩, fun h _ ⟨x, hx⟩ ↦ hx ▸ h x⟩

theorem leibnizKernel_eq_bot_iff : leibnizKernel R L = ⊥ ↔ ∀ x : L, ⁅x, x⁆ = 0 := by
  rw [← le_bot_iff, leibnizKernel_le_iff]; simp

/-- Image of `leibnizKernel R L` under a surjective map is `leibnizKernel` of the target. -/
theorem map_leibnizKernel_of_surjective {L₂ : Type w} [RightLeibnizRing L₂]
    [RightLeibnizAlgebra R L₂] {f : RightLeibnizHom R L L₂} (hf : Function.Surjective f) :
    (leibnizKernel R L).map f = leibnizKernel R L₂ := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr <| leibnizKernel_le_iff.mpr fun x ↦ ?_)
    (leibnizKernel_le_iff.mpr fun y ↦ ?_)
  · change f ⁅x, x⁆ ∈ leibnizKernel R L₂
    rw [f.map_lie]; exact lie_self_mem_leibnizKernel (f x)
  · obtain ⟨x, rfl⟩ := hf y
    rw [← f.map_lie]; exact Ideal.mem_map f (lie_self_mem_leibnizKernel x)

/-- When `leibnizKernel R L ≤ J`, the quotient `L ⧸ J.toSubmodule` has trivial Leibniz kernel. -/
theorem leibnizKernel_quotient_eq_bot_of_le {J : Ideal R L} (h : leibnizKernel R L ≤ J) :
    leibnizKernel R (L ⧸ J.toSubmodule) = ⊥ := by
  rw [← map_leibnizKernel_of_surjective J.mkQ_surjective, Ideal.map_mkQ_eq_bot_iff]; exact h

/-- In a right Leibniz algebra with vanishing Leibniz kernel, every right ideal is a two-sided
ideal. -/
@[expose] def Ideal.ofIsRightIdealOfLeibnizKernelEqBot {W : Submodule R L} (hW : IsRightIdeal R L W)
    (hker : leibnizKernel R L = ⊥) : Ideal R L where
  toSubmodule := W
  lie_mem_left' := by intro x y hx; exact hW x hx y
  lie_mem_right' := by
    intro x y hy
    have hswap : ⁅x, y⁆ + ⁅y, x⁆ = 0 :=
      Ideal.mem_bot.mp (hker ▸ lie_add_swap_mem_leibnizKernel x y)
    rw [eq_neg_of_add_eq_zero_left hswap]
    exact W.neg_mem (hW y hy x)

@[simp] theorem Ideal.ofIsRightIdealOfLeibnizKernelEqBot_toSubmodule {W : Submodule R L}
    (hW : IsRightIdeal R L W) (hker : leibnizKernel R L = ⊥) :
    (Ideal.ofIsRightIdealOfLeibnizKernelEqBot hW hker).toSubmodule = W := rfl

/-- When `leibnizKernel R L ≤ J`, the quotient `L ⧸ J.toSubmodule` carries a `LieRing` structure. -/
@[instance_reducible]
def Ideal.lieRingQuotientOfLeibnizKernelLe {J : Ideal R L} (h : leibnizKernel R L ≤ J) :
    LieRing (L ⧸ J.toSubmodule) :=
  RightLeibnizRing.toLieRingOfLieSelf
    (leibnizKernel_eq_bot_iff.mp (leibnizKernel_quotient_eq_bot_of_le h))

/-- When `leibnizKernel R L ≤ J`, the quotient `L ⧸ J.toSubmodule` carries a `LieAlgebra R`
structure. -/
@[instance_reducible]
def Ideal.lieAlgebraQuotientOfLeibnizKernelLe {J : Ideal R L} (h : leibnizKernel R L ≤ J) :
    @LieAlgebra R (L ⧸ J.toSubmodule) _ (Ideal.lieRingQuotientOfLeibnizKernelLe h) :=
  @LieAlgebra.mk R (L ⧸ J.toSubmodule) _ (Ideal.lieRingQuotientOfLeibnizKernelLe h)
    (Submodule.Quotient.module J.toSubmodule)
    (by intro r x y; exact RightLeibnizAlgebra.lie_smul r x y)

end LeibnizKernel

section LiezationDef

/-- The Lie-zation `L ⧸ (leibnizKernel R L).toSubmodule` of a right Leibniz algebra `L`. -/
abbrev Liezation (R : Type u) (L : Type v) [CommRing R] [RightLeibnizRing L]
    [RightLeibnizAlgebra R L] : Type v :=
  L ⧸ (leibnizKernel R L).toSubmodule

/-- Canonical `LieRing` instance on `Liezation R L`. -/
instance instLieRingLiezation (R : Type u) (L : Type v) [CommRing R] [RightLeibnizRing L]
    [RightLeibnizAlgebra R L] : LieRing (Liezation R L) :=
  Ideal.lieRingQuotientOfLeibnizKernelLe le_rfl

/-- Canonical `LieAlgebra R` instance on `Liezation R L`. -/
instance instLieAlgebraLiezation (R : Type u) (L : Type v) [CommRing R] [RightLeibnizRing L]
    [RightLeibnizAlgebra R L] : LieAlgebra R (Liezation R L) :=
  Ideal.lieAlgebraQuotientOfLeibnizKernelLe le_rfl

end LiezationDef

section LieIdealBridge

variable {R : Type u} {L : Type v} [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

/-- Bridge from `Ideal R M` to `LieIdeal R M` on any Lie algebra `M`. -/
@[expose] def Ideal.toLieIdeal {M : Type v} [LieRing M] [LieAlgebra R M] (J : Ideal R M) :
    LieIdeal R M where
  toSubmodule := J.toSubmodule
  lie_mem := by intro _ _ hm; exact J.lie_mem_right hm

/-- Bridge from `LieIdeal R M` to `Ideal R M` on any Lie algebra `M`. -/
@[expose] def Ideal.ofLieIdeal {M : Type v} [LieRing M] [LieAlgebra R M] (J : LieIdeal R M) :
    Ideal R M where
  toSubmodule := J.toSubmodule
  lie_mem_left' := by
    intro x y hx; rw [← lie_skew]; exact J.neg_mem (J.lie_mem hx)
  lie_mem_right' := by intro _ _ hy; exact J.lie_mem hy

@[simp] theorem Ideal.toLieIdeal_toSubmodule {M : Type v} [LieRing M] [LieAlgebra R M]
    (J : Ideal R M) : J.toLieIdeal.toSubmodule = J.toSubmodule := rfl

@[simp] theorem Ideal.ofLieIdeal_toSubmodule {M : Type v} [LieRing M] [LieAlgebra R M]
    (J : LieIdeal R M) : (Ideal.ofLieIdeal J).toSubmodule = J.toSubmodule := rfl

/-- Bridge from `Ideal R (Liezation R L)` to `LieIdeal R (Liezation R L)`. -/
def Ideal.toLieIdealLiezation (K : Ideal R (Liezation R L)) : LieIdeal R (Liezation R L) :=
  K.toLieIdeal

/-- Bridge from `LieIdeal R (Liezation R L)` to `Ideal R (Liezation R L)`. -/
def Ideal.ofLieIdealLiezation (K : LieIdeal R (Liezation R L)) : Ideal R (Liezation R L) :=
  Ideal.ofLieIdeal K

end LieIdealBridge

/-! ### 3. Centralisers, idealiser, core, minimal ideals, chief factors, Frattini ideal, splitting
-/

section CentralisersAndFrattini

/-- Right centraliser `C_K^r(H) = {k ∈ K | ∀ h ∈ H, ⁅h, k⁆ = 0}` of `H` in `K`. -/
@[expose] def rightCentraliser (R : Type u) {L : Type v} [CommRing R] [RightLeibnizRing L]
    [RightLeibnizAlgebra R L] (K H : Submodule R L) : Submodule R L where
  carrier := {k : L | k ∈ K ∧ ∀ h ∈ H, ⁅h, k⁆ = 0}
  zero_mem' := by exact ⟨K.zero_mem, fun h _ ↦ RightLeibnizRing.lie_zero h⟩
  add_mem' := by
    intro a b ha hb
    exact ⟨K.add_mem ha.1 hb.1, fun h hh ↦ by
      rw [RightLeibnizRing.lie_add, ha.2 h hh, hb.2 h hh, add_zero]⟩
  smul_mem' := by
    intro r k hk
    exact ⟨K.smul_mem r hk.1, fun h hh ↦ by
      rw [RightLeibnizAlgebra.lie_smul, hk.2 h hh, smul_zero]⟩

/-- Two-sided centraliser `C_L(H) = {x ∈ L | ∀ h ∈ H, ⁅x, h⁆ = 0 ∧ ⁅h, x⁆ = 0}` of `H` in `L`. -/
@[expose] def centraliser (R : Type u) {L : Type v} [CommRing R] [RightLeibnizRing L]
    [RightLeibnizAlgebra R L] (H : Submodule R L) : Submodule R L where
  carrier := {x : L | ∀ h ∈ H, ⁅x, h⁆ = 0 ∧ ⁅h, x⁆ = 0}
  zero_mem' := by exact fun h _ ↦ ⟨RightLeibnizRing.zero_lie h, RightLeibnizRing.lie_zero h⟩
  add_mem' := by
    intro a b ha hb h hh
    exact ⟨by rw [RightLeibnizRing.add_lie, (ha h hh).1, (hb h hh).1, add_zero],
      by rw [RightLeibnizRing.lie_add, (ha h hh).2, (hb h hh).2, add_zero]⟩
  smul_mem' := by
    intro r x hx h hh
    exact ⟨by rw [RightLeibnizAlgebra.smul_lie, (hx h hh).1, smul_zero],
      by rw [RightLeibnizAlgebra.lie_smul, (hx h hh).2, smul_zero]⟩

/-- The two-sided center `Z(L)` bundled as an `Ideal R L`. -/
@[expose] def centerIdeal (R : Type u) (L : Type v) [CommRing R] [RightLeibnizRing L]
    [RightLeibnizAlgebra R L] : Ideal R L where
  toSubmodule := RightLeibnizAlgebra.center R L
  lie_mem_left' := by
    intro x y hx; rw [hx.1 y]; exact (RightLeibnizAlgebra.center R L).zero_mem
  lie_mem_right' := by
    intro x y hy; rw [hy.2 x]; exact (RightLeibnizAlgebra.center R L).zero_mem

/-- The Frattini subalgebra of `L`, defined as the intersection of all maximal subalgebras of `L`.
-/
@[expose] def frattiniSubalgebra (R : Type u) (L : Type v) [CommRing R] [RightLeibnizRing L]
    [RightLeibnizAlgebra R L] : Subalgebra R L :=
  sInf {M : Subalgebra R L | IsCoatom M}

/-- `L` splits over its derived ideal `L^2` if `L^2` admits a complementary subalgebra in `L`. -/
@[expose] def SplitsOverDerived (R : Type u) (L : Type v) [CommRing R] [RightLeibnizRing L]
    [RightLeibnizAlgebra R L] : Prop :=
  ∃ C : Subalgebra R L, IsCompl (RightLeibnizAlgebra.lowerCentralSeries R L 1) C.toSubmodule

section

variable {R : Type u} {L : Type v} [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

@[grind =] theorem mem_rightCentraliser_iff {K H : Submodule R L} {x : L} :
    x ∈ rightCentraliser R K H ↔ x ∈ K ∧ ∀ h ∈ H, ⁅h, x⁆ = 0 := Iff.rfl

theorem rightCentraliser_le (K H : Submodule R L) : rightCentraliser R K H ≤ K :=
  fun _ hx ↦ hx.1

@[grind =] theorem mem_centraliser_iff {H : Submodule R L} {x : L} :
    x ∈ centraliser R H ↔ ∀ h ∈ H, ⁅x, h⁆ = 0 ∧ ⁅h, x⁆ = 0 := Iff.rfl

/-- The two-sided centraliser `C_L(J)` of a two-sided ideal `J` is itself a two-sided ideal of `L`.
-/
@[expose] def centraliserIdeal (J : Ideal R L) : Ideal R L where
  toSubmodule := centraliser R J.toSubmodule
  lie_mem_left' := by
    intro x y hx h hh
    refine ⟨?_, ?_⟩
    · rw [RightLeibnizRing.lie_right_leibniz, (hx h hh).1, RightLeibnizRing.zero_lie, zero_add,
        (hx ⁅y, h⁆ (J.lie_mem_right hh)).1]
    · rw [RightLeibnizRing.lie_leibniz, (hx h hh).2, RightLeibnizRing.zero_lie, zero_sub,
        (hx ⁅h, y⁆ (J.lie_mem_left hh)).2, neg_zero]
  lie_mem_right' := by
    intro y x hx h hh
    have hr : ⁅h, ⁅x, y⁆⁆ = 0 := by
      rw [RightLeibnizRing.lie_leibniz, (hx h hh).2, RightLeibnizRing.zero_lie, zero_sub,
        (hx ⁅h, y⁆ (J.lie_mem_left hh)).2, neg_zero]
    refine ⟨?_, ?_⟩
    · rw [RightLeibnizRing.lie_right_leibniz, (hx ⁅y, h⁆ (J.lie_mem_right hh)).2, zero_add,
        (hx h hh).1, RightLeibnizRing.lie_zero]
    · have hswap := RightLeibnizRing.lie_lie_add_swap h x y
      rw [RightLeibnizRing.lie_add, hr, zero_add] at hswap
      exact hswap

@[simp] theorem centraliserIdeal_toSubmodule (J : Ideal R L) :
    (centraliserIdeal J).toSubmodule = centraliser R J.toSubmodule := rfl
@[grind =] theorem mem_centraliserIdeal_iff {J : Ideal R L} {x : L} :
    x ∈ centraliserIdeal J ↔ ∀ h ∈ J, ⁅x, h⁆ = 0 ∧ ⁅h, x⁆ = 0 := Iff.rfl

@[simp] theorem centerIdeal_toSubmodule :
    (centerIdeal R L).toSubmodule = RightLeibnizAlgebra.center R L := rfl
@[grind =] theorem mem_centerIdeal_iff {x : L} :
    x ∈ centerIdeal R L ↔ (∀ y : L, ⁅x, y⁆ = 0) ∧ (∀ y : L, ⁅y, x⁆ = 0) := Iff.rfl
theorem isAbelian_centerIdeal : (centerIdeal R L).IsAbelian :=
  Ideal.isAbelian_iff.mpr fun _ hx y _ ↦ hx.1 y

/-- Idealiser `N_L(U) = {x ∈ L | ∀ u ∈ U, ⁅x, u⁆ ∈ U ∧ ⁅u, x⁆ ∈ U}` of a subalgebra `U`. -/
def Subalgebra.idealiser (U : Subalgebra R L) : Subalgebra R L where
  carrier := {x : L | ∀ u ∈ U, ⁅x, u⁆ ∈ U ∧ ⁅u, x⁆ ∈ U}
  zero_mem' := by
    intro u _; rw [RightLeibnizRing.zero_lie, RightLeibnizRing.lie_zero]
    exact ⟨zero_mem U, zero_mem U⟩
  add_mem' := by
    intro a b ha hb u hu
    rw [RightLeibnizRing.add_lie, RightLeibnizRing.lie_add]
    exact ⟨add_mem (ha u hu).1 (hb u hu).1, add_mem (ha u hu).2 (hb u hu).2⟩
  smul_mem' := by
    intro r x hx u hu
    rw [RightLeibnizAlgebra.smul_lie, RightLeibnizAlgebra.lie_smul]
    exact ⟨SMulMemClass.smul_mem r (hx u hu).1, SMulMemClass.smul_mem r (hx u hu).2⟩
  lie_mem' := by
    intro x y hx hy u hu
    refine ⟨?_, ?_⟩
    · rw [RightLeibnizRing.lie_right_leibniz]
      exact add_mem (hy ⁅x, u⁆ (hx u hu).1).2 (hx ⁅y, u⁆ (hy u hu).1).1
    · rw [RightLeibnizRing.lie_leibniz]
      exact sub_mem (hy ⁅u, x⁆ (hx u hu).2).2 (hx ⁅u, y⁆ (hy u hu).2).2

@[grind =] theorem Subalgebra.mem_idealiser_iff {U : Subalgebra R L} {x : L} :
    x ∈ U.idealiser ↔ ∀ u ∈ U, ⁅x, u⁆ ∈ U ∧ ⁅u, x⁆ ∈ U := Iff.rfl

theorem Subalgebra.le_idealiser (U : Subalgebra R L) : U ≤ U.idealiser :=
  fun _ hx _ hu ↦ ⟨U.lie_mem hx hu, U.lie_mem hu hx⟩

theorem Subalgebra.idealiser_eq_top_iff (U : Subalgebra R L) :
    U.idealiser = ⊤ ↔ ∃ J : Ideal R L, J.toSubalgebra = U := by
  refine ⟨fun htop ↦ ⟨{ toSubmodule := U.toSubmodule, lie_mem_left' := ?_, lie_mem_right' := ?_ },
    rfl⟩, fun ⟨J, hJ⟩ ↦ ?_⟩
  · intro x y hx; have hy : y ∈ U.idealiser := htop ▸ Subalgebra.mem_top y; exact (hy x hx).2
  · intro x y hy; have hx : x ∈ U.idealiser := htop ▸ Subalgebra.mem_top x; exact (hx y hy).1
  · subst hJ; ext x; simp only [Subalgebra.mem_idealiser_iff, Ideal.mem_toSubalgebra,
      Subalgebra.mem_top, iff_true]
    exact fun u hu ↦ ⟨J.lie_mem_right hu, J.lie_mem_left hu⟩

/-- A maximal subalgebra that is not a two-sided ideal is self-idealising. -/
theorem Subalgebra.idealiser_eq_self_of_isCoatom {M : Subalgebra R L} (hmax : IsCoatom M)
    (hnot : ¬ ∃ J : Ideal R L, J.toSubalgebra = M) : M.idealiser = M := by
  by_contra hne
  have hlt : M < M.idealiser := lt_of_le_of_ne M.le_idealiser (Ne.symm hne)
  exact hnot ((M.idealiser_eq_top_iff).mp (hmax.2 _ hlt))

/-- If `M` is a maximal subalgebra of `L` containing an ideal `J` and `M` is not an ideal of `L`,
then `M.map J.mkQ` is self-idealising in `L ⧸ J.toSubmodule`. -/
theorem Subalgebra.idealiser_map_mkQ_eq_self_of_isCoatom {J : Ideal R L} {M : Subalgebra R L}
    (hJ : J.toSubmodule ≤ M.toSubmodule) (hmax : IsCoatom M)
    (hnot : ¬ ∃ K : Ideal R L, K.toSubalgebra = M) :
    (M.map J.mkQ).idealiser = M.map J.mkQ := by
  refine Subalgebra.idealiser_eq_self_of_isCoatom ((Subalgebra.isCoatom_map_mkQ_iff hJ).mpr hmax) ?_
  rintro ⟨K, hK⟩
  refine hnot ⟨K.comap J.mkQ, ?_⟩
  rw [Ideal.comap_toSubalgebra, hK, Subalgebra.comap_mkQ_map_mkQ hJ]

/-- Core `U_L` of a subalgebra `U`, defined as the largest ideal of `L` contained in `U`. -/
@[expose] def Subalgebra.core (U : Subalgebra R L) : Ideal R L :=
  sSup {J : Ideal R L | J.toSubmodule ≤ U.toSubmodule}

theorem Subalgebra.core_def (U : Subalgebra R L) :
    U.core = sSup {J : Ideal R L | J.toSubmodule ≤ U.toSubmodule} := rfl

theorem Subalgebra.core_le (U : Subalgebra R L) : U.core.toSubmodule ≤ U.toSubmodule := by
  rw [Subalgebra.core, Ideal.sSup_toSubmodule, sSup_le_iff]
  rintro _ ⟨J, hJ, rfl⟩; exact hJ

@[simp] theorem Subalgebra.le_core_iff {J : Ideal R L} {U : Subalgebra R L} :
    J ≤ U.core ↔ J.toSubmodule ≤ U.toSubmodule :=
  ⟨fun h ↦ le_trans (Ideal.toSubmodule_le_toSubmodule.mpr h) U.core_le,
    fun h ↦ le_sSup (s := {K : Ideal R L | K.toSubmodule ≤ U.toSubmodule}) h⟩

/-- An ideal `J` is a minimal ideal of `L` if it is an atom in `Ideal R L`. -/
@[expose] def Ideal.IsMinimal (J : Ideal R L) : Prop := IsAtom J
theorem Ideal.isMinimal_def (J : Ideal R L) : J.IsMinimal = IsAtom J := rfl

@[grind =] theorem Ideal.isMinimal_iff {J : Ideal R L} :
    J.IsMinimal ↔ J ≠ ⊥ ∧ ∀ K : Ideal R L, K < J → K = ⊥ :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

theorem Ideal.IsMinimal.eq_bot_or_eq {J K : Ideal R L} (hJ : J.IsMinimal) (hKJ : K ≤ J) :
    K = ⊥ ∨ K = J := by
  rcases eq_or_lt_of_le hKJ with rfl | hlt
  · exact Or.inr rfl
  · exact Or.inl (hJ.2 K hlt)

/-- A pair of ideals `(A, B)` defines a chief factor `A / B` of `L` if `B < A` and there are no
ideals strictly between `B` and `A`. -/
@[expose] def IsChiefFactor (A B : Ideal R L) : Prop :=
  B < A ∧ ∀ K : Ideal R L, B ≤ K → K ≤ A → K = B ∨ K = A

theorem isChiefFactor_def (A B : Ideal R L) :
    IsChiefFactor A B = (B < A ∧ ∀ K : Ideal R L, B ≤ K → K ≤ A → K = B ∨ K = A) := rfl

/-- `IsChiefFactor A B` holds if and only if `B ≤ A` and the image of `A` in `L ⧸ B.toSubmodule` is
a minimal ideal of `L ⧸ B.toSubmodule`. -/
theorem isChiefFactor_iff_map_mkQ_isMinimal {A B : Ideal R L} :
    IsChiefFactor A B ↔ B ≤ A ∧ (A.map B.mkQ).IsMinimal := by
  rw [IsChiefFactor, Ideal.isMinimal_iff]
  refine ⟨fun ⟨hlt, hchief⟩ ↦ ⟨hlt.le, ?_, fun K' hK' ↦ ?_⟩,
    fun ⟨hle, hne, hmin⟩ ↦ ⟨lt_of_le_of_ne hle ?_, fun K hBK hKA ↦ ?_⟩⟩
  · rw [Ne, Ideal.map_mkQ_eq_bot_iff]; exact not_le_of_gt hlt
  · let K := K'.comap B.mkQ
    have hBK : B ≤ K := (Ideal.comapMkQRelIso B K').2
    have hKA : K ≤ A := by
      rw [← Ideal.map_mkQ_le_map_mkQ_iff hBK hlt.le, Ideal.map_mkQ_comap_mkQ]; exact hK'.le
    rcases hchief K hBK hKA with hKB | hKA'
    · have hc : K'.comap B.mkQ = B := hKB
      rw [← Ideal.map_mkQ_comap_mkQ B K', hc, Ideal.map_mkQ_eq_bot_iff.mpr le_rfl]
    · have hc : K'.comap B.mkQ = A := hKA'
      exact absurd (Ideal.map_mkQ_comap_mkQ B K' ▸ hc ▸ rfl) hK'.ne
  · rintro rfl; exact hne (Ideal.map_mkQ_eq_bot_iff.mpr le_rfl)
  · rcases eq_or_lt_of_le ((Ideal.map_mkQ_le_map_mkQ_iff hBK hle).mpr hKA) with heq | hlt
    · exact Or.inr (by rw [← Ideal.comap_mkQ_map_mkQ hBK, heq, Ideal.comap_mkQ_map_mkQ hle])
    · exact Or.inl (le_antisymm (Ideal.map_mkQ_eq_bot_iff.mp (hmin _ hlt)) hBK)

theorem le_frattiniSubalgebra_iff {S : Subalgebra R L} :
    S ≤ frattiniSubalgebra R L ↔ ∀ M : Subalgebra R L, IsCoatom M → S ≤ M := le_sInf_iff

end

/-- The Frattini ideal `φ(L)` of `L`, defined as the core of `frattiniSubalgebra R L` (the largest
ideal of `L` contained in every maximal subalgebra of `L`). -/
@[expose] def frattiniIdeal (R : Type u) (L : Type v) [CommRing R] [RightLeibnizRing L]
    [RightLeibnizAlgebra R L] : Ideal R L :=
  (frattiniSubalgebra R L).core

section

variable {R : Type u} {L : Type v} [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

theorem le_frattiniIdeal_iff {J : Ideal R L} :
    J ≤ frattiniIdeal R L ↔ ∀ M : Subalgebra R L, IsCoatom M → J.toSubmodule ≤ M.toSubmodule := by
  rw [frattiniIdeal, Subalgebra.le_core_iff]
  change J.toSubalgebra.toSubmodule ≤ (frattiniSubalgebra R L).toSubmodule ↔ _
  rw [Subalgebra.toSubmodule_le_toSubmodule, le_frattiniSubalgebra_iff]
  rfl

theorem frattiniIdeal_le_of_isCoatom {M : Subalgebra R L} (hM : IsCoatom M) :
    (frattiniIdeal R L).toSubmodule ≤ M.toSubmodule :=
  (le_frattiniIdeal_iff.mp le_rfl) M hM

/-- Quotient image of `frattiniIdeal R L` lies inside `frattiniIdeal R (L ⧸ J.toSubmodule)`. -/
theorem frattiniIdeal_map_mkQ_le (J : Ideal R L) :
    (frattiniIdeal R L).map J.mkQ ≤ frattiniIdeal R (L ⧸ J.toSubmodule) := by
  rw [le_frattiniIdeal_iff]
  intro M hM
  rw [Ideal.map_toSubmodule_of_surjective J.mkQ_surjective, Submodule.map_le_iff_le_comap]
  exact frattiniIdeal_le_of_isCoatom ((Subalgebra.isCoatom_comap_mkQ_iff J M).mpr hM)

theorem frattiniIdeal_le_of_frattiniIdeal_quotient_eq_bot {J : Ideal R L}
    (h : frattiniIdeal R (L ⧸ J.toSubmodule) = ⊥) : frattiniIdeal R L ≤ J :=
  Ideal.map_mkQ_eq_bot_iff.mp (le_bot_iff.mp (h ▸ frattiniIdeal_map_mkQ_le J))

theorem splitsOverDerived_iff :
    SplitsOverDerived R L ↔
      ∃ C : Subalgebra R L, IsCompl (RightLeibnizAlgebra.lowerCentralSeries R L 1) C.toSubmodule :=
  Iff.rfl

/-- Any subalgebra disjoint from `L^2` is automatically abelian. -/
theorem isAbelian_of_disjoint_derived {C : Subalgebra R L}
    (hd : Disjoint (RightLeibnizAlgebra.lowerCentralSeries R L 1) C.toSubmodule) :
    C.IsAbelian := by
  rw [Subalgebra.isAbelian_iff]
  intro x hx y hy
  have h1 : ⁅x, y⁆ ∈ RightLeibnizAlgebra.lowerCentralSeries R L 1 :=
    RightLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top Submodule.mem_top
  have h2 : ⁅x, y⁆ ∈ C.toSubmodule := C.lie_mem hx hy
  exact (Submodule.mem_bot R).mp (hd.le_bot ⟨h1, h2⟩)

theorem isAbelian_of_isCompl_derived {C : Subalgebra R L}
    (hc : IsCompl (RightLeibnizAlgebra.lowerCentralSeries R L 1) C.toSubmodule) : C.IsAbelian :=
  isAbelian_of_disjoint_derived hc.disjoint

end

end CentralisersAndFrattini

end Papers.arxiv_2105_06797
