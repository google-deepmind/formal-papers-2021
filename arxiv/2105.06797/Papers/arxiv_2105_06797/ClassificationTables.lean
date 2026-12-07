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

public import Papers.arxiv_2105_06797.Tables
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5 Classification Table Verifications (`Table3L3`, `Table5L3`)

This module verifies representative benchmark algebras from the Section 5 classification tables of
Ceballos and Towers (`arXiv:2105.06797v1`), under standard Lean axioms:

1. `Table3L3`: the 5-dimensional solvable right Leibniz algebra `L_3` of Table 3 (3-dimensional
   nilradical), proved solvable, non-Lie, and satisfying `α(L) = β(L) = 2` whenever `(2 : F) ≠ 0`,
   disproving the remark on `main.tex` line 1039 citing Table 3 `L_3` as having `α ≠ β`.
2. `Table5L3`: the 6-dimensional nilpotent right Leibniz algebra `L_3` of Table 5 (4-dimensional
   derived algebra), proved nilpotent and satisfying `α(L) = β(L) = 5` over any field.

## Main declarations

- `Papers.arxiv_2105_06797.Table3L3`: `isSolvable`, `not_lie`, `alpha_eq`, `beta_eq`.
- `Papers.arxiv_2105_06797.Table5L3`: `isNilpotent`, `alpha_eq`, `beta_eq`.

## Source correspondence

- `main.tex` (`arXiv:2105.06797v1`), Section 5 (Tables 3 and 5,
  lines 588--591, 733--736, and 1039): `Table3L3`, `Table5L3`.

## Formalization Notes

- Section 5, concluding remark (`arXiv:2105.06797v1`, `main.tex` line 1039): cites `L_3` of
  Table 3 as a complex Leibniz algebra with `α ≠ β`,
  whereas `Table3L3.alpha_eq` and `Table3L3.beta_eq` establish `α = β = 2` (consistent with the
  values `α = 2, β = 2` printed in Table 3 itself, whereas Table 1 `L_3` is the table entry
  listing `α = 2 ≠ 1 = β`).
-/

public section

namespace Papers.arxiv_2105_06797

universe u

section TableBenchmarks

/-- Concrete 5-dimensional solvable non-Lie right Leibniz algebra on `F⁵` with nonzero basis
brackets `⁅e₁, e₁⁆ = e₃`, `⁅e₁, e₄⁆ = e₁`, `⁅e₄, e₁⁆ = -e₁`, `⁅e₃, e₄⁆ = 2 e₃`, and
`⁅e₂, e₅⁆ = e₂`. Over any field `F` with `(2 : F) ≠ 0`, `Table3L3 F` has dimension `5` and
satisfies `alpha F (Table3L3 F) = 2` and `beta F (Table3L3 F) = 2`. -/
@[ext]
structure Table3L3 (F : Type u) where
  /-- First basis coordinate (`e₁`). -/
  x1 : F
  /-- Second basis coordinate (`e₂`). -/
  x2 : F
  /-- Third basis coordinate (`e₃`). -/
  x3 : F
  /-- Fourth basis coordinate (`e₄`). -/
  x4 : F
  /-- Fifth basis coordinate (`e₅`). -/
  x5 : F

namespace Table3L3

variable {F : Type u} [Field F]

instance : Add (Table3L3 F) where
  add a b := ⟨a.x1 + b.x1, a.x2 + b.x2, a.x3 + b.x3, a.x4 + b.x4, a.x5 + b.x5⟩
instance : Zero (Table3L3 F) where zero := ⟨0, 0, 0, 0, 0⟩
instance : Neg (Table3L3 F) where neg a := ⟨-a.x1, -a.x2, -a.x3, -a.x4, -a.x5⟩
instance : Sub (Table3L3 F) where
  sub a b := ⟨a.x1 - b.x1, a.x2 - b.x2, a.x3 - b.x3, a.x4 - b.x4, a.x5 - b.x5⟩
instance : SMul F (Table3L3 F) where
  smul c a := ⟨c * a.x1, c * a.x2, c * a.x3, c * a.x4, c * a.x5⟩

@[simp] private lemma add_def (a b : Table3L3 F) :
    a + b = ⟨a.x1 + b.x1, a.x2 + b.x2, a.x3 + b.x3, a.x4 + b.x4, a.x5 + b.x5⟩ := rfl
@[simp] private lemma zero_def : (0 : Table3L3 F) = ⟨0, 0, 0, 0, 0⟩ := rfl
@[simp] private lemma neg_def (a : Table3L3 F) : -a = ⟨-a.x1, -a.x2, -a.x3, -a.x4, -a.x5⟩ := rfl
@[simp] private lemma sub_def (a b : Table3L3 F) :
    a - b = ⟨a.x1 - b.x1, a.x2 - b.x2, a.x3 - b.x3, a.x4 - b.x4, a.x5 - b.x5⟩ := rfl
@[simp] private lemma smul_def (c : F) (a : Table3L3 F) :
    c • a = ⟨c * a.x1, c * a.x2, c * a.x3, c * a.x4, c * a.x5⟩ := rfl

@[simp] theorem zero_x1 : (0 : Table3L3 F).x1 = 0 := rfl
@[simp] theorem zero_x2 : (0 : Table3L3 F).x2 = 0 := rfl
@[simp] theorem zero_x3 : (0 : Table3L3 F).x3 = 0 := rfl
@[simp] theorem zero_x4 : (0 : Table3L3 F).x4 = 0 := rfl
@[simp] theorem zero_x5 : (0 : Table3L3 F).x5 = 0 := rfl
@[simp] theorem add_x1 (a b : Table3L3 F) : (a + b).x1 = a.x1 + b.x1 := rfl
@[simp] theorem add_x2 (a b : Table3L3 F) : (a + b).x2 = a.x2 + b.x2 := rfl
@[simp] theorem add_x3 (a b : Table3L3 F) : (a + b).x3 = a.x3 + b.x3 := rfl
@[simp] theorem add_x4 (a b : Table3L3 F) : (a + b).x4 = a.x4 + b.x4 := rfl
@[simp] theorem add_x5 (a b : Table3L3 F) : (a + b).x5 = a.x5 + b.x5 := rfl
@[simp] theorem neg_x1 (a : Table3L3 F) : (-a).x1 = -a.x1 := rfl
@[simp] theorem neg_x2 (a : Table3L3 F) : (-a).x2 = -a.x2 := rfl
@[simp] theorem neg_x3 (a : Table3L3 F) : (-a).x3 = -a.x3 := rfl
@[simp] theorem neg_x4 (a : Table3L3 F) : (-a).x4 = -a.x4 := rfl
@[simp] theorem neg_x5 (a : Table3L3 F) : (-a).x5 = -a.x5 := rfl
@[simp] theorem sub_x1 (a b : Table3L3 F) : (a - b).x1 = a.x1 - b.x1 := rfl
@[simp] theorem sub_x2 (a b : Table3L3 F) : (a - b).x2 = a.x2 - b.x2 := rfl
@[simp] theorem sub_x3 (a b : Table3L3 F) : (a - b).x3 = a.x3 - b.x3 := rfl
@[simp] theorem sub_x4 (a b : Table3L3 F) : (a - b).x4 = a.x4 - b.x4 := rfl
@[simp] theorem sub_x5 (a b : Table3L3 F) : (a - b).x5 = a.x5 - b.x5 := rfl
@[simp] theorem smul_x1 (c : F) (a : Table3L3 F) : (c • a).x1 = c * a.x1 := rfl
@[simp] theorem smul_x2 (c : F) (a : Table3L3 F) : (c • a).x2 = c * a.x2 := rfl
@[simp] theorem smul_x3 (c : F) (a : Table3L3 F) : (c • a).x3 = c * a.x3 := rfl
@[simp] theorem smul_x4 (c : F) (a : Table3L3 F) : (c • a).x4 = c * a.x4 := rfl
@[simp] theorem smul_x5 (c : F) (a : Table3L3 F) : (c • a).x5 = c * a.x5 := rfl

instance : AddCommGroup (Table3L3 F) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module F (Table3L3 F) where
  one_smul a := by ext <;> simp
  mul_smul c d a := by ext <;> simp [mul_assoc]
  smul_zero c := by ext <;> simp
  smul_add c a b := by ext <;> simp [mul_add]
  add_smul c d a := by ext <;> simp [add_mul]
  zero_smul a := by ext <;> simp

instance : Bracket (Table3L3 F) (Table3L3 F) where
  bracket a b :=
    { x1 := a.x1 * b.x4 - a.x4 * b.x1
      x2 := a.x2 * b.x5
      x3 := a.x1 * b.x1 + 2 * (a.x3 * b.x4)
      x4 := 0
      x5 := 0 }

@[simp] private lemma bracket_def (a b : Table3L3 F) :
    ⁅a, b⁆ =
      { x1 := a.x1 * b.x4 - a.x4 * b.x1
        x2 := a.x2 * b.x5
        x3 := a.x1 * b.x1 + 2 * (a.x3 * b.x4)
        x4 := 0
        x5 := 0 } := rfl

@[simp] theorem bracket_x1 (a b : Table3L3 F) : ⁅a, b⁆.x1 = a.x1 * b.x4 - a.x4 * b.x1 := rfl
@[simp] theorem bracket_x2 (a b : Table3L3 F) : ⁅a, b⁆.x2 = a.x2 * b.x5 := rfl
@[simp] theorem bracket_x3 (a b : Table3L3 F) :
    ⁅a, b⁆.x3 = a.x1 * b.x1 + 2 * (a.x3 * b.x4) := rfl
@[simp] theorem bracket_x4 (a b : Table3L3 F) : ⁅a, b⁆.x4 = 0 := rfl
@[simp] theorem bracket_x5 (a b : Table3L3 F) : ⁅a, b⁆.x5 = 0 := rfl

instance : RightLeibnizRing (Table3L3 F) where
  add_lie a b c := by ext <;> simp <;> ring
  lie_add a b c := by ext <;> simp <;> ring
  lie_leibniz a b c := by ext <;> simp <;> ring

instance : RightLeibnizAlgebra F (Table3L3 F) where
  smul_lie c a b := by ext <;> simp <;> ring
  lie_smul c a b := by ext <;> simp <;> ring

/-- Standard coordinate basis `(e₁, e₂, e₃, e₄, e₅)` of `Table3L3 F`. -/
noncomputable def basis : Module.Basis (Fin 5) F (Table3L3 F) :=
  Module.Basis.ofEquivFun
    { toFun := fun a ↦ ![a.x1, a.x2, a.x3, a.x4, a.x5]
      invFun := fun f ↦ ⟨f 0, f 1, f 2, f 3, f 4⟩
      left_inv := fun _ ↦ by ext <;> rfl
      right_inv := fun f ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }

theorem finrank_eq : Module.finrank F (Table3L3 F) = 5 := by
  rw [Module.finrank_eq_card_basis basis, Fintype.card_fin]

private lemma bracket_eq_zero_iff (a b : Table3L3 F) :
    ⁅a, b⁆ = 0 ↔
      a.x1 * b.x4 - a.x4 * b.x1 = 0 ∧ a.x2 * b.x5 = 0 ∧
      a.x1 * b.x1 + 2 * (a.x3 * b.x4) = 0 := by
  rw [Table3L3.ext_iff]
  simp

private theorem two_le_beta : 2 ≤ beta F (Table3L3 F) := by
  let S : Submodule F (Table3L3 F) :=
    Submodule.span F {(⟨0, 1, 0, 0, 0⟩ : Table3L3 F), ⟨0, 0, 1, 0, 0⟩}
  have hS_mem : ∀ x : Table3L3 F, x ∈ S ↔ x.x1 = 0 ∧ x.x4 = 0 ∧ x.x5 = 0 := by
    intro x
    constructor
    · intro hx
      refine Submodule.span_induction (p := fun y _ ↦ y.x1 = 0 ∧ y.x4 = 0 ∧ y.x5 = 0)
        ?_ ⟨rfl, rfl, rfl⟩
        (fun u v _ _ hu hv ↦ ⟨by simp [hu.1, hv.1], by simp [hu.2.1, hv.2.1],
          by simp [hu.2.2, hv.2.2]⟩)
        (fun c u _ hu ↦ ⟨by simp [hu.1], by simp [hu.2.1], by simp [hu.2.2]⟩) hx
      rintro y (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨h1, h4, h5⟩
      have hsum : x = x.x2 • (⟨0, 1, 0, 0, 0⟩ : Table3L3 F) + x.x3 • ⟨0, 0, 1, 0, 0⟩ := by
        ext <;> simp [h1, h4, h5]
      rw [hsum]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))
  let J : Ideal F (Table3L3 F) :=
    { toSubmodule := S
      lie_mem_left' := fun {_ _} hb ↦ by
        obtain ⟨hb1, hb4, hb5⟩ := (hS_mem _).mp hb
        exact (hS_mem _).mpr ⟨by simp [hb1, hb4], rfl, rfl⟩
      lie_mem_right' := fun {_ _} ha ↦ by
        obtain ⟨ha1, ha4, ha5⟩ := (hS_mem _).mp ha
        exact (hS_mem _).mpr ⟨by simp [ha1, ha4], rfl, rfl⟩ }
  have hJab : J.IsAbelian := by
    rw [Ideal.isAbelian_iff]
    intro x hx y hy
    obtain ⟨hx1, hx4, _⟩ := (hS_mem x).mp hx
    obtain ⟨hy1, hy4, hy5⟩ := (hS_mem y).mp hy
    ext <;> simp [hx1, hx4, hy1, hy4, hy5]
  have hJdim : Module.finrank F ↥J.toSubmodule = 2 := by
    let e : ↥J.toSubmodule ≃ₗ[F] (F × F) :=
      { toFun := fun x ↦ (x.1.x2, x.1.x3)
        invFun := fun p ↦ ⟨⟨0, p.1, p.2, 0, 0⟩, (hS_mem _).mpr ⟨rfl, rfl, rfl⟩⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          obtain ⟨h1, h4, h5⟩ := (hS_mem x).mp hx
          exact Subtype.ext (Table3L3.ext h1.symm rfl rfl h4.symm h5.symm)
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have : FiniteDimensional F (Table3L3 F) := Module.Finite.of_basis basis
  exact hJdim ▸ finrank_le_beta_of_isAbelian hJab

private theorem isAbelian_subalgebra_le_two (h2 : (2 : F) ≠ 0) {A : Subalgebra F (Table3L3 F)}
    (hAab : A.IsAbelian) : Module.finrank F ↥A.toSubmodule ≤ 2 := by
  have : FiniteDimensional F (Table3L3 F) := Module.Finite.of_basis basis
  have hmem0 : ∀ x ∈ A, x.x4 = 0 → x.x1 = 0 := by
    intro x hx hx4
    have h0 := (bracket_eq_zero_iff x x).mp (Subalgebra.isAbelian_iff.mp hAab x hx x hx)
    have hsq : x.x1 * x.x1 = 0 := by simpa [hx4] using h0.2.2
    exact mul_self_eq_zero.mp hsq
  by_cases h4 : ∃ u ∈ A, u.x4 ≠ 0
  · obtain ⟨u, huA, hu4⟩ := h4
    have hx13 : ∀ y ∈ A, y.x4 = 0 → y.x1 = 0 ∧ y.x3 = 0 := by
      intro y hy hy4
      have hy1 := hmem0 y hy hy4
      have huy := (bracket_eq_zero_iff y u).mp (Subalgebra.isAbelian_iff.mp hAab y hy u huA)
      have h3 : 2 * (y.x3 * u.x4) = 0 := by simpa [hy1] using huy.2.2
      have h2u : (2 : F) * u.x4 ≠ 0 := mul_ne_zero h2 hu4
      have h3' : y.x3 * (2 * u.x4) = 0 := by linear_combination h3
      exact ⟨hy1, (mul_eq_zero.mp h3').resolve_right h2u⟩
    by_cases h5 : ∃ v ∈ A, v.x5 ≠ 0
    · obtain ⟨v, hvA, hv5⟩ := h5
      let f : ↥A.toSubmodule →ₗ[F] (F × F) :=
        { toFun := fun y ↦ (y.1.x4, y.1.x5)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hinj : Function.Injective f := by
        rw [injective_iff_map_eq_zero]
        intro ⟨y, hy⟩ hy0
        have hy4 : y.x4 = 0 := congrArg Prod.fst hy0
        have hy5 : y.x5 = 0 := congrArg Prod.snd hy0
        obtain ⟨hy1, hy3⟩ := hx13 y hy hy4
        have hyv := (bracket_eq_zero_iff y v).mp (Subalgebra.isAbelian_iff.mp hAab y hy v hvA)
        have hy2 : y.x2 = 0 := (mul_eq_zero.mp hyv.2.1).resolve_right hv5
        exact Subtype.ext (Table3L3.ext hy1 hy2 hy3 hy4 hy5)
      calc Module.finrank F ↥A.toSubmodule
          ≤ Module.finrank F (F × F) := LinearMap.finrank_le_finrank_of_injective hinj
        _ = 2 := by rw [Module.finrank_prod, Module.finrank_self]
    · push Not at h5
      let f : ↥A.toSubmodule →ₗ[F] (F × F) :=
        { toFun := fun y ↦ (y.1.x2, y.1.x4)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hinj : Function.Injective f := by
        rw [injective_iff_map_eq_zero]
        intro ⟨y, hy⟩ hy0
        have hy2 : y.x2 = 0 := congrArg Prod.fst hy0
        have hy4 : y.x4 = 0 := congrArg Prod.snd hy0
        obtain ⟨hy1, hy3⟩ := hx13 y hy hy4
        have hy5 : y.x5 = 0 := h5 y hy
        exact Subtype.ext (Table3L3.ext hy1 hy2 hy3 hy4 hy5)
      calc Module.finrank F ↥A.toSubmodule
          ≤ Module.finrank F (F × F) := LinearMap.finrank_le_finrank_of_injective hinj
        _ = 2 := by rw [Module.finrank_prod, Module.finrank_self]
  · push Not at h4
    by_cases h5 : ∃ v ∈ A, v.x5 ≠ 0
    · obtain ⟨v, hvA, hv5⟩ := h5
      let f : ↥A.toSubmodule →ₗ[F] (F × F) :=
        { toFun := fun y ↦ (y.1.x3, y.1.x5)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hinj : Function.Injective f := by
        rw [injective_iff_map_eq_zero]
        intro ⟨y, hy⟩ hy0
        have hy3 : y.x3 = 0 := congrArg Prod.fst hy0
        have hy5 : y.x5 = 0 := congrArg Prod.snd hy0
        have hy4 : y.x4 = 0 := h4 y hy
        have hy1 : y.x1 = 0 := hmem0 y hy hy4
        have hyv := (bracket_eq_zero_iff y v).mp (Subalgebra.isAbelian_iff.mp hAab y hy v hvA)
        have hy2 : y.x2 = 0 := (mul_eq_zero.mp hyv.2.1).resolve_right hv5
        exact Subtype.ext (Table3L3.ext hy1 hy2 hy3 hy4 hy5)
      calc Module.finrank F ↥A.toSubmodule
          ≤ Module.finrank F (F × F) := LinearMap.finrank_le_finrank_of_injective hinj
        _ = 2 := by rw [Module.finrank_prod, Module.finrank_self]
    · push Not at h5
      let f : ↥A.toSubmodule →ₗ[F] (F × F) :=
        { toFun := fun y ↦ (y.1.x2, y.1.x3)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hinj : Function.Injective f := by
        rw [injective_iff_map_eq_zero]
        intro ⟨y, hy⟩ hy0
        have hy2 : y.x2 = 0 := congrArg Prod.fst hy0
        have hy3 : y.x3 = 0 := congrArg Prod.snd hy0
        have hy4 : y.x4 = 0 := h4 y hy
        have hy5 : y.x5 = 0 := h5 y hy
        have hy1 : y.x1 = 0 := hmem0 y hy hy4
        exact Subtype.ext (Table3L3.ext hy1 hy2 hy3 hy4 hy5)
      calc Module.finrank F ↥A.toSubmodule
          ≤ Module.finrank F (F × F) := LinearMap.finrank_le_finrank_of_injective hinj
        _ = 2 := by rw [Module.finrank_prod, Module.finrank_self]

theorem alpha_eq (h2 : (2 : F) ≠ 0) : alpha F (Table3L3 F) = 2 := by
  have : FiniteDimensional F (Table3L3 F) := Module.Finite.of_basis basis
  have hle : alpha F (Table3L3 F) ≤ 2 := by
    rw [alpha_le_iff]
    intro A hA
    exact isAbelian_subalgebra_le_two h2 hA
  have hge := two_le_beta (F := F)
  have hba := beta_le_alpha (F := F) (L := Table3L3 F)
  omega

theorem beta_eq (h2 : (2 : F) ≠ 0) : beta F (Table3L3 F) = 2 := by
  have : FiniteDimensional F (Table3L3 F) := Module.Finite.of_basis basis
  have hge := two_le_beta (F := F)
  have hba := beta_le_alpha (F := F) (L := Table3L3 F)
  have ha := alpha_eq h2
  omega

theorem not_lie :
    ⁅(⟨1, 0, 0, 0, 0⟩ : Table3L3 F), (⟨1, 0, 0, 0, 0⟩ : Table3L3 F)⁆ ≠ 0 := by
  intro h0; have := congrArg Table3L3.x3 h0; simp at this

theorem isSolvable : IsSolvable F (Table3L3 F) := by
  refine ⟨3, ?_⟩
  have h1 : derivedSeries F (Table3L3 F) 1 ≤
      Submodule.span F {(⟨1, 0, 0, 0, 0⟩ : Table3L3 F), ⟨0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0⟩} := by
    rw [derivedSeries_succ, derivedSeries_zero, RightLeibnizAlgebra.bracketSubmodule_le_iff]
    intro a _ b _
    have heq : ⁅a, b⁆ = (a.x1 * b.x4 - a.x4 * b.x1) • (⟨1, 0, 0, 0, 0⟩ : Table3L3 F) +
        (a.x2 * b.x5) • ⟨0, 1, 0, 0, 0⟩ + (a.x1 * b.x1 + 2 * (a.x3 * b.x4)) • ⟨0, 0, 1, 0, 0⟩ := by
      ext <;> simp
    rw [heq]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inl rfl)))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inr rfl))))
  have h2 : derivedSeries F (Table3L3 F) 2 ≤
      Submodule.span F {(⟨0, 0, 1, 0, 0⟩ : Table3L3 F)} := by
    rw [derivedSeries_succ, RightLeibnizAlgebra.bracketSubmodule_le_iff]
    intro a ha b hb
    have ha45 : a.x4 = 0 ∧ a.x5 = 0 := by
      have ha' := h1 ha
      refine Submodule.span_induction (p := fun y _ ↦ y.x4 = 0 ∧ y.x5 = 0) ?_ ⟨rfl, rfl⟩
        (fun u v _ _ hu hv ↦ ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩)
        (fun c u _ hu ↦ ⟨by simp [hu.1], by simp [hu.2]⟩) ha'
      rintro y (rfl | rfl | rfl) <;> exact ⟨rfl, rfl⟩
    have hb45 : b.x4 = 0 ∧ b.x5 = 0 := by
      have hb' := h1 hb
      refine Submodule.span_induction (p := fun y _ ↦ y.x4 = 0 ∧ y.x5 = 0) ?_ ⟨rfl, rfl⟩
        (fun u v _ _ hu hv ↦ ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩)
        (fun c u _ hu ↦ ⟨by simp [hu.1], by simp [hu.2]⟩) hb'
      rintro y (rfl | rfl | rfl) <;> exact ⟨rfl, rfl⟩
    have heq : ⁅a, b⁆ = (a.x1 * b.x1) • (⟨0, 0, 1, 0, 0⟩ : Table3L3 F) := by
      ext <;> simp [ha45.1, hb45.1, hb45.2]
    rw [heq]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  rw [eq_bot_iff, derivedSeries_succ, RightLeibnizAlgebra.bracketSubmodule_le_iff]
  intro a ha b hb
  obtain ⟨ca, rfl⟩ := Submodule.mem_span_singleton.mp (h2 ha)
  obtain ⟨cb, rfl⟩ := Submodule.mem_span_singleton.mp (h2 hb)
  ext <;> simp

end Table3L3

/-- Concrete 6-dimensional nilpotent right Leibniz algebra on `F⁶` with nonzero basis brackets
`⁅e₁, e₁⁆ = e₆`, `⁅e₁, e₂⁆ = e₃ = -⁅e₂, e₁⁆`, `⁅e₁, e₃⁆ = e₄ = -⁅e₃, e₁⁆`, and
`⁅e₁, e₄⁆ = e₅ = -⁅e₄, e₁⁆`. Over any field `F`, `Table5L3 F` is nilpotent of dimension `6` with
4-dimensional derived algebra and `alpha F (Table5L3 F) = beta F (Table5L3 F) = 5` (achieved by
the 5-dimensional abelian ideal `span{e₂, e₃, e₄, e₅, e₆}`). -/
@[ext]
structure Table5L3 (F : Type u) where
  /-- First basis coordinate (`e₁`). -/
  x1 : F
  /-- Second basis coordinate (`e₂`). -/
  x2 : F
  /-- Third basis coordinate (`e₃`). -/
  x3 : F
  /-- Fourth basis coordinate (`e₄`). -/
  x4 : F
  /-- Fifth basis coordinate (`e₅`). -/
  x5 : F
  /-- Sixth basis coordinate (`e₆`). -/
  x6 : F

namespace Table5L3

variable {F : Type u} [Field F]

instance : Add (Table5L3 F) where
  add a b := ⟨a.x1 + b.x1, a.x2 + b.x2, a.x3 + b.x3, a.x4 + b.x4, a.x5 + b.x5, a.x6 + b.x6⟩
instance : Zero (Table5L3 F) where zero := ⟨0, 0, 0, 0, 0, 0⟩
instance : Neg (Table5L3 F) where neg a := ⟨-a.x1, -a.x2, -a.x3, -a.x4, -a.x5, -a.x6⟩
instance : Sub (Table5L3 F) where
  sub a b := ⟨a.x1 - b.x1, a.x2 - b.x2, a.x3 - b.x3, a.x4 - b.x4, a.x5 - b.x5, a.x6 - b.x6⟩
instance : SMul F (Table5L3 F) where
  smul c a := ⟨c * a.x1, c * a.x2, c * a.x3, c * a.x4, c * a.x5, c * a.x6⟩

@[simp] private lemma add_def (a b : Table5L3 F) :
    a + b = ⟨a.x1 + b.x1, a.x2 + b.x2, a.x3 + b.x3, a.x4 + b.x4, a.x5 + b.x5, a.x6 + b.x6⟩ := rfl
@[simp] private lemma zero_def : (0 : Table5L3 F) = ⟨0, 0, 0, 0, 0, 0⟩ := rfl
@[simp] private lemma neg_def (a : Table5L3 F) :
    -a = ⟨-a.x1, -a.x2, -a.x3, -a.x4, -a.x5, -a.x6⟩ := rfl
@[simp] private lemma sub_def (a b : Table5L3 F) :
    a - b = ⟨a.x1 - b.x1, a.x2 - b.x2, a.x3 - b.x3, a.x4 - b.x4, a.x5 - b.x5, a.x6 - b.x6⟩ := rfl
@[simp] private lemma smul_def (c : F) (a : Table5L3 F) :
    c • a = ⟨c * a.x1, c * a.x2, c * a.x3, c * a.x4, c * a.x5, c * a.x6⟩ := rfl

@[simp] theorem zero_x1 : (0 : Table5L3 F).x1 = 0 := rfl
@[simp] theorem zero_x2 : (0 : Table5L3 F).x2 = 0 := rfl
@[simp] theorem zero_x3 : (0 : Table5L3 F).x3 = 0 := rfl
@[simp] theorem zero_x4 : (0 : Table5L3 F).x4 = 0 := rfl
@[simp] theorem zero_x5 : (0 : Table5L3 F).x5 = 0 := rfl
@[simp] theorem zero_x6 : (0 : Table5L3 F).x6 = 0 := rfl
@[simp] theorem add_x1 (a b : Table5L3 F) : (a + b).x1 = a.x1 + b.x1 := rfl
@[simp] theorem add_x2 (a b : Table5L3 F) : (a + b).x2 = a.x2 + b.x2 := rfl
@[simp] theorem add_x3 (a b : Table5L3 F) : (a + b).x3 = a.x3 + b.x3 := rfl
@[simp] theorem add_x4 (a b : Table5L3 F) : (a + b).x4 = a.x4 + b.x4 := rfl
@[simp] theorem add_x5 (a b : Table5L3 F) : (a + b).x5 = a.x5 + b.x5 := rfl
@[simp] theorem add_x6 (a b : Table5L3 F) : (a + b).x6 = a.x6 + b.x6 := rfl
@[simp] theorem neg_x1 (a : Table5L3 F) : (-a).x1 = -a.x1 := rfl
@[simp] theorem neg_x2 (a : Table5L3 F) : (-a).x2 = -a.x2 := rfl
@[simp] theorem neg_x3 (a : Table5L3 F) : (-a).x3 = -a.x3 := rfl
@[simp] theorem neg_x4 (a : Table5L3 F) : (-a).x4 = -a.x4 := rfl
@[simp] theorem neg_x5 (a : Table5L3 F) : (-a).x5 = -a.x5 := rfl
@[simp] theorem neg_x6 (a : Table5L3 F) : (-a).x6 = -a.x6 := rfl
@[simp] theorem sub_x1 (a b : Table5L3 F) : (a - b).x1 = a.x1 - b.x1 := rfl
@[simp] theorem sub_x2 (a b : Table5L3 F) : (a - b).x2 = a.x2 - b.x2 := rfl
@[simp] theorem sub_x3 (a b : Table5L3 F) : (a - b).x3 = a.x3 - b.x3 := rfl
@[simp] theorem sub_x4 (a b : Table5L3 F) : (a - b).x4 = a.x4 - b.x4 := rfl
@[simp] theorem sub_x5 (a b : Table5L3 F) : (a - b).x5 = a.x5 - b.x5 := rfl
@[simp] theorem sub_x6 (a b : Table5L3 F) : (a - b).x6 = a.x6 - b.x6 := rfl
@[simp] theorem smul_x1 (c : F) (a : Table5L3 F) : (c • a).x1 = c * a.x1 := rfl
@[simp] theorem smul_x2 (c : F) (a : Table5L3 F) : (c • a).x2 = c * a.x2 := rfl
@[simp] theorem smul_x3 (c : F) (a : Table5L3 F) : (c • a).x3 = c * a.x3 := rfl
@[simp] theorem smul_x4 (c : F) (a : Table5L3 F) : (c • a).x4 = c * a.x4 := rfl
@[simp] theorem smul_x5 (c : F) (a : Table5L3 F) : (c • a).x5 = c * a.x5 := rfl
@[simp] theorem smul_x6 (c : F) (a : Table5L3 F) : (c • a).x6 = c * a.x6 := rfl

instance : AddCommGroup (Table5L3 F) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module F (Table5L3 F) where
  one_smul a := by ext <;> simp
  mul_smul c d a := by ext <;> simp [mul_assoc]
  smul_zero c := by ext <;> simp
  smul_add c a b := by ext <;> simp [mul_add]
  add_smul c d a := by ext <;> simp [add_mul]
  zero_smul a := by ext <;> simp

instance : Bracket (Table5L3 F) (Table5L3 F) where
  bracket a b :=
    { x1 := 0
      x2 := 0
      x3 := a.x1 * b.x2 - a.x2 * b.x1
      x4 := a.x1 * b.x3 - a.x3 * b.x1
      x5 := a.x1 * b.x4 - a.x4 * b.x1
      x6 := a.x1 * b.x1 }

@[simp] private lemma bracket_def (a b : Table5L3 F) :
    ⁅a, b⁆ =
      { x1 := 0
        x2 := 0
        x3 := a.x1 * b.x2 - a.x2 * b.x1
        x4 := a.x1 * b.x3 - a.x3 * b.x1
        x5 := a.x1 * b.x4 - a.x4 * b.x1
        x6 := a.x1 * b.x1 } := rfl

@[simp] theorem bracket_x1 (a b : Table5L3 F) : ⁅a, b⁆.x1 = 0 := rfl
@[simp] theorem bracket_x2 (a b : Table5L3 F) : ⁅a, b⁆.x2 = 0 := rfl
@[simp] theorem bracket_x3 (a b : Table5L3 F) : ⁅a, b⁆.x3 = a.x1 * b.x2 - a.x2 * b.x1 := rfl
@[simp] theorem bracket_x4 (a b : Table5L3 F) : ⁅a, b⁆.x4 = a.x1 * b.x3 - a.x3 * b.x1 := rfl
@[simp] theorem bracket_x5 (a b : Table5L3 F) : ⁅a, b⁆.x5 = a.x1 * b.x4 - a.x4 * b.x1 := rfl
@[simp] theorem bracket_x6 (a b : Table5L3 F) : ⁅a, b⁆.x6 = a.x1 * b.x1 := rfl

instance : RightLeibnizRing (Table5L3 F) where
  add_lie a b c := by ext <;> simp <;> ring
  lie_add a b c := by ext <;> simp <;> ring
  lie_leibniz a b c := by ext <;> simp <;> ring

instance : RightLeibnizAlgebra F (Table5L3 F) where
  smul_lie c a b := by ext <;> simp <;> ring
  lie_smul c a b := by ext <;> simp <;> ring

/-- Standard coordinate basis `(e₁, e₂, e₃, e₄, e₅, e₆)` of `Table5L3 F`. -/
noncomputable def basis : Module.Basis (Fin 6) F (Table5L3 F) :=
  Module.Basis.ofEquivFun
    { toFun := fun a ↦ ![a.x1, a.x2, a.x3, a.x4, a.x5, a.x6]
      invFun := fun f ↦ ⟨f 0, f 1, f 2, f 3, f 4, f 5⟩
      left_inv := fun _ ↦ by ext <;> rfl
      right_inv := fun f ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }

theorem finrank_eq : Module.finrank F (Table5L3 F) = 6 := by
  rw [Module.finrank_eq_card_basis basis, Fintype.card_fin]

theorem isNilpotent : RightLeibnizAlgebra.IsNilpotent F (Table5L3 F) := by
  refine ⟨4, ?_⟩
  have h1 : RightLeibnizAlgebra.lowerCentralSeries F (Table5L3 F) 1 ≤
      Submodule.span F {(⟨0, 0, 1, 0, 0, 0⟩ : Table5L3 F), ⟨0, 0, 0, 1, 0, 0⟩,
        ⟨0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 1⟩} := by
    rw [RightLeibnizAlgebra.lowerCentralSeries_succ, RightLeibnizAlgebra.lowerCentralSeries_zero,
      RightLeibnizAlgebra.bracketSubmodule_le_iff]
    intro a _ b _
    have heq : ⁅a, b⁆ = (a.x1 * b.x2 - a.x2 * b.x1) • (⟨0, 0, 1, 0, 0, 0⟩ : Table5L3 F) +
        (a.x1 * b.x3 - a.x3 * b.x1) • ⟨0, 0, 0, 1, 0, 0⟩ +
        (a.x1 * b.x4 - a.x4 * b.x1) • ⟨0, 0, 0, 0, 1, 0⟩ +
        (a.x1 * b.x1) • ⟨0, 0, 0, 0, 0, 1⟩ := by
      ext <;> simp
    rw [heq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inl rfl)))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inr (Or.inl rfl))))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inr (Or.inr rfl)))))
  have hx12 : ∀ x ∈ RightLeibnizAlgebra.lowerCentralSeries F (Table5L3 F) 1,
      x.x1 = 0 ∧ x.x2 = 0 := by
    intro x hx
    refine Submodule.span_induction (p := fun y _ ↦ y.x1 = 0 ∧ y.x2 = 0) ?_ ⟨rfl, rfl⟩
      (fun u v _ _ hu hv ↦ ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩)
      (fun c u _ hu ↦ ⟨by simp [hu.1], by simp [hu.2]⟩) (h1 hx)
    rintro y (rfl | rfl | rfl | rfl) <;> exact ⟨rfl, rfl⟩
  have hx123 : ∀ x ∈ RightLeibnizAlgebra.lowerCentralSeries F (Table5L3 F) 2,
      x.x1 = 0 ∧ x.x2 = 0 ∧ x.x3 = 0 := by
    intro x hx
    rw [RightLeibnizAlgebra.lowerCentralSeries_succ] at hx
    refine Submodule.span_induction (p := fun y _ ↦ y.x1 = 0 ∧ y.x2 = 0 ∧ y.x3 = 0) ?_
      ⟨rfl, rfl, rfl⟩
      (fun u v _ _ hu hv ↦ ⟨by simp [hu.1, hv.1], by simp [hu.2.1, hv.2.1],
        by simp [hu.2.2, hv.2.2]⟩)
      (fun c u _ hu ↦ ⟨by simp [hu.1], by simp [hu.2.1], by simp [hu.2.2]⟩) hx
    rintro _ ⟨a, ha, b, _, rfl⟩
    obtain ⟨ha1, ha2⟩ := hx12 a ha
    exact ⟨rfl, rfl, by simp [ha1, ha2]⟩
  have hx1234 : ∀ x ∈ RightLeibnizAlgebra.lowerCentralSeries F (Table5L3 F) 3,
      x.x1 = 0 ∧ x.x2 = 0 ∧ x.x3 = 0 ∧ x.x4 = 0 := by
    intro x hx
    rw [RightLeibnizAlgebra.lowerCentralSeries_succ] at hx
    refine Submodule.span_induction
      (p := fun y _ ↦ y.x1 = 0 ∧ y.x2 = 0 ∧ y.x3 = 0 ∧ y.x4 = 0) ?_ ⟨rfl, rfl, rfl, rfl⟩
      (fun u v _ _ hu hv ↦ ⟨by simp [hu.1, hv.1], by simp [hu.2.1, hv.2.1],
        by simp [hu.2.2.1, hv.2.2.1], by simp [hu.2.2.2, hv.2.2.2]⟩)
      (fun c u _ hu ↦ ⟨by simp [hu.1], by simp [hu.2.1], by simp [hu.2.2.1],
        by simp [hu.2.2.2]⟩) hx
    rintro _ ⟨a, ha, b, _, rfl⟩
    obtain ⟨ha1, ha2, ha3⟩ := hx123 a ha
    exact ⟨rfl, rfl, by simp [ha1, ha2], by simp [ha1, ha3]⟩
  rw [eq_bot_iff, RightLeibnizAlgebra.lowerCentralSeries_succ,
    RightLeibnizAlgebra.bracketSubmodule_le_iff]
  intro a ha b _
  obtain ⟨ha1, ha2, ha3, ha4⟩ := hx1234 a ha
  ext <;> simp [ha1, ha2, ha3, ha4]

private theorem five_le_beta : 5 ≤ beta F (Table5L3 F) := by
  have : FiniteDimensional F (Table5L3 F) := Module.Finite.of_basis basis
  let S : Submodule F (Table5L3 F) :=
    Submodule.span F {⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0⟩,
      ⟨0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 1⟩}
  have hS_mem : ∀ x : Table5L3 F, x ∈ S ↔ x.x1 = 0 := by
    intro x
    constructor
    · intro hx
      refine Submodule.span_induction (p := fun y _ ↦ y.x1 = 0) ?_ rfl
        (fun u v _ _ hu hv ↦ by simp [hu, hv])
        (fun c u _ hu ↦ by simp [hu]) hx
      rintro y (rfl | rfl | rfl | rfl | rfl) <;> rfl
    · intro hx1
      have hsum : x = x.x2 • (⟨0, 1, 0, 0, 0, 0⟩ : Table5L3 F) +
          x.x3 • ⟨0, 0, 1, 0, 0, 0⟩ + x.x4 • ⟨0, 0, 0, 1, 0, 0⟩ +
          x.x5 • ⟨0, 0, 0, 0, 1, 0⟩ + x.x6 • ⟨0, 0, 0, 0, 0, 1⟩ := by
        ext <;> simp [hx1]
      rw [hsum]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inl rfl)))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inr (Or.inl rfl))))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  let J : Ideal F (Table5L3 F) :=
    { toSubmodule := S
      lie_mem_left' := fun {_ _} _ ↦ (hS_mem _).mpr rfl
      lie_mem_right' := fun {_ _} _ ↦ (hS_mem _).mpr rfl }
  have hJab : J.IsAbelian := by
    rw [Ideal.isAbelian_iff]
    intro x hx y hy
    have hx1 := (hS_mem x).mp hx
    have hy1 := (hS_mem y).mp hy
    ext <;> simp [hx1, hy1]
  have hJdim : Module.finrank F ↥J.toSubmodule = 5 := by
    let e : ↥J.toSubmodule ≃ₗ[F] (Fin 5 → F) :=
      { toFun := fun x ↦ ![x.1.x2, x.1.x3, x.1.x4, x.1.x5, x.1.x6]
        invFun := fun f ↦ ⟨⟨0, f 0, f 1, f 2, f 3, f 4⟩, (hS_mem _).mpr rfl⟩
        left_inv := fun ⟨x, hx⟩ ↦
          Subtype.ext (Table5L3.ext ((hS_mem x).mp hx).symm rfl rfl rfl rfl rfl)
        right_inv := fun f ↦ by ext i; fin_cases i <;> rfl
        map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
        map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
    rw [e.finrank_eq, Module.finrank_fin_fun]
  exact hJdim ▸ finrank_le_beta_of_isAbelian hJab

theorem alpha_eq : alpha F (Table5L3 F) = 5 := by
  have : FiniteDimensional F (Table5L3 F) := Module.Finite.of_basis basis
  have hle : alpha F (Table5L3 F) ≤ 5 := by
    rw [alpha_le_iff]
    intro A hA
    by_contra hgt
    have htop : Module.finrank F ↥A.toSubmodule = 6 := by
      have := Submodule.finrank_le A.toSubmodule
      rw [finrank_eq] at this
      omega
    have hAtop : A = ⊤ :=
      Subalgebra.toSubmodule_injective (Submodule.eq_top_of_finrank_eq (by rw [finrank_eq, htop]))
    have hLab : RightLeibnizAlgebra.IsAbelian F (Table5L3 F) :=
      Subalgebra.isAbelian_top_iff.mp (hAtop ▸ hA)
    have h0 := RightLeibnizAlgebra.isAbelian_iff.mp hLab (⟨1, 0, 0, 0, 0, 0⟩ : Table5L3 F)
      ⟨1, 0, 0, 0, 0, 0⟩
    have hx6 := congrArg Table5L3.x6 h0
    simp at hx6
  have hge := five_le_beta (F := F)
  have hba := beta_le_alpha (F := F) (L := Table5L3 F)
  omega

theorem beta_eq : beta F (Table5L3 F) = 5 := by
  have : FiniteDimensional F (Table5L3 F) := Module.Finite.of_basis basis
  have hge := five_le_beta (F := F)
  have hba := beta_le_alpha (F := F) (L := Table5L3 F)
  have ha := alpha_eq (F := F)
  omega

end Table5L3

end TableBenchmarks

end Papers.arxiv_2105_06797
