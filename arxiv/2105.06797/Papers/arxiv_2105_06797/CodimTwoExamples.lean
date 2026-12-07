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

public import Papers.arxiv_2105_06797.CodimTwo
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Intended-Domain Witnesses for Codimension-Two Regimes

This module provides concrete right Leibniz algebra models witnessing joint intended-domain
non-vacuity for the three structural regimes in Section 3 of Ceballos and Towers
(`arXiv:2105.06797v1`), under standard Lean axioms:

1. `Heisenberg5 F`: the 5-dimensional Heisenberg Lie algebra over any field `F` with `(2 : F) ≠ 0`,
   which is nilpotent and supersolvable with `dim L = 5` and `α(L) = β(L) = 3` (inhabiting
   `nilpcodim2`, `supsolvcodim2`, and branch (i) of `solvcodim2`).
2. `Example31.satisfies_solvcodim2_branch_two`: over `ℝ`, `Example31 ℝ` (`dim = 4`, `α = 2`,
   `β = 1`, solvable Lie) inhabits branch (ii) of `solvcodim2_codim_two`.
3. `Example32.satisfies_solvcodim2_branch_three`: over `ℝ`, `Example32 ℝ` (`dim = 5`, `α = 3`,
   `β = 2`, solvable non-Lie with nontrivial Leibniz kernel) inhabits branch (iii) of
   `solvcodim2_codim_two`.

## Main declarations

- `Papers.arxiv_2105_06797.Heisenberg5`: 5-dimensional Heisenberg Lie algebra (`isNilpotent`,
  `isSupersolvable`, `finrank_eq`, `alpha_eq`, `beta_eq`).
- `Papers.arxiv_2105_06797.Example31.satisfies_solvcodim2_branch_two`: explicit branch-(ii)
  inhabitation witness for `Example31 ℝ`.
- `Papers.arxiv_2105_06797.Example32.satisfies_solvcodim2_branch_three`: explicit branch-(iii)
  inhabitation witness for `Example32 ℝ`.

## Source correspondence

- `main.tex` (`arXiv:2105.06797v1`), Section 3 (lines 210--361):
  `Heisenberg5`, `Example31.satisfies_solvcodim2_branch_two`,
  `Example32.satisfies_solvcodim2_branch_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_06797

universe u

/-! ### 1. Five-dimensional Heisenberg Lie algebra (`nilpcodim2` / `supsolvcodim2` witness) -/

section HeisenbergFive

/-- The 5-dimensional Heisenberg Lie (hence right Leibniz) algebra on `F⁵` with nonzero brackets
`⁅e₁, e₂⁆ = -⁅e₂, e₁⁆ = e₅` and `⁅e₃, e₄⁆ = -⁅e₄, e₃⁆ = e₅`. -/
@[ext]
structure Heisenberg5 (F : Type u) where
  /-- First basis coordinate (`e₁`). -/
  x1 : F
  /-- Second basis coordinate (`e₂`). -/
  x2 : F
  /-- Third basis coordinate (`e₃`). -/
  x3 : F
  /-- Fourth basis coordinate (`e₄`). -/
  x4 : F
  /-- Fifth (central) basis coordinate (`e₅`). -/
  x5 : F

namespace Heisenberg5

section Field

variable {F : Type u} [Field F]

instance instZero : Zero (Heisenberg5 F) := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance instAdd : Add (Heisenberg5 F) :=
  ⟨fun u v ↦ ⟨u.x1 + v.x1, u.x2 + v.x2, u.x3 + v.x3, u.x4 + v.x4, u.x5 + v.x5⟩⟩
instance instNeg : Neg (Heisenberg5 F) := ⟨fun u ↦ ⟨-u.x1, -u.x2, -u.x3, -u.x4, -u.x5⟩⟩
instance instSub : Sub (Heisenberg5 F) :=
  ⟨fun u v ↦ ⟨u.x1 - v.x1, u.x2 - v.x2, u.x3 - v.x3, u.x4 - v.x4, u.x5 - v.x5⟩⟩
instance instSMul : SMul F (Heisenberg5 F) :=
  ⟨fun r u ↦ ⟨r * u.x1, r * u.x2, r * u.x3, r * u.x4, r * u.x5⟩⟩
instance instBracket : Bracket (Heisenberg5 F) (Heisenberg5 F) :=
  ⟨fun u v ↦ ⟨0, 0, 0, 0, u.x1 * v.x2 - u.x2 * v.x1 + u.x3 * v.x4 - u.x4 * v.x3⟩⟩

@[simp] theorem zero_x1 : (0 : Heisenberg5 F).x1 = 0 := rfl
@[simp] theorem zero_x2 : (0 : Heisenberg5 F).x2 = 0 := rfl
@[simp] theorem zero_x3 : (0 : Heisenberg5 F).x3 = 0 := rfl
@[simp] theorem zero_x4 : (0 : Heisenberg5 F).x4 = 0 := rfl
@[simp] theorem zero_x5 : (0 : Heisenberg5 F).x5 = 0 := rfl
@[simp] theorem add_x1 (u v : Heisenberg5 F) : (u + v).x1 = u.x1 + v.x1 := rfl
@[simp] theorem add_x2 (u v : Heisenberg5 F) : (u + v).x2 = u.x2 + v.x2 := rfl
@[simp] theorem add_x3 (u v : Heisenberg5 F) : (u + v).x3 = u.x3 + v.x3 := rfl
@[simp] theorem add_x4 (u v : Heisenberg5 F) : (u + v).x4 = u.x4 + v.x4 := rfl
@[simp] theorem add_x5 (u v : Heisenberg5 F) : (u + v).x5 = u.x5 + v.x5 := rfl
@[simp] theorem sub_x1 (u v : Heisenberg5 F) : (u - v).x1 = u.x1 - v.x1 := rfl
@[simp] theorem sub_x2 (u v : Heisenberg5 F) : (u - v).x2 = u.x2 - v.x2 := rfl
@[simp] theorem sub_x3 (u v : Heisenberg5 F) : (u - v).x3 = u.x3 - v.x3 := rfl
@[simp] theorem sub_x4 (u v : Heisenberg5 F) : (u - v).x4 = u.x4 - v.x4 := rfl
@[simp] theorem sub_x5 (u v : Heisenberg5 F) : (u - v).x5 = u.x5 - v.x5 := rfl
@[simp] theorem smul_x1 (r : F) (u : Heisenberg5 F) : (r • u).x1 = r * u.x1 := rfl
@[simp] theorem smul_x2 (r : F) (u : Heisenberg5 F) : (r • u).x2 = r * u.x2 := rfl
@[simp] theorem smul_x3 (r : F) (u : Heisenberg5 F) : (r • u).x3 = r * u.x3 := rfl
@[simp] theorem smul_x4 (r : F) (u : Heisenberg5 F) : (r • u).x4 = r * u.x4 := rfl
@[simp] theorem smul_x5 (r : F) (u : Heisenberg5 F) : (r • u).x5 = r * u.x5 := rfl
@[simp] theorem bracket_x1 (u v : Heisenberg5 F) : ⁅u, v⁆.x1 = 0 := rfl
@[simp] theorem bracket_x2 (u v : Heisenberg5 F) : ⁅u, v⁆.x2 = 0 := rfl
@[simp] theorem bracket_x3 (u v : Heisenberg5 F) : ⁅u, v⁆.x3 = 0 := rfl
@[simp] theorem bracket_x4 (u v : Heisenberg5 F) : ⁅u, v⁆.x4 = 0 := rfl
@[simp] theorem bracket_x5 (u v : Heisenberg5 F) :
    ⁅u, v⁆.x5 = u.x1 * v.x2 - u.x2 * v.x1 + u.x3 * v.x4 - u.x4 * v.x3 := rfl

instance instAddCommGroup : AddCommGroup (Heisenberg5 F) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  add_comm _ _ := by ext <;> exact add_comm _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  nsmul := nsmulRec; zsmul := zsmulRec

instance instModule : Module F (Heisenberg5 F) where
  one_smul _ := by ext <;> exact one_mul _
  mul_smul _ _ _ := by ext <;> exact mul_assoc _ _ _
  smul_zero _ := by ext <;> exact mul_zero _
  smul_add _ _ _ := by ext <;> exact mul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_mul _ _ _
  zero_smul _ := by ext <;> exact zero_mul _

instance instRightLeibnizRing : RightLeibnizRing (Heisenberg5 F) where
  add_lie _ _ _ := by ext <;> simp; ring
  lie_add _ _ _ := by ext <;> simp; ring
  lie_leibniz _ _ _ := by ext <;> simp

instance instRightLeibnizAlgebra : RightLeibnizAlgebra F (Heisenberg5 F) where
  smul_lie _ _ _ := by ext <;> simp; ring
  lie_smul _ _ _ := by ext <;> simp; ring

/-- Coordinate linear equivalence `Heisenberg5 F ≃ₗ[F] (Fin 5 → F)`. -/
def equivFin5 : Heisenberg5 F ≃ₗ[F] (Fin 5 → F) :=
  ⟨⟨⟨fun u ↦ ![u.x1, u.x2, u.x3, u.x4, u.x5], fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩,
    fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩,
    fun f ↦ ⟨f 0, f 1, f 2, f 3, f 4⟩, fun _ ↦ by ext <;> rfl,
    fun _ ↦ by ext i; fin_cases i <;> rfl⟩

instance instFiniteDimensional : FiniteDimensional F (Heisenberg5 F) :=
  FiniteDimensional.of_injective (equivFin5 (F := F)).toLinearMap (equivFin5 (F := F)).injective

/-- `Heisenberg5 F` has dimension `5`. -/
@[simp] theorem finrank_eq : Module.finrank F (Heisenberg5 F) = 5 := by
  rw [(equivFin5 (F := F)).finrank_eq, Module.finrank_fin_fun]

/-- `Heisenberg5 F` is 2-step nilpotent. -/
theorem isNilpotent : RightLeibnizAlgebra.IsNilpotent F (Heisenberg5 F) := by
  let Z : Submodule F (Heisenberg5 F) :=
    { carrier := {u | u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 ∧ u.x4 = 0}
      zero_mem' := ⟨rfl, rfl, rfl, rfl⟩
      add_mem' := fun {a b} ha hb ↦
        ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1],
         by simp [ha.2.2.1, hb.2.2.1], by simp [ha.2.2.2, hb.2.2.2]⟩
      smul_mem' := fun _ {u} hu ↦
        ⟨by simp [hu.1], by simp [hu.2.1], by simp [hu.2.2.1], by simp [hu.2.2.2]⟩ }
  have h1 : RightLeibnizAlgebra.lowerCentralSeries F (Heisenberg5 F) 1 ≤ Z :=
    RightLeibnizAlgebra.bracketSubmodule_le_iff.mpr fun _ _ _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨2, eq_bot_iff.mpr (le_trans (RightLeibnizAlgebra.bracketSubmodule_mono h1 le_top) ?_)⟩
  exact RightLeibnizAlgebra.bracketSubmodule_le_iff.mpr fun u hu _ _ ↦
    (Submodule.mem_bot F).mpr (by ext <;> simp [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2])

/-- `Heisenberg5 F` is supersolvable. -/
theorem isSupersolvable : IsSupersolvable F (Heisenberg5 F) := by
  let p1 : Heisenberg5 F →ₗ[F] F := ⟨⟨x1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let p2 : Heisenberg5 F →ₗ[F] F := ⟨⟨x2, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let p3 : Heisenberg5 F →ₗ[F] F := ⟨⟨x3, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let p4 : Heisenberg5 F →ₗ[F] F := ⟨⟨x4, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let J1 : Ideal F (Heisenberg5 F) :=
    { toSubmodule := LinearMap.ker p1 ⊓ (LinearMap.ker p2 ⊓ (LinearMap.ker p3 ⊓ LinearMap.ker p4))
      lie_mem_left' := fun {a b} _ ↦ ⟨rfl, rfl, rfl, rfl⟩
      lie_mem_right' := fun {a b} _ ↦ ⟨rfl, rfl, rfl, rfl⟩ }
  let J2 : Ideal F (Heisenberg5 F) :=
    { toSubmodule := LinearMap.ker p1 ⊓ (LinearMap.ker p2 ⊓ LinearMap.ker p3)
      lie_mem_left' := fun {a b} _ ↦ ⟨rfl, rfl, rfl⟩
      lie_mem_right' := fun {a b} _ ↦ ⟨rfl, rfl, rfl⟩ }
  let J3 : Ideal F (Heisenberg5 F) :=
    { toSubmodule := LinearMap.ker p1 ⊓ LinearMap.ker p2
      lie_mem_left' := fun {a b} _ ↦ ⟨rfl, rfl⟩
      lie_mem_right' := fun {a b} _ ↦ ⟨rfl, rfl⟩ }
  let J4 : Ideal F (Heisenberg5 F) :=
    { toSubmodule := LinearMap.ker p1
      lie_mem_left' := fun {a b} _ ↦ rfl
      lie_mem_right' := fun {a b} _ ↦ rfl }
  have h12 : J1 ≤ J2 := fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩
  have h23 : J2 ≤ J3 := fun _ h ↦ ⟨h.1, h.2.1⟩
  have h34 : J3 ≤ J4 := fun _ h ↦ h.1
  have hd1 : Module.finrank F ↥J1.toSubmodule = 1 := by
    let e : ↥J1.toSubmodule ≃ₗ[F] F :=
      ⟨⟨⟨fun u ↦ u.1.x5, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
        fun c ↦ ⟨⟨0, 0, 0, 0, c⟩, by dsimp [J1]; exact ⟨rfl, rfl, rfl, rfl⟩⟩,
        fun ⟨u, hu⟩ ↦ Subtype.ext (by
          dsimp [J1] at hu
          change u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 ∧ u.x4 = 0 at hu
          ext <;> simp [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2]),
        fun _ ↦ rfl⟩
    rw [e.finrank_eq, Module.finrank_self]
  have hd2 : Module.finrank F ↥J2.toSubmodule = 2 := by
    let e : ↥J2.toSubmodule ≃ₗ[F] (Fin 2 → F) :=
      ⟨⟨⟨fun u ↦ ![u.1.x4, u.1.x5], fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩,
        fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩,
        fun f ↦ ⟨⟨0, 0, 0, f 0, f 1⟩, by dsimp [J2]; exact ⟨rfl, rfl, rfl⟩⟩,
        fun ⟨u, hu⟩ ↦ Subtype.ext (by
          dsimp [J2] at hu
          change u.x1 = 0 ∧ u.x2 = 0 ∧ u.x3 = 0 at hu
          ext <;> simp [hu.1, hu.2.1, hu.2.2]),
        fun _ ↦ by ext i; fin_cases i <;> rfl⟩
    rw [e.finrank_eq, Module.finrank_fin_fun]
  have hd3 : Module.finrank F ↥J3.toSubmodule = 3 := by
    let e : ↥J3.toSubmodule ≃ₗ[F] (Fin 3 → F) :=
      ⟨⟨⟨fun u ↦ ![u.1.x3, u.1.x4, u.1.x5], fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩,
        fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩,
        fun f ↦ ⟨⟨0, 0, f 0, f 1, f 2⟩, by dsimp [J3]; exact ⟨rfl, rfl⟩⟩,
        fun ⟨u, hu⟩ ↦ Subtype.ext (by
          dsimp [J3] at hu
          change u.x1 = 0 ∧ u.x2 = 0 at hu
          ext <;> simp [hu.1, hu.2]),
        fun _ ↦ by ext i; fin_cases i <;> rfl⟩
    rw [e.finrank_eq, Module.finrank_fin_fun]
  have hd4 : Module.finrank F ↥J4.toSubmodule = 4 := by
    let e : ↥J4.toSubmodule ≃ₗ[F] (Fin 4 → F) :=
      ⟨⟨⟨fun u ↦ ![u.1.x2, u.1.x3, u.1.x4, u.1.x5], fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩,
        fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩,
        fun f ↦ ⟨⟨0, f 0, f 1, f 2, f 3⟩, by dsimp [J4]; rfl⟩,
        fun ⟨u, hu⟩ ↦ Subtype.ext (by
          dsimp [J4] at hu
          have hu1 : u.x1 = 0 := hu
          ext <;> simp [hu1]),
        fun _ ↦ by ext i; fin_cases i <;> rfl⟩
    rw [e.finrank_eq, Module.finrank_fin_fun]
  let flag : ℕ → Ideal F (Heisenberg5 F) := fun k ↦
    if k = 0 then ⊥ else if k = 1 then J1 else if k = 2 then J2 else if k = 3 then J3
    else if k = 4 then J4 else ⊤
  have hflag_mono : Monotone flag := monotone_nat_of_le_succ fun n ↦ by
    rcases n with _ | _ | _ | _ | _ | n
    · exact bot_le
    · exact h12
    · exact h23
    · exact h34
    · exact le_top
    · exact le_top
  have hflag_dim : ∀ k : ℕ, k ≤ 5 → Module.finrank F ↥(flag k).toSubmodule = k := by
    intro k hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact show Module.finrank F ↥(⊥ : Ideal F (Heisenberg5 F)).toSubmodule = 0 by simp
    · exact hd1
    · exact hd2
    · exact hd3
    · exact hd4
    · exact show Module.finrank F ↥(⊤ : Ideal F (Heisenberg5 F)).toSubmodule = 5 by simp
  refine ⟨inferInstance, fun i ↦ flag i.val, fun i j hij ↦ hflag_mono hij, fun i ↦ ?_⟩
  dsimp only
  have h5 : Module.finrank F (Heisenberg5 F) = 5 := finrank_eq
  exact hflag_dim i.val (by omega)

/-- Over any field `F`, `alpha F (Heisenberg5 F) = 3` (achieved by `span{e₁, e₃, e₅}`). -/
theorem alpha_eq : alpha F (Heisenberg5 F) = 3 := by
  rw [eq_alpha_iff]
  let p2 : Heisenberg5 F →ₗ[F] F := ⟨⟨x2, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let p4 : Heisenberg5 F →ₗ[F] F := ⟨⟨x4, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let W : Submodule F (Heisenberg5 F) := LinearMap.ker p2 ⊓ LinearMap.ker p4
  have hWlie : ∀ u ∈ W, ∀ v ∈ W, ⁅u, v⁆ = 0 := fun u hu v hv ↦ by
    change u.x2 = 0 ∧ u.x4 = 0 at hu; change v.x2 = 0 ∧ v.x4 = 0 at hv
    ext <;> simp [hu.1, hu.2, hv.1, hv.2]
  let eW : ↥W ≃ₗ[F] (Fin 3 → F) :=
    ⟨⟨⟨fun u ↦ ![u.1.x1, u.1.x3, u.1.x5], fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩,
      fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩,
      fun f ↦ ⟨⟨f 0, 0, f 1, 0, f 2⟩, ⟨rfl, rfl⟩⟩,
      fun ⟨u, hu⟩ ↦ Subtype.ext (by
        change u.x2 = 0 ∧ u.x4 = 0 at hu
        ext <;> simp [hu.1, hu.2]),
      fun _ ↦ by ext i; fin_cases i <;> rfl⟩
  refine ⟨⟨Subalgebra.ofSubmoduleOfLieZero W hWlie,
    Subalgebra.isAbelian_ofSubmoduleOfLieZero W hWlie,
    by change Module.finrank F ↥W = 3; rw [eW.finrank_eq, Module.finrank_fin_fun]⟩, fun B hB ↦ ?_⟩
  let proj : Heisenberg5 F →ₗ[F] (Fin 4 → F) :=
    ⟨⟨fun u ↦ ![u.x1, u.x2, u.x3, u.x4], fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩,
      fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩
  have hker_proj : Module.finrank F ↥(LinearMap.ker proj) = 1 := by
    let eK : ↥(LinearMap.ker proj) ≃ₗ[F] F :=
      ⟨⟨⟨fun u ↦ u.1.x5, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
        fun c ↦ ⟨⟨0, 0, 0, 0, c⟩, by ext i; fin_cases i <;> rfl⟩,
        fun ⟨u, hu⟩ ↦ Subtype.ext (by
          have h0 := congrFun hu 0; have h1 := congrFun hu 1
          have h2 := congrFun hu 2; have h3 := congrFun hu 3
          ext <;> simp_all [proj]),
        fun _ ↦ rfl⟩
    rw [eK.finrank_eq, Module.finrank_self]
  let U : Submodule F (Fin 4 → F) := B.toSubmodule.map proj
  have hU_dim : Module.finrank F ↥B.toSubmodule ≤ Module.finrank F ↥U + 1 := by
    let rproj : ↥B.toSubmodule →ₗ[F] ↥U := proj.restrict fun _ h ↦ Submodule.mem_map_of_mem h
    have hrn := LinearMap.finrank_range_add_finrank_ker rproj
    have hrg : LinearMap.range rproj = ⊤ := by
      ext ⟨y, hy⟩; simp only [Submodule.mem_top, iff_true, LinearMap.mem_range]
      obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.mp hy
      exact ⟨⟨b, hb⟩, rfl⟩
    rw [hrg, finrank_top] at hrn
    have hker_le : Module.finrank F ↥(LinearMap.ker rproj) ≤ 1 := by
      let f : ↥(LinearMap.ker rproj) →ₗ[F] ↥(LinearMap.ker proj) :=
        ⟨⟨fun x ↦ ⟨x.1.1, Subtype.ext_iff.mp x.2⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      have hfinj : Function.Injective f := fun x y hxy ↦
        Subtype.ext (Subtype.ext (congrArg (fun z : ↥(LinearMap.ker proj) ↦ z.1) hxy))
      simpa [hker_proj] using LinearMap.finrank_le_finrank_of_injective hfinj
    omega
  let Jsymp : (Fin 4 → F) →ₗ[F] (Fin 4 → F) :=
    ⟨⟨fun v ↦ ![v 1, -v 0, v 3, -v 2], fun _ _ ↦ by ext i; fin_cases i <;> dsimp <;> ring⟩,
      fun _ _ ↦ by ext i; fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, mul_neg]⟩
  have hJ_inj : Function.Injective Jsymp := fun v w hvw ↦ by
    have h0 : v 1 = w 1 := congrFun hvw 0
    have h1 : -v 0 = -w 0 := congrFun hvw 1
    have h2 : v 3 = w 3 := congrFun hvw 2
    have h3 : -v 2 = -w 2 := congrFun hvw 3
    ext i
    fin_cases i
    · exact neg_injective h1
    · exact h0
    · exact neg_injective h3
    · exact h2
  have hJU_dim : Module.finrank F ↥(U.map Jsymp) = Module.finrank F ↥U :=
    (U.equivMapOfInjective Jsymp hJ_inj).symm.finrank_eq
  let evalU : (Fin 4 → F) →ₗ[F] (↥U →ₗ[F] F) :=
    ⟨⟨fun w ↦ ⟨⟨fun y ↦ w 0 * y.1 0 + w 1 * y.1 1 + w 2 * y.1 2 + w 3 * y.1 3,
        fun _ _ ↦ by simp; ring⟩, fun _ _ ↦ by simp; ring⟩,
      fun _ _ ↦ by ext ⟨y, _⟩; simp; ring⟩,
      fun _ _ ↦ by ext ⟨y, _⟩; simp; ring⟩
  have heval_surj : Function.Surjective evalU := by
    intro φ
    obtain ⟨ψ, hψ⟩ := LinearMap.dualMap_surjective_iff.mpr U.injective_subtype φ
    refine ⟨![ψ ![1, 0, 0, 0], ψ ![0, 1, 0, 0], ψ ![0, 0, 1, 0], ψ ![0, 0, 0, 1]], ?_⟩
    ext ⟨y, _⟩
    have hy : y = y 0 • ![1, 0, 0, 0] + y 1 • ![0, 1, 0, 0] +
        y 2 • ![0, 0, 1, 0] + y 3 • ![0, 0, 0, 1] := by
      ext i; fin_cases i <;> simp
    have hval := DFunLike.congr_fun hψ ⟨y, ‹_›⟩
    change ψ y = φ ⟨y, ‹_›⟩ at hval
    have hψ_expand : ψ y =
        y 0 * ψ ![1, 0, 0, 0] + y 1 * ψ ![0, 1, 0, 0] +
        y 2 * ψ ![0, 0, 1, 0] + y 3 * ψ ![0, 0, 0, 1] := by
      conv_lhs => rw [hy]
      rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    rw [← hval, hψ_expand]
    simp [evalU, mul_comm]
  have hker_eval : Module.finrank F ↥U + Module.finrank F ↥(LinearMap.ker evalU) = 4 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker evalU
    rw [LinearMap.range_eq_top.mpr heval_surj, finrank_top, Subspace.dual_finrank_eq,
      Module.finrank_fin_fun] at hrn
    exact hrn
  have hJU_le_ker : U.map Jsymp ≤ LinearMap.ker evalU := by
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    ext ⟨_, ⟨b, hb, rfl⟩⟩
    have h0 := congrArg Heisenberg5.x5 (Subalgebra.isAbelian_iff.mp hB a ha b hb)
    simp only [bracket_x5, zero_x5] at h0
    change a.x2 * b.x1 + -a.x1 * b.x2 + a.x4 * b.x3 + -a.x3 * b.x4 = 0
    linear_combination -h0
  have hJU_le : Module.finrank F ↥(U.map Jsymp) ≤ Module.finrank F ↥(LinearMap.ker evalU) :=
    Submodule.finrank_mono hJU_le_ker
  omega

/-- Over any field `F` with `(2 : F) ≠ 0`, `beta F (Heisenberg5 F) = 3`. -/
theorem beta_eq (hchar : (2 : F) ≠ 0) : beta F (Heisenberg5 F) = 3 := by
  have h := nilpcodim2 (F := F) (L := Heisenberg5 F) isNilpotent hchar
    (by rw [finrank_eq]; omega) (by rw [alpha_eq, finrank_eq])
  rw [finrank_eq] at h
  exact h

end Field

end Heisenberg5

end HeisenbergFive

/-! ### 2. Solvable branch-(ii) and branch-(iii) inhabitation witnesses -/

section BranchWitnesses

private theorem Example31.branch_two_data :
    ∃ (A : Subalgebra ℝ (Example31 ℝ)) (L₁ : Submodule ℝ (Example31 ℝ)) (x y : Example31 ℝ),
      IsCoatom A ∧ A.IsAbelian ∧
      Module.finrank ℝ ↥A.toSubmodule + 2 = Module.finrank ℝ (Example31 ℝ) ∧
      IsCompl L₁ A.toSubmodule ∧ L₁ = (ℝ ∙ x) ⊔ (ℝ ∙ y) ∧ Module.finrank ℝ ↥L₁ = 2 ∧
      (¬ ∃ S : Subalgebra ℝ (Example31 ℝ), S.toSubmodule = L₁ ∧ S.IsAbelian) ∧
      RightLeibnizAlgebra.bracketSubmodule ℝ (Example31 ℝ) L₁ A.toSubmodule = L₁ ∧
      (derivedIdeal ℝ (Example31 ℝ)).toSubmodule =
        L₁ ⊔ (ℝ ∙ ⁅x, y⁆) ⊔ (leibnizKernel ℝ (Example31 ℝ)).toSubmodule ∧
      (derivedSeriesIdeal ℝ (Example31 ℝ) 2 ⊔ leibnizKernel ℝ (Example31 ℝ)).toSubmodule =
        (ℝ ∙ ⁅x, y⁆) ⊔ (leibnizKernel ℝ (Example31 ℝ)).toSubmodule := by
  let e₁ : Example31 ℝ := ⟨1, 0, 0, 0⟩
  let e₂ : Example31 ℝ := ⟨0, 1, 0, 0⟩
  let e₃ : Example31 ℝ := ⟨0, 0, 1, 0⟩
  let e₄ : Example31 ℝ := ⟨0, 0, 0, 1⟩
  let c1 : Example31 ℝ →ₗ[ℝ] ℝ := ⟨⟨Example31.x1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let c2 : Example31 ℝ →ₗ[ℝ] ℝ := ⟨⟨Example31.x2, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let c3 : Example31 ℝ →ₗ[ℝ] ℝ := ⟨⟨Example31.x3, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let c4 : Example31 ℝ →ₗ[ℝ] ℝ := ⟨⟨Example31.x4, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let W_A : Submodule ℝ (Example31 ℝ) := LinearMap.ker c2 ⊓ LinearMap.ker c3
  have hW_Alie : ∀ u ∈ W_A, ∀ v ∈ W_A, ⁅u, v⁆ = 0 := fun u hu v hv ↦ by
    change u.x2 = 0 ∧ u.x3 = 0 at hu; change v.x2 = 0 ∧ v.x3 = 0 at hv
    ext <;> simp [hu.1, hu.2, hv.1, hv.2]
  let A : Subalgebra ℝ (Example31 ℝ) := Subalgebra.ofSubmoduleOfLieZero W_A hW_Alie
  let L₁ : Submodule ℝ (Example31 ℝ) := LinearMap.ker c1 ⊓ LinearMap.ker c4
  have hAdim : Module.finrank ℝ ↥A.toSubmodule = 2 := by
    let eA : ↥A.toSubmodule ≃ₗ[ℝ] (Fin 2 → ℝ) :=
      ⟨⟨⟨fun u ↦ ![u.1.x1, u.1.x4], fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩,
        fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩,
        fun f ↦ ⟨⟨f 0, 0, 0, f 1⟩, ⟨rfl, rfl⟩⟩,
        fun ⟨u, hu⟩ ↦ Subtype.ext (by
          change u.x2 = 0 ∧ u.x3 = 0 at hu
          ext <;> simp [hu.1, hu.2]),
        fun _ ↦ by ext i; fin_cases i <;> rfl⟩
    rw [eA.finrank_eq, Module.finrank_fin_fun]
  have hL₁dim : Module.finrank ℝ ↥L₁ = 2 := by
    let eL : ↥L₁ ≃ₗ[ℝ] (Fin 2 → ℝ) :=
      ⟨⟨⟨fun u ↦ ![u.1.x2, u.1.x3], fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩,
        fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩,
        fun f ↦ ⟨⟨0, f 0, f 1, 0⟩, ⟨rfl, rfl⟩⟩,
        fun ⟨u, hu⟩ ↦ Subtype.ext (by
          change u.x1 = 0 ∧ u.x4 = 0 at hu
          ext <;> simp [hu.1, hu.2]),
        fun _ ↦ by ext i; fin_cases i <;> rfl⟩
    rw [eL.finrank_eq, Module.finrank_fin_fun]
  have he₁A : e₁ ∈ A := ⟨rfl, rfl⟩
  have he₄A : e₄ ∈ A := ⟨rfl, rfl⟩
  have he₂L₁ : e₂ ∈ L₁ := ⟨rfl, rfl⟩
  have he₃L₁ : e₃ ∈ L₁ := ⟨rfl, rfl⟩
  have hmax : IsCoatom A := by
    refine ⟨fun htop ↦ by
      have h0 : e₂ ∈ A := htop ▸ trivial
      exact one_ne_zero h0.1, fun K hAK ↦ ?_⟩
    obtain ⟨u, huK, huA⟩ := Set.not_subset.mp fun hle ↦
      hAK.ne (Subalgebra.toSubmodule_inj.mp
        (le_antisymm (Subalgebra.toSubmodule_le_toSubmodule.mpr hAK.le) hle))
    have h23 : u.x2 ≠ 0 ∨ u.x3 ≠ 0 := by
      by_contra hall; push Not at hall; exact huA ⟨hall.1, hall.2⟩
    have he₁K : e₁ ∈ K := hAK.le he₁A
    have he₂₃K : e₂ ∈ K ∧ e₃ ∈ K := by
      let u' : Example31 ℝ := u - u.x1 • e₁ - u.x4 • e₄
      have hu'K : u' ∈ K :=
        K.sub_mem (K.sub_mem huK (K.smul_mem _ he₁K)) (K.smul_mem _ (hAK.le he₄A))
      have hbr1 : ⁅e₁, u'⁆ = ⟨0, -u.x3, u.x2, 0⟩ := by ext <;> simp [u', e₁, e₄]
      have hcomb : u.x2 • u' - u.x3 • ⁅e₁, u'⁆ = (u.x2 ^ 2 + u.x3 ^ 2) • e₂ := by
        rw [hbr1]
        ext <;> simp [u', e₁, e₂, e₄] <;> ring
      have hsq : u.x2 ^ 2 + u.x3 ^ 2 ≠ 0 := by rcases h23 with h | h <;> positivity
      have he₂K : e₂ ∈ K := by
        have hmem : (u.x2 ^ 2 + u.x3 ^ 2) • e₂ ∈ K :=
          hcomb ▸ K.sub_mem (K.smul_mem _ hu'K) (K.smul_mem _ (K.lie_mem he₁K hu'K))
        have := K.smul_mem (u.x2 ^ 2 + u.x3 ^ 2)⁻¹ hmem
        rwa [smul_smul, inv_mul_cancel₀ hsq, one_smul] at this
      have hbr2 : ⁅e₁, e₂⁆ = e₃ := by ext <;> simp [e₁, e₂, e₃]
      exact ⟨he₂K, hbr2 ▸ K.lie_mem he₁K he₂K⟩
    apply Subalgebra.toSubmodule_inj.mp
    rw [Subalgebra.top_toSubmodule, eq_top_iff]
    intro z _
    have hz : z = z.x1 • e₁ + z.x2 • e₂ + z.x3 • e₃ + z.x4 • e₄ := by
      ext <;> simp [e₁, e₂, e₃, e₄]
    rw [hz]
    exact K.add_mem (K.add_mem (K.add_mem (K.smul_mem _ he₁K) (K.smul_mem _ he₂₃K.1))
      (K.smul_mem _ he₂₃K.2)) (K.smul_mem _ (hAK.le he₄A))
  have hcomp : IsCompl L₁ A.toSubmodule := by
    rw [isCompl_iff]
    refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun z ⟨hzL, hzA⟩ ↦ ?_),
      codisjoint_iff.mpr (eq_top_iff.mpr fun z _ ↦ ?_)⟩
    · change z.x1 = 0 ∧ z.x4 = 0 at hzL
      change z.x2 = 0 ∧ z.x3 = 0 at hzA
      exact (Submodule.mem_bot ℝ).mpr (by ext <;> simp [hzL.1, hzL.2, hzA.1, hzA.2])
    · have hz : z = ⟨0, z.x2, z.x3, 0⟩ + ⟨z.x1, 0, 0, z.x4⟩ := by ext <;> simp
      rw [hz]
      exact Submodule.add_mem_sup ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  have hL₁_span : L₁ = (ℝ ∙ e₂) ⊔ (ℝ ∙ e₃) := by
    refine le_antisymm (fun z hz ↦ ?_)
      (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr he₂L₁)
        ((Submodule.span_singleton_le_iff_mem _ _).mpr he₃L₁))
    change z.x1 = 0 ∧ z.x4 = 0 at hz
    have hz_eq : z = z.x2 • e₂ + z.x3 • e₃ := by ext <;> simp [hz.1, hz.2, e₂, e₃]
    rw [hz_eq]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have hnot_ab_L₁ : ¬ ∃ S : Subalgebra ℝ (Example31 ℝ), S.toSubmodule = L₁ ∧ S.IsAbelian := by
    rintro ⟨S, hSL₁, hSab⟩
    have he₂S : e₂ ∈ S := by rw [← Subalgebra.mem_toSubmodule, hSL₁]; exact he₂L₁
    have he₃S : e₃ ∈ S := by rw [← Subalgebra.mem_toSubmodule, hSL₁]; exact he₃L₁
    have h0 := congrArg Example31.x4 (Subalgebra.isAbelian_iff.mp hSab e₂ he₂S e₃ he₃S)
    simp [e₂, e₃] at h0
  have hbr : RightLeibnizAlgebra.bracketSubmodule ℝ (Example31 ℝ) L₁ A.toSubmodule = L₁ := by
    refine le_antisymm (RightLeibnizAlgebra.bracketSubmodule_le_iff.mpr fun l hl a ha ↦ ?_) ?_
    · change a.x2 = 0 ∧ a.x3 = 0 at ha
      exact ⟨rfl, by change ⁅l, a⁆.x4 = 0; simp [ha.1, ha.2]⟩
    · rw (occs := [1]) [hL₁_span]
      apply sup_le
      · rw [Submodule.span_singleton_le_iff_mem]
        have hmem :
            ⁅e₃, e₁⁆ ∈ RightLeibnizAlgebra.bracketSubmodule ℝ (Example31 ℝ) L₁ A.toSubmodule :=
          RightLeibnizAlgebra.lie_mem_bracketSubmodule he₃L₁ he₁A
        have heq : ⁅e₃, e₁⁆ = e₂ := by ext <;> simp [e₁, e₂, e₃]
        rwa [heq] at hmem
      · rw [Submodule.span_singleton_le_iff_mem]
        have hmem : ⁅(-1 : ℝ) • e₂, e₁⁆ ∈
            RightLeibnizAlgebra.bracketSubmodule ℝ (Example31 ℝ) L₁ A.toSubmodule :=
          RightLeibnizAlgebra.lie_mem_bracketSubmodule (L₁.smul_mem (-1) he₂L₁) he₁A
        have hb21_add : ⁅e₂, e₁⁆ + e₃ = 0 := by ext <;> simp [e₁, e₂, e₃]
        have heq : ⁅(-1 : ℝ) • e₂, e₁⁆ = e₃ := by
          rw [RightLeibnizAlgebra.smul_lie, neg_one_smul]
          exact neg_eq_iff_add_eq_zero.mpr hb21_add
        rwa [heq] at hmem
  have hxy_eq : ⁅e₃, e₂⁆ = e₄ := by ext <;> simp [e₂, e₃, e₄]
  have hder_eq : (derivedIdeal ℝ (Example31 ℝ)).toSubmodule = LinearMap.ker c1 := by
    refine le_antisymm (RightLeibnizAlgebra.bracketSubmodule_le_iff.mpr fun _ _ _ _ ↦ rfl)
      fun z hz ↦ ?_
    change z.x1 = 0 at hz
    have hb13_add : ⁅e₁, e₃⁆ + e₂ = 0 := by ext <;> simp [e₁, e₂, e₃]
    have hb13 : ⁅e₁, e₃⁆ = (-1 : ℝ) • e₂ := by
      rw [neg_one_smul]
      exact eq_neg_of_add_eq_zero_left hb13_add
    have hb12 : ⁅e₁, e₂⁆ = e₃ := by ext <;> simp [e₁, e₂, e₃]
    have hz_eq' : z = (-z.x2) • ⁅e₁, e₃⁆ + z.x3 • ⁅e₁, e₂⁆ + z.x4 • ⁅e₃, e₂⁆ := by
      rw [hb13, hb12, hxy_eq]
      ext <;> simp [hz, e₂, e₃, e₄]
    rw [hz_eq', derivedIdeal_toSubmodule, RightLeibnizAlgebra.lowerCentralSeries_succ,
      RightLeibnizAlgebra.lowerCentralSeries_zero]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (RightLeibnizAlgebra.lie_mem_bracketSubmodule trivial trivial))
      (Submodule.smul_mem _ _ (RightLeibnizAlgebra.lie_mem_bracketSubmodule trivial trivial)))
      (Submodule.smul_mem _ _ (RightLeibnizAlgebra.lie_mem_bracketSubmodule trivial trivial))
  have hd2_eq : (derivedSeriesIdeal ℝ (Example31 ℝ) 2).toSubmodule = ℝ ∙ e₄ := by
    refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
    · rw [derivedSeriesIdeal_toSubmodule, derivedSeries_succ,
        derivedSeries_one_eq_lowerCentralSeries_one, ← derivedIdeal_toSubmodule, hder_eq,
        RightLeibnizAlgebra.bracketSubmodule_le_iff]
      intro u hu v hv
      change u.x1 = 0 at hu; change v.x1 = 0 at hv
      exact Submodule.mem_span_singleton.mpr ⟨⁅u, v⁆.x4, by
        ext <;> simp [hu, hv, e₄]⟩
    · rw [← hxy_eq, derivedSeriesIdeal_toSubmodule, derivedSeries_succ,
        derivedSeries_one_eq_lowerCentralSeries_one, ← derivedIdeal_toSubmodule, hder_eq]
      exact RightLeibnizAlgebra.lie_mem_bracketSubmodule rfl rfl
  refine ⟨A, L₁, e₃, e₂, hmax, Subalgebra.isAbelian_ofSubmoduleOfLieZero W_A hW_Alie,
    by rw [hAdim, Example31.finrank_eq], hcomp, by rw [hL₁_span, sup_comm], hL₁dim, hnot_ab_L₁,
    hbr, ?_, ?_⟩
  · rw [hder_eq, Example31.leibnizKernel_eq_bot, Ideal.bot_toSubmodule, sup_bot_eq, hL₁_span,
      sup_comm (a := ℝ ∙ e₂), hxy_eq]
    refine le_antisymm (fun z hz ↦ ?_)
      (sup_le (sup_le
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (show e₃.x1 = 0 from rfl))
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (show e₂.x1 = 0 from rfl)))
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (show e₄.x1 = 0 from rfl)))
    change z.x1 = 0 at hz
    have hz_eq : z = (z.x3 • e₃ + z.x2 • e₂) + z.x4 • e₄ := by
      ext <;> simp [hz, e₂, e₃, e₄]
    rw [hz_eq]
    exact Submodule.add_mem_sup
      (Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  · rw [Ideal.sup_toSubmodule, hd2_eq, Example31.leibnizKernel_eq_bot, Ideal.bot_toSubmodule,
      sup_bot_eq, sup_bot_eq, hxy_eq]

private theorem Example31.branch_two_frattini_chief :
    derivedSeriesIdeal ℝ (Example31 ℝ) 2 ⊔ leibnizKernel ℝ (Example31 ℝ) =
      frattiniIdeal ℝ (Example31 ℝ) ∧
    frattiniIdeal ℝ (Example31 ℝ) =
      centerIdeal ℝ (Example31 ℝ) ⊓ derivedIdeal ℝ (Example31 ℝ) ∧
    IsChiefFactor (derivedIdeal ℝ (Example31 ℝ))
      (derivedSeriesIdeal ℝ (Example31 ℝ) 2 ⊔ leibnizKernel ℝ (Example31 ℝ)) := by
  let e₁ : Example31 ℝ := ⟨1, 0, 0, 0⟩
  let e₂ : Example31 ℝ := ⟨0, 1, 0, 0⟩
  let e₃ : Example31 ℝ := ⟨0, 0, 1, 0⟩
  let e₄ : Example31 ℝ := ⟨0, 0, 0, 1⟩
  let c1 : Example31 ℝ →ₗ[ℝ] ℝ := ⟨⟨Example31.x1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let c2 : Example31 ℝ →ₗ[ℝ] ℝ := ⟨⟨Example31.x2, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let c3 : Example31 ℝ →ₗ[ℝ] ℝ := ⟨⟨Example31.x3, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let W_A : Submodule ℝ (Example31 ℝ) := LinearMap.ker c2 ⊓ LinearMap.ker c3
  have hW_Alie : ∀ u ∈ W_A, ∀ v ∈ W_A, ⁅u, v⁆ = 0 := fun u hu v hv ↦ by
    change u.x2 = 0 ∧ u.x3 = 0 at hu; change v.x2 = 0 ∧ v.x3 = 0 at hv
    ext <;> simp [hu.1, hu.2, hv.1, hv.2]
  let A : Subalgebra ℝ (Example31 ℝ) := Subalgebra.ofSubmoduleOfLieZero W_A hW_Alie
  have hmaxA : IsCoatom A := by
    refine ⟨fun htop ↦ by
      have h0 : e₂ ∈ A := htop ▸ trivial
      exact one_ne_zero h0.1, fun K hAK ↦ ?_⟩
    obtain ⟨u, huK, huA⟩ := Set.not_subset.mp fun hle ↦
      hAK.ne (Subalgebra.toSubmodule_inj.mp
        (le_antisymm (Subalgebra.toSubmodule_le_toSubmodule.mpr hAK.le) hle))
    have h23 : u.x2 ≠ 0 ∨ u.x3 ≠ 0 := by
      by_contra hall; push Not at hall; exact huA ⟨hall.1, hall.2⟩
    have he₁K : e₁ ∈ K := hAK.le (⟨rfl, rfl⟩ : e₁ ∈ A)
    have he₄K : e₄ ∈ K := hAK.le (⟨rfl, rfl⟩ : e₄ ∈ A)
    have he₂₃K : e₂ ∈ K ∧ e₃ ∈ K := by
      let u' : Example31 ℝ := u - u.x1 • e₁ - u.x4 • e₄
      have hu'K : u' ∈ K :=
        K.sub_mem (K.sub_mem huK (K.smul_mem _ he₁K)) (K.smul_mem _ he₄K)
      have hbr1 : ⁅e₁, u'⁆ = ⟨0, -u.x3, u.x2, 0⟩ := by ext <;> simp [u', e₁, e₄]
      have hcomb : u.x2 • u' - u.x3 • ⁅e₁, u'⁆ = (u.x2 ^ 2 + u.x3 ^ 2) • e₂ := by
        rw [hbr1]
        ext <;> simp [u', e₁, e₂, e₄] <;> ring
      have hsq : u.x2 ^ 2 + u.x3 ^ 2 ≠ 0 := by rcases h23 with h | h <;> positivity
      have he₂K : e₂ ∈ K := by
        have hmem : (u.x2 ^ 2 + u.x3 ^ 2) • e₂ ∈ K :=
          hcomb ▸ K.sub_mem (K.smul_mem _ hu'K) (K.smul_mem _ (K.lie_mem he₁K hu'K))
        have := K.smul_mem (u.x2 ^ 2 + u.x3 ^ 2)⁻¹ hmem
        rwa [smul_smul, inv_mul_cancel₀ hsq, one_smul] at this
      have hbr2 : ⁅e₁, e₂⁆ = e₃ := by ext <;> simp [e₁, e₂, e₃]
      exact ⟨he₂K, hbr2 ▸ K.lie_mem he₁K he₂K⟩
    apply Subalgebra.toSubmodule_inj.mp
    rw [Subalgebra.top_toSubmodule, eq_top_iff]
    intro z _
    have hz : z = z.x1 • e₁ + z.x2 • e₂ + z.x3 • e₃ + z.x4 • e₄ := by
      ext <;> simp [e₁, e₂, e₃, e₄]
    rw [hz]
    exact K.add_mem (K.add_mem (K.add_mem (K.smul_mem _ he₁K) (K.smul_mem _ he₂₃K.1))
      (K.smul_mem _ he₂₃K.2)) (K.smul_mem _ he₄K)
  have hxy_eq : ⁅e₃, e₂⁆ = e₄ := by ext <;> simp [e₂, e₃, e₄]
  have hder_eq : (derivedIdeal ℝ (Example31 ℝ)).toSubmodule = LinearMap.ker c1 := by
    refine le_antisymm (RightLeibnizAlgebra.bracketSubmodule_le_iff.mpr fun _ _ _ _ ↦ rfl)
      fun z hz ↦ ?_
    change z.x1 = 0 at hz
    have hb13_add : ⁅e₁, e₃⁆ + e₂ = 0 := by ext <;> simp [e₁, e₂, e₃]
    have hb13 : ⁅e₁, e₃⁆ = (-1 : ℝ) • e₂ := by
      rw [neg_one_smul]
      exact eq_neg_of_add_eq_zero_left hb13_add
    have hb12 : ⁅e₁, e₂⁆ = e₃ := by ext <;> simp [e₁, e₂, e₃]
    have hz_eq' : z = (-z.x2) • ⁅e₁, e₃⁆ + z.x3 • ⁅e₁, e₂⁆ + z.x4 • ⁅e₃, e₂⁆ := by
      rw [hb13, hb12, hxy_eq]
      ext <;> simp [hz, e₂, e₃, e₄]
    rw [hz_eq', derivedIdeal_toSubmodule, RightLeibnizAlgebra.lowerCentralSeries_succ,
      RightLeibnizAlgebra.lowerCentralSeries_zero]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (RightLeibnizAlgebra.lie_mem_bracketSubmodule trivial trivial))
      (Submodule.smul_mem _ _ (RightLeibnizAlgebra.lie_mem_bracketSubmodule trivial trivial)))
      (Submodule.smul_mem _ _ (RightLeibnizAlgebra.lie_mem_bracketSubmodule trivial trivial))
  have hd2_eq : (derivedSeriesIdeal ℝ (Example31 ℝ) 2).toSubmodule = ℝ ∙ e₄ := by
    refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
    · rw [derivedSeriesIdeal_toSubmodule, derivedSeries_succ,
        derivedSeries_one_eq_lowerCentralSeries_one, ← derivedIdeal_toSubmodule, hder_eq,
        RightLeibnizAlgebra.bracketSubmodule_le_iff]
      intro u hu v hv
      change u.x1 = 0 at hu; change v.x1 = 0 at hv
      exact Submodule.mem_span_singleton.mpr ⟨⁅u, v⁆.x4, by
        ext <;> simp [hu, hv, e₄]⟩
    · rw [← hxy_eq, derivedSeriesIdeal_toSubmodule, derivedSeries_succ,
        derivedSeries_one_eq_lowerCentralSeries_one, ← derivedIdeal_toSubmodule, hder_eq]
      exact RightLeibnizAlgebra.lie_mem_bracketSubmodule rfl rfl
  have hZ_eq : (centerIdeal ℝ (Example31 ℝ)).toSubmodule = ℝ ∙ e₄ := by
    refine le_antisymm (Example31.le_span_e4_of_isAbelian_ideal
      (Ideal.isAbelian_iff.mpr fun _ hx y _ ↦ (mem_centerIdeal_iff.mp hx).1 y))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr
        (mem_centerIdeal_iff.mpr ⟨fun _ ↦ by ext <;> simp [e₄], fun _ ↦ by ext <;> simp [e₄]⟩))
  have hfrat_eq : (frattiniIdeal ℝ (Example31 ℝ)).toSubmodule = ℝ ∙ e₄ := by
    refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
    · let H : Ideal ℝ (Example31 ℝ) :=
        { toSubmodule := LinearMap.ker c1
          lie_mem_left' := fun {a b} _ ↦ show (⁅a, b⁆).x1 = 0 from rfl
          lie_mem_right' := fun {a b} _ ↦ show (⁅a, b⁆).x1 = 0 from rfl }
      have hHdim : Module.finrank ℝ ↥H.toSubmodule + 1 = Module.finrank ℝ (Example31 ℝ) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker c1
        have hsurj : Function.Surjective c1 := fun r ↦ ⟨r • e₁, by simp [c1, e₁]⟩
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hrn
        have hfin : Module.finrank ℝ (Example31 ℝ) = 4 := Example31.finrank_eq
        dsimp [H]; omega
      have hHmax : IsCoatom H.toSubalgebra := isCoatom_of_codim_one hHdim
      intro z hz
      have hzA : z ∈ A.toSubmodule := frattiniIdeal_le_of_isCoatom hmaxA hz
      have hzH : z ∈ H.toSubmodule := frattiniIdeal_le_of_isCoatom hHmax hz
      change z.x2 = 0 ∧ z.x3 = 0 at hzA
      have hzH1 : z.x1 = 0 := show c1 z = 0 from hzH
      exact Submodule.mem_span_singleton.mpr ⟨z.x4, by
        ext <;> simp [hzA.1, hzA.2, hzH1, e₄]⟩
    · let Je4 : Ideal ℝ (Example31 ℝ) :=
        { toSubmodule := ℝ ∙ e₄
          lie_mem_left' := by
            intro a b ha
            obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
            have h0 : ⁅r • e₄, b⁆ = 0 := by ext <;> simp [e₄]
            rw [h0]; exact Submodule.zero_mem _
          lie_mem_right' := by
            intro a b hb
            obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hb
            have h0 : ⁅a, r • e₄⁆ = 0 := by ext <;> simp [e₄]
            rw [h0]; exact Submodule.zero_mem _ }
      have hJe4 : Je4 ≤ frattiniIdeal ℝ (Example31 ℝ) := by
        rw [le_frattiniIdeal_iff]
        intro M hMmax
        rw [Submodule.span_singleton_le_iff_mem]
        by_contra he₄M
        let M' : Subalgebra ℝ (Example31 ℝ) :=
          { toSubmodule := M.toSubmodule ⊔ (ℝ ∙ e₄)
            lie_mem' := fun {u v} hu hv ↦ by
              obtain ⟨mu, hmu, wu, hwu, rfl⟩ := Submodule.mem_sup.mp hu
              obtain ⟨mv, hmv, wv, hwv, rfl⟩ := Submodule.mem_sup.mp hv
              obtain ⟨ru, rfl⟩ := Submodule.mem_span_singleton.mp hwu
              obtain ⟨rv, rfl⟩ := Submodule.mem_span_singleton.mp hwv
              have h01 : ⁅mu, rv • e₄⁆ = 0 := by ext <;> simp [e₄]
              have h02 : ⁅ru • e₄, mv⁆ = 0 := by ext <;> simp [e₄]
              have h03 : ⁅ru • e₄, rv • e₄⁆ = 0 := by ext <;> simp [e₄]
              rw [RightLeibnizRing.add_lie, RightLeibnizRing.lie_add, RightLeibnizRing.lie_add,
                h01, h02, h03, add_zero, add_zero, add_zero]
              exact Submodule.mem_sup_left (M.lie_mem hmu hmv) }
        have hlt : M < M' :=
          lt_of_le_of_ne (fun _ h ↦ Submodule.mem_sup_left h) fun heq ↦
            he₄M (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self e₄))
        have hM'top : M' = ⊤ := hMmax.2 M' hlt
        have he₂M' : e₂ ∈ M.toSubmodule ⊔ (ℝ ∙ e₄) := by
          change e₂ ∈ M'; rw [hM'top]; trivial
        have he₃M' : e₃ ∈ M.toSubmodule ⊔ (ℝ ∙ e₄) := by
          change e₃ ∈ M'; rw [hM'top]; trivial
        obtain ⟨m₂, hm₂, w₂, hw₂, hm₂w₂⟩ := Submodule.mem_sup.mp he₂M'
        obtain ⟨m₃, hm₃, w₃, hw₃, hm₃w₃⟩ := Submodule.mem_sup.mp he₃M'
        obtain ⟨r₂, rfl⟩ := Submodule.mem_span_singleton.mp hw₂
        obtain ⟨r₃, rfl⟩ := Submodule.mem_span_singleton.mp hw₃
        have hbr_eq : ⁅m₃, m₂⁆ = e₄ := by
          have h1 : m₂ = e₂ - r₂ • e₄ := eq_sub_of_add_eq hm₂w₂
          have h2 : m₃ = e₃ - r₃ • e₄ := eq_sub_of_add_eq hm₃w₃
          rw [h1, h2]; ext <;> simp [e₂, e₃, e₄]
        exact he₄M (hbr_eq ▸ M.lie_mem hm₃ hm₂)
      exact Ideal.toSubmodule_le_toSubmodule.mpr hJe4 (Submodule.mem_span_singleton_self e₄)
  refine ⟨?_, ?_, ?_⟩
  · apply Ideal.toSubmodule_inj.mp
    rw [Ideal.sup_toSubmodule, hd2_eq, Example31.leibnizKernel_eq_bot, Ideal.bot_toSubmodule,
      sup_bot_eq, hfrat_eq]
  · apply Ideal.toSubmodule_inj.mp
    rw [Ideal.inf_toSubmodule, hfrat_eq, hZ_eq, hder_eq, left_eq_inf]
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr rfl
  · rw [isChiefFactor_def]
    have hJ_sub :
        (derivedSeriesIdeal ℝ (Example31 ℝ) 2 ⊔ leibnizKernel ℝ (Example31 ℝ)).toSubmodule =
          ℝ ∙ e₄ := by
      rw [Ideal.sup_toSubmodule, hd2_eq, Example31.leibnizKernel_eq_bot, Ideal.bot_toSubmodule,
        sup_bot_eq]
    refine ⟨lt_of_le_of_ne (Ideal.toSubmodule_le_toSubmodule.mp ?_) fun heq ↦ ?_,
      fun K hJK hKder ↦ ?_⟩
    · rw [hJ_sub, hder_eq]; exact (Submodule.span_singleton_le_iff_mem _ _).mpr rfl
    · have h0 : e₂ ∈
          (derivedSeriesIdeal ℝ (Example31 ℝ) 2 ⊔ leibnizKernel ℝ (Example31 ℝ)).toSubmodule := by
        rw [heq, hder_eq]; rfl
      rw [hJ_sub] at h0
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp h0
      have hx2 := congrArg Example31.x2 hr
      simp [e₂, e₄] at hx2
    · by_cases hK_le : K.toSubmodule ≤ ℝ ∙ e₄
      · exact Or.inl (Ideal.toSubmodule_inj.mp
          (le_antisymm (hJ_sub ▸ hK_le) (Ideal.toSubmodule_le_toSubmodule.mpr hJK)))
      · right
        obtain ⟨u, huK, hu4⟩ := Set.not_subset.mp hK_le
        have hu1 : u.x1 = 0 := by
          have hu' : u ∈ (derivedIdeal ℝ (Example31 ℝ)).toSubmodule := hKder huK
          rw [hder_eq] at hu'
          exact hu'
        have h23 : u.x2 ≠ 0 ∨ u.x3 ≠ 0 := by
          by_contra hall; push Not at hall
          exact hu4 (Submodule.mem_span_singleton.mpr ⟨u.x4, by
            ext <;> simp [hu1, hall.1, hall.2, e₄]⟩)
        have he₄K : e₄ ∈ K := by
          have : e₄ ∈ (derivedSeriesIdeal ℝ (Example31 ℝ) 2 ⊔
              leibnizKernel ℝ (Example31 ℝ)).toSubmodule := by
            rw [hJ_sub]; exact Submodule.mem_span_singleton_self e₄
          exact hJK this
        have he₂₃K : e₂ ∈ K ∧ e₃ ∈ K := by
          let u' : Example31 ℝ := u - u.x4 • e₄
          have hu'K : u' ∈ K := K.sub_mem huK (K.smul_mem _ he₄K)
          have hbr1 : ⁅e₁, u'⁆ = ⟨0, -u.x3, u.x2, 0⟩ := by ext <;> simp [u', e₁, e₄]
          have hcomb : u.x2 • u' - u.x3 • ⁅e₁, u'⁆ = (u.x2 ^ 2 + u.x3 ^ 2) • e₂ := by
            rw [hbr1]
            ext <;> simp [u', hu1, e₂, e₄] <;> ring
          have hsq : u.x2 ^ 2 + u.x3 ^ 2 ≠ 0 := by rcases h23 with h | h <;> positivity
          have he₂K : e₂ ∈ K := by
            have hmem : (u.x2 ^ 2 + u.x3 ^ 2) • e₂ ∈ K :=
              hcomb ▸ K.sub_mem (K.smul_mem _ hu'K) (K.smul_mem _ (K.lie_mem_right hu'K))
            have := K.smul_mem (u.x2 ^ 2 + u.x3 ^ 2)⁻¹ hmem
            rwa [smul_smul, inv_mul_cancel₀ hsq, one_smul] at this
          have hbr2 : ⁅e₁, e₂⁆ = e₃ := by ext <;> simp [e₁, e₂, e₃]
          exact ⟨he₂K, hbr2 ▸ K.lie_mem_right he₂K⟩
        apply Ideal.toSubmodule_inj.mp
        refine le_antisymm hKder fun z hz ↦ ?_
        rw [hder_eq] at hz
        change z.x1 = 0 at hz
        have hz_eq : z = z.x2 • e₂ + z.x3 • e₃ + z.x4 • e₄ := by
          ext <;> simp [hz, e₂, e₃, e₄]
        rw [hz_eq]
        exact K.add_mem (K.add_mem (K.smul_mem _ he₂₃K.1) (K.smul_mem _ he₂₃K.2))
          (K.smul_mem _ he₄K)

/-- Over `ℝ`, `Example31 ℝ` (`dim = 4`, `α = 2`, `β = 1`, solvable Lie algebra) inhabits branch (ii)
of `solvcodim2_codim_two` with abelian maximal subalgebra `A = ℝ e₁ ⊕ ℝ e₄` and non-abelian Fitting
complement `L₁ = ℝ e₂ ⊕ ℝ e₃`. -/
theorem Example31.satisfies_solvcodim2_branch_two :
    ∃ (A : Subalgebra ℝ (Example31 ℝ)) (L₁ : Submodule ℝ (Example31 ℝ)) (x y : Example31 ℝ),
      IsCoatom A ∧ A.IsAbelian ∧
      Module.finrank ℝ ↥A.toSubmodule + 2 = Module.finrank ℝ (Example31 ℝ) ∧
      IsCompl L₁ A.toSubmodule ∧ L₁ = (ℝ ∙ x) ⊔ (ℝ ∙ y) ∧ Module.finrank ℝ ↥L₁ = 2 ∧
      (¬ ∃ S : Subalgebra ℝ (Example31 ℝ), S.toSubmodule = L₁ ∧ S.IsAbelian) ∧
      RightLeibnizAlgebra.bracketSubmodule ℝ (Example31 ℝ) L₁ A.toSubmodule = L₁ ∧
      (derivedIdeal ℝ (Example31 ℝ)).toSubmodule =
        L₁ ⊔ (ℝ ∙ ⁅x, y⁆) ⊔ (leibnizKernel ℝ (Example31 ℝ)).toSubmodule ∧
      derivedSeriesIdeal ℝ (Example31 ℝ) 2 ⊔ leibnizKernel ℝ (Example31 ℝ) =
        frattiniIdeal ℝ (Example31 ℝ) ∧
      frattiniIdeal ℝ (Example31 ℝ) =
        centerIdeal ℝ (Example31 ℝ) ⊓ derivedIdeal ℝ (Example31 ℝ) ∧
      (derivedSeriesIdeal ℝ (Example31 ℝ) 2 ⊔ leibnizKernel ℝ (Example31 ℝ)).toSubmodule =
        (ℝ ∙ ⁅x, y⁆) ⊔ (leibnizKernel ℝ (Example31 ℝ)).toSubmodule ∧
      IsChiefFactor (derivedIdeal ℝ (Example31 ℝ))
        (derivedSeriesIdeal ℝ (Example31 ℝ) 2 ⊔ leibnizKernel ℝ (Example31 ℝ)) ∧
      beta ℝ (Example31 ℝ) + 3 ≤ Module.finrank ℝ (Example31 ℝ) := by
  obtain ⟨A, L₁, x, y, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := Example31.branch_two_data
  obtain ⟨h11, h12, h13⟩ := Example31.branch_two_frattini_chief
  exact ⟨A, L₁, x, y, h1, h2, h3, h4, h5, h6, h7, h8, h9, h11, h12, h10, h13,
    by rw [Example31.beta_real, Example31.finrank_eq]⟩

/-- Over `ℝ`, `Example32 ℝ` (`dim = 5`, `α = 3`, `β = 2`, solvable non-Lie with nontrivial Leibniz
kernel) inhabits branch (iii) of `solvcodim2_codim_two`. -/
theorem Example32.satisfies_solvcodim2_branch_three :
    ∃ A : Subalgebra ℝ (Example32 ℝ),
      A.IsAbelian ∧ A.toSubmodule ≤ (nilradical ℝ (Example32 ℝ)).toSubmodule ∧
      (∀ m ∈ nilradical ℝ (Example32 ℝ), ∀ a ∈ A, ⁅m, a⁆ ∈ A ∧ ⁅a, m⁆ ∈ A) ∧
      Module.finrank ℝ ↥A.toSubmodule + 1 =
        Module.finrank ℝ ↥(nilradical ℝ (Example32 ℝ)).toSubmodule ∧
      Module.finrank ℝ ↥(nilradical ℝ (Example32 ℝ)).toSubmodule + 1 =
        Module.finrank ℝ (Example32 ℝ) ∧
      (∀ x : Example32 ℝ, (nilradical ℝ (Example32 ℝ)).toSubmodule ⊔ (ℝ ∙ x) = ⊤ →
        ∃ e₁ ∈ nilradical ℝ (Example32 ℝ), ∃ e₂ ∈ A,
          A.toSubmodule ⊔ (ℝ ∙ e₁) = (nilradical ℝ (Example32 ℝ)).toSubmodule ∧
          (e₁ = ⁅x, e₂⁆ ∨ e₁ = ⁅e₂, x⁆) ∧
          (nilradical ℝ (Example32 ℝ)).derived.toSubmodule ≤
            (ℝ ∙ ⁅e₁, e₂⁆) ⊔ (ℝ ∙ ⁅e₁, e₁⁆) ∧
          (ℝ ∙ ⁅e₁, e₂⁆) ⊔ (ℝ ∙ ⁅e₁, e₁⁆) ≤ A.toSubmodule) ∧
      (idealCenter (nilradical ℝ (Example32 ℝ))).IsAbelian ∧
      Module.finrank ℝ ↥(idealCenter (nilradical ℝ (Example32 ℝ))).toSubmodule =
        beta ℝ (Example32 ℝ) ∧
      beta ℝ (Example32 ℝ) + 3 = Module.finrank ℝ (Example32 ℝ) ∧
      leibnizKernel ℝ (Example32 ℝ) ≤ idealCenter (nilradical ℝ (Example32 ℝ)) := by
  have hchar : (2 : ℝ) ≠ 0 := by norm_num
  rcases solvcodim2_codim_two (Example32.isSolvable) hchar
    (by rw [Example32.alpha_real, Example32.finrank_eq]) with h1 | h2 | h3
  · exfalso
    rw [Example32.beta_real, Example32.finrank_eq] at h1
    omega
  · exfalso
    obtain ⟨A, L₁, _, _, _, hA, _, hcomp, _, _, _, hbr, _, hJ_frat, hfrat_Z, _, _, _⟩ := h2
    exact Example32.leibnizKernel_ne_bot
      (leibnizKernel_eq_bot_of_solvcodim2_branch_two hchar hA hcomp hbr hJ_frat hfrat_Z)
  · exact h3

end BranchWitnesses

end Papers.arxiv_2105_06797
