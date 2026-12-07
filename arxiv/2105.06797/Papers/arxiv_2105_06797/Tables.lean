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

public import Papers.arxiv_2105_06797.Filiform
public import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counterexamples, Benchmark Models, and $p = 1$ Refutations

This module provides concrete right Leibniz algebra models and Section 4 counterexamples for
Ceballos and Towers (`arXiv:2105.06797v1`), under standard Lean axioms (Section 5 benchmark
algebras live in `Papers.arxiv_2105_06797.ClassificationTables`):

1. `FiliformF2Counterexample`: 8-dimensional filiform Lie algebra over `ZMod 2` satisfying
   `(R_u)^6 = 0` for every `u`, proving that the adapted basis lemma fails over $\mathbb{F}_2$
   without the field-size assumption (`FiliformF2Counterexample.no_adapted_basis`).
2. `NullFiliformModel F n`: canonical $n$-dimensional null-filiform right Leibniz algebra over any
   field `F` (`n ≥ 1`), witnessing joint intended-domain non-vacuity of `IsNullFiliform` and the
   null-filiform maximality theorem.
3. `table1L3_not_rightLeibniz`, `table1L8_not_rightLeibniz`, `table3L1_inconsistent`,
   `table4L17_not_rightLeibniz`, `Heisenberg3 F` (3-dimensional filiform Lie algebra), and
   `FiliformMu1Zero F` (4-dimensional non-Lie `1`-filiform right Leibniz algebra): Section 5
   classification table consistency checks and Section 4 refutations of the unrestricted `p ≥ 1`
   uniqueness/maximality claims over every field.

## Main declarations

- `Papers.arxiv_2105_06797.FiliformF2Counterexample`: 8-dimensional filiform Lie algebra over
  `ZMod 2` with no adapted basis (`isFiliform`, `rightMul_pow_six_eq_zero`, `no_adapted_basis`).
- `Papers.arxiv_2105_06797.NullFiliformModel`: $n$-dimensional null-filiform right Leibniz
  algebra (`isNullFiliform`).
- `Papers.arxiv_2105_06797.table1L3_not_rightLeibniz`,
  `Papers.arxiv_2105_06797.table1L8_not_rightLeibniz`,
  `Papers.arxiv_2105_06797.table3L1_inconsistent`,
  `Papers.arxiv_2105_06797.table4L17_not_rightLeibniz`: Section 5 table checks.
- `Papers.arxiv_2105_06797.Heisenberg3`, `Papers.arxiv_2105_06797.FiliformMu1Zero`: $p = 1$
  counterexamples (`isFiliform`, `isKAbelian_two`, `Heisenberg3.two_distinct_max_abelian_ideals`,
  `FiliformMu1Zero.not_unique_L2_max_abelian_ideal`).

## Source correspondence

- `main.tex` (`arXiv:2105.06797v1`), Section 4
  (``, lines 383--425): `FiliformF2Counterexample`, `NullFiliformModel`,
  `Heisenberg3`, `FiliformMu1Zero`.
- `main.tex` (`arXiv:2105.06797v1`), Section 5 (Tables 1, 3, and
  4, lines 455--460, 487--491, 576--581, and 675--679): `table1L3_not_rightLeibniz`,
  `table1L8_not_rightLeibniz`, `table3L1_inconsistent`, `table4L17_not_rightLeibniz`.

## Formalization Notes

- Section 4, Lemma (``, `arXiv:2105.06797v1`, `main.tex` lines 383--403):
  `FiliformF2Counterexample` is an 8-dimensional filiform Lie algebra over $\mathbb{F}_2$
  lacking any adapted basis (`no_adapted_basis`).
- Section 4, Proposition (`arXiv:2105.06797v1`, `main.tex` lines 405--419) and Example (`lines
  422--425`): `Heisenberg3 F` (`1`-filiform, `2`-abelian, `dim L^2 = 1`) has two distinct
  2-dimensional abelian ideals, while `FiliformMu1Zero F` (4-dimensional non-Lie `1`-filiform,
  `2`-abelian, `dim L^2 = 2`) has a 3-dimensional abelian ideal `span{e_2, e_3, e_4}` strictly
  containing `L^2`.
- Section 5, Table 1 (`L_3`, lines 455--460; `L_8`, lines 487--491), Table 3 (`L_1`, lines
  576--581), and Table 4 (`L_{17}`, lines 675--679): `table1L3_not_rightLeibniz`,
  `table1L8_not_rightLeibniz`, `table3L1_inconsistent`, and `table4L17_not_rightLeibniz` verify
  the printed bracket entries fail the right Leibniz identity (or prescribe contradictory values).
-/

public section

namespace Papers.arxiv_2105_06797

universe u

/-! ### 1. Counterexample over $\mathbb{F}_2$ to the unrestricted adapted basis lemma -/

section F2Counterexample

/-- Concrete 8-dimensional filiform Lie (hence right Leibniz) algebra over `ZMod 2` in which
`(R_u)^6 = 0` for every element `u : FiliformF2Counterexample`, refuting the existence of an
adapted basis with `(R_u)^6 ≠ 0` when `|F| = 2`. -/
@[ext]
structure FiliformF2Counterexample where
  /-- First basis coordinate (`e₁`). -/
  x1 : ZMod 2
  /-- Second basis coordinate (`e₂`). -/
  x2 : ZMod 2
  /-- Third basis coordinate (`e₃`). -/
  x3 : ZMod 2
  /-- Fourth basis coordinate (`e₄`). -/
  x4 : ZMod 2
  /-- Fifth basis coordinate (`e₅`). -/
  x5 : ZMod 2
  /-- Sixth basis coordinate (`e₆`). -/
  x6 : ZMod 2
  /-- Seventh basis coordinate (`e₇`). -/
  x7 : ZMod 2
  /-- Eighth basis coordinate (`e₈`). -/
  x8 : ZMod 2
  deriving DecidableEq

namespace FiliformF2Counterexample

instance : Add FiliformF2Counterexample where
  add a b := ⟨a.x1 + b.x1, a.x2 + b.x2, a.x3 + b.x3, a.x4 + b.x4,
    a.x5 + b.x5, a.x6 + b.x6, a.x7 + b.x7, a.x8 + b.x8⟩

instance : Zero FiliformF2Counterexample where
  zero := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

instance : Neg FiliformF2Counterexample where
  neg a := ⟨-a.x1, -a.x2, -a.x3, -a.x4, -a.x5, -a.x6, -a.x7, -a.x8⟩

instance : Sub FiliformF2Counterexample where
  sub a b := ⟨a.x1 - b.x1, a.x2 - b.x2, a.x3 - b.x3, a.x4 - b.x4,
    a.x5 - b.x5, a.x6 - b.x6, a.x7 - b.x7, a.x8 - b.x8⟩

instance : SMul (ZMod 2) FiliformF2Counterexample where
  smul c a := ⟨c * a.x1, c * a.x2, c * a.x3, c * a.x4,
    c * a.x5, c * a.x6, c * a.x7, c * a.x8⟩

@[simp] private lemma add_def (a b : FiliformF2Counterexample) :
    a + b = ⟨a.x1 + b.x1, a.x2 + b.x2, a.x3 + b.x3, a.x4 + b.x4,
      a.x5 + b.x5, a.x6 + b.x6, a.x7 + b.x7, a.x8 + b.x8⟩ := rfl
@[simp] private lemma zero_def : (0 : FiliformF2Counterexample) = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ := rfl
@[simp] private lemma neg_def (a : FiliformF2Counterexample) :
    -a = ⟨-a.x1, -a.x2, -a.x3, -a.x4, -a.x5, -a.x6, -a.x7, -a.x8⟩ := rfl
@[simp] private lemma sub_def (a b : FiliformF2Counterexample) :
    a - b = ⟨a.x1 - b.x1, a.x2 - b.x2, a.x3 - b.x3, a.x4 - b.x4,
      a.x5 - b.x5, a.x6 - b.x6, a.x7 - b.x7, a.x8 - b.x8⟩ := rfl
@[simp] private lemma smul_def (c : ZMod 2) (a : FiliformF2Counterexample) :
    c • a = ⟨c * a.x1, c * a.x2, c * a.x3, c * a.x4,
      c * a.x5, c * a.x6, c * a.x7, c * a.x8⟩ := rfl

@[simp] theorem zero_x1 : (0 : FiliformF2Counterexample).x1 = 0 := rfl
@[simp] theorem zero_x2 : (0 : FiliformF2Counterexample).x2 = 0 := rfl
@[simp] theorem zero_x3 : (0 : FiliformF2Counterexample).x3 = 0 := rfl
@[simp] theorem zero_x4 : (0 : FiliformF2Counterexample).x4 = 0 := rfl
@[simp] theorem zero_x5 : (0 : FiliformF2Counterexample).x5 = 0 := rfl
@[simp] theorem zero_x6 : (0 : FiliformF2Counterexample).x6 = 0 := rfl
@[simp] theorem zero_x7 : (0 : FiliformF2Counterexample).x7 = 0 := rfl
@[simp] theorem zero_x8 : (0 : FiliformF2Counterexample).x8 = 0 := rfl
@[simp] theorem add_x1 (a b : FiliformF2Counterexample) : (a + b).x1 = a.x1 + b.x1 := rfl
@[simp] theorem add_x2 (a b : FiliformF2Counterexample) : (a + b).x2 = a.x2 + b.x2 := rfl
@[simp] theorem add_x3 (a b : FiliformF2Counterexample) : (a + b).x3 = a.x3 + b.x3 := rfl
@[simp] theorem add_x4 (a b : FiliformF2Counterexample) : (a + b).x4 = a.x4 + b.x4 := rfl
@[simp] theorem add_x5 (a b : FiliformF2Counterexample) : (a + b).x5 = a.x5 + b.x5 := rfl
@[simp] theorem add_x6 (a b : FiliformF2Counterexample) : (a + b).x6 = a.x6 + b.x6 := rfl
@[simp] theorem add_x7 (a b : FiliformF2Counterexample) : (a + b).x7 = a.x7 + b.x7 := rfl
@[simp] theorem add_x8 (a b : FiliformF2Counterexample) : (a + b).x8 = a.x8 + b.x8 := rfl
@[simp] theorem neg_x1 (a : FiliformF2Counterexample) : (-a).x1 = -a.x1 := rfl
@[simp] theorem neg_x2 (a : FiliformF2Counterexample) : (-a).x2 = -a.x2 := rfl
@[simp] theorem neg_x3 (a : FiliformF2Counterexample) : (-a).x3 = -a.x3 := rfl
@[simp] theorem neg_x4 (a : FiliformF2Counterexample) : (-a).x4 = -a.x4 := rfl
@[simp] theorem neg_x5 (a : FiliformF2Counterexample) : (-a).x5 = -a.x5 := rfl
@[simp] theorem neg_x6 (a : FiliformF2Counterexample) : (-a).x6 = -a.x6 := rfl
@[simp] theorem neg_x7 (a : FiliformF2Counterexample) : (-a).x7 = -a.x7 := rfl
@[simp] theorem neg_x8 (a : FiliformF2Counterexample) : (-a).x8 = -a.x8 := rfl
@[simp] theorem sub_x1 (a b : FiliformF2Counterexample) : (a - b).x1 = a.x1 - b.x1 := rfl
@[simp] theorem sub_x2 (a b : FiliformF2Counterexample) : (a - b).x2 = a.x2 - b.x2 := rfl
@[simp] theorem sub_x3 (a b : FiliformF2Counterexample) : (a - b).x3 = a.x3 - b.x3 := rfl
@[simp] theorem sub_x4 (a b : FiliformF2Counterexample) : (a - b).x4 = a.x4 - b.x4 := rfl
@[simp] theorem sub_x5 (a b : FiliformF2Counterexample) : (a - b).x5 = a.x5 - b.x5 := rfl
@[simp] theorem sub_x6 (a b : FiliformF2Counterexample) : (a - b).x6 = a.x6 - b.x6 := rfl
@[simp] theorem sub_x7 (a b : FiliformF2Counterexample) : (a - b).x7 = a.x7 - b.x7 := rfl
@[simp] theorem sub_x8 (a b : FiliformF2Counterexample) : (a - b).x8 = a.x8 - b.x8 := rfl
@[simp] theorem smul_x1 (c : ZMod 2) (a : FiliformF2Counterexample) : (c • a).x1 = c * a.x1 := rfl
@[simp] theorem smul_x2 (c : ZMod 2) (a : FiliformF2Counterexample) : (c • a).x2 = c * a.x2 := rfl
@[simp] theorem smul_x3 (c : ZMod 2) (a : FiliformF2Counterexample) : (c • a).x3 = c * a.x3 := rfl
@[simp] theorem smul_x4 (c : ZMod 2) (a : FiliformF2Counterexample) : (c • a).x4 = c * a.x4 := rfl
@[simp] theorem smul_x5 (c : ZMod 2) (a : FiliformF2Counterexample) : (c • a).x5 = c * a.x5 := rfl
@[simp] theorem smul_x6 (c : ZMod 2) (a : FiliformF2Counterexample) : (c • a).x6 = c * a.x6 := rfl
@[simp] theorem smul_x7 (c : ZMod 2) (a : FiliformF2Counterexample) : (c • a).x7 = c * a.x7 := rfl
@[simp] theorem smul_x8 (c : ZMod 2) (a : FiliformF2Counterexample) : (c • a).x8 = c * a.x8 := rfl

instance : AddCommGroup FiliformF2Counterexample where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module (ZMod 2) FiliformF2Counterexample where
  one_smul a := by ext <;> simp
  mul_smul c d a := by ext <;> simp [mul_assoc]
  smul_zero c := by ext <;> simp
  smul_add c a b := by ext <;> simp [mul_add]
  add_smul c d a := by ext <;> simp [add_mul]
  zero_smul a := by ext <;> simp

/-- Skew-symmetric Lie bracket over `ZMod 2` on an 8-dimensional vector space `e₁, ..., e₈`,
constructed so that `L` is filiform (`1`-filiform, Lie, nilpotent of class `7`) while
`(R_u)^6 = 0` for every `u ∈ L`, violating the conclusion of `exists_pFiliform_adapted_basis`
when `|F| = 2` and `n = 8 > |F| + p + 1 = 4`. -/
instance : Bracket FiliformF2Counterexample FiliformF2Counterexample where
  bracket a b :=
    { x1 := 0
      x2 := 0
      x3 := a.x1 * b.x2 - a.x2 * b.x1
      x4 := (a.x1 * b.x3 - a.x3 * b.x1) + (a.x2 * b.x3 - a.x3 * b.x2)
      x5 := (a.x1 * b.x4 - a.x4 * b.x1) + (a.x2 * b.x4 - a.x4 * b.x2)
      x6 := (a.x2 * b.x5 - a.x5 * b.x2) + (a.x3 * b.x4 - a.x4 * b.x3)
      x7 := (a.x1 * b.x6 - a.x6 * b.x1) + (a.x2 * b.x6 - a.x6 * b.x2) +
        (a.x3 * b.x5 - a.x5 * b.x3)
      x8 := (a.x1 * b.x7 - a.x7 * b.x1) + (a.x3 * b.x6 - a.x6 * b.x3) +
        (a.x4 * b.x5 - a.x5 * b.x4) }

@[simp] private lemma bracket_def (a b : FiliformF2Counterexample) :
    ⁅a, b⁆ =
      { x1 := 0
        x2 := 0
        x3 := a.x1 * b.x2 - a.x2 * b.x1
        x4 := (a.x1 * b.x3 - a.x3 * b.x1) + (a.x2 * b.x3 - a.x3 * b.x2)
        x5 := (a.x1 * b.x4 - a.x4 * b.x1) + (a.x2 * b.x4 - a.x4 * b.x2)
        x6 := (a.x2 * b.x5 - a.x5 * b.x2) + (a.x3 * b.x4 - a.x4 * b.x3)
        x7 := (a.x1 * b.x6 - a.x6 * b.x1) + (a.x2 * b.x6 - a.x6 * b.x2) +
          (a.x3 * b.x5 - a.x5 * b.x3)
        x8 := (a.x1 * b.x7 - a.x7 * b.x1) + (a.x3 * b.x6 - a.x6 * b.x3) +
          (a.x4 * b.x5 - a.x5 * b.x4) } := rfl

@[simp] theorem bracket_x1 (a b : FiliformF2Counterexample) : ⁅a, b⁆.x1 = 0 := rfl
@[simp] theorem bracket_x2 (a b : FiliformF2Counterexample) : ⁅a, b⁆.x2 = 0 := rfl
@[simp] theorem bracket_x3 (a b : FiliformF2Counterexample) :
    ⁅a, b⁆.x3 = a.x1 * b.x2 - a.x2 * b.x1 := rfl
@[simp] theorem bracket_x4 (a b : FiliformF2Counterexample) :
    ⁅a, b⁆.x4 = (a.x1 * b.x3 - a.x3 * b.x1) + (a.x2 * b.x3 - a.x3 * b.x2) := rfl
@[simp] theorem bracket_x5 (a b : FiliformF2Counterexample) :
    ⁅a, b⁆.x5 = (a.x1 * b.x4 - a.x4 * b.x1) + (a.x2 * b.x4 - a.x4 * b.x2) := rfl
@[simp] theorem bracket_x6 (a b : FiliformF2Counterexample) :
    ⁅a, b⁆.x6 = (a.x2 * b.x5 - a.x5 * b.x2) + (a.x3 * b.x4 - a.x4 * b.x3) := rfl
@[simp] theorem bracket_x7 (a b : FiliformF2Counterexample) :
    ⁅a, b⁆.x7 = (a.x1 * b.x6 - a.x6 * b.x1) + (a.x2 * b.x6 - a.x6 * b.x2) +
      (a.x3 * b.x5 - a.x5 * b.x3) := rfl
@[simp] theorem bracket_x8 (a b : FiliformF2Counterexample) :
    ⁅a, b⁆.x8 = (a.x1 * b.x7 - a.x7 * b.x1) + (a.x3 * b.x6 - a.x6 * b.x3) +
      (a.x4 * b.x5 - a.x5 * b.x4) := rfl

private theorem zmod2_mul_self (a : ZMod 2) : a * a = a := by
  revert a; decide

private theorem zmod2_neg_eq (a : ZMod 2) : -a = a := by
  revert a; decide

private theorem zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  revert a b; decide

instance : RightLeibnizRing FiliformF2Counterexample where
  add_lie a b c := by ext <;> simp <;> ring
  lie_add a b c := by ext <;> simp <;> ring
  lie_leibniz a b c := by
    ext <;> simp <;>
    · simp only [zmod2_sub_eq_add]
      ring_nf
      simp [show (2 : ZMod 2) = 0 from rfl]

instance : RightLeibnizAlgebra (ZMod 2) FiliformF2Counterexample where
  smul_lie c a b := by ext <;> simp <;> ring
  lie_smul c a b := by ext <;> simp <;> ring

/-- Canonical basis `e₀, ..., e₇` of `FiliformF2Counterexample` over `ZMod 2`. -/
noncomputable def basis : Module.Basis (Fin 8) (ZMod 2) FiliformF2Counterexample :=
  Module.Basis.ofEquivFun
    { toFun := fun a ↦ ![a.x1, a.x2, a.x3, a.x4, a.x5, a.x6, a.x7, a.x8]
      invFun := fun f ↦ ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7⟩
      left_inv := fun a ↦ by ext <;> rfl
      right_inv := fun f ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun a b ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> rfl }

theorem finrank_eq : Module.finrank (ZMod 2) FiliformF2Counterexample = 8 := by
  rw [Module.finrank_eq_card_basis basis, Fintype.card_fin]

theorem isLie : ∀ x : FiliformF2Counterexample, ⁅x, x⁆ = 0 := by
  intro x; ext <;> simp <;> ring

private def suffixSubmodule (k : ℕ) : Submodule (ZMod 2) FiliformF2Counterexample :=
  Submodule.span (ZMod 2)
    {x : FiliformF2Counterexample | ∃ i : Fin 8, k ≤ i.val ∧ basis i = x}

private theorem basis_zero : basis 0 = ⟨1, 0, 0, 0, 0, 0, 0, 0⟩ := by
  ext <;> simp [basis, Module.Basis.ofEquivFun]
private theorem basis_one : basis 1 = ⟨0, 1, 0, 0, 0, 0, 0, 0⟩ := by
  ext <;> simp [basis, Module.Basis.ofEquivFun]
private theorem basis_two : basis 2 = ⟨0, 0, 1, 0, 0, 0, 0, 0⟩ := by
  ext <;> simp [basis, Module.Basis.ofEquivFun]
private theorem basis_three : basis 3 = ⟨0, 0, 0, 1, 0, 0, 0, 0⟩ := by
  ext <;> simp [basis, Module.Basis.ofEquivFun]
private theorem basis_four : basis 4 = ⟨0, 0, 0, 0, 1, 0, 0, 0⟩ := by
  ext <;> simp [basis, Module.Basis.ofEquivFun]
private theorem basis_five : basis 5 = ⟨0, 0, 0, 0, 0, 1, 0, 0⟩ := by
  ext <;> simp [basis, Module.Basis.ofEquivFun]
private theorem basis_six : basis 6 = ⟨0, 0, 0, 0, 0, 0, 1, 0⟩ := by
  ext <;> simp [basis, Module.Basis.ofEquivFun]
private theorem basis_seven : basis 7 = ⟨0, 0, 0, 0, 0, 0, 0, 1⟩ := by
  ext <;> simp [basis, Module.Basis.ofEquivFun]

private def coord : Fin 8 → FiliformF2Counterexample → ZMod 2
  | 0, x => x.x1 | 1, x => x.x2 | 2, x => x.x3 | 3, x => x.x4
  | 4, x => x.x5 | 5, x => x.x6 | 6, x => x.x7 | 7, x => x.x8

private theorem coord_add (j : Fin 8) (a b : FiliformF2Counterexample) :
    coord j (a + b) = coord j a + coord j b := by
  fin_cases j <;> rfl

private theorem coord_smul (j : Fin 8) (c : ZMod 2) (a : FiliformF2Counterexample) :
    coord j (c • a) = c * coord j a := by
  fin_cases j <;> rfl

private theorem coord_basis (i j : Fin 8) :
    coord j (basis i) = if i = j then 1 else 0 := by
  have hb0 := basis_zero; have hb1 := basis_one; have hb2 := basis_two; have hb3 := basis_three
  have hb4 := basis_four; have hb5 := basis_five; have hb6 := basis_six; have hb7 := basis_seven
  fin_cases i <;> fin_cases j <;> simp_all [coord]

private theorem mem_suffixSubmodule_iff (k : ℕ) (x : FiliformF2Counterexample) :
    x ∈ suffixSubmodule k ↔ ∀ j : Fin 8, j.val < k → coord j x = 0 := by
  constructor
  · intro hx
    refine Submodule.span_induction (p := fun y _ ↦ ∀ j : Fin 8, j.val < k → coord j y = 0)
      ?_ ?_ ?_ ?_ hx
    · rintro y ⟨i, hi, rfl⟩ j hj
      rw [coord_basis]
      have hne : i ≠ j := fun h ↦ by subst h; omega
      simp [hne]
    · intro j _; fin_cases j <;> rfl
    · intro a b _ _ ha hb j hj
      rw [coord_add, ha j hj, hb j hj, add_zero]
    · intro c a _ ha j hj
      rw [coord_smul, ha j hj, mul_zero]
  · intro hx
    have hsum : x = ∑ i : Fin 8, (basis.repr x i) • basis i := (basis.sum_repr x).symm
    rw [hsum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hki : k ≤ i.val
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hki, rfl⟩)
    · have hzero : basis.repr x i = 0 := by
        have hlt : i.val < k := Nat.lt_of_not_ge hki
        have hrepr : basis.repr x i = coord i x := by
          fin_cases i <;> rfl
        rw [hrepr]
        exact hx i hlt
      rw [hzero, zero_smul]
      exact (suffixSubmodule k).zero_mem

private theorem finrank_suffixSubmodule (k : ℕ) (hk : k ≤ 8) :
    Module.finrank (ZMod 2) ↥(suffixSubmodule k) = 8 - k := by
  let f : {i : Fin 8 // k ≤ i.val} → FiliformF2Counterexample := fun i ↦ basis i.1
  have hspan : Submodule.span (ZMod 2) (Set.range f) = suffixSubmodule k := by
    congr 1; ext x; simp [f]
  have hli : LinearIndependent (ZMod 2) f :=
    basis.linearIndependent.comp Subtype.val Subtype.coe_injective
  rw [← hspan, finrank_span_eq_card hli, Fintype.card_subtype]
  interval_cases k <;> decide

private theorem lowerPower_eq_suffixSubmodule (k : ℕ) (hk2 : 2 ≤ k) (hk8 : k ≤ 8) :
    lowerPower (ZMod 2) FiliformF2Counterexample k = suffixSubmodule k := by
  induction k, hk2 using Nat.le_induction with
  | base =>
    rw [lowerPower_two, RightLeibnizAlgebra.lowerCentralSeries_succ,
      RightLeibnizAlgebra.lowerCentralSeries_zero]
    refine le_antisymm ?_ ?_
    · rw [RightLeibnizAlgebra.bracketSubmodule_le_iff]
      intro a _ b _
      rw [mem_suffixSubmodule_iff]
      intro j hj
      fin_cases j
      · rfl
      · rfl
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
    · rw [suffixSubmodule, Submodule.span_le]
      rintro x ⟨i, hi, rfl⟩
      have hi0 : i.val ≠ 0 := by omega
      have hi1 : i.val ≠ 1 := by omega
      fin_cases i
      · exact absurd rfl hi0
      · exact absurd rfl hi1
      · have h := RightLeibnizAlgebra.lie_mem_bracketSubmodule (R := ZMod 2)
          (A := FiliformF2Counterexample) (u := basis 0) (v := basis 1)
          Submodule.mem_top Submodule.mem_top
        have heq : ⁅basis 0, basis 1⁆ = basis 2 := by
          rw [basis_zero, basis_one, basis_two]; ext <;> simp
        rwa [heq] at h
      · have h := RightLeibnizAlgebra.lie_mem_bracketSubmodule (R := ZMod 2)
          (A := FiliformF2Counterexample) (u := basis 0) (v := basis 2)
          Submodule.mem_top Submodule.mem_top
        have heq : ⁅basis 0, basis 2⁆ = basis 3 := by
          rw [basis_zero, basis_two, basis_three]; ext <;> simp
        rwa [heq] at h
      · have h := RightLeibnizAlgebra.lie_mem_bracketSubmodule (R := ZMod 2)
          (A := FiliformF2Counterexample) (u := basis 0) (v := basis 3)
          Submodule.mem_top Submodule.mem_top
        have heq : ⁅basis 0, basis 3⁆ = basis 4 := by
          rw [basis_zero, basis_three, basis_four]; ext <;> simp
        rwa [heq] at h
      · have h := RightLeibnizAlgebra.lie_mem_bracketSubmodule (R := ZMod 2)
          (A := FiliformF2Counterexample) (u := basis 1) (v := basis 4)
          Submodule.mem_top Submodule.mem_top
        have heq : ⁅basis 1, basis 4⁆ = basis 5 := by
          rw [basis_one, basis_four, basis_five]; ext <;> simp
        rwa [heq] at h
      · have h := RightLeibnizAlgebra.lie_mem_bracketSubmodule (R := ZMod 2)
          (A := FiliformF2Counterexample) (u := basis 0) (v := basis 5)
          Submodule.mem_top Submodule.mem_top
        have heq : ⁅basis 0, basis 5⁆ = basis 6 := by
          rw [basis_zero, basis_five, basis_six]; ext <;> simp
        rwa [heq] at h
      · have h := RightLeibnizAlgebra.lie_mem_bracketSubmodule (R := ZMod 2)
          (A := FiliformF2Counterexample) (u := basis 0) (v := basis 6)
          Submodule.mem_top Submodule.mem_top
        have heq : ⁅basis 0, basis 6⁆ = basis 7 := by
          rw [basis_zero, basis_six, basis_seven]; ext <;> simp
        rwa [heq] at h
  | succ k hk ih =>
    rw [lowerPower_succ_of_one_le (by omega), ih (by omega)]
    refine le_antisymm ?_ ?_
    · rw [RightLeibnizAlgebra.bracketSubmodule_le_iff]
      intro a ha b _
      rw [mem_suffixSubmodule_iff] at ha ⊢
      intro j hj
      have hj' : j.val < k + 1 := hj
      fin_cases j
      · rfl
      · rfl
      · have h2 : (2 : ℕ) < k + 1 := hj'
        have hk2 : 2 ≤ k := Nat.lt_succ_iff.mp h2
        have h0 : a.x1 = 0 := ha 0 (Nat.lt_of_lt_of_le (by decide) hk2)
        have h1 : a.x2 = 0 := ha 1 (Nat.lt_of_lt_of_le (by decide) hk2)
        change ⁅a, b⁆.x3 = 0
        simp [h0, h1]
      · have h3 : 3 ≤ k := Nat.lt_succ_iff.mp hj'
        have h0 : a.x1 = 0 := ha 0 (Nat.lt_of_lt_of_le (by decide) h3)
        have h1 : a.x2 = 0 := ha 1 (Nat.lt_of_lt_of_le (by decide) h3)
        have h2 : a.x3 = 0 := ha 2 (Nat.lt_of_lt_of_le (by decide) h3)
        change ⁅a, b⁆.x4 = 0
        simp [h0, h1, h2]
      · have h4 : 4 ≤ k := Nat.lt_succ_iff.mp hj'
        have h0 : a.x1 = 0 := ha 0 (Nat.lt_of_lt_of_le (by decide) h4)
        have h1 : a.x2 = 0 := ha 1 (Nat.lt_of_lt_of_le (by decide) h4)
        have h3 : a.x4 = 0 := ha 3 (Nat.lt_of_lt_of_le (by decide) h4)
        change ⁅a, b⁆.x5 = 0
        simp [h0, h1, h3]
      · have h5 : 5 ≤ k := Nat.lt_succ_iff.mp hj'
        have h1 : a.x2 = 0 := ha 1 (Nat.lt_of_lt_of_le (by decide) h5)
        have h2 : a.x3 = 0 := ha 2 (Nat.lt_of_lt_of_le (by decide) h5)
        have h3 : a.x4 = 0 := ha 3 (Nat.lt_of_lt_of_le (by decide) h5)
        have h4 : a.x5 = 0 := ha 4 (Nat.lt_of_lt_of_le (by decide) h5)
        change ⁅a, b⁆.x6 = 0
        simp [h1, h2, h3, h4]
      · have h6 : 6 ≤ k := Nat.lt_succ_iff.mp hj'
        have h0 : a.x1 = 0 := ha 0 (Nat.lt_of_lt_of_le (by decide) h6)
        have h1 : a.x2 = 0 := ha 1 (Nat.lt_of_lt_of_le (by decide) h6)
        have h2 : a.x3 = 0 := ha 2 (Nat.lt_of_lt_of_le (by decide) h6)
        have h4 : a.x5 = 0 := ha 4 (Nat.lt_of_lt_of_le (by decide) h6)
        have h5 : a.x6 = 0 := ha 5 (Nat.lt_of_lt_of_le (by decide) h6)
        change ⁅a, b⁆.x7 = 0
        simp [h0, h1, h2, h4, h5]
      · have h7 : 7 ≤ k := Nat.lt_succ_iff.mp hj'
        have h0 : a.x1 = 0 := ha 0 (Nat.lt_of_lt_of_le (by decide) h7)
        have h2 : a.x3 = 0 := ha 2 (Nat.lt_of_lt_of_le (by decide) h7)
        have h3 : a.x4 = 0 := ha 3 (Nat.lt_of_lt_of_le (by decide) h7)
        have h4 : a.x5 = 0 := ha 4 (Nat.lt_of_lt_of_le (by decide) h7)
        have h5 : a.x6 = 0 := ha 5 (Nat.lt_of_lt_of_le (by decide) h7)
        have h6 : a.x7 = 0 := ha 6 (Nat.lt_of_lt_of_le (by decide) h7)
        change ⁅a, b⁆.x8 = 0
        simp [h0, h2, h3, h4, h5, h6]
    · rw [suffixSubmodule, Submodule.span_le]
      rintro x ⟨i, hi, rfl⟩
      have hi' : k + 1 ≤ i.val := hi
      have hbi : ∀ (j : Fin 8), k ≤ j.val → basis j ∈ suffixSubmodule k := fun j hj ↦
        Submodule.subset_span ⟨j, hj, rfl⟩
      fin_cases i
      · have h0 : k + 1 ≤ (0 : ℕ) := hi'; omega
      · have h1 : k + 1 ≤ (1 : ℕ) := hi'; omega
      · have h2 : k + 1 ≤ (2 : ℕ) := hi'; omega
      · have hk3 : k ≤ 2 := Nat.le_of_succ_le_succ hi'
        have h := RightLeibnizAlgebra.lie_mem_bracketSubmodule (R := ZMod 2)
          (A := FiliformF2Counterexample) (u := basis 2) (v := basis 0)
          (hbi 2 hk3) Submodule.mem_top
        have heq : ⁅basis 2, basis 0⁆ = basis 3 := by
          rw [basis_two, basis_zero, basis_three]; ext <;> simp
        rwa [heq] at h
      · have hk4 : k ≤ 3 := Nat.le_of_succ_le_succ hi'
        have h := RightLeibnizAlgebra.lie_mem_bracketSubmodule (R := ZMod 2)
          (A := FiliformF2Counterexample) (u := basis 3) (v := basis 0)
          (hbi 3 hk4) Submodule.mem_top
        have heq : ⁅basis 3, basis 0⁆ = basis 4 := by
          rw [basis_three, basis_zero, basis_four]; ext <;> simp
        rwa [heq] at h
      · have hk5 : k ≤ 4 := Nat.le_of_succ_le_succ hi'
        have h := RightLeibnizAlgebra.lie_mem_bracketSubmodule (R := ZMod 2)
          (A := FiliformF2Counterexample) (u := basis 4) (v := basis 1)
          (hbi 4 hk5) Submodule.mem_top
        have heq : ⁅basis 4, basis 1⁆ = basis 5 := by
          rw [basis_four, basis_one, basis_five]; ext <;> simp
        rwa [heq] at h
      · have hk6 : k ≤ 5 := Nat.le_of_succ_le_succ hi'
        have h := RightLeibnizAlgebra.lie_mem_bracketSubmodule (R := ZMod 2)
          (A := FiliformF2Counterexample) (u := basis 5) (v := basis 0)
          (hbi 5 hk6) Submodule.mem_top
        have heq : ⁅basis 5, basis 0⁆ = basis 6 := by
          rw [basis_five, basis_zero, basis_six]; ext <;> simp
        rwa [heq] at h
      · have hk7 : k ≤ 6 := Nat.le_of_succ_le_succ hi'
        have h := RightLeibnizAlgebra.lie_mem_bracketSubmodule (R := ZMod 2)
          (A := FiliformF2Counterexample) (u := basis 6) (v := basis 0)
          (hbi 6 hk7) Submodule.mem_top
        have heq : ⁅basis 6, basis 0⁆ = basis 7 := by
          rw [basis_six, basis_zero, basis_seven]; ext <;> simp
        rwa [heq] at h

/-- `FiliformF2Counterexample` is a finite-dimensional, nilpotent, `1`-filiform (filiform)
Lie algebra over `ZMod 2` of dimension `8`. -/
theorem isFiliform : IsFiliform (ZMod 2) FiliformF2Counterexample := by
  have hbot : lowerPower (ZMod 2) FiliformF2Counterexample 8 = ⊥ := by
    rw [lowerPower_eq_suffixSubmodule 8 (by omega) le_rfl]
    refine eq_bot_iff.mpr fun x hx ↦ ?_
    rw [mem_suffixSubmodule_iff] at hx
    ext <;> first | exact hx 0 (by omega) | exact hx 1 (by omega) |
      exact hx 2 (by omega) | exact hx 3 (by omega) | exact hx 4 (by omega) |
      exact hx 5 (by omega) | exact hx 6 (by omega) | exact hx 7 (by omega)
  refine ⟨Module.Finite.of_basis basis, ⟨7, ?_⟩, ?_, ?_⟩
  · change lowerPower (ZMod 2) FiliformF2Counterexample 8 = ⊥
    exact hbot
  · rw [finrank_eq]; omega
  · intro i hi2 hiub
    rw [finrank_eq] at hiub ⊢
    rw [lowerPower_eq_suffixSubmodule i hi2 (by omega),
      finrank_suffixSubmodule i (by omega)]

/-- For every element `u` of `FiliformF2Counterexample`, the `6`-fold right multiplication
`(rightMul (ZMod 2) FiliformF2Counterexample u) ^ 6` vanishes identically on
`FiliformF2Counterexample`. -/
theorem rightMul_pow_six_eq_zero (u : FiliformF2Counterexample) :
    (RightLeibnizAlgebra.rightMul (ZMod 2) FiliformF2Counterexample u) ^ 6 = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  let R := RightLeibnizAlgebra.rightMul (ZMod 2) FiliformF2Counterexample u
  have hp6 : (R ^ 6) x = ⁅⁅⁅⁅⁅⁅x, u⁆, u⁆, u⁆, u⁆, u⁆, u⁆ := by
    change (R (R (R (R (R (R x)))))) = _; rfl
  rw [hp6]
  set y1 := ⁅x, u⁆
  have hy1 : y1.x1 = 0 ∧ y1.x2 = 0 := ⟨rfl, rfl⟩
  set y2 := ⁅y1, u⁆
  have hy2 : y2.x1 = 0 ∧ y2.x2 = 0 ∧ y2.x3 = 0 ∧
      y2.x4 = (u.x1 + u.x2) * y1.x3 := by
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simp [y2, hy1.1, hy1.2]
    · simp only [y2, bracket_def, hy1.1, hy1.2, zero_mul, sub_self, zmod2_sub_eq_add]
      ring
  set y3 := ⁅y2, u⁆
  have hy3 : y3.x1 = 0 ∧ y3.x2 = 0 ∧ y3.x3 = 0 ∧ y3.x4 = 0 ∧
      y3.x5 = (u.x1 + u.x2) * y2.x4 := by
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩
    · simp [y3, hy2.1, hy2.2.1]
    · simp [y3, hy2.1, hy2.2.1, hy2.2.2.1]
    · simp only [y3, bracket_def, hy2.1, hy2.2.1, hy2.2.2.1, zero_mul, sub_self, zero_add,
        zmod2_sub_eq_add]
      ring
  set y4 := ⁅y3, u⁆
  have hy4 : y4.x1 = 0 ∧ y4.x2 = 0 ∧ y4.x3 = 0 ∧ y4.x4 = 0 ∧ y4.x5 = 0 ∧
      y4.x6 = u.x2 * y3.x5 := by
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
    · simp [y4, hy3.1, hy3.2.1]
    · simp [y4, hy3.1, hy3.2.1, hy3.2.2.1]
    · simp [y4, hy3.1, hy3.2.1, hy3.2.2.2.1]
    · simp only [y4, bracket_def, hy3.1, hy3.2.1, hy3.2.2.1, hy3.2.2.2.1,
        zero_mul, sub_self, zero_add, zero_sub, zmod2_neg_eq]
      ring
  set y5 := ⁅y4, u⁆
  have hy5 : y5.x1 = 0 ∧ y5.x2 = 0 ∧ y5.x3 = 0 ∧ y5.x4 = 0 ∧ y5.x5 = 0 ∧ y5.x6 = 0 ∧
      y5.x7 = (u.x1 + u.x2) * y4.x6 := by
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp [y5, hy4.1, hy4.2.1]
    · simp [y5, hy4.1, hy4.2.1, hy4.2.2.1]
    · simp [y5, hy4.1, hy4.2.1, hy4.2.2.2.1]
    · simp [y5, hy4.2.1, hy4.2.2.1, hy4.2.2.2.1, hy4.2.2.2.2.1]
    · simp only [y5, bracket_def, hy4.1, hy4.2.1, hy4.2.2.1, hy4.2.2.2.2.1,
        zero_mul, sub_self, add_zero, zmod2_sub_eq_add]
      ring
  set y6 := ⁅y5, u⁆
  have hy6_x8 : y6.x8 = 0 := by
    have hx8 : y6.x8 = u.x1 * y5.x7 := by
      simp only [y6, bracket_def, hy5.1, hy5.2.2.1, hy5.2.2.2.1, hy5.2.2.2.2.1,
        hy5.2.2.2.2.2.1, zero_mul, sub_self, add_zero, zero_sub, zmod2_neg_eq]
      ring
    rw [hx8, hy5.2.2.2.2.2.2, hy4.2.2.2.2.2, hy3.2.2.2.2, hy2.2.2.2]
    have hu1 : u.x1 * u.x1 = u.x1 := zmod2_mul_self u.x1
    have hu2 : u.x2 * u.x2 = u.x2 := zmod2_mul_self u.x2
    have h2 : (2 : ZMod 2) = 0 := rfl
    calc u.x1 * ((u.x1 + u.x2) * (u.x2 * ((u.x1 + u.x2) * ((u.x1 + u.x2) * y1.x3))))
        = (u.x1 * u.x1 * u.x2 + u.x1 * (u.x2 * u.x2)) *
            ((u.x1 + u.x2) * (u.x1 + u.x2) * y1.x3) := by ring
      _ = (u.x1 * u.x2 + u.x1 * u.x2) * ((u.x1 + u.x2) * (u.x1 + u.x2) * y1.x3) := by
            rw [hu1, hu2]
      _ = 2 * (u.x1 * u.x2) * ((u.x1 + u.x2) * (u.x1 + u.x2) * y1.x3) := by ring
      _ = 0 := by rw [h2]; ring
  ext
  · rfl
  · rfl
  · simp [y6, hy5.1, hy5.2.1]
  · simp [y6, hy5.1, hy5.2.1, hy5.2.2.1]
  · simp [y6, hy5.1, hy5.2.1, hy5.2.2.2.1]
  · simp [y6, hy5.2.1, hy5.2.2.1, hy5.2.2.2.1, hy5.2.2.2.2.1]
  · simp [y6, hy5.1, hy5.2.1, hy5.2.2.1, hy5.2.2.2.2.1, hy5.2.2.2.2.2.1]
  · exact hy6_x8

private theorem pow_add_one_apply' {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (T : Module.End R M) (m : ℕ) (x : M) : (T ^ (m + 1)) x = T ((T ^ m) x) := by
  rw [pow_succ', mul_apply_eq_comp]

/-- No basis `b` of `FiliformF2Counterexample` satisfies `⁅b i, b 0⁆ = b (i + 1)` for all
`1 ≤ i` with `i + 1 < 8`, demonstrating that the field-size condition in
`exists_pFiliform_adapted_basis` is necessary. -/
theorem no_adapted_basis :
    ¬ ∃ b : Module.Basis (Fin (Module.finrank (ZMod 2) FiliformF2Counterexample))
        (ZMod 2) FiliformF2Counterexample,
        ∀ i : Fin (Module.finrank (ZMod 2) FiliformF2Counterexample),
          1 ≤ i.val → (hi : i.val + 1 < Module.finrank (ZMod 2) FiliformF2Counterexample) →
            ⁅b i, b ⟨0, by omega⟩⁆ = b ⟨i.val + 1, hi⟩ := by
  rintro ⟨b, hb⟩
  let R := RightLeibnizAlgebra.rightMul (ZMod 2) FiliformF2Counterexample
    (b ⟨0, by rw [finrank_eq]; omega⟩)
  have hiter : ∀ k : ℕ, (hk : 1 + k < 8) →
      (R ^ k) (b ⟨1, by rw [finrank_eq]; omega⟩) =
        b ⟨1 + k, by rw [finrank_eq]; exact hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [pow_zero, one_apply_eq_self]
    | succ k ih =>
      intro hk
      rw [pow_add_one_apply', ih (by omega)]
      have h1k : 1 + k < Module.finrank (ZMod 2) FiliformF2Counterexample := by
        rw [finrank_eq]; omega
      have hk_fin : 1 + (k + 1) < Module.finrank (ZMod 2) FiliformF2Counterexample := by
        rw [finrank_eq]; exact hk
      have hstep := hb ⟨1 + k, h1k⟩ (by simp) hk_fin
      exact hstep
  have h6 := hiter 6 (by omega)
  have h0 := DFunLike.congr_fun (rightMul_pow_six_eq_zero (b ⟨0, by rw [finrank_eq]; omega⟩))
    (b ⟨1, by rw [finrank_eq]; omega⟩)
  rw [h6] at h0
  exact b.ne_zero ⟨7, by rw [finrank_eq]; omega⟩ h0

end FiliformF2Counterexample

end F2Counterexample

/-! ### 2. Canonical null-filiform model (joint non-vacuity) -/

section Models

/-- Standard `n`-dimensional null-filiform right Leibniz algebra over any field `F`: basis
`e₀, ..., e_{n-1}` with `⁅e_i, e_0⁆ = e_{i+1}` for `i + 1 < n` and all other basis brackets
zero. Inhabits `IsNullFiliform F (NullFiliformModel F n)` for every `n ≥ 1`. -/
@[ext]
structure NullFiliformModel (F : Type u) (n : ℕ) where
  /-- Coordinate vector in `Fin n → F` relative to `(e₀, ..., e_{n-1})`. -/
  vec : Fin n → F

namespace NullFiliformModel

variable {F : Type u} [Field F] {n : ℕ}

instance : Add (NullFiliformModel F n) where add a b := ⟨a.vec + b.vec⟩
instance : Zero (NullFiliformModel F n) where zero := ⟨0⟩
instance : Neg (NullFiliformModel F n) where neg a := ⟨-a.vec⟩
instance : Sub (NullFiliformModel F n) where sub a b := ⟨a.vec - b.vec⟩
instance : SMul F (NullFiliformModel F n) where smul c a := ⟨c • a.vec⟩

@[simp] private lemma add_def (a b : NullFiliformModel F n) : a + b = ⟨a.vec + b.vec⟩ := rfl
@[simp] private lemma zero_def : (0 : NullFiliformModel F n) = ⟨0⟩ := rfl
@[simp] private lemma neg_def (a : NullFiliformModel F n) : -a = ⟨-a.vec⟩ := rfl
@[simp] private lemma sub_def (a b : NullFiliformModel F n) : a - b = ⟨a.vec - b.vec⟩ := rfl
@[simp] private lemma smul_def (c : F) (a : NullFiliformModel F n) : c • a = ⟨c • a.vec⟩ := rfl

@[simp] theorem add_vec (a b : NullFiliformModel F n) : (a + b).vec = a.vec + b.vec := rfl
@[simp] theorem zero_vec : (0 : NullFiliformModel F n).vec = 0 := rfl
@[simp] theorem neg_vec (a : NullFiliformModel F n) : (-a).vec = -a.vec := rfl
@[simp] theorem sub_vec (a b : NullFiliformModel F n) : (a - b).vec = a.vec - b.vec := rfl
@[simp] theorem smul_vec (c : F) (a : NullFiliformModel F n) : (c • a).vec = c • a.vec := rfl

instance : AddCommGroup (NullFiliformModel F n) where
  add_assoc a b c := by ext i; exact add_assoc (a.vec i) (b.vec i) (c.vec i)
  zero_add a := by ext i; exact zero_add (a.vec i)
  add_zero a := by ext i; exact add_zero (a.vec i)
  neg_add_cancel a := by ext i; exact neg_add_cancel (a.vec i)
  add_comm a b := by ext i; exact add_comm (a.vec i) (b.vec i)
  sub_eq_add_neg a b := by ext i; exact sub_eq_add_neg (a.vec i) (b.vec i)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module F (NullFiliformModel F n) where
  one_smul a := by ext i; exact one_smul F (a.vec i)
  mul_smul c d a := by ext i; exact mul_smul c d (a.vec i)
  smul_zero c := by ext i; exact smul_zero c
  smul_add c a b := by ext i; exact smul_add c (a.vec i) (b.vec i)
  add_smul c d a := by ext i; exact add_smul c d (a.vec i)
  zero_smul a := by ext i; exact zero_smul F (a.vec i)

instance : Bracket (NullFiliformModel F n) (NullFiliformModel F n) where
  bracket a b :=
    ⟨fun i ↦ if h : i.val = 0 then 0 else a.vec ⟨i.val - 1, by omega⟩ * b.vec ⟨0, by omega⟩⟩

@[simp] private lemma bracket_def (a b : NullFiliformModel F n) :
    ⁅a, b⁆ =
      ⟨fun i ↦ if h : i.val = 0 then 0 else a.vec ⟨i.val - 1, by omega⟩ * b.vec ⟨0, by omega⟩⟩ :=
  rfl

@[simp] theorem bracket_vec (a b : NullFiliformModel F n) :
    ⁅a, b⁆.vec =
      fun i ↦ if h : i.val = 0 then 0 else a.vec ⟨i.val - 1, by omega⟩ * b.vec ⟨0, by omega⟩ :=
  rfl

instance : RightLeibnizRing (NullFiliformModel F n) where
  add_lie a b c := by
    ext i; simp only [bracket_def, add_def, Pi.add_apply]; split_ifs <;> simp [add_mul]
  lie_add a b c := by
    ext i; simp only [bracket_def, add_def, Pi.add_apply]; split_ifs <;> simp [mul_add]
  lie_leibniz a b c := by
    ext i
    simp only [bracket_def]
    by_cases hi0 : i.val = 0
    · simp [hi0]
    · by_cases hi1 : i.val = 1
      · simp [hi1]
      · have h1 : (⟨i.val - 1, by omega⟩ : Fin n).val ≠ 0 := by
          change i.val - 1 ≠ 0; omega
        simp [hi0, h1]
        ring

instance : RightLeibnizAlgebra F (NullFiliformModel F n) where
  smul_lie c a b := by
    ext i
    simp only [bracket_def, smul_def, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp [mul_assoc]
  lie_smul c a b := by
    ext i
    simp only [bracket_def, smul_def, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp [mul_left_comm]

private noncomputable def equivFun : NullFiliformModel F n ≃ₗ[F] (Fin n → F) where
  toFun a := a.vec
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finrank_eq : Module.finrank F (NullFiliformModel F n) = n := by
  rw [(equivFun (F := F) (n := n)).finrank_eq, Module.finrank_fin_fun]

theorem isNullFiliform (hn : 1 ≤ n) : IsNullFiliform F (NullFiliformModel F n) := by
  have : FiniteDimensional F (NullFiliformModel F n) :=
    (equivFun (F := F) (n := n)).symm.finiteDimensional
  have hmem_iff : ∀ k : ℕ, 1 ≤ k → k ≤ n + 1 → ∀ x : NullFiliformModel F n,
      x ∈ lowerPower F (NullFiliformModel F n) k ↔ ∀ i : Fin n, i.val + 1 < k → x.vec i = 0 := by
    intro k hk1 hkub
    induction k, hk1 using Nat.le_induction with
    | base =>
      intro x
      rw [lowerPower_one]
      exact ⟨fun _ i hi ↦ absurd hi (by omega), fun _ ↦ Submodule.mem_top⟩
    | succ k hk ih =>
      intro x
      rw [lowerPower_succ_of_one_le hk]
      constructor
      · intro hx i hi
        refine Submodule.span_induction
          (p := fun y _ ↦ y.vec i = 0) ?_ rfl (fun u v _ _ hu hv ↦ by simp [hu, hv])
          (fun c u _ hu ↦ by simp [hu]) hx
        rintro _ ⟨a, ha, b, _, rfl⟩
        have ha' := (ih (by omega) a).mp ha
        by_cases hi0 : i.val = 0
        · simp [hi0]
        · have ha0 : a.vec ⟨i.val - 1, by omega⟩ = 0 := ha' ⟨i.val - 1, by omega⟩ (by
            change i.val - 1 + 1 < k; omega)
          simp [hi0, ha0]
      · intro hx
        have hsum : x =
            ∑ i : Fin n, x.vec i • (⟨Pi.single i (1 : F)⟩ : NullFiliformModel F n) := by
          ext j
          have hmap : (∑ i : Fin n, x.vec i • (⟨Pi.single i (1 : F)⟩ : NullFiliformModel F n)).vec =
              ∑ i : Fin n, x.vec i • (Pi.single i (1 : F) : Fin n → F) := by
            change equivFun (∑ i : Fin n, _) = _; simp [map_sum, equivFun]
          rw [hmap, Finset.sum_apply]
          simp [Pi.single_apply]
        rw [hsum]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        by_cases hi0 : i.val + 1 < k + 1
        · rw [hx i hi0, zero_smul]; exact Submodule.zero_mem _
        · have hi_ge1 : 1 ≤ i.val := by omega
          have hprev_in : (⟨(Pi.single (⟨i.val - 1, by omega⟩ : Fin n) (1 : F) : Fin n → F)⟩ :
              NullFiliformModel F n) ∈ lowerPower F (NullFiliformModel F n) k := by
            rw [ih (by omega)]
            intro j hj
            change (Pi.single (⟨i.val - 1, by omega⟩ : Fin n) (1 : F) : Fin n → F) j = 0
            rw [Pi.single_apply]
            split_ifs with heq
            · have hv := congrArg Fin.val heq
              change j.val = i.val - 1 at hv
              omega
            · rfl
          have hbr : ⁅(⟨(Pi.single (⟨i.val - 1, by omega⟩ : Fin n) (1 : F) : Fin n → F)⟩ :
                NullFiliformModel F n),
              (⟨(Pi.single (⟨0, by omega⟩ : Fin n) (1 : F) : Fin n → F)⟩ :
                NullFiliformModel F n)⁆ =
              ⟨(Pi.single i (1 : F) : Fin n → F)⟩ := by
            ext j
            simp only [bracket_def]
            by_cases hj0 : j.val = 0
            · have hj_ne : i ≠ j := fun h ↦ by
                have := congrArg Fin.val h; omega
              simp [hj0, hj_ne]
            · simp only [hj0, ↓reduceDIte, Pi.single_apply]
              have hval : (⟨j.val - 1, by omega⟩ = (⟨i.val - 1, by omega⟩ : Fin n)) ↔ j = i := by
                constructor
                · intro h
                  have := congrArg Fin.val h
                  change j.val - 1 = i.val - 1 at this
                  exact Fin.ext (by omega)
                · intro h; subst h; rfl
              by_cases h1 : (⟨j.val - 1, by omega⟩ = (⟨i.val - 1, by omega⟩ : Fin n))
              · have h2 : j = i := hval.mp h1
                simp [h2]
              · have h2 : j ≠ i := fun h ↦ h1 (hval.mpr h)
                simp [h1, h2]
          rw [← hbr]
          exact Submodule.smul_mem _ _ (RightLeibnizAlgebra.lie_mem_bracketSubmodule hprev_in
            Submodule.mem_top)
  refine ⟨this, ⟨n, ?_⟩, ?_, ?_⟩
  · change lowerPower F (NullFiliformModel F n) (n + 1) = ⊥
    rw [eq_bot_iff]
    intro x hx
    rw [hmem_iff (n + 1) (by omega) le_rfl] at hx
    ext i; exact hx i (by omega)
  · rw [finrank_eq]; omega
  · intro i hi2 hiub
    rw [finrank_eq] at hiub ⊢
    let e : ↥(lowerPower F (NullFiliformModel F n) i) ≃ₗ[F]
        ({j : Fin n // i - 1 ≤ j.val} → F) :=
      { toFun := fun x j ↦ x.1.vec j.1
        invFun := fun f ↦ ⟨⟨fun j ↦ if hj : i - 1 ≤ j.val then f ⟨j, hj⟩ else 0⟩, by
          rw [hmem_iff i (by omega) (by omega)]
          intro j hj
          have hnot : ¬ (i - 1 ≤ j.val) := by omega
          simp [hnot]⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (NullFiliformModel.ext (funext fun j ↦ by
          by_cases hj : i - 1 ≤ j.val
          · simp [hj]
          · have hx' := (hmem_iff i (by omega) (by omega) x).mp hx j (by omega)
            simp [hj, hx']))
        right_inv := fun f ↦ funext fun ⟨j, hj⟩ ↦ by simp [hj]
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, smul_eq_mul,
      Module.finrank_self, mul_one]
    have hcard : (Finset.univ.filter (fun j : Fin n ↦ i - 1 ≤ j.val)).card = n - 0 + 1 - i := by
      have hset : Finset.univ.filter (fun j : Fin n ↦ i - 1 ≤ j.val) =
          (Finset.Ico (i - 1) n).attach.map
            ⟨fun k ↦ ⟨k.1, (Finset.mem_Ico.mp k.2).2⟩, fun a b hab ↦
              Subtype.ext (congrArg Fin.val hab)⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
        exact ⟨fun hj ↦ ⟨j.val, ⟨hj, j.isLt⟩, rfl⟩, by rintro ⟨k, ⟨hk1, _⟩, rfl⟩; exact hk1⟩
      rw [hset, Finset.card_map, Finset.card_attach, Nat.card_Ico]
      omega
    have hcard' : Fintype.card {j : Fin n // i - 1 ≤ j.val} = n - 0 + 1 - i := by
      simpa [Fintype.card_subtype] using hcard
    simpa [Finset.card_univ] using hcard'

end NullFiliformModel

end Models

/-! ### 3. Low-dimensional table checks and $p = 1$ counterexamples -/

section LowDimChecks

/-- On `Fin 5 → F` over any field `F`, the bilinear bracket with nonzero basis products
`⁅e₁, e₅⁆ = e₁ - e₂ = -⁅e₅, e₁⁆`, `⁅e₂, e₅⁆ = e₂ + e₃ = -⁅e₅, e₂⁆`,
`⁅e₃, e₅⁆ = e₃ = -⁅e₅, e₃⁆`, `⁅e₁, e₂⁆ = e₄ = -⁅e₂, e₁⁆`, `⁅e₁, e₃⁆ = e₄`,
`⁅e₂, e₂⁆ = e₄`, `⁅e₃, e₃⁆ = e₄`, and `⁅e₄, e₅⁆ = 2 e₄` fails the right Leibniz identity on
`(e₂, e₃, e₅)`: `⁅⁅e₂, e₃⁆, e₅⁆ = 0 ≠ e₄ = ⁅⁅e₂, e₅⁆, e₃⁆ + ⁅e₂, ⁅e₃, e₅⁆⁆`. -/
theorem table1L3_not_rightLeibniz (F : Type u) [Field F] :
    let bracket : (Fin 5 → F) → (Fin 5 → F) → (Fin 5 → F) := fun a b ↦
      ![a 0 * b 4 - a 4 * b 0,
        -a 0 * b 4 + a 4 * b 0 + a 1 * b 4 - a 4 * b 1,
        a 1 * b 4 - a 4 * b 1 + a 2 * b 4 - a 4 * b 2,
        a 0 * b 1 + a 0 * b 2 - a 1 * b 0 + a 1 * b 1 + a 2 * b 2 + 2 * (a 3 * b 4),
        0]
    let e₂ : Fin 5 → F := ![0, 1, 0, 0, 0]
    let e₃ : Fin 5 → F := ![0, 0, 1, 0, 0]
    let e₅ : Fin 5 → F := ![0, 0, 0, 0, 1]
    bracket (bracket e₂ e₃) e₅ ≠ bracket (bracket e₂ e₅) e₃ + bracket e₂ (bracket e₃ e₅) := by
  intro bracket e₂ e₃ e₅ heq
  have h3 := congrFun heq 3
  simp [bracket, e₂, e₃, e₅] at h3

/-- On `Fin 5 → F` over any field `F`, the bilinear bracket with nonzero basis products
`⁅e₅, e₁⁆ = -e₁`, `⁅e₂, e₅⁆ = e₂`, `⁅e₁, e₂⁆ = e₃ = -⁅e₂, e₁⁆`,
`⁅e₃, e₅⁆ = e₃ = -⁅e₅, e₃⁆`, and `⁅e₁, e₁⁆ = e₄` (with `⁅e₁, e₅⁆ = 0`) fails the right Leibniz
identity on `(e₁, e₅, e₁)`: `⁅⁅e₁, e₅⁆, e₁⁆ = 0 ≠ -e₄ = ⁅⁅e₁, e₁⁆, e₅⁆ + ⁅e₁, ⁅e₅, e₁⁆⁆`. -/
theorem table1L8_not_rightLeibniz (F : Type u) [Field F] :
    let bracket : (Fin 5 → F) → (Fin 5 → F) → (Fin 5 → F) := fun a b ↦
      ![-a 4 * b 0, a 1 * b 4, a 0 * b 1 - a 1 * b 0 + a 2 * b 4 - a 4 * b 2, a 0 * b 0, 0]
    let e₁ : Fin 5 → F := ![1, 0, 0, 0, 0]
    let e₅ : Fin 5 → F := ![0, 0, 0, 0, 1]
    bracket (bracket e₁ e₅) e₁ ≠ bracket (bracket e₁ e₁) e₅ + bracket e₁ (bracket e₅ e₁) := by
  intro bracket e₁ e₅ heq
  have h3 := congrFun heq 3
  simp [bracket, e₁, e₅] at h3

/-- Over any field `F` with `(2 : F) ≠ 0`, no binary operation on `Fin 5 → F` can simultaneously
satisfy `bracket e₅ e₂ = e₂` and `bracket e₅ e₂ = -e₂` for the standard basis vectors
`e₂ = ![0, 1, 0, 0, 0]` and `e₅ = ![0, 0, 0, 0, 1]`. -/
theorem table3L1_inconsistent (F : Type u) [Field F] (hchar : (2 : F) ≠ 0)
    (bracket : (Fin 5 → F) → (Fin 5 → F) → (Fin 5 → F))
    (h1 : bracket ![0, 0, 0, 0, 1] ![0, 1, 0, 0, 0] = ![0, 1, 0, 0, 0])
    (h2 : bracket ![0, 0, 0, 0, 1] ![0, 1, 0, 0, 0] = -![0, 1, 0, 0, 0]) : False := by
  have heq := h1.symm.trans h2
  have hcoord := congrFun heq 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.neg_apply] at hcoord
  apply hchar
  calc (2 : F) = 1 + 1 := one_add_one_eq_two.symm
    _ = 1 + -1 := by rw [← hcoord]
    _ = 0 := add_neg_cancel 1

/-- On `Fin 5 → F` over any field `F`, the bilinear bracket with nonzero basis products
`⁅e₁, e₄⁆ = e₁ = -⁅e₄, e₁⁆`, `⁅e₁, e₅⁆ = e₂ = -⁅e₅, e₁⁆`, `⁅e₄, e₂⁆ = -e₂`, `⁅e₂, e₄⁆ = e₃`,
and `⁅e₃, e₅⁆ = e₃` fails the right Leibniz identity on `(e₁, e₄, e₅)`:
`⁅⁅e₁, e₄⁆, e₅⁆ = e₂ ≠ e₃ = ⁅⁅e₁, e₅⁆, e₄⁆ + ⁅e₁, ⁅e₄, e₅⁆⁆`. -/
theorem table4L17_not_rightLeibniz (F : Type u) [Field F] :
    let bracket : (Fin 5 → F) → (Fin 5 → F) → (Fin 5 → F) := fun a b ↦
      ![a 0 * b 3 - a 3 * b 0, a 0 * b 4 - a 3 * b 1 - a 4 * b 0, a 1 * b 3 + a 2 * b 4, 0, 0]
    let e₁ : Fin 5 → F := ![1, 0, 0, 0, 0]
    let e₄ : Fin 5 → F := ![0, 0, 0, 1, 0]
    let e₅ : Fin 5 → F := ![0, 0, 0, 0, 1]
    bracket (bracket e₁ e₄) e₅ ≠ bracket (bracket e₁ e₅) e₄ + bracket e₁ (bracket e₄ e₅) := by
  intro bracket e₁ e₄ e₅ heq
  have h1 := congrFun heq 1
  simp [bracket, e₁, e₄, e₅] at h1

/-- Concrete 3-dimensional right Leibniz algebra (the 3-dimensional Heisenberg Lie algebra):
basis `e₁, e₂, e₃` with `⁅e₂, e₁⁆ = e₃`, `⁅e₁, e₂⁆ = -e₃`, and remaining brackets zero. It is
`1`-filiform and `2`-abelian of dimension `3`, yet possesses two distinct `2`-dimensional abelian
ideals (`span{e₁, e₃}` and `span{e₂, e₃}`). -/
@[ext]
structure Heisenberg3 (F : Type u) where
  /-- First basis coordinate (`e₁`). -/
  x1 : F
  /-- Second basis coordinate (`e₂`). -/
  x2 : F
  /-- Third (central) basis coordinate (`e₃`). -/
  x3 : F

namespace Heisenberg3

variable {F : Type u} [Field F]

instance : Add (Heisenberg3 F) where add a b := ⟨a.x1 + b.x1, a.x2 + b.x2, a.x3 + b.x3⟩
instance : Zero (Heisenberg3 F) where zero := ⟨0, 0, 0⟩
instance : Neg (Heisenberg3 F) where neg a := ⟨-a.x1, -a.x2, -a.x3⟩
instance : Sub (Heisenberg3 F) where sub a b := ⟨a.x1 - b.x1, a.x2 - b.x2, a.x3 - b.x3⟩
instance : SMul F (Heisenberg3 F) where smul c a := ⟨c * a.x1, c * a.x2, c * a.x3⟩

@[simp] private lemma add_def (a b : Heisenberg3 F) :
    a + b = ⟨a.x1 + b.x1, a.x2 + b.x2, a.x3 + b.x3⟩ := rfl
@[simp] private lemma zero_def : (0 : Heisenberg3 F) = ⟨0, 0, 0⟩ := rfl
@[simp] private lemma neg_def (a : Heisenberg3 F) : -a = ⟨-a.x1, -a.x2, -a.x3⟩ := rfl
@[simp] private lemma sub_def (a b : Heisenberg3 F) :
    a - b = ⟨a.x1 - b.x1, a.x2 - b.x2, a.x3 - b.x3⟩ := rfl
@[simp] private lemma smul_def (c : F) (a : Heisenberg3 F) :
    c • a = ⟨c * a.x1, c * a.x2, c * a.x3⟩ := rfl

@[simp] theorem zero_x1 : (0 : Heisenberg3 F).x1 = 0 := rfl
@[simp] theorem zero_x2 : (0 : Heisenberg3 F).x2 = 0 := rfl
@[simp] theorem zero_x3 : (0 : Heisenberg3 F).x3 = 0 := rfl
@[simp] theorem add_x1 (a b : Heisenberg3 F) : (a + b).x1 = a.x1 + b.x1 := rfl
@[simp] theorem add_x2 (a b : Heisenberg3 F) : (a + b).x2 = a.x2 + b.x2 := rfl
@[simp] theorem add_x3 (a b : Heisenberg3 F) : (a + b).x3 = a.x3 + b.x3 := rfl
@[simp] theorem neg_x1 (a : Heisenberg3 F) : (-a).x1 = -a.x1 := rfl
@[simp] theorem neg_x2 (a : Heisenberg3 F) : (-a).x2 = -a.x2 := rfl
@[simp] theorem neg_x3 (a : Heisenberg3 F) : (-a).x3 = -a.x3 := rfl
@[simp] theorem sub_x1 (a b : Heisenberg3 F) : (a - b).x1 = a.x1 - b.x1 := rfl
@[simp] theorem sub_x2 (a b : Heisenberg3 F) : (a - b).x2 = a.x2 - b.x2 := rfl
@[simp] theorem sub_x3 (a b : Heisenberg3 F) : (a - b).x3 = a.x3 - b.x3 := rfl
@[simp] theorem smul_x1 (c : F) (a : Heisenberg3 F) : (c • a).x1 = c * a.x1 := rfl
@[simp] theorem smul_x2 (c : F) (a : Heisenberg3 F) : (c • a).x2 = c * a.x2 := rfl
@[simp] theorem smul_x3 (c : F) (a : Heisenberg3 F) : (c • a).x3 = c * a.x3 := rfl

instance : AddCommGroup (Heisenberg3 F) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module F (Heisenberg3 F) where
  one_smul a := by ext <;> simp
  mul_smul c d a := by ext <;> simp [mul_assoc]
  smul_zero c := by ext <;> simp
  smul_add c a b := by ext <;> simp [mul_add]
  add_smul c d a := by ext <;> simp [add_mul]
  zero_smul a := by ext <;> simp

instance : Bracket (Heisenberg3 F) (Heisenberg3 F) where
  bracket a b := ⟨0, 0, a.x2 * b.x1 - a.x1 * b.x2⟩

@[simp] private lemma bracket_def (a b : Heisenberg3 F) :
    ⁅a, b⁆ = ⟨0, 0, a.x2 * b.x1 - a.x1 * b.x2⟩ := rfl

@[simp] theorem bracket_x1 (a b : Heisenberg3 F) : ⁅a, b⁆.x1 = 0 := rfl
@[simp] theorem bracket_x2 (a b : Heisenberg3 F) : ⁅a, b⁆.x2 = 0 := rfl
@[simp] theorem bracket_x3 (a b : Heisenberg3 F) :
    ⁅a, b⁆.x3 = a.x2 * b.x1 - a.x1 * b.x2 := rfl

instance : RightLeibnizRing (Heisenberg3 F) where
  add_lie a b c := by ext <;> simp; ring
  lie_add a b c := by ext <;> simp; ring
  lie_leibniz a b c := by ext <;> simp

instance : RightLeibnizAlgebra F (Heisenberg3 F) where
  smul_lie c a b := by ext <;> simp; ring
  lie_smul c a b := by ext <;> simp; ring

/-- Standard coordinate basis `(e₁, e₂, e₃)` of `Heisenberg3 F`. -/
noncomputable def basis : Module.Basis (Fin 3) F (Heisenberg3 F) :=
  Module.Basis.ofEquivFun
    { toFun := fun a ↦ ![a.x1, a.x2, a.x3]
      invFun := fun f ↦ ⟨f 0, f 1, f 2⟩
      left_inv := fun _ ↦ by ext <;> rfl
      right_inv := fun f ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }

theorem finrank_eq : Module.finrank F (Heisenberg3 F) = 3 := by
  rw [Module.finrank_eq_card_basis basis, Fintype.card_fin]

theorem isFiliform : IsFiliform F (Heisenberg3 F) := by
  have hL2 : lowerPower F (Heisenberg3 F) 2 = Submodule.span F {(⟨0, 0, 1⟩ : Heisenberg3 F)} := by
    rw [lowerPower_two, RightLeibnizAlgebra.lowerCentralSeries_succ,
      RightLeibnizAlgebra.lowerCentralSeries_zero]
    refine le_antisymm ?_ ?_
    · rw [RightLeibnizAlgebra.bracketSubmodule_le_iff]
      intro a _ b _
      have heq : ⁅a, b⁆ = (a.x2 * b.x1 - a.x1 * b.x2) • (⟨0, 0, 1⟩ : Heisenberg3 F) := by
        ext <;> simp
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_singleton_le_iff_mem]
      have heq : (⟨0, 0, 1⟩ : Heisenberg3 F) = ⁅(⟨0, 1, 0⟩ : Heisenberg3 F), ⟨1, 0, 0⟩⁆ := by
        ext <;> simp
      rw [heq]
      exact RightLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top Submodule.mem_top
  have hL3 : lowerPower F (Heisenberg3 F) 3 = ⊥ := by
    rw [lowerPower_succ_of_one_le (by omega), hL2, eq_bot_iff,
      RightLeibnizAlgebra.bracketSubmodule_le_iff]
    intro x hx y _
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    ext <;> simp
  refine ⟨Module.Finite.of_basis basis, ⟨2, ?_⟩, ?_, ?_⟩
  · change lowerPower F (Heisenberg3 F) 3 = ⊥; exact hL3
  · rw [finrank_eq]; omega
  · intro i hi2 hiub
    rw [finrank_eq] at hiub ⊢
    have hi23 : i = 2 ∨ i = 3 := by omega
    rcases hi23 with rfl | rfl
    · rw [hL2, finrank_span_singleton (by
          intro h0; have := congrArg Heisenberg3.x3 h0; simp at this)]
    · rw [hL3, finrank_bot]

theorem isKAbelian_two : IsKAbelian F (Heisenberg3 F) 2 := by
  refine ⟨by omega, ?_, fun j hj1 hjlt ↦ ?_⟩
  · rw [Ideal.isAbelian_iff]
    intro x hx y hy
    rw [← Ideal.mem_toSubmodule, lowerCentralSeriesIdeal_toSubmodule,
      RightLeibnizAlgebra.lowerCentralSeries_succ, RightLeibnizAlgebra.lowerCentralSeries_zero]
      at hx hy
    have hx12 : x.x1 = 0 ∧ x.x2 = 0 := by
      refine Submodule.span_induction (p := fun z _ ↦ z.x1 = 0 ∧ z.x2 = 0) ?_ ⟨rfl, rfl⟩
        (fun u v _ _ hu hv ↦ ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩)
        (fun c u _ hu ↦ ⟨by simp [hu.1], by simp [hu.2]⟩) hx
      rintro _ ⟨a, _, b, _, rfl⟩; exact ⟨rfl, rfl⟩
    ext <;> simp [hx12.1, hx12.2]
  · obtain rfl : j = 1 := by omega
    intro htop_ab
    have h0 := (Ideal.isAbelian_iff.mp htop_ab) (⟨0, 1, 0⟩ : Heisenberg3 F) trivial
      ⟨1, 0, 0⟩ trivial
    have hx3 := congrArg Heisenberg3.x3 h0
    simp at hx3

theorem two_distinct_max_abelian_ideals :
    ∃ J₁ J₂ : Ideal F (Heisenberg3 F),
      J₁ ≠ J₂ ∧ J₁.IsAbelian ∧ J₂.IsAbelian ∧
      Module.finrank F ↥J₁.toSubmodule = 2 ∧ Module.finrank F ↥J₂.toSubmodule = 2 := by
  let S₁ : Submodule F (Heisenberg3 F) := Submodule.span F {⟨1, 0, 0⟩, ⟨0, 0, 1⟩}
  let S₂ : Submodule F (Heisenberg3 F) := Submodule.span F {⟨0, 1, 0⟩, ⟨0, 0, 1⟩}
  have hS₁_mem : ∀ x : Heisenberg3 F, x ∈ S₁ ↔ x.x2 = 0 := by
    intro x
    constructor
    · intro hx
      refine Submodule.span_induction (p := fun y _ ↦ y.x2 = 0) ?_ rfl
        (fun u v _ _ hu hv ↦ by simp [hu, hv])
        (fun c u _ hu ↦ by simp [hu]) hx
      rintro y (rfl | rfl) <;> rfl
    · intro hx2
      have hsum : x = x.x1 • (⟨1, 0, 0⟩ : Heisenberg3 F) + x.x3 • ⟨0, 0, 1⟩ := by
        ext <;> simp [hx2]
      rw [hsum]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))
  have hS₂_mem : ∀ x : Heisenberg3 F, x ∈ S₂ ↔ x.x1 = 0 := by
    intro x
    constructor
    · intro hx
      refine Submodule.span_induction (p := fun y _ ↦ y.x1 = 0) ?_ rfl
        (fun u v _ _ hu hv ↦ by simp [hu, hv])
        (fun c u _ hu ↦ by simp [hu]) hx
      rintro y (rfl | rfl) <;> rfl
    · intro hx1
      have hsum : x = x.x2 • (⟨0, 1, 0⟩ : Heisenberg3 F) + x.x3 • ⟨0, 0, 1⟩ := by
        ext <;> simp [hx1]
      rw [hsum]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))
  let J₁ : Ideal F (Heisenberg3 F) :=
    { toSubmodule := S₁
      lie_mem_left' := fun {a b} _ ↦ (hS₁_mem ⁅a, b⁆).mpr rfl
      lie_mem_right' := fun {a b} _ ↦ (hS₁_mem ⁅a, b⁆).mpr rfl }
  let J₂ : Ideal F (Heisenberg3 F) :=
    { toSubmodule := S₂
      lie_mem_left' := fun {a b} _ ↦ (hS₂_mem ⁅a, b⁆).mpr rfl
      lie_mem_right' := fun {a b} _ ↦ (hS₂_mem ⁅a, b⁆).mpr rfl }
  refine ⟨J₁, J₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have hmem : (⟨1, 0, 0⟩ : Heisenberg3 F) ∈ J₂ := heq ▸ (hS₁_mem _).mpr rfl
    have h0 := (hS₂_mem _).mp hmem
    exact one_ne_zero h0
  · rw [Ideal.isAbelian_iff]
    intro x hx y hy
    have hx2 := (hS₁_mem x).mp hx
    have hy2 := (hS₁_mem y).mp hy
    ext <;> simp [hx2, hy2]
  · rw [Ideal.isAbelian_iff]
    intro x hx y hy
    have hx1 := (hS₂_mem x).mp hx
    have hy1 := (hS₂_mem y).mp hy
    ext <;> simp [hx1, hy1]
  · let e : ↥J₁.toSubmodule ≃ₗ[F] (F × F) :=
      { toFun := fun x ↦ (x.1.x1, x.1.x3)
        invFun := fun p ↦ ⟨⟨p.1, 0, p.2⟩, (hS₁_mem _).mpr rfl⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (Heisenberg3.ext rfl ((hS₁_mem x).mp hx).symm rfl)
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]
  · let e : ↥J₂.toSubmodule ≃ₗ[F] (F × F) :=
      { toFun := fun x ↦ (x.1.x2, x.1.x3)
        invFun := fun p ↦ ⟨⟨0, p.1, p.2⟩, (hS₂_mem _).mpr rfl⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (Heisenberg3.ext ((hS₂_mem x).mp hx).symm rfl rfl)
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]

end Heisenberg3

/-- Non-Lie 4-dimensional `1`-filiform right Leibniz algebra over any field `F` (zero-parameter
specialization of the `[GO]` `1`-filiform family): basis `e₁, e₂, e₃, e₄` with `⁅e₂, e₁⁆ = e₃`,
`⁅e₃, e₁⁆ = e₄`, and all other basis brackets zero. Here `L^2 = span{e₃, e₄}` is `2`-dimensional
and abelian (`IsKAbelian F (FiliformMu1Zero F) 2`), yet the `3`-dimensional ideal
`span{e₂, e₃, e₄}` is also abelian (strictly larger than `L^2`), refuting the unrestricted
`p ≥ 1` uniqueness and maximality claims over every field. -/
@[ext]
structure FiliformMu1Zero (F : Type u) where
  /-- First basis coordinate (`e₁`). -/
  x1 : F
  /-- Second basis coordinate (`e₂`). -/
  x2 : F
  /-- Third basis coordinate (`e₃`). -/
  x3 : F
  /-- Fourth basis coordinate (`e₄`). -/
  x4 : F

namespace FiliformMu1Zero

variable {F : Type u} [Field F]

instance : Add (FiliformMu1Zero F) where
  add a b := ⟨a.x1 + b.x1, a.x2 + b.x2, a.x3 + b.x3, a.x4 + b.x4⟩
instance : Zero (FiliformMu1Zero F) where zero := ⟨0, 0, 0, 0⟩
instance : Neg (FiliformMu1Zero F) where neg a := ⟨-a.x1, -a.x2, -a.x3, -a.x4⟩
instance : Sub (FiliformMu1Zero F) where
  sub a b := ⟨a.x1 - b.x1, a.x2 - b.x2, a.x3 - b.x3, a.x4 - b.x4⟩
instance : SMul F (FiliformMu1Zero F) where
  smul c a := ⟨c * a.x1, c * a.x2, c * a.x3, c * a.x4⟩

@[simp] private lemma add_def (a b : FiliformMu1Zero F) :
    a + b = ⟨a.x1 + b.x1, a.x2 + b.x2, a.x3 + b.x3, a.x4 + b.x4⟩ := rfl
@[simp] private lemma zero_def : (0 : FiliformMu1Zero F) = ⟨0, 0, 0, 0⟩ := rfl
@[simp] private lemma neg_def (a : FiliformMu1Zero F) : -a = ⟨-a.x1, -a.x2, -a.x3, -a.x4⟩ := rfl
@[simp] private lemma sub_def (a b : FiliformMu1Zero F) :
    a - b = ⟨a.x1 - b.x1, a.x2 - b.x2, a.x3 - b.x3, a.x4 - b.x4⟩ := rfl
@[simp] private lemma smul_def (c : F) (a : FiliformMu1Zero F) :
    c • a = ⟨c * a.x1, c * a.x2, c * a.x3, c * a.x4⟩ := rfl

@[simp] theorem zero_x1 : (0 : FiliformMu1Zero F).x1 = 0 := rfl
@[simp] theorem zero_x2 : (0 : FiliformMu1Zero F).x2 = 0 := rfl
@[simp] theorem zero_x3 : (0 : FiliformMu1Zero F).x3 = 0 := rfl
@[simp] theorem zero_x4 : (0 : FiliformMu1Zero F).x4 = 0 := rfl
@[simp] theorem add_x1 (a b : FiliformMu1Zero F) : (a + b).x1 = a.x1 + b.x1 := rfl
@[simp] theorem add_x2 (a b : FiliformMu1Zero F) : (a + b).x2 = a.x2 + b.x2 := rfl
@[simp] theorem add_x3 (a b : FiliformMu1Zero F) : (a + b).x3 = a.x3 + b.x3 := rfl
@[simp] theorem add_x4 (a b : FiliformMu1Zero F) : (a + b).x4 = a.x4 + b.x4 := rfl
@[simp] theorem neg_x1 (a : FiliformMu1Zero F) : (-a).x1 = -a.x1 := rfl
@[simp] theorem neg_x2 (a : FiliformMu1Zero F) : (-a).x2 = -a.x2 := rfl
@[simp] theorem neg_x3 (a : FiliformMu1Zero F) : (-a).x3 = -a.x3 := rfl
@[simp] theorem neg_x4 (a : FiliformMu1Zero F) : (-a).x4 = -a.x4 := rfl
@[simp] theorem sub_x1 (a b : FiliformMu1Zero F) : (a - b).x1 = a.x1 - b.x1 := rfl
@[simp] theorem sub_x2 (a b : FiliformMu1Zero F) : (a - b).x2 = a.x2 - b.x2 := rfl
@[simp] theorem sub_x3 (a b : FiliformMu1Zero F) : (a - b).x3 = a.x3 - b.x3 := rfl
@[simp] theorem sub_x4 (a b : FiliformMu1Zero F) : (a - b).x4 = a.x4 - b.x4 := rfl
@[simp] theorem smul_x1 (c : F) (a : FiliformMu1Zero F) : (c • a).x1 = c * a.x1 := rfl
@[simp] theorem smul_x2 (c : F) (a : FiliformMu1Zero F) : (c • a).x2 = c * a.x2 := rfl
@[simp] theorem smul_x3 (c : F) (a : FiliformMu1Zero F) : (c • a).x3 = c * a.x3 := rfl
@[simp] theorem smul_x4 (c : F) (a : FiliformMu1Zero F) : (c • a).x4 = c * a.x4 := rfl

instance : AddCommGroup (FiliformMu1Zero F) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module F (FiliformMu1Zero F) where
  one_smul a := by ext <;> simp
  mul_smul c d a := by ext <;> simp [mul_assoc]
  smul_zero c := by ext <;> simp
  smul_add c a b := by ext <;> simp [mul_add]
  add_smul c d a := by ext <;> simp [add_mul]
  zero_smul a := by ext <;> simp

instance : Bracket (FiliformMu1Zero F) (FiliformMu1Zero F) where
  bracket a b := ⟨0, 0, a.x2 * b.x1, a.x3 * b.x1⟩

@[simp] private lemma bracket_def (a b : FiliformMu1Zero F) :
    ⁅a, b⁆ = ⟨0, 0, a.x2 * b.x1, a.x3 * b.x1⟩ := rfl

@[simp] theorem bracket_x1 (a b : FiliformMu1Zero F) : ⁅a, b⁆.x1 = 0 := rfl
@[simp] theorem bracket_x2 (a b : FiliformMu1Zero F) : ⁅a, b⁆.x2 = 0 := rfl
@[simp] theorem bracket_x3 (a b : FiliformMu1Zero F) : ⁅a, b⁆.x3 = a.x2 * b.x1 := rfl
@[simp] theorem bracket_x4 (a b : FiliformMu1Zero F) : ⁅a, b⁆.x4 = a.x3 * b.x1 := rfl

instance : RightLeibnizRing (FiliformMu1Zero F) where
  add_lie a b c := by ext <;> simp <;> ring
  lie_add a b c := by ext <;> simp <;> ring
  lie_leibniz a b c := by ext <;> simp; ring

instance : RightLeibnizAlgebra F (FiliformMu1Zero F) where
  smul_lie c a b := by ext <;> simp <;> ring
  lie_smul c a b := by ext <;> simp <;> ring

/-- Standard coordinate basis `(e₁, e₂, e₃, e₄)` of `FiliformMu1Zero F`. -/
noncomputable def basis : Module.Basis (Fin 4) F (FiliformMu1Zero F) :=
  Module.Basis.ofEquivFun
    { toFun := fun a ↦ ![a.x1, a.x2, a.x3, a.x4]
      invFun := fun f ↦ ⟨f 0, f 1, f 2, f 3⟩
      left_inv := fun _ ↦ by ext <;> rfl
      right_inv := fun f ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }

theorem finrank_eq : Module.finrank F (FiliformMu1Zero F) = 4 := by
  rw [Module.finrank_eq_card_basis basis, Fintype.card_fin]

theorem not_lie :
    ⁅(⟨1, 1, 0, 0⟩ : FiliformMu1Zero F), (⟨1, 1, 0, 0⟩ : FiliformMu1Zero F)⁆ ≠ 0 := by
  intro h0
  have := congrArg FiliformMu1Zero.x3 h0
  simp at this

theorem isFiliform : IsFiliform F (FiliformMu1Zero F) := by
  have hL2 : lowerPower F (FiliformMu1Zero F) 2 =
      Submodule.span F {(⟨0, 0, 1, 0⟩ : FiliformMu1Zero F), ⟨0, 0, 0, 1⟩} := by
    rw [lowerPower_two, RightLeibnizAlgebra.lowerCentralSeries_succ,
      RightLeibnizAlgebra.lowerCentralSeries_zero]
    refine le_antisymm ?_ ?_
    · rw [RightLeibnizAlgebra.bracketSubmodule_le_iff]
      intro a _ b _
      have heq : ⁅a, b⁆ = (a.x2 * b.x1) • (⟨0, 0, 1, 0⟩ : FiliformMu1Zero F) +
          (a.x3 * b.x1) • ⟨0, 0, 0, 1⟩ := by
        ext <;> simp
      rw [heq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))
    · rw [Submodule.span_le]
      rintro x (rfl | rfl)
      · have heq : (⟨0, 0, 1, 0⟩ : FiliformMu1Zero F) =
            ⁅(⟨0, 1, 0, 0⟩ : FiliformMu1Zero F), ⟨1, 0, 0, 0⟩⁆ := by
          ext <;> simp
        rw [heq]
        exact RightLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top Submodule.mem_top
      · have heq : (⟨0, 0, 0, 1⟩ : FiliformMu1Zero F) =
            ⁅(⟨0, 0, 1, 0⟩ : FiliformMu1Zero F), ⟨1, 0, 0, 0⟩⁆ := by
          ext <;> simp
        rw [heq]
        exact RightLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top Submodule.mem_top
  have hL3 : lowerPower F (FiliformMu1Zero F) 3 =
      Submodule.span F {(⟨0, 0, 0, 1⟩ : FiliformMu1Zero F)} := by
    rw [lowerPower_succ_of_one_le (by omega), hL2]
    refine le_antisymm ?_ ?_
    · rw [RightLeibnizAlgebra.bracketSubmodule_le_iff]
      intro a ha b _
      have ha12 : a.x1 = 0 ∧ a.x2 = 0 := by
        refine Submodule.span_induction (p := fun y _ ↦ y.x1 = 0 ∧ y.x2 = 0) ?_ ⟨rfl, rfl⟩
          (fun u v _ _ hu hv ↦ ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩)
          (fun c u _ hu ↦ ⟨by simp [hu.1], by simp [hu.2]⟩) ha
        rintro y (rfl | rfl) <;> exact ⟨rfl, rfl⟩
      have heq : ⁅a, b⁆ = (a.x3 * b.x1) • (⟨0, 0, 0, 1⟩ : FiliformMu1Zero F) := by
        ext <;> simp [ha12.2]
      rw [heq]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_singleton_le_iff_mem]
      have heq : (⟨0, 0, 0, 1⟩ : FiliformMu1Zero F) =
          ⁅(⟨0, 0, 1, 0⟩ : FiliformMu1Zero F), ⟨1, 0, 0, 0⟩⁆ := by
        ext <;> simp
      rw [heq]
      exact RightLeibnizAlgebra.lie_mem_bracketSubmodule
        (Submodule.subset_span (Or.inl rfl)) Submodule.mem_top
  have hL4 : lowerPower F (FiliformMu1Zero F) 4 = ⊥ := by
    rw [lowerPower_succ_of_one_le (by omega), hL3, eq_bot_iff,
      RightLeibnizAlgebra.bracketSubmodule_le_iff]
    intro a ha b _
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
    ext <;> simp
  refine ⟨Module.Finite.of_basis basis, ⟨3, ?_⟩, ?_, ?_⟩
  · change lowerPower F (FiliformMu1Zero F) 4 = ⊥; exact hL4
  · rw [finrank_eq]; omega
  · intro i hi2 hiub
    rw [finrank_eq] at hiub ⊢
    have hi234 : i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hi234 with rfl | rfl | rfl
    · rw [hL2]
      have hli : LinearIndependent F ![((⟨0, 0, 1, 0⟩ : FiliformMu1Zero F)), ⟨0, 0, 0, 1⟩] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc i
        have h1 : (c 0 • (⟨0, 0, 1, 0⟩ : FiliformMu1Zero F) + c 1 • ⟨0, 0, 0, 1⟩).x3 = 0 := by
          have hc' : ∑ j, c j • ![((⟨0, 0, 1, 0⟩ : FiliformMu1Zero F)), ⟨0, 0, 0, 1⟩] j =
              c 0 • (⟨0, 0, 1, 0⟩ : FiliformMu1Zero F) + c 1 • ⟨0, 0, 0, 1⟩ :=
            Fin.sum_univ_two _
          rw [← hc', hc]; rfl
        have h2 : (c 0 • (⟨0, 0, 1, 0⟩ : FiliformMu1Zero F) + c 1 • ⟨0, 0, 0, 1⟩).x4 = 0 := by
          have hc' : ∑ j, c j • ![((⟨0, 0, 1, 0⟩ : FiliformMu1Zero F)), ⟨0, 0, 0, 1⟩] j =
              c 0 • (⟨0, 0, 1, 0⟩ : FiliformMu1Zero F) + c 1 • ⟨0, 0, 0, 1⟩ :=
            Fin.sum_univ_two _
          rw [← hc', hc]; rfl
        simp only [add_def, smul_def, mul_one, mul_zero, add_zero, zero_add] at h1 h2
        fin_cases i
        · exact h1
        · exact h2
      have hsp : Submodule.span F
          (Set.range ![((⟨0, 0, 1, 0⟩ : FiliformMu1Zero F)), ⟨0, 0, 0, 1⟩]) =
          Submodule.span F {(⟨0, 0, 1, 0⟩ : FiliformMu1Zero F), ⟨0, 0, 0, 1⟩} := by
        congr 1; ext x
        simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (h | h)
          · exact Or.inl h.symm
          · exact Or.inr h.symm
        · rintro (h | h)
          · exact Or.inl h.symm
          · exact Or.inr h.symm
      rw [← hsp, finrank_span_eq_card hli, Fintype.card_fin]
    · rw [hL3, finrank_span_singleton (by
          intro h0; have := congrArg FiliformMu1Zero.x4 h0; simp at this)]
    · rw [hL4, finrank_bot]

theorem isKAbelian_two : IsKAbelian F (FiliformMu1Zero F) 2 := by
  refine ⟨by omega, ?_, fun j hj1 hjlt ↦ ?_⟩
  · rw [Ideal.isAbelian_iff]
    intro x _ y hy
    rw [← Ideal.mem_toSubmodule, lowerCentralSeriesIdeal_toSubmodule,
      RightLeibnizAlgebra.lowerCentralSeries_succ, RightLeibnizAlgebra.lowerCentralSeries_zero]
      at hy
    have hy1 : y.x1 = 0 := by
      refine Submodule.span_induction (p := fun z _ ↦ z.x1 = 0) ?_ rfl
        (fun u v _ _ hu hv ↦ by simp [hu, hv])
        (fun c u _ hu ↦ by simp [hu]) hy
      rintro _ ⟨a, _, b, _, rfl⟩; rfl
    ext <;> simp [hy1]
  · obtain rfl : j = 1 := by omega
    intro htop_ab
    exact not_lie ((Ideal.isAbelian_iff.mp htop_ab) _ trivial _ trivial)

theorem not_unique_L2_max_abelian_ideal :
    ∃ J : Ideal F (FiliformMu1Zero F),
      J.IsAbelian ∧ Module.finrank F ↥J.toSubmodule = 3 ∧
      J ≠ derivedIdeal F (FiliformMu1Zero F) := by
  let S : Submodule F (FiliformMu1Zero F) :=
    Submodule.span F {⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩}
  have hS_mem : ∀ x : FiliformMu1Zero F, x ∈ S ↔ x.x1 = 0 := by
    intro x
    constructor
    · intro hx
      refine Submodule.span_induction (p := fun y _ ↦ y.x1 = 0) ?_ rfl
        (fun u v _ _ hu hv ↦ by simp [hu, hv])
        (fun c u _ hu ↦ by simp [hu]) hx
      rintro y (rfl | rfl | rfl) <;> rfl
    · intro hx1
      have hsum : x = x.x2 • (⟨0, 1, 0, 0⟩ : FiliformMu1Zero F) +
          x.x3 • ⟨0, 0, 1, 0⟩ + x.x4 • ⟨0, 0, 0, 1⟩ := by
        ext <;> simp [hx1]
      rw [hsum]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inl rfl)))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inr rfl))))
  let J : Ideal F (FiliformMu1Zero F) :=
    { toSubmodule := S
      lie_mem_left' := fun {a b} _ ↦ (hS_mem ⁅a, b⁆).mpr rfl
      lie_mem_right' := fun {a b} _ ↦ (hS_mem ⁅a, b⁆).mpr rfl }
  refine ⟨J, ?_, ?_, ?_⟩
  · rw [Ideal.isAbelian_iff]
    intro x hx y hy
    have hy1 := (hS_mem y).mp hy
    ext <;> simp [hy1]
  · let e : ↥J.toSubmodule ≃ₗ[F] (F × F × F) :=
      { toFun := fun x ↦ (x.1.x2, x.1.x3, x.1.x4)
        invFun := fun p ↦ ⟨⟨0, p.1, p.2.1, p.2.2⟩, (hS_mem _).mpr rfl⟩
        left_inv := fun ⟨x, hx⟩ ↦
          Subtype.ext (FiliformMu1Zero.ext ((hS_mem x).mp hx).symm rfl rfl rfl)
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [e.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
  · intro heq
    have hmem : (⟨0, 1, 0, 0⟩ : FiliformMu1Zero F) ∈ derivedIdeal F (FiliformMu1Zero F) :=
      heq ▸ (hS_mem _).mpr rfl
    rw [← Ideal.mem_toSubmodule, derivedIdeal_toSubmodule,
      RightLeibnizAlgebra.lowerCentralSeries_succ, RightLeibnizAlgebra.lowerCentralSeries_zero]
      at hmem
    have hx2 : (⟨0, 1, 0, 0⟩ : FiliformMu1Zero F).x2 = 0 := by
      refine Submodule.span_induction (p := fun y _ ↦ y.x2 = 0) ?_ rfl
        (fun u v _ _ hu hv ↦ by simp [hu, hv])
        (fun c u _ hu ↦ by simp [hu]) hmem
      rintro _ ⟨a, _, b, _, rfl⟩; rfl
    exact one_ne_zero hx2

end FiliformMu1Zero

end LowDimChecks

end Papers.arxiv_2105_06797
