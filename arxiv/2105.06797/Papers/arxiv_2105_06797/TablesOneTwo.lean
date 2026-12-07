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

public import Papers.arxiv_2105_06797.TableAlgebra
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5 Classification Tables 1 and 2 (`5`-Dimensional Solvable, `4`-Dim Nilradical)

This module formalizes all 18 entries of Tables 1 and 2 (`main.tex`, Section 5, lines 434--566)
of Ceballos and Towers (`arXiv:2105.06797v1`) under standard Lean axioms:

- **Table 1** (`L_1^\alpha` through `L_9^\alpha`, lines 434--501):
  - Valid solvable algebras: `Table1L1` (`α = β = 2` for `(2 : F) ≠ 0` and `i^2 = -1`),
    `Table1L4`, `Table1L5`, `Table1L6`, `Table1L7`, `Table1L9` (`α = β = 3` over any field).
  - Printed non-Leibniz entries: `table1L2_not_rightLeibniz` (fails right Leibniz on
    `(e₅, e₂, e₅)`), plus `table1L3_not_rightLeibniz` and `table1L8_not_rightLeibniz` already
    proved in `Papers.arxiv_2105_06797.Tables`.
- **Table 2** (`L_{10}^\alpha` through `L_{18}^\alpha`, lines 506--566):
  - `Table2L10`, `Table2L11`, `Table2L12`, `Table2L13`, `Table2L14`, `Table2L15`
    (`α = β = 3` over any field).
  - `Table2L16`, `Table2L17`, `Table2L18` (`α = β = 2` over any field).
-/

public section

namespace Papers.arxiv_2105_06797

universe u

section Table1

/-! ### Table 1 (`L₁`--`L₉`) -/

/-- Bilinear bracket specification for Table 1 `L₁^α` (`main.tex:441-446`). -/
@[expose] def table1L1Mul {F : Type u} [Field F] (α : F) (a b : Fin 5 → F) : Fin 5 → F :=
  ![a 0 * b 4 - a 4 * b 0 + α * (a 1 * b 4 - a 4 * b 1),
    -α * (a 0 * b 4 - a 4 * b 0) + (a 1 * b 4 - a 4 * b 1),
    a 2 * b 4 - a 4 * b 2,
    a 0 * b 0 + α * (a 0 * b 1 - a 1 * b 0) + a 1 * b 1 + a 2 * b 2 + 2 * (a 3 * b 4),
    0]

/-- `BracketSpec` for Table 1 `L₁^α`. -/
@[expose] def table1L1Spec (F : Type u) [Field F] (α : F) : BracketSpec F 5 where
  mul := table1L1Mul α
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table1L1Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table1L1Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table1L1Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table1L1Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table1L1Mul] <;> ring

/-- Table 1 `L₁^α`: `5`-dimensional solvable right Leibniz algebra (`main.tex:441-446`). -/
abbrev Table1L1 (F : Type u) [Field F] (α : F) := SpecAlgebra (table1L1Spec F α)

namespace Table1L1

variable {F : Type u} [Field F] {α : F}

theorem finrank_eq : Module.finrank F (Table1L1 F α) = 5 := SpecAlgebra.finrank_eq

theorem isSolvable : IsSolvable F (Table1L1 F α) := by
  refine SpecAlgebra.isSolvable_of_coord_support _ (fun i ↦ i = 4) (fun i ↦ i ≠ 3) ?_ ?_ ?_
  · intro a b i hi; subst hi; rfl
  · intro a b ha hb i hi; fin_cases i
    all_goals first | exact absurd rfl hi | simp [table1L1Spec, table1L1Mul, ha 4 rfl, hb 4 rfl]
  · intro a b ha hb; ext i; fin_cases i <;>
      simp [table1L1Spec, table1L1Mul, ha 0 (by decide), ha 1 (by decide), ha 2 (by decide),
        ha 4 (by decide), hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 4 (by decide)]

private theorem two_le_beta {i : F} (hi : i ^ 2 = -1) :
    2 ≤ beta F (Table1L1 F α) := by
  let g : (Fin 5 → F) →ₗ[F] (Fin 3 → F) :=
    { toFun := fun x ↦ ![x 1 - i * x 0, x 2, x 4]
      map_add' := fun x y ↦ by ext k; fin_cases k <;> simp; ring
      map_smul' := fun c x ↦ by ext k; fin_cases k <;> simp; ring }
  refine SpecAlgebra.sub_le_beta_of_surj_ker_ideal _ g ?_ ?_ ?_ ?_
  · intro y; refine ⟨![0, y 0, y 1, 0, y 2], ?_⟩; ext k; fin_cases k <;> simp [g]
  · intro a b ha
    have h1 : a 1 = i * a 0 := sub_eq_zero.mp (congrFun ha 0)
    have h2 : a 2 = 0 := congrFun ha 1
    have h4 : a 4 = 0 := congrFun ha 2
    ext k; fin_cases k
    · simp only [g, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
        Fin.zero_eta, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply,
        table1L1Spec, table1L1Mul, h1, h2, h4]
      linear_combination -(a 0 * b 4 * α) * hi
    · simp [g, table1L1Spec, table1L1Mul, h2, h4]
    · rfl
  · intro a b hb
    have h1 : b 1 = i * b 0 := sub_eq_zero.mp (congrFun hb 0)
    have h2 : b 2 = 0 := congrFun hb 1
    have h4 : b 4 = 0 := congrFun hb 2
    ext k; fin_cases k
    · simp only [g, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
        Fin.zero_eta, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply,
        table1L1Spec, table1L1Mul, h1, h2, h4]
      linear_combination (a 4 * b 0 * α) * hi
    · simp [g, table1L1Spec, table1L1Mul, h2, h4]
    · rfl
  · intro a b ha hb
    have ha1 : a 1 = i * a 0 := sub_eq_zero.mp (congrFun ha 0)
    have ha2 : a 2 = 0 := congrFun ha 1
    have ha4 : a 4 = 0 := congrFun ha 2
    have hb1 : b 1 = i * b 0 := sub_eq_zero.mp (congrFun hb 0)
    have hb2 : b 2 = 0 := congrFun hb 1
    have hb4 : b 4 = 0 := congrFun hb 2
    ext k; fin_cases k <;>
      simp [table1L1Spec, table1L1Mul, ha1, ha2, ha4, hb1, hb2, hb4];
      ring_nf; simp [hi]

private theorem alpha_le_two (h2 : (2 : F) ≠ 0) :
    alpha F (Table1L1 F α) ≤ 2 := by
  have : FiniteDimensional F (Table1L1 F α) := SpecAlgebra.finiteDimensional
  rw [alpha_le_iff]
  intro A hA
  by_cases h4 : ∃ u ∈ A, u.vec 4 ≠ 0
  · obtain ⟨u, huA, hu4⟩ := h4
    let f : ↥A.toSubmodule →ₗ[F] (F × F) :=
      { toFun := fun x ↦ (x.1.vec 1, x.1.vec 4)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro x hx0
      have hx1 : x.1.vec 1 = 0 := (Prod.mk.inj hx0).1
      have hx4 : x.1.vec 4 = 0 := (Prod.mk.inj hx0).2
      have hxu := Subalgebra.isAbelian_iff.mp hA x.1 x.2 u huA
      have hx00 : x.1.vec 0 = 0 := by
        have hc := congrArg (fun z : Table1L1 F α ↦ z.vec 0) hxu
        simp only [SpecAlgebra.bracket_vec, table1L1Spec, table1L1Mul, hx1, hx4,
          SpecAlgebra.zero_vec, Pi.zero_apply, sub_zero, zero_mul, mul_zero, add_zero] at hc
        exact (mul_eq_zero.mp hc).resolve_right hu4
      have hx20 : x.1.vec 2 = 0 := by
        have hc := congrArg (fun z : Table1L1 F α ↦ z.vec 2) hxu
        simp only [SpecAlgebra.bracket_vec, table1L1Spec, table1L1Mul, hx4, SpecAlgebra.zero_vec,
          Pi.zero_apply, zero_mul, sub_zero] at hc
        exact (mul_eq_zero.mp hc).resolve_right hu4
      have hx30 : x.1.vec 3 = 0 := by
        have hc := congrArg (fun z : Table1L1 F α ↦ z.vec 3) hxu
        simp only [SpecAlgebra.bracket_vec, table1L1Spec, table1L1Mul, hx00, hx1, hx20,
          SpecAlgebra.zero_vec, Pi.zero_apply, zero_mul, mul_zero, sub_zero, add_zero,
          zero_add] at hc
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left h2)).resolve_right hu4
      apply Subtype.ext; ext i; fin_cases i <;> simp [hx00, hx1, hx20, hx30, hx4]
    calc Module.finrank F ↥A.toSubmodule
        ≤ Module.finrank F (F × F) := LinearMap.finrank_le_finrank_of_injective hinj
      _ = 2 := by rw [Module.finrank_prod, Module.finrank_self]
  · push Not at h4
    let π : ↥A.toSubmodule →ₗ[F] (F × F) :=
      { toFun := fun x ↦ (x.1.vec 0, x.1.vec 1)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hrn := LinearMap.finrank_range_add_finrank_ker π
    have hker : Module.finrank F ↥(LinearMap.ker π) ≤ 1 := by
      let f : ↥(LinearMap.ker π) →ₗ[F] F :=
        { toFun := fun x ↦ x.1.1.vec 3
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hinj : Function.Injective f := by
        rw [injective_iff_map_eq_zero]
        intro x hx3
        have hx3' : x.1.1.vec 3 = 0 := hx3
        have hx01 : (x.1.1.vec 0, x.1.1.vec 1) = (0, 0) := x.2
        have hx0 : x.1.1.vec 0 = 0 := (Prod.mk.inj hx01).1
        have hx1 : x.1.1.vec 1 = 0 := (Prod.mk.inj hx01).2
        have hx4 : x.1.1.vec 4 = 0 := h4 x.1.1 x.1.2
        have hxx := congrArg (fun z : Table1L1 F α ↦ z.vec 3)
          (Subalgebra.isAbelian_iff.mp hA x.1.1 x.1.2 x.1.1 x.1.2)
        simp only [SpecAlgebra.bracket_vec, table1L1Spec, table1L1Mul, hx0, hx1, hx4,
          SpecAlgebra.zero_vec, Pi.zero_apply, zero_mul, mul_zero, sub_self, add_zero,
          zero_add] at hxx
        have hx2 : x.1.1.vec 2 = 0 := mul_self_eq_zero.mp hxx
        apply Subtype.ext; apply Subtype.ext; ext i
        fin_cases i <;> simp [hx0, hx1, hx2, hx3', hx4]
      exact (LinearMap.finrank_le_finrank_of_injective hinj).trans (by simp)
    have hrange : Module.finrank F ↥(LinearMap.range π) ≤ 1 := by
      by_contra hgt
      have htop : LinearMap.range π = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          have hle := Submodule.finrank_le (LinearMap.range π)
          rw [Module.finrank_prod, Module.finrank_self] at hle ⊢; omega)
      obtain ⟨x, hx⟩ := (htop ▸ Submodule.mem_top : (1, (0 : F)) ∈ LinearMap.range π)
      obtain ⟨y, hy⟩ := (htop ▸ Submodule.mem_top : ((0 : F), 1) ∈ LinearMap.range π)
      obtain ⟨hx0, hx1⟩ := Prod.mk.inj hx
      obtain ⟨hy0, hy1⟩ := Prod.mk.inj hy
      have hxx := congrArg (fun z : Table1L1 F α ↦ z.vec 3)
        (Subalgebra.isAbelian_iff.mp hA x.1 x.2 x.1 x.2)
      have hyy := congrArg (fun z : Table1L1 F α ↦ z.vec 3)
        (Subalgebra.isAbelian_iff.mp hA y.1 y.2 y.1 y.2)
      have hxy := congrArg (fun z : Table1L1 F α ↦ z.vec 3)
        (Subalgebra.isAbelian_iff.mp hA x.1 x.2 y.1 y.2)
      have hyx := congrArg (fun z : Table1L1 F α ↦ z.vec 3)
        (Subalgebra.isAbelian_iff.mp hA y.1 y.2 x.1 x.2)
      simp only [SpecAlgebra.bracket_vec, table1L1Spec, table1L1Mul, hx0, hx1, hy0, hy1,
        h4 x.1 x.2, h4 y.1 y.2, SpecAlgebra.zero_vec, Pi.zero_apply,
        Matrix.cons_val] at hxx hyy hxy hyx
      have hx2sq : x.1.vec 2 ^ 2 = -1 := by linear_combination hxx
      have hy2sq : y.1.vec 2 ^ 2 = -1 := by linear_combination hyy
      have h2prod : 2 * (x.1.vec 2 * y.1.vec 2) = 0 := by linear_combination hxy + hyx
      have hprod : x.1.vec 2 * y.1.vec 2 = 0 := (mul_eq_zero.mp h2prod).resolve_left h2
      have h10 : (1 : F) = 0 := by
        calc (1 : F) = (-1 : F) * (-1) := by ring
          _ = x.1.vec 2 ^ 2 * y.1.vec 2 ^ 2 := by rw [hx2sq, hy2sq]
          _ = (x.1.vec 2 * y.1.vec 2) ^ 2 := by ring
          _ = 0 := by rw [hprod]; ring
      exact one_ne_zero h10
    omega

theorem alpha_eq (h2 : (2 : F) ≠ 0) {i : F} (hi : i ^ 2 = -1) :
    alpha F (Table1L1 F α) = 2 :=
  SpecAlgebra.alpha_eq_of_bounds (alpha_le_two h2) (two_le_beta hi)

theorem beta_eq (h2 : (2 : F) ≠ 0) {i : F} (hi : i ^ 2 = -1) :
    beta F (Table1L1 F α) = 2 :=
  SpecAlgebra.beta_eq_of_bounds (alpha_le_two h2) (two_le_beta hi)

end Table1L1

/-- Printed bracket of Table 1 `L₂` (`main.tex:448-453`) fails the right Leibniz identity on
`(e₅, e₂, e₅)` over every field `F` and every `i : F` (`diff = e₄ ≠ 0`). -/
theorem table1L2_not_rightLeibniz (F : Type u) [Field F] (i : F) :
    let bracket : (Fin 5 → F) → (Fin 5 → F) → (Fin 5 → F) := fun a b ↦
      ![a 0 * b 4 - a 4 * b 0 + i * (a 1 * b 4 - a 4 * b 1),
        -i * (a 0 * b 4 - a 4 * b 0) + (a 1 * b 4 - a 4 * b 1),
        a 2 * b 4 - a 4 * b 2,
        a 0 * b 0 + i * (a 0 * b 1 - a 1 * b 0) + a 1 * b 1 + a 2 * b 2 +
          2 * (a 3 * b 4) + a 4 * b 1,
        0]
    let e₂ : Fin 5 → F := ![0, 1, 0, 0, 0]
    let e₅ : Fin 5 → F := ![0, 0, 0, 0, 1]
    bracket (bracket e₅ e₂) e₅ ≠ bracket (bracket e₅ e₅) e₂ + bracket e₅ (bracket e₂ e₅) := by
  intro bracket e₂ e₅ heq
  have h3 := congrFun heq 3
  simp [bracket, e₂, e₅] at h3
  ring_nf at h3
  exact one_ne_zero (by linear_combination h3 : (1 : F) = 0)

/-- Bilinear bracket specification for Table 1 `L₄^α` (`main.tex:462-467`). -/
@[expose] def table1L4Mul {F : Type u} [Field F] (α : F) (a b : Fin 5 → F) : Fin 5 → F :=
  ![a 0 * b 4 - a 4 * b 0,
    α * (a 1 * b 4 - a 4 * b 1),
    a 0 * b 1 + (1 + α) * (a 2 * b 4) - a 4 * b 2 + a 4 * b 3,
    a 1 * b 0 + α * (a 4 * b 2) + (1 + α) * (a 3 * b 4) - α * (a 4 * b 3),
    0]

/-- `BracketSpec` for Table 1 `L₄^α`. -/
@[expose] def table1L4Spec (F : Type u) [Field F] (α : F) : BracketSpec F 5 where
  mul := table1L4Mul α
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table1L4Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table1L4Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table1L4Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table1L4Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table1L4Mul] <;> ring

/-- Table 1 `L₄^α`: `5`-dimensional solvable right Leibniz algebra (`main.tex:462-467`). -/
abbrev Table1L4 (F : Type u) [Field F] (α : F) := SpecAlgebra (table1L4Spec F α)

namespace Table1L4

variable {F : Type u} [Field F] {α : F}

theorem finrank_eq : Module.finrank F (Table1L4 F α) = 5 := SpecAlgebra.finrank_eq

theorem isSolvable : IsSolvable F (Table1L4 F α) := by
  refine SpecAlgebra.isSolvable_of_coord_support _ (fun i ↦ i = 4) (fun i ↦ i = 0 ∨ i = 1 ∨ i = 4)
    (fun _ _ _ hi ↦ by subst hi; rfl) ?_ ?_
  · intro a b ha hb i hi
    rcases hi with rfl | rfl | rfl <;> simp [table1L4Spec, table1L4Mul, ha 4 rfl, hb 4 rfl]
  · intro a b ha hb; ext i; fin_cases i <;>
      simp [table1L4Spec, table1L4Mul, ha 0 (Or.inl rfl), ha 1 (Or.inr (Or.inl rfl)),
        ha 4 (Or.inr (Or.inr rfl)), hb 0 (Or.inl rfl), hb 1 (Or.inr (Or.inl rfl)),
        hb 4 (Or.inr (Or.inr rfl))]

private lemma three_le_beta : 3 ≤ beta F (Table1L4 F α) := by
  refine le_trans (by decide) (SpecAlgebra.card_le_beta_of_coord_ideal _
    (fun i : Fin 5 ↦ i = 1 ∨ i = 4) ?_ ?_ ?_)
  · intro a b ha i hi
    rcases hi with rfl | rfl <;> simp [table1L4Spec, table1L4Mul, ha 1 (Or.inl rfl),
        ha 4 (Or.inr rfl)]
  · intro a b hb i hi
    rcases hi with rfl | rfl <;> simp [table1L4Spec, table1L4Mul, hb 1 (Or.inl rfl),
        hb 4 (Or.inr rfl)]
  · intro a b ha hb; ext i; fin_cases i <;>
      simp [table1L4Spec, table1L4Mul, ha 1 (Or.inl rfl), ha 4 (Or.inr rfl),
        hb 1 (Or.inl rfl), hb 4 (Or.inr rfl)]

private lemma alpha_le_three : alpha F (Table1L4 F α) ≤ 3 := by
  refine SpecAlgebra.alpha_le_three_of_proj5 _
    ⟨![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], rfl, rfl, fun h ↦
      one_ne_zero (α := F) (by simpa [table1L4Spec, table1L4Mul] using congrFun h 2)⟩ ?_
  intro u hu4 _
  by_cases hα : α = 0
  · refine ⟨0, 2, by decide, fun v hv4 hvu _ _ ↦ ?_⟩
    have h0 : v 0 = 0 := by simpa [table1L4Spec, table1L4Mul, hu4, hv4] using congrFun hvu 0
    have h2 : v 2 = 0 := by
      simpa [table1L4Spec, table1L4Mul, hu4, hv4, h0, hα] using congrFun hvu 2
    exact ⟨h0, h2⟩
  · refine ⟨0, 1, by decide, fun v hv4 hvu _ _ ↦ ?_⟩
    have h0 : v 0 = 0 := by simpa [table1L4Spec, table1L4Mul, hu4, hv4] using congrFun hvu 0
    have h1' : α * v 1 = 0 := by simpa [table1L4Spec, table1L4Mul, hu4, hv4] using congrFun hvu 1
    exact ⟨h0, (mul_eq_zero.mp h1').resolve_left hα⟩

theorem alpha_eq : alpha F (Table1L4 F α) = 3 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_three three_le_beta

theorem beta_eq : beta F (Table1L4 F α) = 3 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_three three_le_beta

end Table1L4

/-- Bilinear bracket specification for Table 1 `L₅` (`main.tex:469-473`). -/
@[expose] def table1L5Mul (F : Type u) [Field F] (a b : Fin 5 → F) : Fin 5 → F :=
  ![a 0 * b 4 - a 4 * b 0,
    0,
    a 0 * b 1 + a 0 * b 4 + a 2 * b 4 - a 4 * b 2 + a 4 * b 3,
    a 1 * b 0 + a 4 * b 0 + a 3 * b 4,
    0]

/-- `BracketSpec` for Table 1 `L₅`. -/
@[expose] def table1L5Spec (F : Type u) [Field F] : BracketSpec F 5 where
  mul := table1L5Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table1L5Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table1L5Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table1L5Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table1L5Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table1L5Mul] <;> ring

/-- Table 1 `L₅`: `5`-dimensional solvable right Leibniz algebra (`main.tex:469-473`). -/
abbrev Table1L5 (F : Type u) [Field F] := SpecAlgebra (table1L5Spec F)

namespace Table1L5

variable {F : Type u} [Field F]

theorem finrank_eq : Module.finrank F (Table1L5 F) = 5 := SpecAlgebra.finrank_eq

theorem isSolvable : IsSolvable F (Table1L5 F) := by
  refine SpecAlgebra.isSolvable_of_coord_support _ (fun i ↦ i = 4) (fun i ↦ i = 0 ∨ i = 1 ∨ i = 4)
    (fun _ _ _ hi ↦ by subst hi; rfl) ?_ ?_
  · intro a b ha hb i hi
    rcases hi with rfl | rfl | rfl <;> simp [table1L5Spec, table1L5Mul, ha 4 rfl, hb 4 rfl]
  · intro a b ha hb; ext i; fin_cases i <;>
      simp [table1L5Spec, table1L5Mul, ha 0 (Or.inl rfl), ha 1 (Or.inr (Or.inl rfl)),
        ha 4 (Or.inr (Or.inr rfl)), hb 0 (Or.inl rfl), hb 1 (Or.inr (Or.inl rfl)),
        hb 4 (Or.inr (Or.inr rfl))]

private lemma three_le_beta : 3 ≤ beta F (Table1L5 F) := by
  refine le_trans (by decide) (SpecAlgebra.card_le_beta_of_coord_ideal _
    (fun i : Fin 5 ↦ i = 0 ∨ i = 4) ?_ ?_ ?_)
  · intro a b ha i hi
    rcases hi with rfl | rfl <;> simp [table1L5Spec, table1L5Mul, ha 0 (Or.inl rfl),
        ha 4 (Or.inr rfl)]
  · intro a b hb i hi
    rcases hi with rfl | rfl <;> simp [table1L5Spec, table1L5Mul, hb 0 (Or.inl rfl),
        hb 4 (Or.inr rfl)]
  · intro a b ha hb; ext i; fin_cases i <;>
      simp [table1L5Spec, table1L5Mul, ha 0 (Or.inl rfl), ha 4 (Or.inr rfl),
        hb 0 (Or.inl rfl), hb 4 (Or.inr rfl)]

private lemma alpha_le_three : alpha F (Table1L5 F) ≤ 3 := by
  refine SpecAlgebra.alpha_le_three_of_proj5 _
    ⟨![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], rfl, rfl, fun h ↦
      one_ne_zero (α := F) (by simpa [table1L5Spec, table1L5Mul] using congrFun h 2)⟩ ?_
  intro u hu4 _
  refine ⟨0, 2, by decide, fun v hv4 hvu _ _ ↦ ?_⟩
  have h0 : v 0 = 0 := by simpa [table1L5Spec, table1L5Mul, hu4, hv4] using congrFun hvu 0
  have h2 : v 2 = 0 := by simpa [table1L5Spec, table1L5Mul, hu4, hv4, h0] using congrFun hvu 2
  exact ⟨h0, h2⟩

theorem alpha_eq : alpha F (Table1L5 F) = 3 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_three three_le_beta

theorem beta_eq : beta F (Table1L5 F) = 3 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_three three_le_beta

end Table1L5

/-- Bilinear bracket specification for Table 1 `L₆` (`main.tex:475-479`). -/
@[expose] def table1L6Mul (F : Type u) [Field F] (a b : Fin 5 → F) : Fin 5 → F :=
  ![a 0 * b 4 - a 4 * b 0,
    a 0 * b 4 - a 4 * b 0 + a 1 * b 4 - a 4 * b 1,
    a 0 * b 1 - a 1 * b 0 + 2 * (a 2 * b 4) - 2 * (a 4 * b 2),
    a 0 * b 0 + 2 * (a 3 * b 4),
    0]

/-- `BracketSpec` for Table 1 `L₆`. -/
@[expose] def table1L6Spec (F : Type u) [Field F] : BracketSpec F 5 where
  mul := table1L6Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table1L6Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table1L6Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table1L6Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table1L6Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table1L6Mul] <;> ring

/-- Table 1 `L₆`: `5`-dimensional solvable right Leibniz algebra (`main.tex:475-479`). -/
abbrev Table1L6 (F : Type u) [Field F] := SpecAlgebra (table1L6Spec F)

namespace Table1L6

variable {F : Type u} [Field F]

theorem finrank_eq : Module.finrank F (Table1L6 F) = 5 := SpecAlgebra.finrank_eq

theorem isSolvable : IsSolvable F (Table1L6 F) := by
  refine SpecAlgebra.isSolvable_of_coord_support _ (fun i ↦ i = 4) (fun i ↦ i = 0 ∨ i = 1 ∨ i = 4)
    (fun _ _ _ hi ↦ by subst hi; rfl) ?_ ?_
  · intro a b ha hb i hi
    rcases hi with rfl | rfl | rfl <;> simp [table1L6Spec, table1L6Mul, ha 4 rfl, hb 4 rfl]
  · intro a b ha hb; ext i; fin_cases i <;>
      simp [table1L6Spec, table1L6Mul, ha 0 (Or.inl rfl), ha 1 (Or.inr (Or.inl rfl)),
        ha 4 (Or.inr (Or.inr rfl)), hb 0 (Or.inl rfl), hb 1 (Or.inr (Or.inl rfl)),
        hb 4 (Or.inr (Or.inr rfl))]

private lemma three_le_beta : 3 ≤ beta F (Table1L6 F) := by
  refine le_trans (by decide) (SpecAlgebra.card_le_beta_of_coord_ideal _
    (fun i : Fin 5 ↦ i = 0 ∨ i = 4) ?_ ?_ ?_)
  · intro a b ha i hi
    rcases hi with rfl | rfl <;> simp [table1L6Spec, table1L6Mul, ha 0 (Or.inl rfl),
        ha 4 (Or.inr rfl)]
  · intro a b hb i hi
    rcases hi with rfl | rfl <;> simp [table1L6Spec, table1L6Mul, hb 0 (Or.inl rfl),
        hb 4 (Or.inr rfl)]
  · intro a b ha hb; ext i; fin_cases i <;>
      simp [table1L6Spec, table1L6Mul, ha 0 (Or.inl rfl), ha 4 (Or.inr rfl),
        hb 0 (Or.inl rfl), hb 4 (Or.inr rfl)]

private lemma alpha_le_three : alpha F (Table1L6 F) ≤ 3 := by
  refine SpecAlgebra.alpha_le_three_of_proj5 _
    ⟨![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], rfl, rfl, fun h ↦
      one_ne_zero (α := F) (by simpa [table1L6Spec, table1L6Mul] using congrFun h 2)⟩ ?_
  intro u hu4 _
  refine ⟨0, 1, by decide, fun v hv4 hvu _ _ ↦ ?_⟩
  have h0 : v 0 = 0 := by simpa [table1L6Spec, table1L6Mul, hu4, hv4] using congrFun hvu 0
  have h1 : v 1 = 0 := by simpa [table1L6Spec, table1L6Mul, hu4, hv4, h0] using congrFun hvu 1
  exact ⟨h0, h1⟩

theorem alpha_eq : alpha F (Table1L6 F) = 3 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_three three_le_beta

theorem beta_eq : beta F (Table1L6 F) = 3 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_three three_le_beta

end Table1L6

/-- Bilinear bracket specification for Table 1 `L₇^α` (`main.tex:481-485`). -/
@[expose] def table1L7Mul {F : Type u} [Field F] (α : F) (a b : Fin 5 → F) : Fin 5 → F :=
  ![a 0 * b 4 - a 4 * b 0,
    α * (a 1 * b 4 - a 4 * b 1),
    a 0 * b 1 - a 1 * b 0 + (1 + α) * (a 2 * b 4 - a 4 * b 2),
    a 0 * b 0 + 2 * (a 3 * b 4),
    0]

/-- `BracketSpec` for Table 1 `L₇^α`. -/
@[expose] def table1L7Spec (F : Type u) [Field F] (α : F) : BracketSpec F 5 where
  mul := table1L7Mul α
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table1L7Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table1L7Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table1L7Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table1L7Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table1L7Mul] <;> ring

/-- Table 1 `L₇^α`: `5`-dimensional solvable right Leibniz algebra (`main.tex:481-485`). -/
abbrev Table1L7 (F : Type u) [Field F] (α : F) := SpecAlgebra (table1L7Spec F α)

namespace Table1L7

variable {F : Type u} [Field F] {α : F}

theorem finrank_eq : Module.finrank F (Table1L7 F α) = 5 := SpecAlgebra.finrank_eq

theorem isSolvable : IsSolvable F (Table1L7 F α) := by
  refine SpecAlgebra.isSolvable_of_coord_support _ (fun i ↦ i = 4) (fun i ↦ i = 0 ∨ i = 1 ∨ i = 4)
    (fun _ _ _ hi ↦ by subst hi; rfl) ?_ ?_
  · intro a b ha hb i hi
    rcases hi with rfl | rfl | rfl <;> simp [table1L7Spec, table1L7Mul, ha 4 rfl, hb 4 rfl]
  · intro a b ha hb; ext i; fin_cases i <;>
      simp [table1L7Spec, table1L7Mul, ha 0 (Or.inl rfl), ha 1 (Or.inr (Or.inl rfl)),
        ha 4 (Or.inr (Or.inr rfl)), hb 0 (Or.inl rfl), hb 1 (Or.inr (Or.inl rfl)),
        hb 4 (Or.inr (Or.inr rfl))]

private lemma three_le_beta : 3 ≤ beta F (Table1L7 F α) := by
  refine le_trans (by decide) (SpecAlgebra.card_le_beta_of_coord_ideal _
    (fun i : Fin 5 ↦ i = 0 ∨ i = 4) ?_ ?_ ?_)
  · intro a b ha i hi
    rcases hi with rfl | rfl <;> simp [table1L7Spec, table1L7Mul, ha 0 (Or.inl rfl),
        ha 4 (Or.inr rfl)]
  · intro a b hb i hi
    rcases hi with rfl | rfl <;> simp [table1L7Spec, table1L7Mul, hb 0 (Or.inl rfl),
        hb 4 (Or.inr rfl)]
  · intro a b ha hb; ext i; fin_cases i <;>
      simp [table1L7Spec, table1L7Mul, ha 0 (Or.inl rfl), ha 4 (Or.inr rfl),
        hb 0 (Or.inl rfl), hb 4 (Or.inr rfl)]

private lemma alpha_le_three : alpha F (Table1L7 F α) ≤ 3 := by
  refine SpecAlgebra.alpha_le_three_of_proj5 _
    ⟨![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], rfl, rfl, fun h ↦
      one_ne_zero (α := F) (by simpa [table1L7Spec, table1L7Mul] using congrFun h 2)⟩ ?_
  intro u hu4 huu
  by_cases hα : α = 0
  · by_cases h2 : (2 : F) = 0
    · refine ⟨0, 2, by decide, fun v hv4 hvu _ _ ↦ ?_⟩
      have h0 : v 0 = 0 := by simpa [table1L7Spec, table1L7Mul, hu4, hv4] using congrFun hvu 0
      have hu0 : u 0 = 0 := by
        have h3 := congrFun huu 3
        simp only [table1L7Spec, table1L7Mul, hu4, mul_one, Pi.zero_apply] at h3
        rw [h2, zero_mul, add_zero] at h3
        exact mul_self_eq_zero.mp h3
      have h2v : v 2 = 0 := by
        simpa [table1L7Spec, table1L7Mul, hu4, hv4, h0, hu0, hα] using congrFun hvu 2
      exact ⟨h0, h2v⟩
    · refine ⟨0, 3, by decide, fun v hv4 hvu _ _ ↦ ?_⟩
      have h0 : v 0 = 0 := by simpa [table1L7Spec, table1L7Mul, hu4, hv4] using congrFun hvu 0
      have h3 : 2 * v 3 = 0 := by
        simpa [table1L7Spec, table1L7Mul, hu4, hv4, h0] using congrFun hvu 3
      exact ⟨h0, (mul_eq_zero.mp h3).resolve_left h2⟩
  · refine ⟨0, 1, by decide, fun v hv4 hvu _ _ ↦ ?_⟩
    have h0 : v 0 = 0 := by simpa [table1L7Spec, table1L7Mul, hu4, hv4] using congrFun hvu 0
    have h1' : α * v 1 = 0 := by simpa [table1L7Spec, table1L7Mul, hu4, hv4] using congrFun hvu 1
    exact ⟨h0, (mul_eq_zero.mp h1').resolve_left hα⟩

theorem alpha_eq : alpha F (Table1L7 F α) = 3 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_three three_le_beta

theorem beta_eq : beta F (Table1L7 F α) = 3 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_three three_le_beta

end Table1L7

/-- Bilinear bracket specification for Table 1 `L₉^α` (`main.tex:493-497`). -/
@[expose] def table1L9Mul {F : Type u} [Field F] (α : F) (a b : Fin 5 → F) : Fin 5 → F :=
  ![0,
    a 1 * b 4 - a 4 * b 1,
    a 0 * b 1 - a 1 * b 0 + a 2 * b 4 - a 4 * b 2,
    a 0 * b 0 + α * (a 4 * b 0),
    0]

/-- `BracketSpec` for Table 1 `L₉^α`. -/
@[expose] def table1L9Spec (F : Type u) [Field F] (α : F) : BracketSpec F 5 where
  mul := table1L9Mul α
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table1L9Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table1L9Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table1L9Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table1L9Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table1L9Mul] <;> ring

/-- Table 1 `L₉^α`: `5`-dimensional solvable right Leibniz algebra (`main.tex:493-497`). -/
abbrev Table1L9 (F : Type u) [Field F] (α : F) := SpecAlgebra (table1L9Spec F α)

namespace Table1L9

variable {F : Type u} [Field F] {α : F}

theorem finrank_eq : Module.finrank F (Table1L9 F α) = 5 := SpecAlgebra.finrank_eq

theorem isSolvable : IsSolvable F (Table1L9 F α) := by
  refine SpecAlgebra.isSolvable_of_coord_support _ (fun i ↦ i = 0 ∨ i = 4) (fun i ↦ i ≠ 3)
    (fun _ _ _ hi ↦ by rcases hi with rfl | rfl <;> rfl) ?_ ?_
  · intro a b ha hb i hi
    fin_cases i
    all_goals first | exact absurd rfl hi |
      simp [table1L9Spec, table1L9Mul, ha 0 (Or.inl rfl), ha 4 (Or.inr rfl),
        hb 0 (Or.inl rfl), hb 4 (Or.inr rfl)]
  · intro a b ha hb; ext i; fin_cases i <;>
      simp [table1L9Spec, table1L9Mul, ha 0 (by decide), ha 1 (by decide),
        ha 4 (by decide), hb 0 (by decide), hb 1 (by decide), hb 4 (by decide)]

private lemma three_le_beta : 3 ≤ beta F (Table1L9 F α) := by
  refine le_trans (by decide) (SpecAlgebra.card_le_beta_of_coord_ideal _
    (fun i : Fin 5 ↦ i = 0 ∨ i = 4) ?_ ?_ ?_)
  · intro a b ha i hi
    rcases hi with rfl | rfl <;> simp [table1L9Spec, table1L9Mul]
  · intro a b hb i hi
    rcases hi with rfl | rfl <;> simp [table1L9Spec, table1L9Mul]
  · intro a b ha hb; ext i; fin_cases i <;>
      simp [table1L9Spec, table1L9Mul, ha 0 (Or.inl rfl), ha 4 (Or.inr rfl),
        hb 0 (Or.inl rfl), hb 4 (Or.inr rfl)]

private lemma alpha_le_three : alpha F (Table1L9 F α) ≤ 3 := by
  refine SpecAlgebra.alpha_le_three_of_proj5 _
    ⟨![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], rfl, rfl, fun h ↦
      one_ne_zero (α := F) (by simpa [table1L9Spec, table1L9Mul] using congrFun h 2)⟩ ?_
  intro u hu4 _
  refine ⟨0, 1, by decide, fun v hv4 hvu _ hvv ↦ ?_⟩
  have h0sq : v 0 * v 0 = 0 := by simpa [table1L9Spec, table1L9Mul, hv4] using congrFun hvv 3
  have h1 : v 1 = 0 := by simpa [table1L9Spec, table1L9Mul, hu4, hv4] using congrFun hvu 1
  exact ⟨mul_self_eq_zero.mp h0sq, h1⟩

theorem alpha_eq : alpha F (Table1L9 F α) = 3 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_three three_le_beta

theorem beta_eq : beta F (Table1L9 F α) = 3 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_three three_le_beta

end Table1L9

end Table1

section Table2

/-! ### Table 2 (`L₁₀`--`L₁₈`) -/

/-- Bilinear bracket specification for Table 2 `L₁₀^α` (`main.tex:513-517`). -/
@[expose] def table2L10Mul {F : Type u} [Field F] (α : F) (a b : Fin 5 → F) : Fin 5 → F :=
  ![0,
    a 1 * b 4 - a 4 * b 1,
    a 0 * b 1 - a 1 * b 0 + a 2 * b 4 - a 4 * b 2,
    a 0 * b 0 + α * (a 4 * b 0) + a 4 * b 4,
    0]

/-- `BracketSpec` for Table 2 `L₁₀^α`. -/
@[expose] def table2L10Spec (F : Type u) [Field F] (α : F) : BracketSpec F 5 where
  mul := table2L10Mul α
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table2L10Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table2L10Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table2L10Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table2L10Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table2L10Mul] <;> ring

/-- Table 2 `L₁₀^α`: `5`-dimensional solvable right Leibniz algebra (`main.tex:513-517`). -/
abbrev Table2L10 (F : Type u) [Field F] (α : F) := SpecAlgebra (table2L10Spec F α)

namespace Table2L10

variable {F : Type u} [Field F] {α : F}

theorem finrank_eq : Module.finrank F (Table2L10 F α) = 5 := SpecAlgebra.finrank_eq

theorem isSolvable : IsSolvable F (Table2L10 F α) := by
  refine SpecAlgebra.isSolvable_of_coord_support _ (fun i ↦ i = 0 ∨ i = 4) (fun i ↦ i ≠ 3)
    (fun _ _ _ hi ↦ by rcases hi with rfl | rfl <;> rfl) ?_ ?_
  · intro a b ha hb i hi
    fin_cases i
    all_goals first | exact absurd rfl hi |
      simp [table2L10Spec, table2L10Mul, ha 0 (Or.inl rfl), ha 4 (Or.inr rfl),
        hb 0 (Or.inl rfl), hb 4 (Or.inr rfl)]
  · intro a b ha hb; ext i; fin_cases i <;>
      simp [table2L10Spec, table2L10Mul, ha 0 (by decide), ha 1 (by decide),
        ha 4 (by decide), hb 0 (by decide), hb 1 (by decide), hb 4 (by decide)]

private lemma three_le_beta : 3 ≤ beta F (Table2L10 F α) := by
  refine le_trans (by decide) (SpecAlgebra.card_le_beta_of_coord_ideal _
    (fun i : Fin 5 ↦ i = 0 ∨ i = 4) ?_ ?_ ?_)
  · intro a b _ i hi; rcases hi with rfl | rfl <;> rfl
  · intro a b _ i hi; rcases hi with rfl | rfl <;> rfl
  · intro a b ha hb; ext i; fin_cases i <;>
      simp [table2L10Spec, table2L10Mul, ha 0 (Or.inl rfl), ha 4 (Or.inr rfl),
        hb 0 (Or.inl rfl), hb 4 (Or.inr rfl)]

private lemma alpha_le_three : alpha F (Table2L10 F α) ≤ 3 := by
  refine SpecAlgebra.alpha_le_three_of_proj5 _
    ⟨![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], rfl, rfl, fun h ↦
      one_ne_zero (α := F) (by simpa [table2L10Spec, table2L10Mul] using congrFun h 2)⟩ ?_
  intro u hu4 _
  refine ⟨0, 1, by decide, fun v hv4 hvu _ hvv ↦ ?_⟩
  have h0sq : v 0 * v 0 = 0 := by simpa [table2L10Spec, table2L10Mul, hv4] using congrFun hvv 3
  have h1 : v 1 = 0 := by simpa [table2L10Spec, table2L10Mul, hu4, hv4] using congrFun hvu 1
  exact ⟨mul_self_eq_zero.mp h0sq, h1⟩

theorem alpha_eq : alpha F (Table2L10 F α) = 3 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_three three_le_beta

theorem beta_eq : beta F (Table2L10 F α) = 3 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_three three_le_beta

end Table2L10

/-- Bilinear bracket specification for Table 2 `L₁₁^{α,δ}` (`main.tex:519-523`). -/
@[expose] def table2L11Mul {F : Type u} [Field F] (α δ : F) (a b : Fin 5 → F) : Fin 5 → F :=
  ![0,
    a 1 * b 4 - a 4 * b 1,
    a 0 * b 1 - a 1 * b 0 + a 1 * b 4 - a 4 * b 1 + a 2 * b 4 - a 4 * b 2,
    a 0 * b 0 + α * (a 4 * b 0) + δ * (a 4 * b 4),
    0]

/-- `BracketSpec` for Table 2 `L₁₁^{α,δ}`. -/
@[expose] def table2L11Spec (F : Type u) [Field F] (α δ : F) : BracketSpec F 5 where
  mul := table2L11Mul α δ
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table2L11Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table2L11Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table2L11Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table2L11Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table2L11Mul] <;> ring

/-- Table 2 `L₁₁^{α,δ}`: `5`-dimensional solvable right Leibniz algebra (`main.tex:519-523`). -/
abbrev Table2L11 (F : Type u) [Field F] (α δ : F) := SpecAlgebra (table2L11Spec F α δ)

namespace Table2L11

variable {F : Type u} [Field F] {α δ : F}

theorem finrank_eq : Module.finrank F (Table2L11 F α δ) = 5 := SpecAlgebra.finrank_eq

theorem isSolvable : IsSolvable F (Table2L11 F α δ) := by
  refine SpecAlgebra.isSolvable_of_coord_support _ (fun i ↦ i = 0 ∨ i = 4) (fun i ↦ i ≠ 3)
    (fun _ _ _ hi ↦ by rcases hi with rfl | rfl <;> rfl) ?_ ?_
  · intro a b ha hb i hi
    fin_cases i
    all_goals first | exact absurd rfl hi |
      simp [table2L11Spec, table2L11Mul, ha 0 (Or.inl rfl), ha 4 (Or.inr rfl),
        hb 0 (Or.inl rfl), hb 4 (Or.inr rfl)]
  · intro a b ha hb; ext i; fin_cases i <;>
      simp [table2L11Spec, table2L11Mul, ha 0 (by decide), ha 1 (by decide),
        ha 4 (by decide), hb 0 (by decide), hb 1 (by decide), hb 4 (by decide)]

private lemma three_le_beta : 3 ≤ beta F (Table2L11 F α δ) := by
  refine le_trans (by decide) (SpecAlgebra.card_le_beta_of_coord_ideal _
    (fun i : Fin 5 ↦ i = 0 ∨ i = 4) ?_ ?_ ?_)
  · intro a b _ i hi; rcases hi with rfl | rfl <;> rfl
  · intro a b _ i hi; rcases hi with rfl | rfl <;> rfl
  · intro a b ha hb; ext i; fin_cases i <;>
      simp [table2L11Spec, table2L11Mul, ha 0 (Or.inl rfl), ha 4 (Or.inr rfl),
        hb 0 (Or.inl rfl), hb 4 (Or.inr rfl)]

private lemma alpha_le_three : alpha F (Table2L11 F α δ) ≤ 3 := by
  refine SpecAlgebra.alpha_le_three_of_proj5 _
    ⟨![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], rfl, rfl, fun h ↦
      one_ne_zero (α := F) (by simpa [table2L11Spec, table2L11Mul] using congrFun h 2)⟩ ?_
  intro u hu4 _
  refine ⟨0, 1, by decide, fun v hv4 hvu _ hvv ↦ ?_⟩
  have h0sq : v 0 * v 0 = 0 := by simpa [table2L11Spec, table2L11Mul, hv4] using congrFun hvv 3
  have h1 : v 1 = 0 := by simpa [table2L11Spec, table2L11Mul, hu4, hv4] using congrFun hvu 1
  exact ⟨mul_self_eq_zero.mp h0sq, h1⟩

theorem alpha_eq : alpha F (Table2L11 F α δ) = 3 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_three three_le_beta

theorem beta_eq : beta F (Table2L11 F α δ) = 3 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_three three_le_beta

end Table2L11

/-- Bilinear bracket specification for Table 2 `L₁₂` (`main.tex:525-528`). -/
@[expose] def table2L12Mul (F : Type u) [Field F] (a b : Fin 5 → F) : Fin 5 → F :=
  ![0,
    a 1 * b 4 - a 4 * b 1,
    a 0 * b 0,
    a 0 * b 1 + a 3 * b 4,
    0]

/-- `BracketSpec` for Table 2 `L₁₂`. -/
@[expose] def table2L12Spec (F : Type u) [Field F] : BracketSpec F 5 where
  mul := table2L12Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table2L12Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table2L12Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table2L12Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table2L12Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table2L12Mul] <;> ring

/-- Table 2 `L₁₂`: `5`-dimensional solvable right Leibniz algebra (`main.tex:525-528`). -/
abbrev Table2L12 (F : Type u) [Field F] := SpecAlgebra (table2L12Spec F)

namespace Table2L12

variable {F : Type u} [Field F]

theorem finrank_eq : Module.finrank F (Table2L12 F) = 5 := SpecAlgebra.finrank_eq

theorem isSolvable : IsSolvable F (Table2L12 F) := by
  refine SpecAlgebra.isSolvable_of_coord_support _ (fun i ↦ i = 0 ∨ i = 4)
    (fun i ↦ i = 0 ∨ i = 4) (fun _ _ _ hi ↦ by rcases hi with rfl | rfl <;> rfl) ?_ ?_
  · intro a b ha hb i hi
    rcases hi with rfl | rfl <;> rfl
  · intro a b ha hb; ext i; fin_cases i <;>
      simp [table2L12Spec, table2L12Mul, ha 0 (Or.inl rfl), ha 4 (Or.inr rfl),
        hb 0 (Or.inl rfl), hb 4 (Or.inr rfl)]

private lemma three_le_beta : 3 ≤ beta F (Table2L12 F) := by
  refine le_trans (by decide) (SpecAlgebra.card_le_beta_of_coord_ideal _
    (fun i : Fin 5 ↦ i = 0 ∨ i = 4) ?_ ?_ ?_)
  · intro a b _ i hi; rcases hi with rfl | rfl <;> rfl
  · intro a b _ i hi; rcases hi with rfl | rfl <;> rfl
  · intro a b ha hb; ext i; fin_cases i <;>
      simp [table2L12Spec, table2L12Mul, ha 0 (Or.inl rfl), ha 4 (Or.inr rfl),
        hb 0 (Or.inl rfl), hb 4 (Or.inr rfl)]

private lemma alpha_le_three : alpha F (Table2L12 F) ≤ 3 := by
  refine SpecAlgebra.alpha_le_three_of_proj5 _
    ⟨![1, 0, 0, 0, 0], ![1, 0, 0, 0, 0], rfl, rfl, fun h ↦
      one_ne_zero (α := F) (by simpa [table2L12Spec, table2L12Mul] using congrFun h 2)⟩ ?_
  intro u hu4 _
  refine ⟨0, 1, by decide, fun v hv4 hvu _ hvv ↦ ?_⟩
  have h0sq : v 0 * v 0 = 0 := by simpa [table2L12Spec, table2L12Mul] using congrFun hvv 2
  have h1 : v 1 = 0 := by simpa [table2L12Spec, table2L12Mul, hu4, hv4] using congrFun hvu 1
  exact ⟨mul_self_eq_zero.mp h0sq, h1⟩

theorem alpha_eq : alpha F (Table2L12 F) = 3 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_three three_le_beta

theorem beta_eq : beta F (Table2L12 F) = 3 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_three three_le_beta

end Table2L12

/-- Bilinear bracket specification for Table 2 `L₁₃` (`main.tex:530-533`). -/
@[expose] def table2L13Mul (F : Type u) [Field F] (a b : Fin 5 → F) : Fin 5 → F :=
  ![0,
    a 1 * b 4 - a 4 * b 1,
    a 0 * b 0 + a 4 * b 4,
    a 0 * b 1 + a 3 * b 4,
    0]

/-- `BracketSpec` for Table 2 `L₁₃`. -/
@[expose] def table2L13Spec (F : Type u) [Field F] : BracketSpec F 5 where
  mul := table2L13Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table2L13Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table2L13Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table2L13Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table2L13Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table2L13Mul] <;> ring

/-- Table 2 `L₁₃`: `5`-dimensional solvable right Leibniz algebra (`main.tex:530-533`). -/
abbrev Table2L13 (F : Type u) [Field F] := SpecAlgebra (table2L13Spec F)

namespace Table2L13

variable {F : Type u} [Field F]

theorem finrank_eq : Module.finrank F (Table2L13 F) = 5 := SpecAlgebra.finrank_eq

theorem isSolvable : IsSolvable F (Table2L13 F) := by
  refine SpecAlgebra.isSolvable_of_coord_support _ (fun i ↦ i = 0 ∨ i = 4)
    (fun i ↦ i = 0 ∨ i = 4) (fun _ _ _ hi ↦ by rcases hi with rfl | rfl <;> rfl) ?_ ?_
  · intro a b ha hb i hi
    rcases hi with rfl | rfl <;> rfl
  · intro a b ha hb; ext i; fin_cases i <;>
      simp [table2L13Spec, table2L13Mul, ha 0 (Or.inl rfl), ha 4 (Or.inr rfl),
        hb 0 (Or.inl rfl), hb 4 (Or.inr rfl)]

private lemma three_le_beta : 3 ≤ beta F (Table2L13 F) := by
  refine le_trans (by decide) (SpecAlgebra.card_le_beta_of_coord_ideal _
    (fun i : Fin 5 ↦ i = 0 ∨ i = 4) ?_ ?_ ?_)
  · intro a b _ i hi; rcases hi with rfl | rfl <;> rfl
  · intro a b _ i hi; rcases hi with rfl | rfl <;> rfl
  · intro a b ha hb; ext i; fin_cases i <;>
      simp [table2L13Spec, table2L13Mul, ha 0 (Or.inl rfl), ha 4 (Or.inr rfl),
        hb 0 (Or.inl rfl), hb 4 (Or.inr rfl)]

private lemma alpha_le_three : alpha F (Table2L13 F) ≤ 3 := by
  refine SpecAlgebra.alpha_le_three_of_proj5 _
    ⟨![1, 0, 0, 0, 0], ![1, 0, 0, 0, 0], rfl, rfl, fun h ↦
      one_ne_zero (α := F) (by simpa [table2L13Spec, table2L13Mul] using congrFun h 2)⟩ ?_
  intro u hu4 _
  refine ⟨0, 1, by decide, fun v hv4 hvu _ hvv ↦ ?_⟩
  have h0sq : v 0 * v 0 = 0 := by simpa [table2L13Spec, table2L13Mul, hv4] using congrFun hvv 2
  have h1 : v 1 = 0 := by simpa [table2L13Spec, table2L13Mul, hu4, hv4] using congrFun hvu 1
  exact ⟨mul_self_eq_zero.mp h0sq, h1⟩

theorem alpha_eq : alpha F (Table2L13 F) = 3 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_three three_le_beta

theorem beta_eq : beta F (Table2L13 F) = 3 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_three three_le_beta

end Table2L13

/-- Bilinear bracket specification for Table 2 `L₁₄^α` (`main.tex:535-538`). -/
@[expose] def table2L14Mul {F : Type u} [Field F] (α : F) (a b : Fin 5 → F) : Fin 5 → F :=
  ![0,
    a 1 * b 4 - a 4 * b 1,
    a 0 * b 0 - a 4 * b 0 + α * (a 4 * b 4),
    a 0 * b 1 + a 3 * b 4,
    0]

/-- `BracketSpec` for Table 2 `L₁₄^α`. -/
@[expose] def table2L14Spec (F : Type u) [Field F] (α : F) : BracketSpec F 5 where
  mul := table2L14Mul α
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table2L14Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table2L14Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table2L14Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table2L14Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table2L14Mul] <;> ring

/-- Table 2 `L₁₄^α`: `5`-dimensional solvable right Leibniz algebra (`main.tex:535-538`). -/
abbrev Table2L14 (F : Type u) [Field F] (α : F) := SpecAlgebra (table2L14Spec F α)

namespace Table2L14

variable {F : Type u} [Field F] {α : F}

theorem finrank_eq : Module.finrank F (Table2L14 F α) = 5 := SpecAlgebra.finrank_eq

theorem isSolvable : IsSolvable F (Table2L14 F α) := by
  refine SpecAlgebra.isSolvable_of_coord_support _ (fun i ↦ i = 0 ∨ i = 4)
    (fun i ↦ i = 0 ∨ i = 4) (fun _ _ _ hi ↦ by rcases hi with rfl | rfl <;> rfl) ?_ ?_
  · intro a b ha hb i hi
    rcases hi with rfl | rfl <;> rfl
  · intro a b ha hb; ext i; fin_cases i <;>
      simp [table2L14Spec, table2L14Mul, ha 0 (Or.inl rfl), ha 4 (Or.inr rfl),
        hb 0 (Or.inl rfl), hb 4 (Or.inr rfl)]

private lemma three_le_beta : 3 ≤ beta F (Table2L14 F α) := by
  refine le_trans (by decide) (SpecAlgebra.card_le_beta_of_coord_ideal _
    (fun i : Fin 5 ↦ i = 0 ∨ i = 4) ?_ ?_ ?_)
  · intro a b _ i hi; rcases hi with rfl | rfl <;> rfl
  · intro a b _ i hi; rcases hi with rfl | rfl <;> rfl
  · intro a b ha hb; ext i; fin_cases i <;>
      simp [table2L14Spec, table2L14Mul, ha 0 (Or.inl rfl), ha 4 (Or.inr rfl),
        hb 0 (Or.inl rfl), hb 4 (Or.inr rfl)]

private lemma alpha_le_three : alpha F (Table2L14 F α) ≤ 3 := by
  refine SpecAlgebra.alpha_le_three_of_proj5 _
    ⟨![1, 0, 0, 0, 0], ![1, 0, 0, 0, 0], rfl, rfl, fun h ↦
      one_ne_zero (α := F) (by simpa [table2L14Spec, table2L14Mul] using congrFun h 2)⟩ ?_
  intro u hu4 _
  refine ⟨0, 1, by decide, fun v hv4 hvu _ hvv ↦ ?_⟩
  have h0sq : v 0 * v 0 = 0 := by simpa [table2L14Spec, table2L14Mul, hv4] using congrFun hvv 2
  have h1 : v 1 = 0 := by simpa [table2L14Spec, table2L14Mul, hu4, hv4] using congrFun hvu 1
  exact ⟨mul_self_eq_zero.mp h0sq, h1⟩

theorem alpha_eq : alpha F (Table2L14 F α) = 3 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_three three_le_beta

theorem beta_eq : beta F (Table2L14 F α) = 3 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_three three_le_beta

end Table2L14

/-- Bilinear bracket specification for Table 2 `L₁₅` (`main.tex:540-544`). -/
@[expose] def table2L15Mul (F : Type u) [Field F] (a b : Fin 5 → F) : Fin 5 → F :=
  ![a 0 * b 4 - a 4 * b 0,
    a 1 * b 4 - a 4 * b 1,
    2 * (a 2 * b 4),
    a 0 * b 1 + a 1 * b 0 + a 1 * b 1 + 2 * (a 3 * b 4),
    0]

/-- `BracketSpec` for Table 2 `L₁₅`. -/
@[expose] def table2L15Spec (F : Type u) [Field F] : BracketSpec F 5 where
  mul := table2L15Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table2L15Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table2L15Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table2L15Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table2L15Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> dsimp [table2L15Mul] <;> ring

/-- Table 2 `L₁₅`: `5`-dimensional solvable right Leibniz algebra (`main.tex:540-544`). -/
abbrev Table2L15 (F : Type u) [Field F] := SpecAlgebra (table2L15Spec F)

namespace Table2L15

variable {F : Type u} [Field F]

theorem finrank_eq : Module.finrank F (Table2L15 F) = 5 := SpecAlgebra.finrank_eq

theorem isSolvable : IsSolvable F (Table2L15 F) := by
  refine SpecAlgebra.isSolvable_of_coord_support _ (fun i ↦ i = 4) (fun i ↦ i ≠ 3)
    (fun _ _ _ hi ↦ by subst hi; rfl) ?_ ?_
  · intro a b ha hb i hi
    fin_cases i
    all_goals first | exact absurd rfl hi | simp [table2L15Spec, table2L15Mul, ha 4 rfl, hb 4 rfl]
  · intro a b ha hb; ext i; fin_cases i <;>
      simp [table2L15Spec, table2L15Mul, ha 0 (by decide), ha 1 (by decide),
        ha 2 (by decide), ha 4 (by decide), hb 0 (by decide), hb 1 (by decide),
        hb 4 (by decide)]

private lemma three_le_beta : 3 ≤ beta F (Table2L15 F) := by
  refine le_trans (by decide) (SpecAlgebra.card_le_beta_of_coord_ideal _
    (fun i : Fin 5 ↦ i = 1 ∨ i = 4) ?_ ?_ ?_)
  · intro a b ha i hi
    rcases hi with rfl | rfl <;> simp [table2L15Spec, table2L15Mul, ha 1 (Or.inl rfl),
        ha 4 (Or.inr rfl)]
  · intro a b hb i hi
    rcases hi with rfl | rfl <;> simp [table2L15Spec, table2L15Mul, hb 1 (Or.inl rfl),
        hb 4 (Or.inr rfl)]
  · intro a b ha hb; ext i; fin_cases i <;>
      simp [table2L15Spec, table2L15Mul, ha 1 (Or.inl rfl), ha 4 (Or.inr rfl),
        hb 1 (Or.inl rfl), hb 4 (Or.inr rfl)]

private lemma alpha_le_three : alpha F (Table2L15 F) ≤ 3 := by
  refine SpecAlgebra.alpha_le_three_of_proj5 _
    ⟨![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], rfl, rfl, fun h ↦
      one_ne_zero (α := F) (by simpa [table2L15Spec, table2L15Mul] using congrFun h 3)⟩ ?_
  intro u hu4 _
  refine ⟨0, 1, by decide, fun v hv4 hvu _ _ ↦ ?_⟩
  have h0 : v 0 = 0 := by simpa [table2L15Spec, table2L15Mul, hu4, hv4] using congrFun hvu 0
  have h1 : v 1 = 0 := by simpa [table2L15Spec, table2L15Mul, hu4, hv4] using congrFun hvu 1
  exact ⟨h0, h1⟩

theorem alpha_eq : alpha F (Table2L15 F) = 3 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_three three_le_beta

theorem beta_eq : beta F (Table2L15 F) = 3 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_three three_le_beta

end Table2L15

private lemma alpha_le_two_L16_18 {F : Type u} [Field F] (S : BracketSpec F 5)
    (h0 : ∀ v u : Fin 5 → F, u 4 = 1 → v 4 = 0 → (S.mul v u) 0 = v 0)
    (h1 : ∀ v u : Fin 5 → F, u 4 = 1 → v 4 = 0 → (S.mul v u) 1 = -v 1)
    (h3 : ∀ v : Fin 5 → F, v 4 = 0 → (S.mul v v) 3 = v 2 * v 2)
    (hsymp : ∀ u w : Fin 5 → F, u 4 = 0 → w 4 = 0 → u 2 = 0 → w 2 = 0 →
      u 0 = 1 → u 1 = 0 → w 0 = 0 → w 1 = 1 → (S.mul u w) 3 = 1) :
    alpha F (SpecAlgebra S) ≤ 2 := by
  refine SpecAlgebra.alpha_le_two_of_proj5_quad S ?_ ?_ ?_
  · intro u hu4 v hv4 hvu hvv
    refine ⟨?_, ?_, ?_⟩
    · simpa [h0 v u hu4 hv4] using congrFun hvu 0
    · have h1v := congrFun hvu 1; rw [h1 v u hu4 hv4] at h1v; exact neg_eq_zero.mp h1v
    · have h3v := congrFun hvv 3; rw [h3 v hv4] at h3v; exact mul_self_eq_zero.mp h3v
  · intro v hv4 hvv
    have h3v := congrFun hvv 3; rw [h3 v hv4] at h3v; exact mul_self_eq_zero.mp h3v
  · intro u w hu4 hw4 hu2 hw2 hu0 hu1 hw0 hw1 h
    exact one_ne_zero (α := F)
      ((hsymp u w hu4 hw4 hu2 hw2 hu0 hu1 hw0 hw1).symm.trans (congrFun h 3))

/-- Bilinear bracket specification for Table 2 `L₁₆` (`main.tex:546-550`). -/
@[expose] def table2L16Mul (F : Type u) [Field F] (a b : Fin 5 → F) : Fin 5 → F :=
  ![a 0 * b 4 - a 4 * b 0,
    -(a 1 * b 4) + a 4 * b 1,
    0,
    a 0 * b 1 - a 1 * b 0 + a 2 * b 2 + a 2 * b 4,
    0]

/-- `BracketSpec` for Table 2 `L₁₆`. -/
@[expose] def table2L16Spec (F : Type u) [Field F] : BracketSpec F 5 where
  mul := table2L16Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table2L16Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table2L16Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table2L16Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table2L16Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table2L16Mul] <;> ring

/-- Table 2 `L₁₆`: `5`-dimensional solvable right Leibniz algebra (`main.tex:546-550`). -/
abbrev Table2L16 (F : Type u) [Field F] := SpecAlgebra (table2L16Spec F)

namespace Table2L16

variable {F : Type u} [Field F]

theorem finrank_eq : Module.finrank F (Table2L16 F) = 5 := SpecAlgebra.finrank_eq

theorem isSolvable : IsSolvable F (Table2L16 F) := by
  refine SpecAlgebra.isSolvable_of_coord_support _ (fun i ↦ i = 2 ∨ i = 4) (fun i ↦ i ≠ 3)
    (fun _ _ _ hi ↦ by rcases hi with rfl | rfl <;> rfl) ?_ ?_
  · intro a b ha hb i hi
    fin_cases i
    all_goals first | exact absurd rfl hi |
      simp [table2L16Spec, table2L16Mul, ha 4 (Or.inr rfl), hb 4 (Or.inr rfl)]
  · intro a b ha hb; ext i; fin_cases i <;>
      simp [table2L16Spec, table2L16Mul, ha 0 (by decide), ha 1 (by decide),
        ha 2 (by decide), ha 4 (by decide), hb 0 (by decide), hb 1 (by decide),
        hb 2 (by decide), hb 4 (by decide)]

private lemma two_le_beta : 2 ≤ beta F (Table2L16 F) := by
  refine le_trans (by decide) (SpecAlgebra.card_le_beta_of_coord_ideal _
    (fun i : Fin 5 ↦ i = 1 ∨ i = 2 ∨ i = 4) ?_ ?_ ?_)
  · intro a b ha i hi
    rcases hi with rfl | rfl | rfl <;>
      simp [table2L16Spec, table2L16Mul, ha 1 (Or.inl rfl), ha 4 (Or.inr (Or.inr rfl))]
  · intro a b hb i hi
    rcases hi with rfl | rfl | rfl <;>
      simp [table2L16Spec, table2L16Mul, hb 1 (Or.inl rfl), hb 4 (Or.inr (Or.inr rfl))]
  · intro a b ha hb; ext i; fin_cases i <;>
      simp [table2L16Spec, table2L16Mul, ha 1 (Or.inl rfl), ha 2 (Or.inr (Or.inl rfl)),
        ha 4 (Or.inr (Or.inr rfl)), hb 1 (Or.inl rfl), hb 2 (Or.inr (Or.inl rfl)),
        hb 4 (Or.inr (Or.inr rfl))]

private lemma alpha_le_two : alpha F (Table2L16 F) ≤ 2 :=
  alpha_le_two_L16_18 (table2L16Spec F)
    (fun v u hu4 hv4 ↦ by simp [table2L16Spec, table2L16Mul, hu4, hv4])
    (fun v u hu4 hv4 ↦ by simp [table2L16Spec, table2L16Mul, hu4, hv4])
    (fun v hv4 ↦ by simp [table2L16Spec, table2L16Mul, hv4]; ring)
    (fun u w hu4 hw4 hu2 hw2 hu0 hu1 hw0 hw1 ↦ by
      simp [table2L16Spec, table2L16Mul, hu4, hw4, hu2, hw2, hu0, hu1, hw0, hw1])

theorem alpha_eq : alpha F (Table2L16 F) = 2 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_two two_le_beta

theorem beta_eq : beta F (Table2L16 F) = 2 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_two two_le_beta

end Table2L16

/-- Bilinear bracket specification for Table 2 `L₁₇` (`main.tex:552-556`). -/
@[expose] def table2L17Mul (F : Type u) [Field F] (a b : Fin 5 → F) : Fin 5 → F :=
  ![a 0 * b 4 - a 4 * b 0,
    -(a 1 * b 4) + a 4 * b 1,
    0,
    a 0 * b 1 - a 1 * b 0 + a 2 * b 2 + a 2 * b 4 + a 4 * b 2,
    0]

/-- `BracketSpec` for Table 2 `L₁₇`. -/
@[expose] def table2L17Spec (F : Type u) [Field F] : BracketSpec F 5 where
  mul := table2L17Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table2L17Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table2L17Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table2L17Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table2L17Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table2L17Mul] <;> ring

/-- Table 2 `L₁₇`: `5`-dimensional solvable right Leibniz algebra (`main.tex:552-556`). -/
abbrev Table2L17 (F : Type u) [Field F] := SpecAlgebra (table2L17Spec F)

namespace Table2L17

variable {F : Type u} [Field F]

theorem finrank_eq : Module.finrank F (Table2L17 F) = 5 := SpecAlgebra.finrank_eq

theorem isSolvable : IsSolvable F (Table2L17 F) := by
  refine SpecAlgebra.isSolvable_of_coord_support _ (fun i ↦ i = 2 ∨ i = 4) (fun i ↦ i ≠ 3)
    (fun _ _ _ hi ↦ by rcases hi with rfl | rfl <;> rfl) ?_ ?_
  · intro a b ha hb i hi
    fin_cases i
    all_goals first | exact absurd rfl hi |
      simp [table2L17Spec, table2L17Mul, ha 4 (Or.inr rfl), hb 4 (Or.inr rfl)]
  · intro a b ha hb; ext i; fin_cases i <;>
      simp [table2L17Spec, table2L17Mul, ha 0 (by decide), ha 1 (by decide),
        ha 2 (by decide), ha 4 (by decide), hb 0 (by decide), hb 1 (by decide),
        hb 2 (by decide), hb 4 (by decide)]

private lemma two_le_beta : 2 ≤ beta F (Table2L17 F) := by
  refine le_trans (by decide) (SpecAlgebra.card_le_beta_of_coord_ideal _
    (fun i : Fin 5 ↦ i = 1 ∨ i = 2 ∨ i = 4) ?_ ?_ ?_)
  · intro a b ha i hi
    rcases hi with rfl | rfl | rfl <;>
      simp [table2L17Spec, table2L17Mul, ha 1 (Or.inl rfl), ha 4 (Or.inr (Or.inr rfl))]
  · intro a b hb i hi
    rcases hi with rfl | rfl | rfl <;>
      simp [table2L17Spec, table2L17Mul, hb 1 (Or.inl rfl), hb 4 (Or.inr (Or.inr rfl))]
  · intro a b ha hb; ext i; fin_cases i <;>
      simp [table2L17Spec, table2L17Mul, ha 1 (Or.inl rfl), ha 2 (Or.inr (Or.inl rfl)),
        ha 4 (Or.inr (Or.inr rfl)), hb 1 (Or.inl rfl), hb 2 (Or.inr (Or.inl rfl)),
        hb 4 (Or.inr (Or.inr rfl))]

private lemma alpha_le_two : alpha F (Table2L17 F) ≤ 2 :=
  alpha_le_two_L16_18 (table2L17Spec F)
    (fun v u hu4 hv4 ↦ by simp [table2L17Spec, table2L17Mul, hu4, hv4])
    (fun v u hu4 hv4 ↦ by simp [table2L17Spec, table2L17Mul, hu4, hv4])
    (fun v hv4 ↦ by simp [table2L17Spec, table2L17Mul, hv4]; ring)
    (fun u w hu4 hw4 hu2 hw2 hu0 hu1 hw0 hw1 ↦ by
      simp [table2L17Spec, table2L17Mul, hu4, hw4, hu2, hw2, hu0, hu1, hw0, hw1])

theorem alpha_eq : alpha F (Table2L17 F) = 2 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_two two_le_beta

theorem beta_eq : beta F (Table2L17 F) = 2 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_two two_le_beta

end Table2L17

/-- Bilinear bracket specification for Table 2 `L₁₈^α` (`main.tex:558-562`). -/
@[expose] def table2L18Mul {F : Type u} [Field F] (α : F) (a b : Fin 5 → F) : Fin 5 → F :=
  ![a 0 * b 4 - a 4 * b 0,
    -(a 1 * b 4) + a 4 * b 1,
    0,
    a 0 * b 1 - a 1 * b 0 + a 2 * b 2 + a 2 * b 4 + α * (a 4 * b 2) + a 4 * b 4,
    0]

/-- `BracketSpec` for Table 2 `L₁₈^α`. -/
@[expose] def table2L18Spec (F : Type u) [Field F] (α : F) : BracketSpec F 5 where
  mul := table2L18Mul α
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table2L18Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table2L18Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table2L18Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table2L18Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table2L18Mul] <;> ring

/-- Table 2 `L₁₈^α`: `5`-dimensional solvable right Leibniz algebra (`main.tex:558-562`). -/
abbrev Table2L18 (F : Type u) [Field F] (α : F) := SpecAlgebra (table2L18Spec F α)

namespace Table2L18

variable {F : Type u} [Field F] {α : F}

theorem finrank_eq : Module.finrank F (Table2L18 F α) = 5 := SpecAlgebra.finrank_eq

theorem isSolvable : IsSolvable F (Table2L18 F α) := by
  refine SpecAlgebra.isSolvable_of_coord_support _ (fun i ↦ i = 2 ∨ i = 4) (fun i ↦ i ≠ 3)
    (fun _ _ _ hi ↦ by rcases hi with rfl | rfl <;> rfl) ?_ ?_
  · intro a b ha hb i hi
    fin_cases i
    all_goals first | exact absurd rfl hi |
      simp [table2L18Spec, table2L18Mul, ha 4 (Or.inr rfl), hb 4 (Or.inr rfl)]
  · intro a b ha hb; ext i; fin_cases i <;>
      simp [table2L18Spec, table2L18Mul, ha 0 (by decide), ha 1 (by decide),
        ha 2 (by decide), ha 4 (by decide), hb 0 (by decide), hb 1 (by decide),
        hb 2 (by decide), hb 4 (by decide)]

private lemma two_le_beta : 2 ≤ beta F (Table2L18 F α) := by
  refine le_trans (by decide) (SpecAlgebra.card_le_beta_of_coord_ideal _
    (fun i : Fin 5 ↦ i = 1 ∨ i = 2 ∨ i = 4) ?_ ?_ ?_)
  · intro a b ha i hi
    rcases hi with rfl | rfl | rfl <;>
      simp [table2L18Spec, table2L18Mul, ha 1 (Or.inl rfl), ha 4 (Or.inr (Or.inr rfl))]
  · intro a b hb i hi
    rcases hi with rfl | rfl | rfl <;>
      simp [table2L18Spec, table2L18Mul, hb 1 (Or.inl rfl), hb 4 (Or.inr (Or.inr rfl))]
  · intro a b ha hb; ext i; fin_cases i <;>
      simp [table2L18Spec, table2L18Mul, ha 1 (Or.inl rfl), ha 2 (Or.inr (Or.inl rfl)),
        ha 4 (Or.inr (Or.inr rfl)), hb 1 (Or.inl rfl), hb 2 (Or.inr (Or.inl rfl)),
        hb 4 (Or.inr (Or.inr rfl))]

private lemma alpha_le_two : alpha F (Table2L18 F α) ≤ 2 :=
  alpha_le_two_L16_18 (table2L18Spec F α)
    (fun v u hu4 hv4 ↦ by simp [table2L18Spec, table2L18Mul, hu4, hv4])
    (fun v u hu4 hv4 ↦ by simp [table2L18Spec, table2L18Mul, hu4, hv4])
    (fun v hv4 ↦ by simp [table2L18Spec, table2L18Mul, hv4]; ring)
    (fun u w hu4 hw4 hu2 hw2 hu0 hu1 hw0 hw1 ↦ by
      simp [table2L18Spec, table2L18Mul, hu4, hw4, hu2, hw2, hu0, hu1, hw0, hw1])

theorem alpha_eq : alpha F (Table2L18 F α) = 2 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_two two_le_beta

theorem beta_eq : beta F (Table2L18 F α) = 2 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_two two_le_beta

end Table2L18

end Table2

end Papers.arxiv_2105_06797
