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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5 Classification Tables 7, 8, and 9 (`6`-Dimensional Nilpotent, Derived Codim `2`)

This module formalizes all 22 entries of Tables 7, 8, and 9 (`main.tex`, Section 5, lines
856--1037) of Ceballos and Towers (`arXiv:2105.06797v1`) under standard Lean axioms:

- **Table 7** (`L_{21}`--`L_{30}`, lines 856--921):
  - Valid entries: `Table7L21`, `Table7L22`, `Table7L24`, `Table7L27`, `Table7L28` (`α = β = 4`),
    `Table7L26` (`α = β = 5`).
  - Conditionally valid entries:
    - `L_{23}^a`: `table7L23_not_rightLeibniz` whenever `a ≠ 0`; `Table7L23` valid at `a = 0`
      (`α = β = 4`).
    - `L_{25}^{a,b}`: `table7L25_not_rightLeibniz` whenever `b ≠ 0`; `Table7L25` valid at `b = 0`
      (`α = β = 4`).
  - Printed non-Leibniz entries: `table7L29_not_rightLeibniz`, `table7L30_not_rightLeibniz`.
- **Table 8** (`L_{31}`--`L_{38}`, lines 925--986):
  - Valid entries: `Table8L31`, `Table8L32`, `Table8L33`, `Table8L37`, `Table8L38` (`α = β = 4`).
  - Printed non-Leibniz entries: `table8L34_not_rightLeibniz`, `table8L35_not_rightLeibniz`,
    `table8L36_not_rightLeibniz`.
- **Table 9** (`L_{39}`--`L_{42}`, lines 991--1037):
  - Printed non-Leibniz entries: `table9L39_not_rightLeibniz`, `table9L40_not_rightLeibniz`,
    `table9L41_not_rightLeibniz` (for `i ≠ 0`).
  - Conditionally valid entry `L_{42}^{a,b}`: `table9L42_not_rightLeibniz` whenever `a ≠ b`;
    valid `Table9L42` at `b = a` has `α = β = 4` when `a ≠ 0`, and `α = β = 5` when `a = 0` and
    `i ^ 2 = -1` (since `span{e₁ + i e₂, e₃, e₄, e₅, e₆}` is a `5`-dimensional abelian ideal).
-/

public section

namespace Papers.arxiv_2105_06797

universe u

section Helpers

variable {F : Type u} [Field F]

private lemma four_le_beta_01 (S : BracketSpec F 6)
    (h01 : ∀ a b : Fin 6 → F, (S.mul a b) 0 = 0 ∧ (S.mul a b) 1 = 0)
    (hvan : ∀ a b : Fin 6 → F, a 0 = 0 → a 1 = 0 → b 0 = 0 → b 1 = 0 → S.mul a b = 0) :
    4 ≤ beta F (SpecAlgebra S) := by
  refine le_trans (by decide) (SpecAlgebra.card_le_beta_of_coord_ideal S
    (fun i : Fin 6 ↦ i = 0 ∨ i = 1) ?_ ?_ ?_)
  · intro a b _ i hi; rcases hi with rfl | rfl
    · exact (h01 a b).1
    · exact (h01 a b).2
  · intro a b _ i hi; rcases hi with rfl | rfl
    · exact (h01 a b).1
    · exact (h01 a b).2
  · intro a b ha hb
    exact hvan a b (ha 0 (Or.inl rfl)) (ha 1 (Or.inr rfl)) (hb 0 (Or.inl rfl)) (hb 1 (Or.inr rfl))

private lemma not_rightLeibniz_of_124 (bracket : (Fin 6 → F) → (Fin 6 → F) → (Fin 6 → F))
    (h : (bracket (bracket ![1, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 0]) ![0, 0, 0, 1, 0, 0]) 5 ≠
      (bracket (bracket ![1, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 0]) ![0, 1, 0, 0, 0, 0] +
        bracket ![1, 0, 0, 0, 0, 0] (bracket ![0, 1, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 0])) 5) :
    bracket (bracket ![1, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 0]) ![0, 0, 0, 1, 0, 0] ≠
      bracket (bracket ![1, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 0]) ![0, 1, 0, 0, 0, 0] +
        bracket ![1, 0, 0, 0, 0, 0] (bracket ![0, 1, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 0]) :=
  fun heq ↦ h (congrFun heq 5)

private lemma not_rightLeibniz_of_123 (bracket : (Fin 6 → F) → (Fin 6 → F) → (Fin 6 → F))
    (h : (bracket (bracket ![1, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 0]) ![0, 0, 1, 0, 0, 0]) 5 ≠
      (bracket (bracket ![1, 0, 0, 0, 0, 0] ![0, 0, 1, 0, 0, 0]) ![0, 1, 0, 0, 0, 0] +
        bracket ![1, 0, 0, 0, 0, 0] (bracket ![0, 1, 0, 0, 0, 0] ![0, 0, 1, 0, 0, 0])) 5) :
    bracket (bracket ![1, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 0]) ![0, 0, 1, 0, 0, 0] ≠
      bracket (bracket ![1, 0, 0, 0, 0, 0] ![0, 0, 1, 0, 0, 0]) ![0, 1, 0, 0, 0, 0] +
        bracket ![1, 0, 0, 0, 0, 0] (bracket ![0, 1, 0, 0, 0, 0] ![0, 0, 1, 0, 0, 0]) :=
  fun heq ↦ h (congrFun heq 5)

end Helpers

section Table7

/-! ### Table 7 (`L₂₁`--`L₃₀`) -/

/-- Bilinear bracket specification for Table 7 `L₂₁` (`main.tex:863-868`). -/
@[expose] def table7L21Mul {F : Type u} [Field F] (i : F) (a b : Fin 6 → F) : Fin 6 → F :=
  ![0, 0, a 0 * b 1 - a 1 * b 0,
    a 0 * b 2 - a 2 * b 0 + i * (a 1 * b 2 - a 2 * b 1),
    a 1 * b 2 - a 2 * b 1 + a 0 * b 3 - a 3 * b 0 + i * (a 1 * b 3 - a 3 * b 1),
    a 0 * b 0 + a 1 * b 1 + a 1 * b 2 - a 2 * b 1]

/-- `BracketSpec` for Table 7 `L₂₁`. -/
@[expose] def table7L21Spec (F : Type u) [Field F] (i : F) : BracketSpec F 6 where
  mul := table7L21Mul i
  add_mul := by intro a b c; ext k; fin_cases k <;> simp [table7L21Mul] <;> ring
  mul_add := by intro a b c; ext k; fin_cases k <;> simp [table7L21Mul] <;> ring
  smul_mul := by intro r a b; ext k; fin_cases k <;> simp [table7L21Mul] <;> ring
  mul_smul := by intro r a b; ext k; fin_cases k <;> simp [table7L21Mul] <;> ring
  mul_leibniz := by intro a b c; ext k; fin_cases k <;> simp [table7L21Mul] <;> ring

/-- Table 7 `L₂₁`: `6`-dimensional nilpotent right Leibniz algebra (`main.tex:863-868`). -/
abbrev Table7L21 (F : Type u) [Field F] (i : F) := SpecAlgebra (table7L21Spec F i)

namespace Table7L21
variable {F : Type u} [Field F] {i : F}
theorem finrank_eq : Module.finrank F (Table7L21 F i) = 6 := SpecAlgebra.finrank_eq
theorem isNilpotent : RightLeibnizAlgebra.IsNilpotent F (Table7L21 F i) :=
  SpecAlgebra.isNilpotent_of_triang _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a _ h0 h1 ↦ by simp [table7L21Spec, table7L21Mul, h0, h1])
    (fun a _ h0 h1 h2 ↦ by simp [table7L21Spec, table7L21Mul, h0, h1, h2])
    (fun a _ h0 h1 h2 h3 ↦ by simp [table7L21Spec, table7L21Mul, h0, h1, h2, h3])
    (fun a _ h0 h1 h2 _ _ ↦ by simp [table7L21Spec, table7L21Mul, h0, h1, h2])
private lemma four_le_beta : 4 ≤ beta F (Table7L21 F i) :=
  four_le_beta_01 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha0 ha1 hb0 hb1 ↦ by
      ext k; fin_cases k <;> simp [table7L21Spec, table7L21Mul, ha0, ha1, hb0, hb1])
private lemma alpha_le_four : alpha F (Table7L21 F i) ≤ 4 := by
  refine SpecAlgebra.alpha_le_four_of_e3_bracket _ (fun _ _ ↦ rfl) ?_
  intro c₁ c₂ v _ h3 _ _
  have h4' : c₂ = 0 := by simpa [table7L21Spec, table7L21Mul, v] using congrFun h3 4
  have h3' : c₁ + i * c₂ = 0 := by simpa [table7L21Spec, table7L21Mul, v] using congrFun h3 3
  rw [h4', mul_zero, add_zero] at h3'
  exact ⟨h3', h4'⟩
theorem alpha_eq : alpha F (Table7L21 F i) = 4 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_four four_le_beta
theorem beta_eq : beta F (Table7L21 F i) = 4 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_four four_le_beta
end Table7L21

/-- Bilinear bracket specification for Table 7 `L₂₂` (`main.tex:870-873`). -/
@[expose] def table7L22Mul (F : Type u) [Field F] (a b : Fin 6 → F) : Fin 6 → F :=
  ![0, 0, a 0 * b 1 - a 1 * b 0, a 0 * b 2 - a 2 * b 0, a 1 * b 2 - a 2 * b 1,
    a 0 * b 0 + a 1 * b 3 - a 3 * b 1 + a 0 * b 4 - a 4 * b 0]

/-- `BracketSpec` for Table 7 `L₂₂`. -/
@[expose] def table7L22Spec (F : Type u) [Field F] : BracketSpec F 6 where
  mul := table7L22Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table7L22Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table7L22Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table7L22Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table7L22Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table7L22Mul] <;> ring

/-- Table 7 `L₂₂`: `6`-dimensional nilpotent right Leibniz algebra (`main.tex:870-873`). -/
abbrev Table7L22 (F : Type u) [Field F] := SpecAlgebra (table7L22Spec F)

namespace Table7L22
variable {F : Type u} [Field F]
theorem finrank_eq : Module.finrank F (Table7L22 F) = 6 := SpecAlgebra.finrank_eq
theorem isNilpotent : RightLeibnizAlgebra.IsNilpotent F (Table7L22 F) :=
  SpecAlgebra.isNilpotent_of_triang _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a _ h0 h1 ↦ by simp [table7L22Spec, table7L22Mul, h0, h1])
    (fun a _ h0 _ h2 ↦ by simp [table7L22Spec, table7L22Mul, h0, h2])
    (fun a _ _ h1 h2 _ ↦ by simp [table7L22Spec, table7L22Mul, h1, h2])
    (fun a _ h0 h1 _ h3 h4 ↦ by simp [table7L22Spec, table7L22Mul, h0, h1, h3, h4])
private lemma four_le_beta : 4 ≤ beta F (Table7L22 F) :=
  four_le_beta_01 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha0 ha1 hb0 hb1 ↦ by
      ext i; fin_cases i <;> simp [table7L22Spec, table7L22Mul, ha0, ha1, hb0, hb1])
private lemma alpha_le_four : alpha F (Table7L22 F) ≤ 4 := by
  refine SpecAlgebra.alpha_le_four_of_e3_bracket _ (fun _ _ ↦ rfl) ?_
  intro c₁ c₂ v _ h3 _ _
  exact ⟨by simpa [table7L22Spec, table7L22Mul, v] using congrFun h3 3,
    by simpa [table7L22Spec, table7L22Mul, v] using congrFun h3 4⟩
theorem alpha_eq : alpha F (Table7L22 F) = 4 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_four four_le_beta
theorem beta_eq : beta F (Table7L22 F) = 4 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_four four_le_beta
end Table7L22

/-- Printed bracket of Table 7 `L₂₃^a` (`main.tex:875-879`) fails the right Leibniz identity on
`(e₁, e₂, e₃)` whenever `a ≠ 0` (`diff = a * e₆`). -/
theorem table7L23_not_rightLeibniz (F : Type u) [Field F] {a : F} (ha : a ≠ 0) :
    let bracket : (Fin 6 → F) → (Fin 6 → F) → (Fin 6 → F) := fun x y ↦
      ![0, 0, x 0 * y 1 - x 1 * y 0, x 0 * y 2 - x 2 * y 0, x 1 * y 2 - x 2 * y 1,
        x 0 * y 0 + x 0 * y 3 - x 3 * y 0 + a * (x 1 * y 3 - x 3 * y 1) + x 1 * y 4 - x 4 * y 1]
    bracket (bracket ![1, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 0]) ![0, 0, 1, 0, 0, 0] ≠
      bracket (bracket ![1, 0, 0, 0, 0, 0] ![0, 0, 1, 0, 0, 0]) ![0, 1, 0, 0, 0, 0] +
        bracket ![1, 0, 0, 0, 0, 0] (bracket ![0, 1, 0, 0, 0, 0] ![0, 0, 1, 0, 0, 0]) := by
  intro bracket; exact not_rightLeibniz_of_123 bracket (by simpa [bracket] using ha)

/-- Bilinear bracket specification for Table 7 `L₂₃` at `a = 0` (`main.tex:875-879`). -/
@[expose] def table7L23Mul (F : Type u) [Field F] (a b : Fin 6 → F) : Fin 6 → F :=
  ![0, 0, a 0 * b 1 - a 1 * b 0, a 0 * b 2 - a 2 * b 0, a 1 * b 2 - a 2 * b 1,
    a 0 * b 0 + a 0 * b 3 - a 3 * b 0 + a 1 * b 4 - a 4 * b 1]

/-- `BracketSpec` for Table 7 `L₂₃` (at `a = 0`). -/
@[expose] def table7L23Spec (F : Type u) [Field F] : BracketSpec F 6 where
  mul := table7L23Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table7L23Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table7L23Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table7L23Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table7L23Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table7L23Mul] <;> ring

/-- Table 7 `L₂₃` (at `a = 0`): `6`-dimensional nilpotent right Leibniz algebra
(`main.tex:875-879`). -/
abbrev Table7L23 (F : Type u) [Field F] := SpecAlgebra (table7L23Spec F)

namespace Table7L23
variable {F : Type u} [Field F]
theorem finrank_eq : Module.finrank F (Table7L23 F) = 6 := SpecAlgebra.finrank_eq
theorem isNilpotent : RightLeibnizAlgebra.IsNilpotent F (Table7L23 F) :=
  SpecAlgebra.isNilpotent_of_triang _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a _ h0 h1 ↦ by simp [table7L23Spec, table7L23Mul, h0, h1])
    (fun a _ h0 _ h2 ↦ by simp [table7L23Spec, table7L23Mul, h0, h2])
    (fun a _ _ h1 h2 _ ↦ by simp [table7L23Spec, table7L23Mul, h1, h2])
    (fun a _ h0 h1 _ h3 h4 ↦ by simp [table7L23Spec, table7L23Mul, h0, h1, h3, h4])
private lemma four_le_beta : 4 ≤ beta F (Table7L23 F) :=
  four_le_beta_01 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha0 ha1 hb0 hb1 ↦ by
      ext i; fin_cases i <;> simp [table7L23Spec, table7L23Mul, ha0, ha1, hb0, hb1])
private lemma alpha_le_four : alpha F (Table7L23 F) ≤ 4 := by
  refine SpecAlgebra.alpha_le_four_of_e3_bracket _ (fun _ _ ↦ rfl) ?_
  intro c₁ c₂ v _ h3 _ _
  exact ⟨by simpa [table7L23Spec, table7L23Mul, v] using congrFun h3 3,
    by simpa [table7L23Spec, table7L23Mul, v] using congrFun h3 4⟩
theorem alpha_eq : alpha F (Table7L23 F) = 4 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_four four_le_beta
theorem beta_eq : beta F (Table7L23 F) = 4 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_four four_le_beta
end Table7L23

/-- Bilinear bracket specification for Table 7 `L₂₄` (`main.tex:881-884`). -/
@[expose] def table7L24Mul (F : Type u) [Field F] (a b : Fin 6 → F) : Fin 6 → F :=
  ![0, 0, a 0 * b 1 - a 1 * b 0, a 0 * b 2 - a 2 * b 0, a 1 * b 2 - a 2 * b 1,
    a 0 * b 0 + a 1 * b 1 + a 1 * b 3 - a 3 * b 1 + a 0 * b 4 - a 4 * b 0]

/-- `BracketSpec` for Table 7 `L₂₄`. -/
@[expose] def table7L24Spec (F : Type u) [Field F] : BracketSpec F 6 where
  mul := table7L24Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table7L24Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table7L24Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table7L24Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table7L24Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table7L24Mul] <;> ring

/-- Table 7 `L₂₄`: `6`-dimensional nilpotent right Leibniz algebra (`main.tex:881-884`). -/
abbrev Table7L24 (F : Type u) [Field F] := SpecAlgebra (table7L24Spec F)

namespace Table7L24
variable {F : Type u} [Field F]
theorem finrank_eq : Module.finrank F (Table7L24 F) = 6 := SpecAlgebra.finrank_eq
theorem isNilpotent : RightLeibnizAlgebra.IsNilpotent F (Table7L24 F) :=
  SpecAlgebra.isNilpotent_of_triang _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a _ h0 h1 ↦ by simp [table7L24Spec, table7L24Mul, h0, h1])
    (fun a _ h0 _ h2 ↦ by simp [table7L24Spec, table7L24Mul, h0, h2])
    (fun a _ _ h1 h2 _ ↦ by simp [table7L24Spec, table7L24Mul, h1, h2])
    (fun a _ h0 h1 _ h3 h4 ↦ by simp [table7L24Spec, table7L24Mul, h0, h1, h3, h4])
private lemma four_le_beta : 4 ≤ beta F (Table7L24 F) :=
  four_le_beta_01 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha0 ha1 hb0 hb1 ↦ by
      ext i; fin_cases i <;> simp [table7L24Spec, table7L24Mul, ha0, ha1, hb0, hb1])
private lemma alpha_le_four : alpha F (Table7L24 F) ≤ 4 := by
  refine SpecAlgebra.alpha_le_four_of_e3_bracket _ (fun _ _ ↦ rfl) ?_
  intro c₁ c₂ v _ h3 _ _
  exact ⟨by simpa [table7L24Spec, table7L24Mul, v] using congrFun h3 3,
    by simpa [table7L24Spec, table7L24Mul, v] using congrFun h3 4⟩
theorem alpha_eq : alpha F (Table7L24 F) = 4 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_four four_le_beta
theorem beta_eq : beta F (Table7L24 F) = 4 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_four four_le_beta
end Table7L24

/-- Printed bracket of Table 7 `L₂₅^{a,b}` (`main.tex:886-889`) fails the right Leibniz identity
on `(e₁, e₂, e₃)` whenever `b ≠ 0` (`diff = -b * e₆`). -/
theorem table7L25_not_rightLeibniz (F : Type u) [Field F] (a : F) {b : F} (hb : b ≠ 0) :
    let bracket : (Fin 6 → F) → (Fin 6 → F) → (Fin 6 → F) := fun x y ↦
      ![0, 0, x 0 * y 1 - x 1 * y 0, x 0 * y 2 - x 2 * y 0, x 1 * y 2 - x 2 * y 1,
        x 0 * y 0 + x 1 * y 1 + a * (x 0 * y 3 - x 3 * y 0) +
          b * (x 0 * y 4 - x 4 * y 0) + x 1 * y 4 - x 4 * y 1]
    bracket (bracket ![1, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 0]) ![0, 0, 1, 0, 0, 0] ≠
      bracket (bracket ![1, 0, 0, 0, 0, 0] ![0, 0, 1, 0, 0, 0]) ![0, 1, 0, 0, 0, 0] +
        bracket ![1, 0, 0, 0, 0, 0] (bracket ![0, 1, 0, 0, 0, 0] ![0, 0, 1, 0, 0, 0]) := by
  intro bracket; exact not_rightLeibniz_of_123 bracket (by simpa [bracket] using hb.symm)

/-- Bilinear bracket specification for Table 7 `L₂₅^a` at `b = 0` (`main.tex:886-889`). -/
@[expose] def table7L25Mul {F : Type u} [Field F] (a : F) (x y : Fin 6 → F) : Fin 6 → F :=
  ![0, 0, x 0 * y 1 - x 1 * y 0, x 0 * y 2 - x 2 * y 0, x 1 * y 2 - x 2 * y 1,
    x 0 * y 0 + x 1 * y 1 + a * (x 0 * y 3 - x 3 * y 0) + x 1 * y 4 - x 4 * y 1]

/-- `BracketSpec` for Table 7 `L₂₅^a` (at `b = 0`). -/
@[expose] def table7L25Spec (F : Type u) [Field F] (a : F) : BracketSpec F 6 where
  mul := table7L25Mul a
  add_mul := by intro x y z; ext i; fin_cases i <;> simp [table7L25Mul] <;> ring
  mul_add := by intro x y z; ext i; fin_cases i <;> simp [table7L25Mul] <;> ring
  smul_mul := by intro r x y; ext i; fin_cases i <;> simp [table7L25Mul] <;> ring
  mul_smul := by intro r x y; ext i; fin_cases i <;> simp [table7L25Mul] <;> ring
  mul_leibniz := by intro x y z; ext i; fin_cases i <;> simp [table7L25Mul] <;> ring

/-- Table 7 `L₂₅^a` (at `b = 0`): `6`-dimensional nilpotent right Leibniz algebra
(`main.tex:886-889`). -/
abbrev Table7L25 (F : Type u) [Field F] (a : F) := SpecAlgebra (table7L25Spec F a)

namespace Table7L25
variable {F : Type u} [Field F] {a : F}
theorem finrank_eq : Module.finrank F (Table7L25 F a) = 6 := SpecAlgebra.finrank_eq
theorem isNilpotent : RightLeibnizAlgebra.IsNilpotent F (Table7L25 F a) :=
  SpecAlgebra.isNilpotent_of_triang _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun x _ h0 h1 ↦ by simp [table7L25Spec, table7L25Mul, h0, h1])
    (fun x _ h0 _ h2 ↦ by simp [table7L25Spec, table7L25Mul, h0, h2])
    (fun x _ _ h1 h2 _ ↦ by simp [table7L25Spec, table7L25Mul, h1, h2])
    (fun x _ h0 h1 _ h3 h4 ↦ by simp [table7L25Spec, table7L25Mul, h0, h1, h3, h4])
private lemma four_le_beta : 4 ≤ beta F (Table7L25 F a) :=
  four_le_beta_01 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun x y hx0 hx1 hy0 hy1 ↦ by
      ext i; fin_cases i <;> simp [table7L25Spec, table7L25Mul, hx0, hx1, hy0, hy1])
private lemma alpha_le_four : alpha F (Table7L25 F a) ≤ 4 := by
  refine SpecAlgebra.alpha_le_four_of_e3_bracket _ (fun _ _ ↦ rfl) ?_
  intro c₁ c₂ v _ h3 _ _
  exact ⟨by simpa [table7L25Spec, table7L25Mul, v] using congrFun h3 3,
    by simpa [table7L25Spec, table7L25Mul, v] using congrFun h3 4⟩
theorem alpha_eq : alpha F (Table7L25 F a) = 4 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_four four_le_beta
theorem beta_eq : beta F (Table7L25 F a) = 4 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_four four_le_beta
end Table7L25

/-- Bilinear bracket specification for Table 7 `L₂₆` (`main.tex:891-894`). -/
@[expose] def table7L26Mul (F : Type u) [Field F] (a b : Fin 6 → F) : Fin 6 → F :=
  ![0, 0, a 0 * b 1 - a 1 * b 0, a 0 * b 2 - a 2 * b 0, a 0 * b 3 - a 3 * b 0,
    a 0 * b 0 + a 0 * b 4 - a 4 * b 0]

/-- `BracketSpec` for Table 7 `L₂₆`. -/
@[expose] def table7L26Spec (F : Type u) [Field F] : BracketSpec F 6 where
  mul := table7L26Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table7L26Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table7L26Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table7L26Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table7L26Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table7L26Mul] <;> ring

/-- Table 7 `L₂₆`: `6`-dimensional nilpotent right Leibniz algebra (`main.tex:891-894`). -/
abbrev Table7L26 (F : Type u) [Field F] := SpecAlgebra (table7L26Spec F)

namespace Table7L26
variable {F : Type u} [Field F]
theorem finrank_eq : Module.finrank F (Table7L26 F) = 6 := SpecAlgebra.finrank_eq
theorem isNilpotent : RightLeibnizAlgebra.IsNilpotent F (Table7L26 F) :=
  SpecAlgebra.isNilpotent_of_triang _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a _ h0 h1 ↦ by simp [table7L26Spec, table7L26Mul, h0, h1])
    (fun a _ h0 _ h2 ↦ by simp [table7L26Spec, table7L26Mul, h0, h2])
    (fun a _ h0 _ _ h3 ↦ by simp [table7L26Spec, table7L26Mul, h0, h3])
    (fun a _ h0 _ _ _ h4 ↦ by simp [table7L26Spec, table7L26Mul, h0, h4])
private lemma five_le_beta : 5 ≤ beta F (Table7L26 F) := by
  refine le_trans (by decide) (SpecAlgebra.card_le_beta_of_coord_ideal _
    (fun i : Fin 6 ↦ i = 0) ?_ ?_ ?_)
  · intro _ _ _ i hi; subst hi; rfl
  · intro _ _ _ i hi; subst hi; rfl
  · intro a b ha hb; ext i; fin_cases i <;>
      simp [table7L26Spec, table7L26Mul, ha 0 rfl, hb 0 rfl]
private lemma alpha_le_five : alpha F (Table7L26 F) ≤ 5 :=
  SpecAlgebra.alpha_le_pred_of_nonabelian _
    ⟨![1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], fun h ↦
      one_ne_zero (α := F) (by simpa [table7L26Spec, table7L26Mul] using congrFun h 5)⟩
theorem alpha_eq : alpha F (Table7L26 F) = 5 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_five five_le_beta
theorem beta_eq : beta F (Table7L26 F) = 5 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_five five_le_beta
end Table7L26

/-- Bilinear bracket specification for Table 7 `L₂₇` (`main.tex:896-899`). -/
@[expose] def table7L27Mul (F : Type u) [Field F] (a b : Fin 6 → F) : Fin 6 → F :=
  ![0, 0, a 0 * b 1 - a 1 * b 0, a 0 * b 2 - a 2 * b 0, a 0 * b 3 - a 3 * b 0,
    a 0 * b 0 + a 1 * b 2 - a 2 * b 1 + a 0 * b 4 - a 4 * b 0]

/-- `BracketSpec` for Table 7 `L₂₇`. -/
@[expose] def table7L27Spec (F : Type u) [Field F] : BracketSpec F 6 where
  mul := table7L27Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table7L27Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table7L27Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table7L27Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table7L27Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table7L27Mul] <;> ring

/-- Table 7 `L₂₇`: `6`-dimensional nilpotent right Leibniz algebra (`main.tex:896-899`). -/
abbrev Table7L27 (F : Type u) [Field F] := SpecAlgebra (table7L27Spec F)

namespace Table7L27
variable {F : Type u} [Field F]
theorem finrank_eq : Module.finrank F (Table7L27 F) = 6 := SpecAlgebra.finrank_eq
theorem isNilpotent : RightLeibnizAlgebra.IsNilpotent F (Table7L27 F) :=
  SpecAlgebra.isNilpotent_of_triang _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a _ h0 h1 ↦ by simp [table7L27Spec, table7L27Mul, h0, h1])
    (fun a _ h0 _ h2 ↦ by simp [table7L27Spec, table7L27Mul, h0, h2])
    (fun a _ h0 _ _ h3 ↦ by simp [table7L27Spec, table7L27Mul, h0, h3])
    (fun a _ h0 h1 h2 _ h4 ↦ by simp [table7L27Spec, table7L27Mul, h0, h1, h2, h4])
private lemma four_le_beta : 4 ≤ beta F (Table7L27 F) :=
  four_le_beta_01 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha0 ha1 hb0 hb1 ↦ by
      ext i; fin_cases i <;> simp [table7L27Spec, table7L27Mul, ha0, ha1, hb0, hb1])
private lemma alpha_le_four : alpha F (Table7L27 F) ≤ 4 := by
  refine SpecAlgebra.alpha_le_four_of_e3_bracket _ (fun _ _ ↦ rfl) ?_
  intro c₁ c₂ v _ h3 _ _
  exact ⟨by simpa [table7L27Spec, table7L27Mul, v] using congrFun h3 3,
    by simpa [table7L27Spec, table7L27Mul, v] using congrFun h3 5⟩
theorem alpha_eq : alpha F (Table7L27 F) = 4 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_four four_le_beta
theorem beta_eq : beta F (Table7L27 F) = 4 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_four four_le_beta
end Table7L27

/-- Bilinear bracket specification for Table 7 `L₂₈` (`main.tex:901-906`). -/
@[expose] def table7L28Mul (F : Type u) [Field F] (a b : Fin 6 → F) : Fin 6 → F :=
  ![0, 0, a 0 * b 1 - a 1 * b 0, a 0 * b 2 - a 2 * b 0,
    a 1 * b 2 - a 2 * b 1 + a 0 * b 3 - a 3 * b 0,
    a 0 * b 0 + a 1 * b 3 - a 3 * b 1 + a 0 * b 4 - a 4 * b 0]

/-- `BracketSpec` for Table 7 `L₂₈`. -/
@[expose] def table7L28Spec (F : Type u) [Field F] : BracketSpec F 6 where
  mul := table7L28Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table7L28Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table7L28Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table7L28Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table7L28Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table7L28Mul] <;> ring

/-- Table 7 `L₂₈`: `6`-dimensional nilpotent right Leibniz algebra (`main.tex:901-906`). -/
abbrev Table7L28 (F : Type u) [Field F] := SpecAlgebra (table7L28Spec F)

namespace Table7L28
variable {F : Type u} [Field F]
theorem finrank_eq : Module.finrank F (Table7L28 F) = 6 := SpecAlgebra.finrank_eq
theorem isNilpotent : RightLeibnizAlgebra.IsNilpotent F (Table7L28 F) :=
  SpecAlgebra.isNilpotent_of_triang _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a _ h0 h1 ↦ by simp [table7L28Spec, table7L28Mul, h0, h1])
    (fun a _ h0 _ h2 ↦ by simp [table7L28Spec, table7L28Mul, h0, h2])
    (fun a _ h0 h1 h2 h3 ↦ by simp [table7L28Spec, table7L28Mul, h0, h1, h2, h3])
    (fun a _ h0 h1 _ h3 h4 ↦ by simp [table7L28Spec, table7L28Mul, h0, h1, h3, h4])
private lemma four_le_beta : 4 ≤ beta F (Table7L28 F) :=
  four_le_beta_01 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha0 ha1 hb0 hb1 ↦ by
      ext i; fin_cases i <;> simp [table7L28Spec, table7L28Mul, ha0, ha1, hb0, hb1])
private lemma alpha_le_four : alpha F (Table7L28 F) ≤ 4 := by
  refine SpecAlgebra.alpha_le_four_of_e3_bracket _ (fun _ _ ↦ rfl) ?_
  intro c₁ c₂ v _ h3 _ _
  exact ⟨by simpa [table7L28Spec, table7L28Mul, v] using congrFun h3 3,
    by simpa [table7L28Spec, table7L28Mul, v] using congrFun h3 4⟩
theorem alpha_eq : alpha F (Table7L28 F) = 4 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_four four_le_beta
theorem beta_eq : beta F (Table7L28 F) = 4 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_four four_le_beta
end Table7L28

/-- Printed bracket of Table 7 `L₂₉` (`main.tex:908-911`) fails the right Leibniz identity on
`(e₁, e₂, e₄)` over every field `F` (`diff = e₆ ≠ 0`). -/
theorem table7L29_not_rightLeibniz (F : Type u) [Field F] :
    let bracket : (Fin 6 → F) → (Fin 6 → F) → (Fin 6 → F) := fun a b ↦
      ![0, 0, a 0 * b 1 - a 1 * b 0, a 0 * b 2 - a 2 * b 0, a 0 * b 3 - a 3 * b 0,
        a 0 * b 0 + a 1 * b 4 - a 4 * b 1]
    bracket (bracket ![1, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 0]) ![0, 0, 0, 1, 0, 0] ≠
      bracket (bracket ![1, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 0]) ![0, 1, 0, 0, 0, 0] +
        bracket ![1, 0, 0, 0, 0, 0] (bracket ![0, 1, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 0]) := by
  intro bracket; exact not_rightLeibniz_of_124 bracket (by simp [bracket])

/-- Printed bracket of Table 7 `L₃₀` (`main.tex:913-917`) fails the right Leibniz identity on
`(e₁, e₂, e₄)` over every field `F` (`diff = e₆ ≠ 0`). -/
theorem table7L30_not_rightLeibniz (F : Type u) [Field F] :
    let bracket : (Fin 6 → F) → (Fin 6 → F) → (Fin 6 → F) := fun a b ↦
      ![0, 0, a 0 * b 1 - a 1 * b 0, a 0 * b 2 - a 2 * b 0,
        a 1 * b 2 - a 2 * b 1 + a 0 * b 3 - a 3 * b 0, a 0 * b 0 + a 1 * b 4 - a 4 * b 1]
    bracket (bracket ![1, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 0]) ![0, 0, 0, 1, 0, 0] ≠
      bracket (bracket ![1, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 0]) ![0, 1, 0, 0, 0, 0] +
        bracket ![1, 0, 0, 0, 0, 0] (bracket ![0, 1, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 0]) := by
  intro bracket; exact not_rightLeibniz_of_124 bracket (by simp [bracket])

end Table7

section Table8

/-! ### Table 8 (`L₃₁`--`L₃₈`) -/

/-- Bilinear bracket specification for Table 8 `L₃₁` (`main.tex:932-936`). -/
@[expose] def table8L31Mul (F : Type u) [Field F] (a b : Fin 6 → F) : Fin 6 → F :=
  ![0, 0, a 0 * b 1 - a 1 * b 0, a 1 * b 2 - a 2 * b 1, a 1 * b 3 - a 3 * b 1,
    a 0 * b 0 + a 1 * b 4 - a 4 * b 1]

/-- `BracketSpec` for Table 8 `L₃₁`. -/
@[expose] def table8L31Spec (F : Type u) [Field F] : BracketSpec F 6 where
  mul := table8L31Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table8L31Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table8L31Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table8L31Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table8L31Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table8L31Mul] <;> ring

/-- Table 8 `L₃₁`: `6`-dimensional nilpotent right Leibniz algebra (`main.tex:932-936`). -/
abbrev Table8L31 (F : Type u) [Field F] := SpecAlgebra (table8L31Spec F)

namespace Table8L31
variable {F : Type u} [Field F]
theorem finrank_eq : Module.finrank F (Table8L31 F) = 6 := SpecAlgebra.finrank_eq
theorem isNilpotent : RightLeibnizAlgebra.IsNilpotent F (Table8L31 F) :=
  SpecAlgebra.isNilpotent_of_triang _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a _ h0 h1 ↦ by simp [table8L31Spec, table8L31Mul, h0, h1])
    (fun a _ _ h1 h2 ↦ by simp [table8L31Spec, table8L31Mul, h1, h2])
    (fun a _ _ h1 _ h3 ↦ by simp [table8L31Spec, table8L31Mul, h1, h3])
    (fun a _ h0 h1 _ _ h4 ↦ by simp [table8L31Spec, table8L31Mul, h0, h1, h4])
private lemma four_le_beta : 4 ≤ beta F (Table8L31 F) :=
  four_le_beta_01 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha0 ha1 hb0 hb1 ↦ by
      ext i; fin_cases i <;> simp [table8L31Spec, table8L31Mul, ha0, ha1, hb0, hb1])
private lemma alpha_le_four : alpha F (Table8L31 F) ≤ 4 := by
  refine SpecAlgebra.alpha_le_four_of_e3_bracket _ (fun _ _ ↦ rfl) ?_
  intro c₁ c₂ v hvv h3 _ _
  have h5' : c₁ * c₁ = 0 := by simpa [table8L31Spec, table8L31Mul, v] using congrFun hvv 5
  exact ⟨mul_self_eq_zero.mp h5',
    by simpa [table8L31Spec, table8L31Mul, v] using congrFun h3 3⟩
theorem alpha_eq : alpha F (Table8L31 F) = 4 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_four four_le_beta
theorem beta_eq : beta F (Table8L31 F) = 4 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_four four_le_beta
end Table8L31

/-- Bilinear bracket specification for Table 8 `L₃₂` (`main.tex:938-942`). -/
@[expose] def table8L32Mul (F : Type u) [Field F] (a b : Fin 6 → F) : Fin 6 → F :=
  ![0, 0, a 0 * b 1 - a 1 * b 0, a 1 * b 2 - a 2 * b 1, a 1 * b 3 - a 3 * b 1,
    a 0 * b 0 + a 0 * b 2 - a 2 * b 0 + a 1 * b 4 - a 4 * b 1]

/-- `BracketSpec` for Table 8 `L₃₂`. -/
@[expose] def table8L32Spec (F : Type u) [Field F] : BracketSpec F 6 where
  mul := table8L32Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table8L32Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table8L32Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table8L32Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table8L32Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table8L32Mul] <;> ring

/-- Table 8 `L₃₂`: `6`-dimensional nilpotent right Leibniz algebra (`main.tex:938-942`). -/
abbrev Table8L32 (F : Type u) [Field F] := SpecAlgebra (table8L32Spec F)

namespace Table8L32
variable {F : Type u} [Field F]
theorem finrank_eq : Module.finrank F (Table8L32 F) = 6 := SpecAlgebra.finrank_eq
theorem isNilpotent : RightLeibnizAlgebra.IsNilpotent F (Table8L32 F) :=
  SpecAlgebra.isNilpotent_of_triang _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a _ h0 h1 ↦ by simp [table8L32Spec, table8L32Mul, h0, h1])
    (fun a _ _ h1 h2 ↦ by simp [table8L32Spec, table8L32Mul, h1, h2])
    (fun a _ _ h1 _ h3 ↦ by simp [table8L32Spec, table8L32Mul, h1, h3])
    (fun a _ h0 h1 h2 _ h4 ↦ by simp [table8L32Spec, table8L32Mul, h0, h1, h2, h4])
private lemma four_le_beta : 4 ≤ beta F (Table8L32 F) :=
  four_le_beta_01 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha0 ha1 hb0 hb1 ↦ by
      ext i; fin_cases i <;> simp [table8L32Spec, table8L32Mul, ha0, ha1, hb0, hb1])
private lemma alpha_le_four : alpha F (Table8L32 F) ≤ 4 := by
  refine SpecAlgebra.alpha_le_four_of_e3_bracket _ (fun _ _ ↦ rfl) ?_
  intro c₁ c₂ v _ h3 _ _
  exact ⟨by simpa [table8L32Spec, table8L32Mul, v] using congrFun h3 5,
    by simpa [table8L32Spec, table8L32Mul, v] using congrFun h3 3⟩
theorem alpha_eq : alpha F (Table8L32 F) = 4 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_four four_le_beta
theorem beta_eq : beta F (Table8L32 F) = 4 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_four four_le_beta
end Table8L32

/-- Bilinear bracket specification for Table 8 `L₃₃` (`main.tex:944-949`). -/
@[expose] def table8L33Mul (F : Type u) [Field F] (a b : Fin 6 → F) : Fin 6 → F :=
  ![0, 0, a 0 * b 1 - a 1 * b 0, a 1 * b 2 - a 2 * b 1,
    a 0 * b 2 - a 2 * b 0 + a 1 * b 3 - a 3 * b 1,
    a 0 * b 0 + a 0 * b 3 - a 3 * b 0 + a 1 * b 4 - a 4 * b 1]

/-- `BracketSpec` for Table 8 `L₃₃`. -/
@[expose] def table8L33Spec (F : Type u) [Field F] : BracketSpec F 6 where
  mul := table8L33Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table8L33Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table8L33Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table8L33Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table8L33Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table8L33Mul] <;> ring

/-- Table 8 `L₃₃`: `6`-dimensional nilpotent right Leibniz algebra (`main.tex:944-949`). -/
abbrev Table8L33 (F : Type u) [Field F] := SpecAlgebra (table8L33Spec F)

namespace Table8L33
variable {F : Type u} [Field F]
theorem finrank_eq : Module.finrank F (Table8L33 F) = 6 := SpecAlgebra.finrank_eq
theorem isNilpotent : RightLeibnizAlgebra.IsNilpotent F (Table8L33 F) :=
  SpecAlgebra.isNilpotent_of_triang _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a _ h0 h1 ↦ by simp [table8L33Spec, table8L33Mul, h0, h1])
    (fun a _ _ h1 h2 ↦ by simp [table8L33Spec, table8L33Mul, h1, h2])
    (fun a _ h0 h1 h2 h3 ↦ by simp [table8L33Spec, table8L33Mul, h0, h1, h2, h3])
    (fun a _ h0 h1 _ h3 h4 ↦ by simp [table8L33Spec, table8L33Mul, h0, h1, h3, h4])
private lemma four_le_beta : 4 ≤ beta F (Table8L33 F) :=
  four_le_beta_01 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha0 ha1 hb0 hb1 ↦ by
      ext i; fin_cases i <;> simp [table8L33Spec, table8L33Mul, ha0, ha1, hb0, hb1])
private lemma alpha_le_four : alpha F (Table8L33 F) ≤ 4 := by
  refine SpecAlgebra.alpha_le_four_of_e3_bracket _ (fun _ _ ↦ rfl) ?_
  intro c₁ c₂ v _ h3 _ _
  exact ⟨by simpa [table8L33Spec, table8L33Mul, v] using congrFun h3 4,
    by simpa [table8L33Spec, table8L33Mul, v] using congrFun h3 3⟩
theorem alpha_eq : alpha F (Table8L33 F) = 4 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_four four_le_beta
theorem beta_eq : beta F (Table8L33 F) = 4 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_four four_le_beta
end Table8L33

/-- Printed bracket of Table 8 `L₃₄` (`main.tex:951-955`) fails the right Leibniz identity on
`(e₁, e₂, e₄)` over every field `F` (`diff = -e₆ ≠ 0`). -/
theorem table8L34_not_rightLeibniz (F : Type u) [Field F] :
    let bracket : (Fin 6 → F) → (Fin 6 → F) → (Fin 6 → F) := fun a b ↦
      ![0, 0, a 0 * b 1 - a 1 * b 0, a 1 * b 2 - a 2 * b 1, a 1 * b 3 - a 3 * b 1,
        a 0 * b 0 + a 0 * b 4 - a 4 * b 0]
    bracket (bracket ![1, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 0]) ![0, 0, 0, 1, 0, 0] ≠
      bracket (bracket ![1, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 0]) ![0, 1, 0, 0, 0, 0] +
        bracket ![1, 0, 0, 0, 0, 0] (bracket ![0, 1, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 0]) := by
  intro bracket; exact not_rightLeibniz_of_124 bracket (by simp [bracket])

/-- Printed bracket of Table 8 `L₃₅` (`main.tex:957-961`) fails the right Leibniz identity on
`(e₁, e₂, e₄)` over every field `F` (`diff = -e₆ ≠ 0`). -/
theorem table8L35_not_rightLeibniz (F : Type u) [Field F] :
    let bracket : (Fin 6 → F) → (Fin 6 → F) → (Fin 6 → F) := fun a b ↦
      ![0, 0, a 0 * b 1 - a 1 * b 0, a 1 * b 2 - a 2 * b 1,
        a 0 * b 3 - a 3 * b 0 + a 1 * b 3 - a 3 * b 1, a 0 * b 0 + a 0 * b 4 - a 4 * b 0]
    bracket (bracket ![1, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 0]) ![0, 0, 0, 1, 0, 0] ≠
      bracket (bracket ![1, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 0]) ![0, 1, 0, 0, 0, 0] +
        bracket ![1, 0, 0, 0, 0, 0] (bracket ![0, 1, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 0]) := by
  intro bracket; exact not_rightLeibniz_of_124 bracket (by simp [bracket])

/-- Printed bracket of Table 8 `L₃₆^a` (`main.tex:963-968`) fails the right Leibniz identity on
`(e₁, e₂, e₄)` over every field `F` and every `a : F` (`diff = -e₆ ≠ 0`). -/
theorem table8L36_not_rightLeibniz (F : Type u) [Field F] (a : F) :
    let bracket : (Fin 6 → F) → (Fin 6 → F) → (Fin 6 → F) := fun x y ↦
      ![0, 0, x 0 * y 1 - x 1 * y 0, x 1 * y 2 - x 2 * y 1,
        a * (x 0 * y 2 - x 2 * y 0) + x 1 * y 3 - x 3 * y 1,
        x 0 * y 0 + x 0 * y 4 - x 4 * y 0 + x 1 * y 4 - x 4 * y 1]
    bracket (bracket ![1, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 0]) ![0, 0, 0, 1, 0, 0] ≠
      bracket (bracket ![1, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 0]) ![0, 1, 0, 0, 0, 0] +
        bracket ![1, 0, 0, 0, 0, 0] (bracket ![0, 1, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 0]) := by
  intro bracket; exact not_rightLeibniz_of_124 bracket (by simp [bracket])

/-- Bilinear bracket specification for Table 8 `L₃₇^a` (`main.tex:970-974`). -/
@[expose] def table8L37Mul {F : Type u} [Field F] (a : F) (x y : Fin 6 → F) : Fin 6 → F :=
  ![0, 0, x 0 * y 1 - x 1 * y 0, x 0 * y 2 - x 2 * y 0, x 0 * y 3 - x 3 * y 0,
    x 0 * y 0 + x 1 * y 1 + a * (x 1 * y 2 - x 2 * y 1) + x 0 * y 4 - x 4 * y 0]

/-- `BracketSpec` for Table 8 `L₃₇^a`. -/
@[expose] def table8L37Spec (F : Type u) [Field F] (a : F) : BracketSpec F 6 where
  mul := table8L37Mul a
  add_mul := by intro x y z; ext i; fin_cases i <;> simp [table8L37Mul] <;> ring
  mul_add := by intro x y z; ext i; fin_cases i <;> simp [table8L37Mul] <;> ring
  smul_mul := by intro r x y; ext i; fin_cases i <;> simp [table8L37Mul] <;> ring
  mul_smul := by intro r x y; ext i; fin_cases i <;> simp [table8L37Mul] <;> ring
  mul_leibniz := by intro x y z; ext i; fin_cases i <;> simp [table8L37Mul] <;> ring

/-- Table 8 `L₃₇^a`: `6`-dimensional nilpotent right Leibniz algebra (`main.tex:970-974`). -/
abbrev Table8L37 (F : Type u) [Field F] (a : F) := SpecAlgebra (table8L37Spec F a)

namespace Table8L37
variable {F : Type u} [Field F] {a : F}
theorem finrank_eq : Module.finrank F (Table8L37 F a) = 6 := SpecAlgebra.finrank_eq
theorem isNilpotent : RightLeibnizAlgebra.IsNilpotent F (Table8L37 F a) :=
  SpecAlgebra.isNilpotent_of_triang _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun x _ h0 h1 ↦ by simp [table8L37Spec, table8L37Mul, h0, h1])
    (fun x _ h0 _ h2 ↦ by simp [table8L37Spec, table8L37Mul, h0, h2])
    (fun x _ h0 _ _ h3 ↦ by simp [table8L37Spec, table8L37Mul, h0, h3])
    (fun x _ h0 h1 h2 _ h4 ↦ by simp [table8L37Spec, table8L37Mul, h0, h1, h2, h4])
private lemma four_le_beta : 4 ≤ beta F (Table8L37 F a) :=
  four_le_beta_01 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun x y hx0 hx1 hy0 hy1 ↦ by
      ext i; fin_cases i <;> simp [table8L37Spec, table8L37Mul, hx0, hx1, hy0, hy1])
private lemma alpha_le_four : alpha F (Table8L37 F a) ≤ 4 := by
  refine SpecAlgebra.alpha_le_four_of_e3_bracket _ (fun _ _ ↦ rfl) ?_
  intro c₁ c₂ v hvv h3 _ _
  have h3' : c₁ = 0 := by simpa [table8L37Spec, table8L37Mul, v] using congrFun h3 3
  have h5' : c₁ * c₁ + c₂ * c₂ = 0 := by
    simpa [table8L37Spec, table8L37Mul, v] using congrFun hvv 5
  rw [h3', zero_mul, zero_add] at h5'
  exact ⟨h3', mul_self_eq_zero.mp h5'⟩
theorem alpha_eq : alpha F (Table8L37 F a) = 4 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_four four_le_beta
theorem beta_eq : beta F (Table8L37 F a) = 4 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_four four_le_beta
end Table8L37

/-- Bilinear bracket specification for Table 8 `L₃₈^{a,b}` (`main.tex:976-982`). -/
@[expose] def table8L38Mul {F : Type u} [Field F] (a b : F) (x y : Fin 6 → F) : Fin 6 → F :=
  ![0, 0, x 0 * y 1 - x 1 * y 0, x 0 * y 2 - x 2 * y 0,
    x 1 * y 2 - x 2 * y 1 + x 0 * y 3 - x 3 * y 0,
    x 0 * y 0 + a * (x 1 * y 1) + b * (x 1 * y 2 - x 2 * y 1) +
      x 1 * y 3 - x 3 * y 1 + x 0 * y 4 - x 4 * y 0]

/-- `BracketSpec` for Table 8 `L₃₈^{a,b}`. -/
@[expose] def table8L38Spec (F : Type u) [Field F] (a b : F) : BracketSpec F 6 where
  mul := table8L38Mul a b
  add_mul := by intro x y z; ext i; fin_cases i <;> simp [table8L38Mul] <;> ring
  mul_add := by intro x y z; ext i; fin_cases i <;> simp [table8L38Mul] <;> ring
  smul_mul := by intro r x y; ext i; fin_cases i <;> simp [table8L38Mul] <;> ring
  mul_smul := by intro r x y; ext i; fin_cases i <;> simp [table8L38Mul] <;> ring
  mul_leibniz := by intro x y z; ext i; fin_cases i <;> simp [table8L38Mul] <;> ring

/-- Table 8 `L₃₈^{a,b}`: `6`-dimensional nilpotent right Leibniz algebra (`main.tex:976-982`). -/
abbrev Table8L38 (F : Type u) [Field F] (a b : F) := SpecAlgebra (table8L38Spec F a b)

namespace Table8L38
variable {F : Type u} [Field F] {a b : F}
theorem finrank_eq : Module.finrank F (Table8L38 F a b) = 6 := SpecAlgebra.finrank_eq
theorem isNilpotent : RightLeibnizAlgebra.IsNilpotent F (Table8L38 F a b) :=
  SpecAlgebra.isNilpotent_of_triang _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun x _ h0 h1 ↦ by simp [table8L38Spec, table8L38Mul, h0, h1])
    (fun x _ h0 _ h2 ↦ by simp [table8L38Spec, table8L38Mul, h0, h2])
    (fun x _ h0 h1 h2 h3 ↦ by simp [table8L38Spec, table8L38Mul, h0, h1, h2, h3])
    (fun x _ h0 h1 h2 h3 h4 ↦ by simp [table8L38Spec, table8L38Mul, h0, h1, h2, h3, h4])
private lemma four_le_beta : 4 ≤ beta F (Table8L38 F a b) :=
  four_le_beta_01 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun x y hx0 hx1 hy0 hy1 ↦ by
      ext i; fin_cases i <;> simp [table8L38Spec, table8L38Mul, hx0, hx1, hy0, hy1])
private lemma alpha_le_four : alpha F (Table8L38 F a b) ≤ 4 := by
  refine SpecAlgebra.alpha_le_four_of_e3_bracket _ (fun _ _ ↦ rfl) ?_
  intro c₁ c₂ v _ h3 _ _
  exact ⟨by simpa [table8L38Spec, table8L38Mul, v] using congrFun h3 3,
    by simpa [table8L38Spec, table8L38Mul, v] using congrFun h3 4⟩
theorem alpha_eq : alpha F (Table8L38 F a b) = 4 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_four four_le_beta
theorem beta_eq : beta F (Table8L38 F a b) = 4 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_four four_le_beta
end Table8L38

end Table8

section Table9

/-! ### Table 9 (`L₃₉`--`L₄₂`) -/

/-- Printed bracket of Table 9 `L₃₉^a` (`main.tex:998-1004`) fails the right Leibniz identity on
`(e₁, e₂, e₄)` over every field `F` and every `a : F` (`diff = e₆ ≠ 0`). -/
theorem table9L39_not_rightLeibniz (F : Type u) [Field F] (a : F) :
    let bracket : (Fin 6 → F) → (Fin 6 → F) → (Fin 6 → F) := fun x y ↦
      ![0, 0, x 0 * y 1 - x 1 * y 0, x 0 * y 2 - x 2 * y 0, x 0 * y 3 - x 3 * y 0,
        x 0 * y 0 + x 1 * y 1 + a * (x 0 * y 4 - x 4 * y 0) + x 1 * y 4 - x 4 * y 1]
    bracket (bracket ![1, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 0]) ![0, 0, 0, 1, 0, 0] ≠
      bracket (bracket ![1, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 0]) ![0, 1, 0, 0, 0, 0] +
        bracket ![1, 0, 0, 0, 0, 0] (bracket ![0, 1, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 0]) := by
  intro bracket; exact not_rightLeibniz_of_124 bracket (by simp [bracket])

/-- Printed bracket of Table 9 `L₄₀^{a,b}` (`main.tex:1006-1014`) fails the right Leibniz
identity on `(e₁, e₂, e₄)` over every field `F` and every `a, b : F` (`diff = e₆ ≠ 0`). -/
theorem table9L40_not_rightLeibniz (F : Type u) [Field F] (a b : F) :
    let bracket : (Fin 6 → F) → (Fin 6 → F) → (Fin 6 → F) := fun x y ↦
      ![0, 0, x 0 * y 1 - x 1 * y 0, x 0 * y 2 - x 2 * y 0,
        x 1 * y 2 - x 2 * y 1 + x 0 * y 3 - x 3 * y 0,
        x 0 * y 0 + a * (x 1 * y 1) + b * (x 1 * y 3 - x 3 * y 1 + x 0 * y 4 - x 4 * y 0) +
          x 1 * y 4 - x 4 * y 1]
    bracket (bracket ![1, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 0]) ![0, 0, 0, 1, 0, 0] ≠
      bracket (bracket ![1, 0, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 0]) ![0, 1, 0, 0, 0, 0] +
        bracket ![1, 0, 0, 0, 0, 0] (bracket ![0, 1, 0, 0, 0, 0] ![0, 0, 0, 1, 0, 0]) := by
  intro bracket; exact not_rightLeibniz_of_124 bracket (by simp [bracket])

/-- Printed bracket of Table 9 `L₄₁^{a,b}` (`main.tex:1016-1023`) fails the right Leibniz
identity on `(e₁, e₂, e₄)` whenever `i ≠ 0` (e.g., `i ^ 2 = -1`, `diff = -i * e₆`). -/
theorem table9L41_not_rightLeibniz (F : Type u) [Field F] {i : F} (hi : i ≠ 0) (a b : F) :
    let bracket : (Fin 6 → F) → (Fin 6 → F) → (Fin 6 → F) := fun x y ↦
      ![0, 0, x 0 * y 1 - x 1 * y 0,
        x 0 * y 2 - x 2 * y 0 + i * (x 1 * y 2 - x 2 * y 1),
        a * (x 1 * y 2 - x 2 * y 1) + x 0 * y 3 - x 3 * y 0 + i * (x 1 * y 3 - x 3 * y 1),
        x 0 * y 0 + x 1 * y 1 + b * (x 1 * y 3 - x 3 * y 1) + x 0 * y 4 - x 4 * y 0]
    let e₁ : Fin 6 → F := ![1, 0, 0, 0, 0, 0]; let e₂ : Fin 6 → F := ![0, 1, 0, 0, 0, 0]
    let e₄ : Fin 6 → F := ![0, 0, 0, 1, 0, 0]
    bracket (bracket e₁ e₂) e₄ ≠ bracket (bracket e₁ e₄) e₂ + bracket e₁ (bracket e₂ e₄) := by
  intro bracket e₁ e₂ e₄ heq
  have h5 := congrFun heq 5
  simp [bracket, e₁, e₂, e₄] at h5
  exact hi h5.symm

/-- Printed bracket of Table 9 `L₄₂^{a,b}` (`main.tex:1025-1033`) fails the right Leibniz
identity on `(e₁, e₂, e₃)` whenever `a ≠ b` (`diff = (a - b) * e₆`). -/
theorem table9L42_not_rightLeibniz (F : Type u) [Field F] (i : F) {a b : F} (hab : a ≠ b) :
    let bracket : (Fin 6 → F) → (Fin 6 → F) → (Fin 6 → F) := fun x y ↦
      ![0, 0, x 0 * y 1 - x 1 * y 0,
        x 0 * y 2 - x 2 * y 0 + i * (x 1 * y 2 - x 2 * y 1),
        a * (x 1 * y 2 - x 2 * y 1) + x 0 * y 3 - x 3 * y 0 + i * (x 1 * y 3 - x 3 * y 1),
        x 0 * y 0 + x 1 * y 1 + b * (x 1 * y 3 - x 3 * y 1) + x 0 * y 4 - x 4 * y 0 +
          i * (x 1 * y 4 - x 4 * y 1)]
    bracket (bracket ![1, 0, 0, 0, 0, 0] ![0, 1, 0, 0, 0, 0]) ![0, 0, 1, 0, 0, 0] ≠
      bracket (bracket ![1, 0, 0, 0, 0, 0] ![0, 0, 1, 0, 0, 0]) ![0, 1, 0, 0, 0, 0] +
        bracket ![1, 0, 0, 0, 0, 0] (bracket ![0, 1, 0, 0, 0, 0] ![0, 0, 1, 0, 0, 0]) := by
  intro bracket
  exact not_rightLeibniz_of_123 bracket (by
    intro h
    have h5 : (0 : F) = -b + a := by simpa [bracket] using h
    exact hab (by linear_combination -h5))

/-- Bilinear bracket specification for Table 9 `L₄₂^{a,a}` at `b = a` (`main.tex:1025-1033`). -/
@[expose] def table9L42Mul {F : Type u} [Field F] (i a : F) (x y : Fin 6 → F) : Fin 6 → F :=
  ![0, 0, x 0 * y 1 - x 1 * y 0,
    x 0 * y 2 - x 2 * y 0 + i * (x 1 * y 2 - x 2 * y 1),
    a * (x 1 * y 2 - x 2 * y 1) + x 0 * y 3 - x 3 * y 0 + i * (x 1 * y 3 - x 3 * y 1),
    x 0 * y 0 + x 1 * y 1 + a * (x 1 * y 3 - x 3 * y 1) + x 0 * y 4 - x 4 * y 0 +
      i * (x 1 * y 4 - x 4 * y 1)]

/-- `BracketSpec` for Table 9 `L₄₂^{a,a}` (at `b = a`). -/
@[expose] def table9L42Spec (F : Type u) [Field F] (i a : F) : BracketSpec F 6 where
  mul := table9L42Mul i a
  add_mul := by intro x y z; ext k; fin_cases k <;> simp [table9L42Mul] <;> ring
  mul_add := by intro x y z; ext k; fin_cases k <;> simp [table9L42Mul] <;> ring
  smul_mul := by intro r x y; ext k; fin_cases k <;> simp [table9L42Mul] <;> ring
  mul_smul := by intro r x y; ext k; fin_cases k <;> simp [table9L42Mul] <;> ring
  mul_leibniz := by intro x y z; ext k; fin_cases k <;> simp [table9L42Mul] <;> ring

/-- Table 9 `L₄₂^{a,a}` (at `b = a`): `6`-dimensional nilpotent right Leibniz algebra
(`main.tex:1025-1033`). Has `α = β = 4` when `a ≠ 0`, and `α = β = 5` when `a = 0, i ^ 2 = -1`. -/
abbrev Table9L42 (F : Type u) [Field F] (i a : F) := SpecAlgebra (table9L42Spec F i a)

namespace Table9L42
variable {F : Type u} [Field F] {i a : F}
theorem finrank_eq : Module.finrank F (Table9L42 F i a) = 6 := SpecAlgebra.finrank_eq
theorem isNilpotent : RightLeibnizAlgebra.IsNilpotent F (Table9L42 F i a) :=
  SpecAlgebra.isNilpotent_of_triang _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun x _ h0 h1 ↦ by simp [table9L42Spec, table9L42Mul, h0, h1])
    (fun x _ h0 h1 h2 ↦ by simp [table9L42Spec, table9L42Mul, h0, h1, h2])
    (fun x _ h0 h1 h2 h3 ↦ by simp [table9L42Spec, table9L42Mul, h0, h1, h2, h3])
    (fun x _ h0 h1 _ h3 h4 ↦ by simp [table9L42Spec, table9L42Mul, h0, h1, h3, h4])
private lemma four_le_beta : 4 ≤ beta F (Table9L42 F i a) :=
  four_le_beta_01 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun x y hx0 hx1 hy0 hy1 ↦ by
      ext k; fin_cases k <;> simp [table9L42Spec, table9L42Mul, hx0, hx1, hy0, hy1])
private lemma alpha_le_four (ha : a ≠ 0) : alpha F (Table9L42 F i a) ≤ 4 := by
  refine SpecAlgebra.alpha_le_four_of_e3_bracket _ (fun _ _ ↦ rfl) ?_
  intro c₁ c₂ v _ h3 _ _
  have h4' : a * c₂ = 0 := by simpa [table9L42Spec, table9L42Mul, v] using congrFun h3 4
  have hc₂ : c₂ = 0 := (mul_eq_zero.mp h4').resolve_left ha
  have h3' : c₁ + i * c₂ = 0 := by simpa [table9L42Spec, table9L42Mul, v] using congrFun h3 3
  rw [hc₂, mul_zero, add_zero] at h3'
  exact ⟨h3', hc₂⟩
theorem alpha_eq (ha : a ≠ 0) : alpha F (Table9L42 F i a) = 4 :=
  SpecAlgebra.alpha_eq_of_bounds (alpha_le_four ha) four_le_beta
theorem beta_eq (ha : a ≠ 0) : beta F (Table9L42 F i a) = 4 :=
  SpecAlgebra.beta_eq_of_bounds (alpha_le_four ha) four_le_beta
private lemma five_le_beta_of_zero (hi : i ^ 2 = -1) : 5 ≤ beta F (Table9L42 F i 0) := by
  let g : (Fin 6 → F) →ₗ[F] (Fin 1 → F) :=
    { toFun := fun x ↦ ![x 1 - i * x 0]
      map_add' := fun x y ↦ by ext k; fin_cases k; simp; ring
      map_smul' := fun c x ↦ by ext k; fin_cases k; simp; ring }
  refine SpecAlgebra.sub_le_beta_of_surj_ker_ideal _ g ?_ ?_ ?_ ?_
  · intro y; refine ⟨![0, y 0, 0, 0, 0, 0], ?_⟩; ext k; fin_cases k; simp [g]
  · intro x y _; ext k; fin_cases k; simp [g, table9L42Spec, table9L42Mul]
  · intro x y _; ext k; fin_cases k; simp [g, table9L42Spec, table9L42Mul]
  · intro x y hx hy
    have hx1 : x 1 = i * x 0 := sub_eq_zero.mp (congrFun hx 0)
    have hy1 : y 1 = i * y 0 := sub_eq_zero.mp (congrFun hy 0)
    ext k; fin_cases k <;> simp [table9L42Spec, table9L42Mul, hx1, hy1]
    all_goals ring_nf
    all_goals simp [hi]
private lemma alpha_le_five_of_zero : alpha F (Table9L42 F i 0) ≤ 5 :=
  SpecAlgebra.alpha_le_pred_of_nonabelian _
    ⟨![1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], fun h ↦
      one_ne_zero (α := F) (by simpa [table9L42Spec, table9L42Mul] using congrFun h 5)⟩
/-- At `a = b = 0` with `i ^ 2 = -1`, Table 9 `L₄₂^{0,0}` has `α = 5` (contradicting the
printed value `4`), since `span{e₁ + i e₂, e₃, e₄, e₅, e₆}` is a `5`-dimensional abelian ideal. -/
theorem alpha_eq_of_zero (hi : i ^ 2 = -1) : alpha F (Table9L42 F i 0) = 5 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_five_of_zero (five_le_beta_of_zero hi)
/-- At `a = b = 0` with `i ^ 2 = -1`, Table 9 `L₄₂^{0,0}` has `β = 5` (contradicting the
printed value `4`). -/
theorem beta_eq_of_zero (hi : i ^ 2 = -1) : beta F (Table9L42 F i 0) = 5 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_five_of_zero (five_le_beta_of_zero hi)
end Table9L42

end Table9

end Papers.arxiv_2105_06797
