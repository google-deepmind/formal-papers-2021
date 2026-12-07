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
# Section 5 Classification Tables 5 and 6 (`6`-Dimensional Nilpotent, Derived Codim `2`)

This module formalizes all 19 remaining entries of Tables 5 and 6 (`main.tex`, Section 5, lines
715--852) of Ceballos and Towers (`arXiv:2105.06797v1`) not already covered by
`Papers.arxiv_2105_06797.Table5L3` (`ClassificationTables.lean`), under standard Lean axioms:

- **Table 5** (`L_1`--`L_{10}`, lines 715--783):
  - `Table5L1`, `Table5L2`, `Table5L4`, `Table5L5`, `Table5L6`, `Table5L7`, `Table5L8`,
    `Table5L10` (`α = β = 4`).
  - `Table5L9` (`α = β = 5` whenever `i ^ 2 = -1`).
- **Table 6** (`L_{11}`--`L_{20}`, lines 787--852):
  - `Table6L11`, `Table6L12`, `Table6L13`, `Table6L14`, `Table6L15`, `Table6L16`, `Table6L17`,
    `Table6L18`, `Table6L19`, `Table6L20` (`α = β = 4`).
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

end Helpers

section Table5

/-! ### Table 5 (`L₁`, `L₂`, `L₄`--`L₁₀`) -/

/-- Bilinear bracket specification for Table 5 `L₁` (`main.tex:722-725`). -/
@[expose] def table5L1Mul (F : Type u) [Field F] (a b : Fin 6 → F) : Fin 6 → F :=
  ![0, 0, a 0 * b 1 - a 1 * b 0, a 0 * b 2 - a 2 * b 0, a 1 * b 2 - a 2 * b 1, a 0 * b 0]

/-- `BracketSpec` for Table 5 `L₁`. -/
@[expose] def table5L1Spec (F : Type u) [Field F] : BracketSpec F 6 where
  mul := table5L1Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table5L1Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table5L1Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table5L1Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table5L1Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table5L1Mul] <;> ring

/-- Table 5 `L₁`: `6`-dimensional nilpotent right Leibniz algebra (`main.tex:722-725`). -/
abbrev Table5L1 (F : Type u) [Field F] := SpecAlgebra (table5L1Spec F)

namespace Table5L1
variable {F : Type u} [Field F]
theorem finrank_eq : Module.finrank F (Table5L1 F) = 6 := SpecAlgebra.finrank_eq
theorem isNilpotent : RightLeibnizAlgebra.IsNilpotent F (Table5L1 F) :=
  SpecAlgebra.isNilpotent_of_triang _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a _ h0 h1 ↦ by simp [table5L1Spec, table5L1Mul, h0, h1])
    (fun a _ h0 _ h2 ↦ by simp [table5L1Spec, table5L1Mul, h0, h2])
    (fun a _ _ h1 h2 _ ↦ by simp [table5L1Spec, table5L1Mul, h1, h2])
    (fun a _ h0 _ _ _ _ ↦ by simp [table5L1Spec, table5L1Mul, h0])
private lemma four_le_beta : 4 ≤ beta F (Table5L1 F) :=
  four_le_beta_01 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha0 ha1 hb0 hb1 ↦ by
      ext i; fin_cases i <;> simp [table5L1Spec, table5L1Mul, ha0, ha1, hb0, hb1])
private lemma alpha_le_four : alpha F (Table5L1 F) ≤ 4 := by
  refine SpecAlgebra.alpha_le_four_of_e3_bracket _ (fun _ _ ↦ rfl) ?_
  intro c₁ c₂ v _ h3 _ _
  exact ⟨by simpa [table5L1Spec, table5L1Mul, v] using congrFun h3 3,
    by simpa [table5L1Spec, table5L1Mul, v] using congrFun h3 4⟩
theorem alpha_eq : alpha F (Table5L1 F) = 4 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_four four_le_beta
theorem beta_eq : beta F (Table5L1 F) = 4 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_four four_le_beta
end Table5L1

/-- Bilinear bracket specification for Table 5 `L₂` (`main.tex:727-731`). -/
@[expose] def table5L2Mul (F : Type u) [Field F] (a b : Fin 6 → F) : Fin 6 → F :=
  ![0, 0, a 0 * b 1 - a 1 * b 0, a 0 * b 2 - a 2 * b 0, a 1 * b 2 - a 2 * b 1,
    a 0 * b 0 + a 1 * b 1]

/-- `BracketSpec` for Table 5 `L₂`. -/
@[expose] def table5L2Spec (F : Type u) [Field F] : BracketSpec F 6 where
  mul := table5L2Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table5L2Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table5L2Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table5L2Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table5L2Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table5L2Mul] <;> ring

/-- Table 5 `L₂`: `6`-dimensional nilpotent right Leibniz algebra (`main.tex:727-731`). -/
abbrev Table5L2 (F : Type u) [Field F] := SpecAlgebra (table5L2Spec F)

namespace Table5L2
variable {F : Type u} [Field F]
theorem finrank_eq : Module.finrank F (Table5L2 F) = 6 := SpecAlgebra.finrank_eq
theorem isNilpotent : RightLeibnizAlgebra.IsNilpotent F (Table5L2 F) :=
  SpecAlgebra.isNilpotent_of_triang _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a _ h0 h1 ↦ by simp [table5L2Spec, table5L2Mul, h0, h1])
    (fun a _ h0 _ h2 ↦ by simp [table5L2Spec, table5L2Mul, h0, h2])
    (fun a _ _ h1 h2 _ ↦ by simp [table5L2Spec, table5L2Mul, h1, h2])
    (fun a _ h0 h1 _ _ _ ↦ by simp [table5L2Spec, table5L2Mul, h0, h1])
private lemma four_le_beta : 4 ≤ beta F (Table5L2 F) :=
  four_le_beta_01 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha0 ha1 hb0 hb1 ↦ by
      ext i; fin_cases i <;> simp [table5L2Spec, table5L2Mul, ha0, ha1, hb0, hb1])
private lemma alpha_le_four : alpha F (Table5L2 F) ≤ 4 := by
  refine SpecAlgebra.alpha_le_four_of_e3_bracket _ (fun _ _ ↦ rfl) ?_
  intro c₁ c₂ v _ h3 _ _
  exact ⟨by simpa [table5L2Spec, table5L2Mul, v] using congrFun h3 3,
    by simpa [table5L2Spec, table5L2Mul, v] using congrFun h3 4⟩
theorem alpha_eq : alpha F (Table5L2 F) = 4 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_four four_le_beta
theorem beta_eq : beta F (Table5L2 F) = 4 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_four four_le_beta
end Table5L2

/-- Bilinear bracket specification for Table 5 `L₄` (`main.tex:738-742`). -/
@[expose] def table5L4Mul (F : Type u) [Field F] (a b : Fin 6 → F) : Fin 6 → F :=
  ![0, 0, a 0 * b 1 - a 1 * b 0, a 0 * b 2 - a 2 * b 0,
    a 1 * b 2 - a 2 * b 1 + a 0 * b 3 - a 3 * b 0, a 0 * b 0]

/-- `BracketSpec` for Table 5 `L₄`. -/
@[expose] def table5L4Spec (F : Type u) [Field F] : BracketSpec F 6 where
  mul := table5L4Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table5L4Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table5L4Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table5L4Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table5L4Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table5L4Mul] <;> ring

/-- Table 5 `L₄`: `6`-dimensional nilpotent right Leibniz algebra (`main.tex:738-742`). -/
abbrev Table5L4 (F : Type u) [Field F] := SpecAlgebra (table5L4Spec F)

namespace Table5L4
variable {F : Type u} [Field F]
theorem finrank_eq : Module.finrank F (Table5L4 F) = 6 := SpecAlgebra.finrank_eq
theorem isNilpotent : RightLeibnizAlgebra.IsNilpotent F (Table5L4 F) :=
  SpecAlgebra.isNilpotent_of_triang _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a _ h0 h1 ↦ by simp [table5L4Spec, table5L4Mul, h0, h1])
    (fun a _ h0 _ h2 ↦ by simp [table5L4Spec, table5L4Mul, h0, h2])
    (fun a _ h0 h1 h2 h3 ↦ by simp [table5L4Spec, table5L4Mul, h0, h1, h2, h3])
    (fun a _ h0 _ _ _ _ ↦ by simp [table5L4Spec, table5L4Mul, h0])
private lemma four_le_beta : 4 ≤ beta F (Table5L4 F) :=
  four_le_beta_01 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha0 ha1 hb0 hb1 ↦ by
      ext i; fin_cases i <;> simp [table5L4Spec, table5L4Mul, ha0, ha1, hb0, hb1])
private lemma alpha_le_four : alpha F (Table5L4 F) ≤ 4 := by
  refine SpecAlgebra.alpha_le_four_of_e3_bracket _ (fun _ _ ↦ rfl) ?_
  intro c₁ c₂ v _ h3 _ _
  exact ⟨by simpa [table5L4Spec, table5L4Mul, v] using congrFun h3 3,
    by simpa [table5L4Spec, table5L4Mul, v] using congrFun h3 4⟩
theorem alpha_eq : alpha F (Table5L4 F) = 4 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_four four_le_beta
theorem beta_eq : beta F (Table5L4 F) = 4 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_four four_le_beta
end Table5L4

/-- Bilinear bracket specification for Table 5 `L₅` (`main.tex:744-747`). -/
@[expose] def table5L5Mul (F : Type u) [Field F] (a b : Fin 6 → F) : Fin 6 → F :=
  ![0, 0, a 0 * b 1 - a 1 * b 0, a 1 * b 2 - a 2 * b 1, a 1 * b 3 - a 3 * b 1, a 0 * b 0]

/-- `BracketSpec` for Table 5 `L₅`. -/
@[expose] def table5L5Spec (F : Type u) [Field F] : BracketSpec F 6 where
  mul := table5L5Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table5L5Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table5L5Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table5L5Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table5L5Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table5L5Mul] <;> ring

/-- Table 5 `L₅`: `6`-dimensional nilpotent right Leibniz algebra (`main.tex:744-747`). -/
abbrev Table5L5 (F : Type u) [Field F] := SpecAlgebra (table5L5Spec F)

namespace Table5L5
variable {F : Type u} [Field F]
theorem finrank_eq : Module.finrank F (Table5L5 F) = 6 := SpecAlgebra.finrank_eq
theorem isNilpotent : RightLeibnizAlgebra.IsNilpotent F (Table5L5 F) :=
  SpecAlgebra.isNilpotent_of_triang _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a _ h0 h1 ↦ by simp [table5L5Spec, table5L5Mul, h0, h1])
    (fun a _ _ h1 h2 ↦ by simp [table5L5Spec, table5L5Mul, h1, h2])
    (fun a _ _ h1 _ h3 ↦ by simp [table5L5Spec, table5L5Mul, h1, h3])
    (fun a _ h0 _ _ _ _ ↦ by simp [table5L5Spec, table5L5Mul, h0])
private lemma four_le_beta : 4 ≤ beta F (Table5L5 F) :=
  four_le_beta_01 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha0 ha1 hb0 hb1 ↦ by
      ext i; fin_cases i <;> simp [table5L5Spec, table5L5Mul, ha0, ha1, hb0, hb1])
private lemma alpha_le_four : alpha F (Table5L5 F) ≤ 4 := by
  refine SpecAlgebra.alpha_le_four_of_e3_bracket _ (fun _ _ ↦ rfl) ?_
  intro c₁ c₂ v hvv h3 _ _
  have h5' : c₁ * c₁ = 0 := by simpa [table5L5Spec, table5L5Mul, v] using congrFun hvv 5
  exact ⟨mul_self_eq_zero.mp h5', by simpa [table5L5Spec, table5L5Mul, v] using congrFun h3 3⟩
theorem alpha_eq : alpha F (Table5L5 F) = 4 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_four four_le_beta
theorem beta_eq : beta F (Table5L5 F) = 4 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_four four_le_beta
end Table5L5

/-- Bilinear bracket specification for Table 5 `L₆` (`main.tex:749-753`). -/
@[expose] def table5L6Mul (F : Type u) [Field F] (a b : Fin 6 → F) : Fin 6 → F :=
  ![0, 0, a 0 * b 1 - a 1 * b 0, a 1 * b 2 - a 2 * b 1,
    a 0 * b 2 - a 2 * b 0 + a 1 * b 3 - a 3 * b 1, a 0 * b 0]

/-- `BracketSpec` for Table 5 `L₆`. -/
@[expose] def table5L6Spec (F : Type u) [Field F] : BracketSpec F 6 where
  mul := table5L6Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table5L6Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table5L6Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table5L6Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table5L6Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table5L6Mul] <;> ring

/-- Table 5 `L₆`: `6`-dimensional nilpotent right Leibniz algebra (`main.tex:749-753`). -/
abbrev Table5L6 (F : Type u) [Field F] := SpecAlgebra (table5L6Spec F)

namespace Table5L6
variable {F : Type u} [Field F]
theorem finrank_eq : Module.finrank F (Table5L6 F) = 6 := SpecAlgebra.finrank_eq
theorem isNilpotent : RightLeibnizAlgebra.IsNilpotent F (Table5L6 F) :=
  SpecAlgebra.isNilpotent_of_triang _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a _ h0 h1 ↦ by simp [table5L6Spec, table5L6Mul, h0, h1])
    (fun a _ _ h1 h2 ↦ by simp [table5L6Spec, table5L6Mul, h1, h2])
    (fun a _ h0 h1 h2 h3 ↦ by simp [table5L6Spec, table5L6Mul, h0, h1, h2, h3])
    (fun a _ h0 _ _ _ _ ↦ by simp [table5L6Spec, table5L6Mul, h0])
private lemma four_le_beta : 4 ≤ beta F (Table5L6 F) :=
  four_le_beta_01 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha0 ha1 hb0 hb1 ↦ by
      ext i; fin_cases i <;> simp [table5L6Spec, table5L6Mul, ha0, ha1, hb0, hb1])
private lemma alpha_le_four : alpha F (Table5L6 F) ≤ 4 := by
  refine SpecAlgebra.alpha_le_four_of_e3_bracket _ (fun _ _ ↦ rfl) ?_
  intro c₁ c₂ v _ h3 _ _
  exact ⟨by simpa [table5L6Spec, table5L6Mul, v] using congrFun h3 4,
    by simpa [table5L6Spec, table5L6Mul, v] using congrFun h3 3⟩
theorem alpha_eq : alpha F (Table5L6 F) = 4 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_four four_le_beta
theorem beta_eq : beta F (Table5L6 F) = 4 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_four four_le_beta
end Table5L6

/-- Bilinear bracket specification for Table 5 `L₇` (`main.tex:755-759`). -/
@[expose] def table5L7Mul (F : Type u) [Field F] (a b : Fin 6 → F) : Fin 6 → F :=
  ![0, 0, a 0 * b 1 - a 1 * b 0, a 0 * b 2 - a 2 * b 0, a 0 * b 3 - a 3 * b 0,
    a 0 * b 0 + a 1 * b 1]

/-- `BracketSpec` for Table 5 `L₇`. -/
@[expose] def table5L7Spec (F : Type u) [Field F] : BracketSpec F 6 where
  mul := table5L7Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table5L7Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table5L7Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table5L7Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table5L7Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table5L7Mul] <;> ring

/-- Table 5 `L₇`: `6`-dimensional nilpotent right Leibniz algebra (`main.tex:755-759`). -/
abbrev Table5L7 (F : Type u) [Field F] := SpecAlgebra (table5L7Spec F)

namespace Table5L7
variable {F : Type u} [Field F]
theorem finrank_eq : Module.finrank F (Table5L7 F) = 6 := SpecAlgebra.finrank_eq
theorem isNilpotent : RightLeibnizAlgebra.IsNilpotent F (Table5L7 F) :=
  SpecAlgebra.isNilpotent_of_triang _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a _ h0 h1 ↦ by simp [table5L7Spec, table5L7Mul, h0, h1])
    (fun a _ h0 _ h2 ↦ by simp [table5L7Spec, table5L7Mul, h0, h2])
    (fun a _ h0 _ _ h3 ↦ by simp [table5L7Spec, table5L7Mul, h0, h3])
    (fun a _ h0 h1 _ _ _ ↦ by simp [table5L7Spec, table5L7Mul, h0, h1])
private lemma four_le_beta : 4 ≤ beta F (Table5L7 F) :=
  four_le_beta_01 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha0 ha1 hb0 hb1 ↦ by
      ext i; fin_cases i <;> simp [table5L7Spec, table5L7Mul, ha0, ha1, hb0, hb1])
private lemma alpha_le_four : alpha F (Table5L7 F) ≤ 4 := by
  refine SpecAlgebra.alpha_le_four_of_e3_bracket _ (fun _ _ ↦ rfl) ?_
  intro c₁ c₂ v hvv h3 _ _
  have h3' : c₁ = 0 := by simpa [table5L7Spec, table5L7Mul, v] using congrFun h3 3
  have h5' : c₁ * c₁ + c₂ * c₂ = 0 := by
    simpa [table5L7Spec, table5L7Mul, v] using congrFun hvv 5
  rw [h3', zero_mul, zero_add] at h5'
  exact ⟨h3', mul_self_eq_zero.mp h5'⟩
theorem alpha_eq : alpha F (Table5L7 F) = 4 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_four four_le_beta
theorem beta_eq : beta F (Table5L7 F) = 4 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_four four_le_beta
end Table5L7

/-- Bilinear bracket specification for Table 5 `L₈` (`main.tex:761-765`). -/
@[expose] def table5L8Mul (F : Type u) [Field F] (a b : Fin 6 → F) : Fin 6 → F :=
  ![0, 0, a 0 * b 1 - a 1 * b 0, a 0 * b 2 - a 2 * b 0,
    a 1 * b 2 - a 2 * b 1 + a 0 * b 3 - a 3 * b 0, a 0 * b 0 + a 1 * b 1]

/-- `BracketSpec` for Table 5 `L₈`. -/
@[expose] def table5L8Spec (F : Type u) [Field F] : BracketSpec F 6 where
  mul := table5L8Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table5L8Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table5L8Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table5L8Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table5L8Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table5L8Mul] <;> ring

/-- Table 5 `L₈`: `6`-dimensional nilpotent right Leibniz algebra (`main.tex:761-765`). -/
abbrev Table5L8 (F : Type u) [Field F] := SpecAlgebra (table5L8Spec F)

namespace Table5L8
variable {F : Type u} [Field F]
theorem finrank_eq : Module.finrank F (Table5L8 F) = 6 := SpecAlgebra.finrank_eq
theorem isNilpotent : RightLeibnizAlgebra.IsNilpotent F (Table5L8 F) :=
  SpecAlgebra.isNilpotent_of_triang _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a _ h0 h1 ↦ by simp [table5L8Spec, table5L8Mul, h0, h1])
    (fun a _ h0 _ h2 ↦ by simp [table5L8Spec, table5L8Mul, h0, h2])
    (fun a _ h0 h1 h2 h3 ↦ by simp [table5L8Spec, table5L8Mul, h0, h1, h2, h3])
    (fun a _ h0 h1 _ _ _ ↦ by simp [table5L8Spec, table5L8Mul, h0, h1])
private lemma four_le_beta : 4 ≤ beta F (Table5L8 F) :=
  four_le_beta_01 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha0 ha1 hb0 hb1 ↦ by
      ext i; fin_cases i <;> simp [table5L8Spec, table5L8Mul, ha0, ha1, hb0, hb1])
private lemma alpha_le_four : alpha F (Table5L8 F) ≤ 4 := by
  refine SpecAlgebra.alpha_le_four_of_e3_bracket _ (fun _ _ ↦ rfl) ?_
  intro c₁ c₂ v _ h3 _ _
  exact ⟨by simpa [table5L8Spec, table5L8Mul, v] using congrFun h3 3,
    by simpa [table5L8Spec, table5L8Mul, v] using congrFun h3 4⟩
theorem alpha_eq : alpha F (Table5L8 F) = 4 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_four four_le_beta
theorem beta_eq : beta F (Table5L8 F) = 4 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_four four_le_beta
end Table5L8

/-- Bilinear bracket specification for Table 5 `L₉` (`main.tex:767-772`). -/
@[expose] def table5L9Mul {F : Type u} [Field F] (i : F) (a b : Fin 6 → F) : Fin 6 → F :=
  ![0, 0, a 0 * b 1 - a 1 * b 0,
    a 0 * b 2 - a 2 * b 0 + i * (a 1 * b 2 - a 2 * b 1),
    a 0 * b 3 - a 3 * b 0 + i * (a 1 * b 3 - a 3 * b 1),
    a 0 * b 0 + a 1 * b 1]

/-- `BracketSpec` for Table 5 `L₉`. -/
@[expose] def table5L9Spec (F : Type u) [Field F] (i : F) : BracketSpec F 6 where
  mul := table5L9Mul i
  add_mul := by intro a b c; ext k; fin_cases k <;> simp [table5L9Mul] <;> ring
  mul_add := by intro a b c; ext k; fin_cases k <;> simp [table5L9Mul] <;> ring
  smul_mul := by intro r a b; ext k; fin_cases k <;> simp [table5L9Mul] <;> ring
  mul_smul := by intro r a b; ext k; fin_cases k <;> simp [table5L9Mul] <;> ring
  mul_leibniz := by intro a b c; ext k; fin_cases k <;> simp [table5L9Mul] <;> ring

/-- Table 5 `L₉`: `6`-dimensional nilpotent right Leibniz algebra (`main.tex:767-772`). -/
abbrev Table5L9 (F : Type u) [Field F] (i : F) := SpecAlgebra (table5L9Spec F i)

namespace Table5L9
variable {F : Type u} [Field F] {i : F}
theorem finrank_eq : Module.finrank F (Table5L9 F i) = 6 := SpecAlgebra.finrank_eq
theorem isNilpotent : RightLeibnizAlgebra.IsNilpotent F (Table5L9 F i) :=
  SpecAlgebra.isNilpotent_of_triang _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a _ h0 h1 ↦ by simp [table5L9Spec, table5L9Mul, h0, h1])
    (fun a _ h0 h1 h2 ↦ by simp [table5L9Spec, table5L9Mul, h0, h1, h2])
    (fun a _ h0 h1 _ h3 ↦ by simp [table5L9Spec, table5L9Mul, h0, h1, h3])
    (fun a _ h0 h1 _ _ _ ↦ by simp [table5L9Spec, table5L9Mul, h0, h1])
private lemma five_le_beta (hi : i ^ 2 = -1) : 5 ≤ beta F (Table5L9 F i) := by
  let g : (Fin 6 → F) →ₗ[F] (Fin 1 → F) :=
    { toFun := fun x ↦ ![x 1 - i * x 0]
      map_add' := fun x y ↦ by ext k; fin_cases k; simp; ring
      map_smul' := fun c x ↦ by ext k; fin_cases k; simp; ring }
  refine SpecAlgebra.sub_le_beta_of_surj_ker_ideal _ g ?_ ?_ ?_ ?_
  · intro y; refine ⟨![0, y 0, 0, 0, 0, 0], ?_⟩; ext k; fin_cases k; simp [g]
  · intro a b _; ext k; fin_cases k; simp [g, table5L9Spec, table5L9Mul]
  · intro a b _; ext k; fin_cases k; simp [g, table5L9Spec, table5L9Mul]
  · intro a b ha hb
    have ha1 : a 1 = i * a 0 := sub_eq_zero.mp (congrFun ha 0)
    have hb1 : b 1 = i * b 0 := sub_eq_zero.mp (congrFun hb 0)
    ext k; fin_cases k <;> simp [table5L9Spec, table5L9Mul, ha1, hb1]
    all_goals ring_nf
    all_goals simp [hi]
private lemma alpha_le_five : alpha F (Table5L9 F i) ≤ 5 :=
  SpecAlgebra.alpha_le_pred_of_nonabelian _
    ⟨![1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], fun h ↦
      one_ne_zero (α := F) (by simpa [table5L9Spec, table5L9Mul] using congrFun h 5)⟩
theorem alpha_eq (hi : i ^ 2 = -1) : alpha F (Table5L9 F i) = 5 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_five (five_le_beta hi)
theorem beta_eq (hi : i ^ 2 = -1) : beta F (Table5L9 F i) = 5 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_five (five_le_beta hi)
end Table5L9

/-- Bilinear bracket specification for Table 5 `L₁₀` (`main.tex:774-779`). -/
@[expose] def table5L10Mul {F : Type u} [Field F] (i : F) (a b : Fin 6 → F) : Fin 6 → F :=
  ![0, 0, a 0 * b 1 - a 1 * b 0,
    a 0 * b 2 - a 2 * b 0 + i * (a 1 * b 2 - a 2 * b 1),
    a 1 * b 2 - a 2 * b 1 + a 0 * b 3 - a 3 * b 0 + i * (a 1 * b 3 - a 3 * b 1),
    a 0 * b 0 + a 1 * b 1]

/-- `BracketSpec` for Table 5 `L₁₀`. -/
@[expose] def table5L10Spec (F : Type u) [Field F] (i : F) : BracketSpec F 6 where
  mul := table5L10Mul i
  add_mul := by intro a b c; ext k; fin_cases k <;> simp [table5L10Mul] <;> ring
  mul_add := by intro a b c; ext k; fin_cases k <;> simp [table5L10Mul] <;> ring
  smul_mul := by intro r a b; ext k; fin_cases k <;> simp [table5L10Mul] <;> ring
  mul_smul := by intro r a b; ext k; fin_cases k <;> simp [table5L10Mul] <;> ring
  mul_leibniz := by intro a b c; ext k; fin_cases k <;> simp [table5L10Mul] <;> ring

/-- Table 5 `L₁₀`: `6`-dimensional nilpotent right Leibniz algebra (`main.tex:774-779`). -/
abbrev Table5L10 (F : Type u) [Field F] (i : F) := SpecAlgebra (table5L10Spec F i)

namespace Table5L10
variable {F : Type u} [Field F] {i : F}
theorem finrank_eq : Module.finrank F (Table5L10 F i) = 6 := SpecAlgebra.finrank_eq
theorem isNilpotent : RightLeibnizAlgebra.IsNilpotent F (Table5L10 F i) :=
  SpecAlgebra.isNilpotent_of_triang _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a _ h0 h1 ↦ by simp [table5L10Spec, table5L10Mul, h0, h1])
    (fun a _ h0 h1 h2 ↦ by simp [table5L10Spec, table5L10Mul, h0, h1, h2])
    (fun a _ h0 h1 h2 h3 ↦ by simp [table5L10Spec, table5L10Mul, h0, h1, h2, h3])
    (fun a _ h0 h1 _ _ _ ↦ by simp [table5L10Spec, table5L10Mul, h0, h1])
private lemma four_le_beta : 4 ≤ beta F (Table5L10 F i) :=
  four_le_beta_01 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha0 ha1 hb0 hb1 ↦ by
      ext k; fin_cases k <;> simp [table5L10Spec, table5L10Mul, ha0, ha1, hb0, hb1])
private lemma alpha_le_four : alpha F (Table5L10 F i) ≤ 4 := by
  refine SpecAlgebra.alpha_le_four_of_e3_bracket _ (fun _ _ ↦ rfl) ?_
  intro c₁ c₂ v _ h3 _ _
  have h4' : c₂ = 0 := by simpa [table5L10Spec, table5L10Mul, v] using congrFun h3 4
  have h3' : c₁ + i * c₂ = 0 := by simpa [table5L10Spec, table5L10Mul, v] using congrFun h3 3
  rw [h4', mul_zero, add_zero] at h3'
  exact ⟨h3', h4'⟩
theorem alpha_eq : alpha F (Table5L10 F i) = 4 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_four four_le_beta
theorem beta_eq : beta F (Table5L10 F i) = 4 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_four four_le_beta
end Table5L10

end Table5

section Table6

/-! ### Table 6 (`L₁₁`--`L₂₀`) -/

/-- Bilinear bracket specification for Table 6 `L₁₁` (`main.tex:794-797`). -/
@[expose] def table6L11Mul (F : Type u) [Field F] (a b : Fin 6 → F) : Fin 6 → F :=
  ![0, 0, a 0 * b 1 - a 1 * b 0, a 0 * b 2 - a 2 * b 0, a 1 * b 2 - a 2 * b 1,
    a 0 * b 0 + a 0 * b 3 - a 3 * b 0]

/-- `BracketSpec` for Table 6 `L₁₁`. -/
@[expose] def table6L11Spec (F : Type u) [Field F] : BracketSpec F 6 where
  mul := table6L11Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table6L11Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table6L11Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table6L11Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table6L11Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table6L11Mul] <;> ring

/-- Table 6 `L₁₁`: `6`-dimensional nilpotent right Leibniz algebra (`main.tex:794-797`). -/
abbrev Table6L11 (F : Type u) [Field F] := SpecAlgebra (table6L11Spec F)

namespace Table6L11
variable {F : Type u} [Field F]
theorem finrank_eq : Module.finrank F (Table6L11 F) = 6 := SpecAlgebra.finrank_eq
theorem isNilpotent : RightLeibnizAlgebra.IsNilpotent F (Table6L11 F) :=
  SpecAlgebra.isNilpotent_of_triang _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a _ h0 h1 ↦ by simp [table6L11Spec, table6L11Mul, h0, h1])
    (fun a _ h0 _ h2 ↦ by simp [table6L11Spec, table6L11Mul, h0, h2])
    (fun a _ _ h1 h2 _ ↦ by simp [table6L11Spec, table6L11Mul, h1, h2])
    (fun a _ h0 _ _ h3 _ ↦ by simp [table6L11Spec, table6L11Mul, h0, h3])
private lemma four_le_beta : 4 ≤ beta F (Table6L11 F) :=
  four_le_beta_01 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha0 ha1 hb0 hb1 ↦ by
      ext i; fin_cases i <;> simp [table6L11Spec, table6L11Mul, ha0, ha1, hb0, hb1])
private lemma alpha_le_four : alpha F (Table6L11 F) ≤ 4 := by
  refine SpecAlgebra.alpha_le_four_of_e3_bracket _ (fun _ _ ↦ rfl) ?_
  intro c₁ c₂ v _ h3 _ _
  exact ⟨by simpa [table6L11Spec, table6L11Mul, v] using congrFun h3 3,
    by simpa [table6L11Spec, table6L11Mul, v] using congrFun h3 4⟩
theorem alpha_eq : alpha F (Table6L11 F) = 4 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_four four_le_beta
theorem beta_eq : beta F (Table6L11 F) = 4 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_four four_le_beta
end Table6L11

/-- Bilinear bracket specification for Table 6 `L₁₂` (`main.tex:799-802`). -/
@[expose] def table6L12Mul (F : Type u) [Field F] (a b : Fin 6 → F) : Fin 6 → F :=
  ![0, 0, a 0 * b 1 - a 1 * b 0, a 1 * b 2 - a 2 * b 1, a 0 * b 2 - a 2 * b 0,
    a 0 * b 0 + a 1 * b 3 - a 3 * b 1]

/-- `BracketSpec` for Table 6 `L₁₂`. -/
@[expose] def table6L12Spec (F : Type u) [Field F] : BracketSpec F 6 where
  mul := table6L12Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table6L12Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table6L12Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table6L12Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table6L12Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table6L12Mul] <;> ring

/-- Table 6 `L₁₂`: `6`-dimensional nilpotent right Leibniz algebra (`main.tex:799-802`). -/
abbrev Table6L12 (F : Type u) [Field F] := SpecAlgebra (table6L12Spec F)

namespace Table6L12
variable {F : Type u} [Field F]
theorem finrank_eq : Module.finrank F (Table6L12 F) = 6 := SpecAlgebra.finrank_eq
theorem isNilpotent : RightLeibnizAlgebra.IsNilpotent F (Table6L12 F) :=
  SpecAlgebra.isNilpotent_of_triang _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a _ h0 h1 ↦ by simp [table6L12Spec, table6L12Mul, h0, h1])
    (fun a _ _ h1 h2 ↦ by simp [table6L12Spec, table6L12Mul, h1, h2])
    (fun a _ h0 _ h2 _ ↦ by simp [table6L12Spec, table6L12Mul, h0, h2])
    (fun a _ h0 h1 _ h3 _ ↦ by simp [table6L12Spec, table6L12Mul, h0, h1, h3])
private lemma four_le_beta : 4 ≤ beta F (Table6L12 F) :=
  four_le_beta_01 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha0 ha1 hb0 hb1 ↦ by
      ext i; fin_cases i <;> simp [table6L12Spec, table6L12Mul, ha0, ha1, hb0, hb1])
private lemma alpha_le_four : alpha F (Table6L12 F) ≤ 4 := by
  refine SpecAlgebra.alpha_le_four_of_e3_bracket _ (fun _ _ ↦ rfl) ?_
  intro c₁ c₂ v _ h3 _ _
  exact ⟨by simpa [table6L12Spec, table6L12Mul, v] using congrFun h3 4,
    by simpa [table6L12Spec, table6L12Mul, v] using congrFun h3 3⟩
theorem alpha_eq : alpha F (Table6L12 F) = 4 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_four four_le_beta
theorem beta_eq : beta F (Table6L12 F) = 4 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_four four_le_beta
end Table6L12

/-- Bilinear bracket specification for Table 6 `L₁₃` (`main.tex:804-807`). -/
@[expose] def table6L13Mul (F : Type u) [Field F] (a b : Fin 6 → F) : Fin 6 → F :=
  ![0, 0, a 0 * b 1 - a 1 * b 0, a 0 * b 2 - a 2 * b 0, a 1 * b 2 - a 2 * b 1,
    a 0 * b 0 + a 1 * b 1 + a 0 * b 3 - a 3 * b 0]

/-- `BracketSpec` for Table 6 `L₁₃`. -/
@[expose] def table6L13Spec (F : Type u) [Field F] : BracketSpec F 6 where
  mul := table6L13Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table6L13Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table6L13Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table6L13Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table6L13Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table6L13Mul] <;> ring

/-- Table 6 `L₁₃`: `6`-dimensional nilpotent right Leibniz algebra (`main.tex:804-807`). -/
abbrev Table6L13 (F : Type u) [Field F] := SpecAlgebra (table6L13Spec F)

namespace Table6L13
variable {F : Type u} [Field F]
theorem finrank_eq : Module.finrank F (Table6L13 F) = 6 := SpecAlgebra.finrank_eq
theorem isNilpotent : RightLeibnizAlgebra.IsNilpotent F (Table6L13 F) :=
  SpecAlgebra.isNilpotent_of_triang _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a _ h0 h1 ↦ by simp [table6L13Spec, table6L13Mul, h0, h1])
    (fun a _ h0 _ h2 ↦ by simp [table6L13Spec, table6L13Mul, h0, h2])
    (fun a _ _ h1 h2 _ ↦ by simp [table6L13Spec, table6L13Mul, h1, h2])
    (fun a _ h0 h1 _ h3 _ ↦ by simp [table6L13Spec, table6L13Mul, h0, h1, h3])
private lemma four_le_beta : 4 ≤ beta F (Table6L13 F) :=
  four_le_beta_01 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha0 ha1 hb0 hb1 ↦ by
      ext i; fin_cases i <;> simp [table6L13Spec, table6L13Mul, ha0, ha1, hb0, hb1])
private lemma alpha_le_four : alpha F (Table6L13 F) ≤ 4 := by
  refine SpecAlgebra.alpha_le_four_of_e3_bracket _ (fun _ _ ↦ rfl) ?_
  intro c₁ c₂ v _ h3 _ _
  exact ⟨by simpa [table6L13Spec, table6L13Mul, v] using congrFun h3 3,
    by simpa [table6L13Spec, table6L13Mul, v] using congrFun h3 4⟩
theorem alpha_eq : alpha F (Table6L13 F) = 4 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_four four_le_beta
theorem beta_eq : beta F (Table6L13 F) = 4 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_four four_le_beta
end Table6L13

/-- Bilinear bracket specification for Table 6 `L₁₄` (`main.tex:809-812`). -/
@[expose] def table6L14Mul {F : Type u} [Field F] (i : F) (a b : Fin 6 → F) : Fin 6 → F :=
  ![0, 0, a 0 * b 1 - a 1 * b 0,
    a 0 * b 2 - a 2 * b 0 + i * (a 1 * b 2 - a 2 * b 1),
    a 1 * b 2 - a 2 * b 1,
    a 0 * b 0 + a 1 * b 1 + a 0 * b 3 - a 3 * b 0 + i * (a 1 * b 3 - a 3 * b 1)]

/-- `BracketSpec` for Table 6 `L₁₄`. -/
@[expose] def table6L14Spec (F : Type u) [Field F] (i : F) : BracketSpec F 6 where
  mul := table6L14Mul i
  add_mul := by intro a b c; ext k; fin_cases k <;> simp [table6L14Mul] <;> ring
  mul_add := by intro a b c; ext k; fin_cases k <;> simp [table6L14Mul] <;> ring
  smul_mul := by intro r a b; ext k; fin_cases k <;> simp [table6L14Mul] <;> ring
  mul_smul := by intro r a b; ext k; fin_cases k <;> simp [table6L14Mul] <;> ring
  mul_leibniz := by intro a b c; ext k; fin_cases k <;> simp [table6L14Mul] <;> ring

/-- Table 6 `L₁₄`: `6`-dimensional nilpotent right Leibniz algebra (`main.tex:809-812`). -/
abbrev Table6L14 (F : Type u) [Field F] (i : F) := SpecAlgebra (table6L14Spec F i)

namespace Table6L14
variable {F : Type u} [Field F] {i : F}
theorem finrank_eq : Module.finrank F (Table6L14 F i) = 6 := SpecAlgebra.finrank_eq
theorem isNilpotent : RightLeibnizAlgebra.IsNilpotent F (Table6L14 F i) :=
  SpecAlgebra.isNilpotent_of_triang _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a _ h0 h1 ↦ by simp [table6L14Spec, table6L14Mul, h0, h1])
    (fun a _ h0 h1 h2 ↦ by simp [table6L14Spec, table6L14Mul, h0, h1, h2])
    (fun a _ _ h1 h2 _ ↦ by simp [table6L14Spec, table6L14Mul, h1, h2])
    (fun a _ h0 h1 _ h3 _ ↦ by simp [table6L14Spec, table6L14Mul, h0, h1, h3])
private lemma four_le_beta : 4 ≤ beta F (Table6L14 F i) :=
  four_le_beta_01 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha0 ha1 hb0 hb1 ↦ by
      ext k; fin_cases k <;> simp [table6L14Spec, table6L14Mul, ha0, ha1, hb0, hb1])
private lemma alpha_le_four : alpha F (Table6L14 F i) ≤ 4 := by
  refine SpecAlgebra.alpha_le_four_of_e3_bracket _ (fun _ _ ↦ rfl) ?_
  intro c₁ c₂ v _ h3 _ _
  have h4' : c₂ = 0 := by simpa [table6L14Spec, table6L14Mul, v] using congrFun h3 4
  have h3' : c₁ + i * c₂ = 0 := by simpa [table6L14Spec, table6L14Mul, v] using congrFun h3 3
  rw [h4', mul_zero, add_zero] at h3'
  exact ⟨h3', h4'⟩
theorem alpha_eq : alpha F (Table6L14 F i) = 4 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_four four_le_beta
theorem beta_eq : beta F (Table6L14 F i) = 4 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_four four_le_beta
end Table6L14

/-- Bilinear bracket specification for Table 6 `L₁₅` (`main.tex:814-817`). -/
@[expose] def table6L15Mul (F : Type u) [Field F] (a b : Fin 6 → F) : Fin 6 → F :=
  ![0, 0, a 0 * b 1 - a 1 * b 0, a 0 * b 2 - a 2 * b 0, a 0 * b 3 - a 3 * b 0,
    a 0 * b 0 + a 1 * b 2 - a 2 * b 1]

/-- `BracketSpec` for Table 6 `L₁₅`. -/
@[expose] def table6L15Spec (F : Type u) [Field F] : BracketSpec F 6 where
  mul := table6L15Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table6L15Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table6L15Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table6L15Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table6L15Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table6L15Mul] <;> ring

/-- Table 6 `L₁₅`: `6`-dimensional nilpotent right Leibniz algebra (`main.tex:814-817`). -/
abbrev Table6L15 (F : Type u) [Field F] := SpecAlgebra (table6L15Spec F)

namespace Table6L15
variable {F : Type u} [Field F]
theorem finrank_eq : Module.finrank F (Table6L15 F) = 6 := SpecAlgebra.finrank_eq
theorem isNilpotent : RightLeibnizAlgebra.IsNilpotent F (Table6L15 F) :=
  SpecAlgebra.isNilpotent_of_triang _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a _ h0 h1 ↦ by simp [table6L15Spec, table6L15Mul, h0, h1])
    (fun a _ h0 _ h2 ↦ by simp [table6L15Spec, table6L15Mul, h0, h2])
    (fun a _ h0 _ _ h3 ↦ by simp [table6L15Spec, table6L15Mul, h0, h3])
    (fun a _ h0 h1 h2 _ _ ↦ by simp [table6L15Spec, table6L15Mul, h0, h1, h2])
private lemma four_le_beta : 4 ≤ beta F (Table6L15 F) :=
  four_le_beta_01 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha0 ha1 hb0 hb1 ↦ by
      ext i; fin_cases i <;> simp [table6L15Spec, table6L15Mul, ha0, ha1, hb0, hb1])
private lemma alpha_le_four : alpha F (Table6L15 F) ≤ 4 := by
  refine SpecAlgebra.alpha_le_four_of_e3_bracket _ (fun _ _ ↦ rfl) ?_
  intro c₁ c₂ v _ h3 _ _
  exact ⟨by simpa [table6L15Spec, table6L15Mul, v] using congrFun h3 3,
    by simpa [table6L15Spec, table6L15Mul, v] using congrFun h3 5⟩
theorem alpha_eq : alpha F (Table6L15 F) = 4 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_four four_le_beta
theorem beta_eq : beta F (Table6L15 F) = 4 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_four four_le_beta
end Table6L15

/-- Bilinear bracket specification for Table 6 `L₁₆` (`main.tex:819-822`). -/
@[expose] def table6L16Mul (F : Type u) [Field F] (a b : Fin 6 → F) : Fin 6 → F :=
  ![0, 0, a 0 * b 1 - a 1 * b 0, a 0 * b 2 - a 2 * b 0,
    a 1 * b 2 - a 2 * b 1 + a 0 * b 3 - a 3 * b 0, a 0 * b 0 + a 1 * b 2 - a 2 * b 1]

/-- `BracketSpec` for Table 6 `L₁₆`. -/
@[expose] def table6L16Spec (F : Type u) [Field F] : BracketSpec F 6 where
  mul := table6L16Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table6L16Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table6L16Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table6L16Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table6L16Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table6L16Mul] <;> ring

/-- Table 6 `L₁₆`: `6`-dimensional nilpotent right Leibniz algebra (`main.tex:819-822`). -/
abbrev Table6L16 (F : Type u) [Field F] := SpecAlgebra (table6L16Spec F)

namespace Table6L16
variable {F : Type u} [Field F]
theorem finrank_eq : Module.finrank F (Table6L16 F) = 6 := SpecAlgebra.finrank_eq
theorem isNilpotent : RightLeibnizAlgebra.IsNilpotent F (Table6L16 F) :=
  SpecAlgebra.isNilpotent_of_triang _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a _ h0 h1 ↦ by simp [table6L16Spec, table6L16Mul, h0, h1])
    (fun a _ h0 _ h2 ↦ by simp [table6L16Spec, table6L16Mul, h0, h2])
    (fun a _ h0 h1 h2 h3 ↦ by simp [table6L16Spec, table6L16Mul, h0, h1, h2, h3])
    (fun a _ h0 h1 h2 _ _ ↦ by simp [table6L16Spec, table6L16Mul, h0, h1, h2])
private lemma four_le_beta : 4 ≤ beta F (Table6L16 F) :=
  four_le_beta_01 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha0 ha1 hb0 hb1 ↦ by
      ext i; fin_cases i <;> simp [table6L16Spec, table6L16Mul, ha0, ha1, hb0, hb1])
private lemma alpha_le_four : alpha F (Table6L16 F) ≤ 4 := by
  refine SpecAlgebra.alpha_le_four_of_e3_bracket _ (fun _ _ ↦ rfl) ?_
  intro c₁ c₂ v _ h3 _ _
  exact ⟨by simpa [table6L16Spec, table6L16Mul, v] using congrFun h3 3,
    by simpa [table6L16Spec, table6L16Mul, v] using congrFun h3 5⟩
theorem alpha_eq : alpha F (Table6L16 F) = 4 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_four four_le_beta
theorem beta_eq : beta F (Table6L16 F) = 4 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_four four_le_beta
end Table6L16

/-- Bilinear bracket specification for Table 6 `L₁₇` (`main.tex:824-828`). -/
@[expose] def table6L17Mul (F : Type u) [Field F] (a b : Fin 6 → F) : Fin 6 → F :=
  ![0, 0, a 0 * b 1 - a 1 * b 0, a 1 * b 2 - a 2 * b 1, a 1 * b 3 - a 3 * b 1,
    a 0 * b 0 + a 0 * b 2 - a 2 * b 0]

/-- `BracketSpec` for Table 6 `L₁₇`. -/
@[expose] def table6L17Spec (F : Type u) [Field F] : BracketSpec F 6 where
  mul := table6L17Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table6L17Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table6L17Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table6L17Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table6L17Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table6L17Mul] <;> ring

/-- Table 6 `L₁₇`: `6`-dimensional nilpotent right Leibniz algebra (`main.tex:824-828`). -/
abbrev Table6L17 (F : Type u) [Field F] := SpecAlgebra (table6L17Spec F)

namespace Table6L17
variable {F : Type u} [Field F]
theorem finrank_eq : Module.finrank F (Table6L17 F) = 6 := SpecAlgebra.finrank_eq
theorem isNilpotent : RightLeibnizAlgebra.IsNilpotent F (Table6L17 F) :=
  SpecAlgebra.isNilpotent_of_triang _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a _ h0 h1 ↦ by simp [table6L17Spec, table6L17Mul, h0, h1])
    (fun a _ _ h1 h2 ↦ by simp [table6L17Spec, table6L17Mul, h1, h2])
    (fun a _ _ h1 _ h3 ↦ by simp [table6L17Spec, table6L17Mul, h1, h3])
    (fun a _ h0 _ h2 _ _ ↦ by simp [table6L17Spec, table6L17Mul, h0, h2])
private lemma four_le_beta : 4 ≤ beta F (Table6L17 F) :=
  four_le_beta_01 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha0 ha1 hb0 hb1 ↦ by
      ext i; fin_cases i <;> simp [table6L17Spec, table6L17Mul, ha0, ha1, hb0, hb1])
private lemma alpha_le_four : alpha F (Table6L17 F) ≤ 4 := by
  refine SpecAlgebra.alpha_le_four_of_e3_bracket _ (fun _ _ ↦ rfl) ?_
  intro c₁ c₂ v _ h3 _ _
  exact ⟨by simpa [table6L17Spec, table6L17Mul, v] using congrFun h3 5,
    by simpa [table6L17Spec, table6L17Mul, v] using congrFun h3 3⟩
theorem alpha_eq : alpha F (Table6L17 F) = 4 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_four four_le_beta
theorem beta_eq : beta F (Table6L17 F) = 4 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_four four_le_beta
end Table6L17

/-- Bilinear bracket specification for Table 6 `L₁₈` (`main.tex:830-834`). -/
@[expose] def table6L18Mul (F : Type u) [Field F] (a b : Fin 6 → F) : Fin 6 → F :=
  ![0, 0, a 0 * b 1 - a 1 * b 0, a 1 * b 2 - a 2 * b 1,
    a 0 * b 2 - a 2 * b 0 + a 1 * b 3 - a 3 * b 1, a 0 * b 0 + a 0 * b 2 - a 2 * b 0]

/-- `BracketSpec` for Table 6 `L₁₈`. -/
@[expose] def table6L18Spec (F : Type u) [Field F] : BracketSpec F 6 where
  mul := table6L18Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table6L18Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table6L18Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table6L18Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table6L18Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table6L18Mul] <;> ring

/-- Table 6 `L₁₈`: `6`-dimensional nilpotent right Leibniz algebra (`main.tex:830-834`). -/
abbrev Table6L18 (F : Type u) [Field F] := SpecAlgebra (table6L18Spec F)

namespace Table6L18
variable {F : Type u} [Field F]
theorem finrank_eq : Module.finrank F (Table6L18 F) = 6 := SpecAlgebra.finrank_eq
theorem isNilpotent : RightLeibnizAlgebra.IsNilpotent F (Table6L18 F) :=
  SpecAlgebra.isNilpotent_of_triang _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a _ h0 h1 ↦ by simp [table6L18Spec, table6L18Mul, h0, h1])
    (fun a _ _ h1 h2 ↦ by simp [table6L18Spec, table6L18Mul, h1, h2])
    (fun a _ h0 h1 h2 h3 ↦ by simp [table6L18Spec, table6L18Mul, h0, h1, h2, h3])
    (fun a _ h0 _ h2 _ _ ↦ by simp [table6L18Spec, table6L18Mul, h0, h2])
private lemma four_le_beta : 4 ≤ beta F (Table6L18 F) :=
  four_le_beta_01 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha0 ha1 hb0 hb1 ↦ by
      ext i; fin_cases i <;> simp [table6L18Spec, table6L18Mul, ha0, ha1, hb0, hb1])
private lemma alpha_le_four : alpha F (Table6L18 F) ≤ 4 := by
  refine SpecAlgebra.alpha_le_four_of_e3_bracket _ (fun _ _ ↦ rfl) ?_
  intro c₁ c₂ v _ h3 _ _
  exact ⟨by simpa [table6L18Spec, table6L18Mul, v] using congrFun h3 5,
    by simpa [table6L18Spec, table6L18Mul, v] using congrFun h3 3⟩
theorem alpha_eq : alpha F (Table6L18 F) = 4 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_four four_le_beta
theorem beta_eq : beta F (Table6L18 F) = 4 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_four four_le_beta
end Table6L18

/-- Bilinear bracket specification for Table 6 `L₁₉^a` (`main.tex:836-841`). -/
@[expose] def table6L19Mul {F : Type u} [Field F] (a : F) (x y : Fin 6 → F) : Fin 6 → F :=
  ![0, 0, x 0 * y 1 - x 1 * y 0, x 0 * y 2 - x 2 * y 0,
    a * (x 1 * y 2 - x 2 * y 1) + x 0 * y 3 - x 3 * y 0,
    x 0 * y 0 + x 1 * y 1 + x 1 * y 2 - x 2 * y 1]

/-- `BracketSpec` for Table 6 `L₁₉^a`. -/
@[expose] def table6L19Spec (F : Type u) [Field F] (a : F) : BracketSpec F 6 where
  mul := table6L19Mul a
  add_mul := by intro x y z; ext i; fin_cases i <;> simp [table6L19Mul] <;> ring
  mul_add := by intro x y z; ext i; fin_cases i <;> simp [table6L19Mul] <;> ring
  smul_mul := by intro r x y; ext i; fin_cases i <;> simp [table6L19Mul] <;> ring
  mul_smul := by intro r x y; ext i; fin_cases i <;> simp [table6L19Mul] <;> ring
  mul_leibniz := by intro x y z; ext i; fin_cases i <;> simp [table6L19Mul] <;> ring

/-- Table 6 `L₁₉^a`: `6`-dimensional nilpotent right Leibniz algebra (`main.tex:836-841`). -/
abbrev Table6L19 (F : Type u) [Field F] (a : F) := SpecAlgebra (table6L19Spec F a)

namespace Table6L19
variable {F : Type u} [Field F] {a : F}
theorem finrank_eq : Module.finrank F (Table6L19 F a) = 6 := SpecAlgebra.finrank_eq
theorem isNilpotent : RightLeibnizAlgebra.IsNilpotent F (Table6L19 F a) :=
  SpecAlgebra.isNilpotent_of_triang _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun x _ h0 h1 ↦ by simp [table6L19Spec, table6L19Mul, h0, h1])
    (fun x _ h0 _ h2 ↦ by simp [table6L19Spec, table6L19Mul, h0, h2])
    (fun x _ h0 h1 h2 h3 ↦ by simp [table6L19Spec, table6L19Mul, h0, h1, h2, h3])
    (fun x _ h0 h1 h2 _ _ ↦ by simp [table6L19Spec, table6L19Mul, h0, h1, h2])
private lemma four_le_beta : 4 ≤ beta F (Table6L19 F a) :=
  four_le_beta_01 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun x y hx0 hx1 hy0 hy1 ↦ by
      ext i; fin_cases i <;> simp [table6L19Spec, table6L19Mul, hx0, hx1, hy0, hy1])
private lemma alpha_le_four : alpha F (Table6L19 F a) ≤ 4 := by
  refine SpecAlgebra.alpha_le_four_of_e3_bracket _ (fun _ _ ↦ rfl) ?_
  intro c₁ c₂ v _ h3 _ _
  exact ⟨by simpa [table6L19Spec, table6L19Mul, v] using congrFun h3 3,
    by simpa [table6L19Spec, table6L19Mul, v] using congrFun h3 5⟩
theorem alpha_eq : alpha F (Table6L19 F a) = 4 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_four four_le_beta
theorem beta_eq : beta F (Table6L19 F a) = 4 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_four four_le_beta
end Table6L19

/-- Bilinear bracket specification for Table 6 `L₂₀` (`main.tex:843-848`). -/
@[expose] def table6L20Mul {F : Type u} [Field F] (i : F) (a b : Fin 6 → F) : Fin 6 → F :=
  ![0, 0, a 0 * b 1 - a 1 * b 0,
    a 0 * b 2 - a 2 * b 0 + i * (a 1 * b 2 - a 2 * b 1),
    a 0 * b 3 - a 3 * b 0 + i * (a 1 * b 3 - a 3 * b 1),
    a 0 * b 0 + a 1 * b 1 + a 1 * b 2 - a 2 * b 1]

/-- `BracketSpec` for Table 6 `L₂₀`. -/
@[expose] def table6L20Spec (F : Type u) [Field F] (i : F) : BracketSpec F 6 where
  mul := table6L20Mul i
  add_mul := by intro a b c; ext k; fin_cases k <;> simp [table6L20Mul] <;> ring
  mul_add := by intro a b c; ext k; fin_cases k <;> simp [table6L20Mul] <;> ring
  smul_mul := by intro r a b; ext k; fin_cases k <;> simp [table6L20Mul] <;> ring
  mul_smul := by intro r a b; ext k; fin_cases k <;> simp [table6L20Mul] <;> ring
  mul_leibniz := by intro a b c; ext k; fin_cases k <;> simp [table6L20Mul] <;> ring

/-- Table 6 `L₂₀`: `6`-dimensional nilpotent right Leibniz algebra (`main.tex:843-848`). -/
abbrev Table6L20 (F : Type u) [Field F] (i : F) := SpecAlgebra (table6L20Spec F i)

namespace Table6L20
variable {F : Type u} [Field F] {i : F}
theorem finrank_eq : Module.finrank F (Table6L20 F i) = 6 := SpecAlgebra.finrank_eq
theorem isNilpotent : RightLeibnizAlgebra.IsNilpotent F (Table6L20 F i) :=
  SpecAlgebra.isNilpotent_of_triang _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a _ h0 h1 ↦ by simp [table6L20Spec, table6L20Mul, h0, h1])
    (fun a _ h0 h1 h2 ↦ by simp [table6L20Spec, table6L20Mul, h0, h1, h2])
    (fun a _ h0 h1 _ h3 ↦ by simp [table6L20Spec, table6L20Mul, h0, h1, h3])
    (fun a _ h0 h1 h2 _ _ ↦ by simp [table6L20Spec, table6L20Mul, h0, h1, h2])
private lemma four_le_beta : 4 ≤ beta F (Table6L20 F i) :=
  four_le_beta_01 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha0 ha1 hb0 hb1 ↦ by
      ext k; fin_cases k <;> simp [table6L20Spec, table6L20Mul, ha0, ha1, hb0, hb1])
private lemma alpha_le_four : alpha F (Table6L20 F i) ≤ 4 := by
  refine SpecAlgebra.alpha_le_four_of_e3_bracket _ (fun _ _ ↦ rfl) ?_
  intro c₁ c₂ v _ h3 _ _
  have h5' : c₂ = 0 := by simpa [table6L20Spec, table6L20Mul, v] using congrFun h3 5
  have h3' : c₁ + i * c₂ = 0 := by simpa [table6L20Spec, table6L20Mul, v] using congrFun h3 3
  rw [h5', mul_zero, add_zero] at h3'
  exact ⟨h3', h5'⟩
theorem alpha_eq : alpha F (Table6L20 F i) = 4 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_four four_le_beta
theorem beta_eq : beta F (Table6L20 F i) = 4 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_four four_le_beta
end Table6L20

end Table6

end Papers.arxiv_2105_06797
