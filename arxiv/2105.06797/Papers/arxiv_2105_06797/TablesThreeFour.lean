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
# Section 5 Classification Tables 3 and 4 (`5`-Dimensional Solvable, `3`-Dim Nilradical)

This module formalizes all entries of Tables 3 and 4 (`main.tex`, Section 5, lines 569--711) of
Ceballos and Towers (`arXiv:2105.06797v1`) not already covered in
`Papers.arxiv_2105_06797.Tables` or `Papers.arxiv_2105_06797.ClassificationTables`, under standard
Lean axioms:

- **Table 3** (`L_1`--`L_{14}`, lines 569--655):
  - `Table3L2` (`α = β = 2` over any field) and `Table3L4` (`α = β = 2` whenever `(2 : F) ≠ 0`).
  - `Table3L5`, `Table3L6`, `Table3L7`, `Table3L8`, `Table3L9`, `Table3L10`, `Table3L11`,
    `Table3L12`, `Table3L13`, `Table3L14` (`α = β = 3` over any field).
  - (`L_1` inconsistency is proved in `Papers.arxiv_2105_06797.table3L1_inconsistent`; `L_3` is
    formalized in `Papers.arxiv_2105_06797.Table3L3`.)
- **Table 4** (`L_{15}`--`L_{22}`, lines 658--711):
  - `Table4L15`, `Table4L16`, `Table4L18`, `Table4L19`, `Table4L20`, `Table4L21`, `Table4L22`
    (`α = β = 3` over any field).
  - (`L_{17}` non-Leibniz disproof is in `Papers.arxiv_2105_06797.table4L17_not_rightLeibniz`.)
-/

public section

namespace Papers.arxiv_2105_06797

universe u

section Helpers

variable {F : Type u} [Field F]

private lemma isSolvable_of_34_zero (S : BracketSpec F 5)
    (h34 : ∀ a b : Fin 5 → F, (S.mul a b) 3 = 0 ∧ (S.mul a b) 4 = 0)
    (hvan : ∀ a b : Fin 5 → F, a 3 = 0 → a 4 = 0 → b 3 = 0 → b 4 = 0 → S.mul a b = 0) :
    IsSolvable F (SpecAlgebra S) := by
  refine SpecAlgebra.isSolvable_of_coord_support _ (fun i ↦ i = 3 ∨ i = 4)
    (fun i ↦ i = 3 ∨ i = 4) ?_ ?_ ?_
  · intro a b i hi; rcases hi with rfl | rfl
    · exact (h34 a b).1
    · exact (h34 a b).2
  · intro a b _ _ i hi; rcases hi with rfl | rfl
    · exact (h34 a b).1
    · exact (h34 a b).2
  · intro a b ha hb
    exact hvan a b (ha 3 (Or.inl rfl)) (ha 4 (Or.inr rfl)) (hb 3 (Or.inl rfl)) (hb 4 (Or.inr rfl))

private lemma three_le_beta_of_34 (S : BracketSpec F 5)
    (h34 : ∀ a b : Fin 5 → F, (S.mul a b) 3 = 0 ∧ (S.mul a b) 4 = 0)
    (hvan : ∀ a b : Fin 5 → F, a 3 = 0 → a 4 = 0 → b 3 = 0 → b 4 = 0 → S.mul a b = 0) :
    3 ≤ beta F (SpecAlgebra S) := by
  refine le_trans (by decide) (SpecAlgebra.card_le_beta_of_coord_ideal _
    (fun i : Fin 5 ↦ i = 3 ∨ i = 4) ?_ ?_ ?_)
  · intro a b _ i hi; rcases hi with rfl | rfl
    · exact (h34 a b).1
    · exact (h34 a b).2
  · intro a b _ i hi; rcases hi with rfl | rfl
    · exact (h34 a b).1
    · exact (h34 a b).2
  · intro a b ha hb
    exact hvan a b (ha 3 (Or.inl rfl)) (ha 4 (Or.inr rfl)) (hb 3 (Or.inl rfl)) (hb 4 (Or.inr rfl))

private lemma alpha_le_three_of_01 (S : BracketSpec F 5)
    (h01 : ∀ v u : Fin 5 → F, v 3 = 0 → v 4 = 0 →
      (S.mul v u) 0 = v 0 * u 3 ∧ (S.mul v u) 1 = v 1 * u 4) :
    alpha F (SpecAlgebra S) ≤ 3 := by
  refine SpecAlgebra.alpha_le_three_of_proj45 S ?_ ?_
  · intro u hu
    rcases hu with hu3 | hu4
    · refine ⟨0, fun v hv3 hv4 hvu ↦ ?_⟩
      have h0 : v 0 * u 3 = 0 := (h01 v u hv3 hv4).1 ▸ congrFun hvu 0
      exact (mul_eq_zero.mp h0).resolve_right hu3
    · refine ⟨1, fun v hv3 hv4 hvu ↦ ?_⟩
      have h1 : v 1 * u 4 = 0 := (h01 v u hv3 hv4).2 ▸ congrFun hvu 1
      exact (mul_eq_zero.mp h1).resolve_right hu4
  · refine ⟨2, fun u w hu3 _ _ hw4 v hv3 hv4 hvu hvw j hj ↦ ?_⟩
    fin_cases j
    · simpa [(h01 v u hv3 hv4).1, hu3] using congrFun hvu 0
    · simpa [(h01 v w hv3 hv4).2, hw4] using congrFun hvw 1
    · exact absurd rfl hj

private lemma alpha_le_three_of_02 (S : BracketSpec F 5)
    (h02 : ∀ v u : Fin 5 → F, v 3 = 0 → v 4 = 0 →
      (S.mul v u) 0 = v 0 * u 3 ∧ (S.mul v u) 2 = v 2 * u 4) :
    alpha F (SpecAlgebra S) ≤ 3 := by
  refine SpecAlgebra.alpha_le_three_of_proj45 S ?_ ?_
  · intro u hu
    rcases hu with hu3 | hu4
    · refine ⟨0, fun v hv3 hv4 hvu ↦ ?_⟩
      have h0 : v 0 * u 3 = 0 := (h02 v u hv3 hv4).1 ▸ congrFun hvu 0
      exact (mul_eq_zero.mp h0).resolve_right hu3
    · refine ⟨2, fun v hv3 hv4 hvu ↦ ?_⟩
      have h2 : v 2 * u 4 = 0 := (h02 v u hv3 hv4).2 ▸ congrFun hvu 2
      exact (mul_eq_zero.mp h2).resolve_right hu4
  · refine ⟨1, fun u w hu3 _ _ hw4 v hv3 hv4 hvu hvw j hj ↦ ?_⟩
    fin_cases j
    · simpa [(h02 v u hv3 hv4).1, hu3] using congrFun hvu 0
    · exact absurd rfl hj
    · simpa [(h02 v w hv3 hv4).2, hw4] using congrFun hvw 2

end Helpers

section Table3

/-! ### Table 3 (`L₂`, `L₄`, `L₅`--`L₁₄`) -/

/-- Bilinear bracket specification for Table 3 `L₂` (`main.tex:583-586`). -/
@[expose] def table3L2Mul (F : Type u) [Field F] (a b : Fin 5 → F) : Fin 5 → F :=
  ![a 0 * b 3 - a 3 * b 0,
    a 1 * b 4,
    a 1 * b 0 + a 2 * (b 3 + b 4),
    0,
    0]

/-- `BracketSpec` for Table 3 `L₂`. -/
@[expose] def table3L2Spec (F : Type u) [Field F] : BracketSpec F 5 where
  mul := table3L2Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table3L2Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table3L2Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table3L2Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table3L2Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table3L2Mul] <;> ring

/-- Table 3 `L₂`: `5`-dimensional solvable right Leibniz algebra (`main.tex:583-586`). -/
abbrev Table3L2 (F : Type u) [Field F] := SpecAlgebra (table3L2Spec F)

namespace Table3L2

variable {F : Type u} [Field F]

theorem finrank_eq : Module.finrank F (Table3L2 F) = 5 := SpecAlgebra.finrank_eq

theorem isSolvable : IsSolvable F (Table3L2 F) := by
  refine SpecAlgebra.isSolvable_of_coord_support _ (fun i ↦ i = 3 ∨ i = 4) (fun i ↦ i ≠ 2)
    (fun _ _ _ hi ↦ by rcases hi with rfl | rfl <;> rfl) ?_ ?_
  · intro a b ha hb i hi; fin_cases i
    all_goals first | exact absurd rfl hi |
      simp [table3L2Spec, table3L2Mul, ha 3 (Or.inl rfl), hb 3 (Or.inl rfl), hb 4 (Or.inr rfl)]
  · intro a b ha hb; ext i; fin_cases i <;>
      simp [table3L2Spec, table3L2Mul, ha 0 (by decide), ha 1 (by decide),
        ha 3 (by decide), hb 0 (by decide), hb 3 (by decide), hb 4 (by decide)]

private lemma two_le_beta : 2 ≤ beta F (Table3L2 F) := by
  refine le_trans (by decide) (SpecAlgebra.card_le_beta_of_coord_ideal _
    (fun i : Fin 5 ↦ i = 1 ∨ i = 3 ∨ i = 4) ?_ ?_ ?_)
  · intro a b ha i hi
    rcases hi with rfl | rfl | rfl <;>
      simp [table3L2Spec, table3L2Mul, ha 1 (Or.inl rfl)]
  · intro a b hb i hi
    rcases hi with rfl | rfl | rfl <;>
      simp [table3L2Spec, table3L2Mul, hb 4 (Or.inr (Or.inr rfl))]
  · intro a b ha hb; ext i; fin_cases i <;>
      simp [table3L2Spec, table3L2Mul, ha 1 (Or.inl rfl), ha 3 (Or.inr (Or.inl rfl)),
        hb 3 (Or.inr (Or.inl rfl)), hb 4 (Or.inr (Or.inr rfl))]

private lemma alpha_le_two : alpha F (Table3L2 F) ≤ 2 := by
  have : FiniteDimensional F (Table3L2 F) := SpecAlgebra.finiteDimensional
  rw [alpha_le_iff]
  intro A hA
  let π : ↥A.toSubmodule →ₗ[F] (F × F) :=
    { toFun := fun x ↦ (x.1.vec 3, x.1.vec 4)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker π
  have hrange_le : Module.finrank F ↥(LinearMap.range π) ≤ 2 := by
    simpa [Module.finrank_prod, Module.finrank_self] using Submodule.finrank_le (LinearMap.range π)
  have hrc : Module.finrank F ↥(LinearMap.range π) = 0 ∨
      Module.finrank F ↥(LinearMap.range π) = 1 ∨
      Module.finrank F ↥(LinearMap.range π) = 2 := by omega
  rcases hrc with hr0 | hr1 | hr2
  · have hpi0 : π = 0 := by
      refine LinearMap.ext fun x ↦ ?_
      have hx : π x ∈ (⊥ : Submodule F (F × F)) :=
        Submodule.finrank_eq_zero.mp hr0 ▸ LinearMap.mem_range_self π x
      exact (Submodule.mem_bot F).mp hx
    have h34 : ∀ x : ↥A.toSubmodule, x.1.vec 3 = 0 ∧ x.1.vec 4 = 0 :=
      fun x ↦ Prod.mk.inj (LinearMap.congr_fun hpi0 x)
    by_cases hex : ∃ u : ↥A.toSubmodule, u.1.vec 0 ≠ 0
    · obtain ⟨u, hu0⟩ := hex
      let f : ↥A.toSubmodule →ₗ[F] (F × F) :=
        { toFun := fun x ↦ (x.1.vec 0, x.1.vec 2)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hinj : Function.Injective f := by
        rw [injective_iff_map_eq_zero]
        intro x hx02
        obtain ⟨hx0, hx2⟩ := Prod.mk.inj hx02
        have hxu := congrArg (fun z : Table3L2 F ↦ z.vec 2)
          (Subalgebra.isAbelian_iff.mp hA x.1 x.2 u.1 u.2)
        simp only [SpecAlgebra.bracket_vec, table3L2Spec, table3L2Mul, (h34 u).1, (h34 u).2,
          add_zero, mul_zero, SpecAlgebra.zero_vec, Pi.zero_apply] at hxu
        have hx1 := (mul_eq_zero.mp hxu).resolve_right hu0
        apply Subtype.ext; ext i; fin_cases i <;> simp [hx0, hx1, hx2, (h34 x).1, (h34 x).2]
      calc Module.finrank F ↥A.toSubmodule
          ≤ Module.finrank F (F × F) := LinearMap.finrank_le_finrank_of_injective hinj
        _ = 2 := by rw [Module.finrank_prod, Module.finrank_self]
    · push Not at hex
      let f : ↥A.toSubmodule →ₗ[F] (F × F) :=
        { toFun := fun x ↦ (x.1.vec 1, x.1.vec 2)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hinj : Function.Injective f := by
        rw [injective_iff_map_eq_zero]
        intro x hx12
        obtain ⟨hx1, hx2⟩ := Prod.mk.inj hx12
        apply Subtype.ext; ext i; fin_cases i <;>
          simp [hex x, hx1, hx2, (h34 x).1, (h34 x).2]
      calc Module.finrank F ↥A.toSubmodule
          ≤ Module.finrank F (F × F) := LinearMap.finrank_le_finrank_of_injective hinj
        _ = 2 := by rw [Module.finrank_prod, Module.finrank_self]
  · have hrange_ne : LinearMap.range π ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hr1; omega
    obtain ⟨p, ⟨u, hu⟩, hp_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hrange_ne
    have hker_le1 : Module.finrank F ↥(LinearMap.ker π) ≤ 1 := by
      have hu34 : u.1.vec 3 ≠ 0 ∨ u.1.vec 4 ≠ 0 := by
        by_contra hboth; push Not at hboth
        exact hp_ne (hu ▸ Prod.ext hboth.1 hboth.2)
      by_cases hu3 : u.1.vec 3 = 0
      · have hu4 : u.1.vec 4 ≠ 0 := hu34.resolve_left (not_not.mpr hu3)
        let f : ↥(LinearMap.ker π) →ₗ[F] F :=
          { toFun := fun x ↦ x.1.1.vec 0
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        have hinj : Function.Injective f := by
          rw [injective_iff_map_eq_zero]
          intro x hx0
          have hx0' : x.1.1.vec 0 = 0 := hx0
          obtain ⟨hx3, hx4⟩ := Prod.mk.inj (show (x.1.1.vec 3, x.1.1.vec 4) = (0, 0) from x.2)
          have hxu := Subalgebra.isAbelian_iff.mp hA x.1.1 x.1.2 u.1 u.2
          have hx1 : x.1.1.vec 1 = 0 := by
            have h1 := congrArg (fun z : Table3L2 F ↦ z.vec 1) hxu
            simp only [SpecAlgebra.bracket_vec, table3L2Spec, table3L2Mul,
              SpecAlgebra.zero_vec, Pi.zero_apply] at h1
            exact (mul_eq_zero.mp h1).resolve_right hu4
          have hx2 : x.1.1.vec 2 = 0 := by
            have h2 := congrArg (fun z : Table3L2 F ↦ z.vec 2) hxu
            simp only [SpecAlgebra.bracket_vec, table3L2Spec, table3L2Mul, hx1, zero_mul,
              zero_add, hu3, SpecAlgebra.zero_vec, Pi.zero_apply] at h2
            exact (mul_eq_zero.mp h2).resolve_right hu4
          apply Subtype.ext; apply Subtype.ext; ext i; fin_cases i <;>
            simp [hx0', hx1, hx2, hx3, hx4]
        exact (LinearMap.finrank_le_finrank_of_injective hinj).trans (by simp)
      · by_cases hsum : u.1.vec 3 + u.1.vec 4 = 0
        · have hu4 : u.1.vec 4 ≠ 0 := fun h4 ↦ hu3 (by linear_combination hsum - h4)
          let f : ↥(LinearMap.ker π) →ₗ[F] F :=
            { toFun := fun x ↦ x.1.1.vec 2
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          have hinj : Function.Injective f := by
            rw [injective_iff_map_eq_zero]
            intro x hx2
            have hx2' : x.1.1.vec 2 = 0 := hx2
            obtain ⟨hx3, hx4⟩ := Prod.mk.inj (show (x.1.1.vec 3, x.1.1.vec 4) = (0, 0) from x.2)
            have hxu := Subalgebra.isAbelian_iff.mp hA x.1.1 x.1.2 u.1 u.2
            have hx0 : x.1.1.vec 0 = 0 := by
              have h0 := congrArg (fun z : Table3L2 F ↦ z.vec 0) hxu
              simp only [SpecAlgebra.bracket_vec, table3L2Spec, table3L2Mul, hx3, zero_mul,
                sub_zero, SpecAlgebra.zero_vec, Pi.zero_apply] at h0
              exact (mul_eq_zero.mp h0).resolve_right hu3
            have hx1 : x.1.1.vec 1 = 0 := by
              have h1 := congrArg (fun z : Table3L2 F ↦ z.vec 1) hxu
              simp only [SpecAlgebra.bracket_vec, table3L2Spec, table3L2Mul,
                SpecAlgebra.zero_vec, Pi.zero_apply] at h1
              exact (mul_eq_zero.mp h1).resolve_right hu4
            apply Subtype.ext; apply Subtype.ext; ext i; fin_cases i <;>
              simp [hx0, hx1, hx2', hx3, hx4]
          exact (LinearMap.finrank_le_finrank_of_injective hinj).trans (by simp)
        · let f : ↥(LinearMap.ker π) →ₗ[F] F :=
            { toFun := fun x ↦ x.1.1.vec 1
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          have hinj : Function.Injective f := by
            rw [injective_iff_map_eq_zero]
            intro x hx1
            have hx1' : x.1.1.vec 1 = 0 := hx1
            obtain ⟨hx3, hx4⟩ := Prod.mk.inj (show (x.1.1.vec 3, x.1.1.vec 4) = (0, 0) from x.2)
            have hxu := Subalgebra.isAbelian_iff.mp hA x.1.1 x.1.2 u.1 u.2
            have hx0 : x.1.1.vec 0 = 0 := by
              have h0 := congrArg (fun z : Table3L2 F ↦ z.vec 0) hxu
              simp only [SpecAlgebra.bracket_vec, table3L2Spec, table3L2Mul, hx3, zero_mul,
                sub_zero, SpecAlgebra.zero_vec, Pi.zero_apply] at h0
              exact (mul_eq_zero.mp h0).resolve_right hu3
            have hx2 : x.1.1.vec 2 = 0 := by
              have h2 := congrArg (fun z : Table3L2 F ↦ z.vec 2) hxu
              simp only [SpecAlgebra.bracket_vec, table3L2Spec, table3L2Mul, hx1',
                SpecAlgebra.zero_vec, Pi.zero_apply, Matrix.cons_val,
                zero_mul, zero_add] at h2
              exact (mul_eq_zero.mp h2).resolve_right hsum
            apply Subtype.ext; apply Subtype.ext; ext i; fin_cases i <;>
              simp [hx0, hx1', hx2, hx3, hx4]
          exact (LinearMap.finrank_le_finrank_of_injective hinj).trans (by simp)
    omega
  · have htop : LinearMap.range π = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_prod, Module.finrank_self]; omega)
    obtain ⟨u, hu⟩ := (htop ▸ Submodule.mem_top : (1, (0 : F)) ∈ LinearMap.range π)
    obtain ⟨w, hw⟩ := (htop ▸ Submodule.mem_top : ((0 : F), 1) ∈ LinearMap.range π)
    obtain ⟨hu3, hu4⟩ := Prod.mk.inj hu
    obtain ⟨hw3, hw4⟩ := Prod.mk.inj hw
    have hker0 : LinearMap.ker π = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨hx3, hx4⟩ := Prod.mk.inj (show (x.1.vec 3, x.1.vec 4) = (0, 0) from hx)
      have hxu := Subalgebra.isAbelian_iff.mp hA x.1 x.2 u.1 u.2
      have hxw := Subalgebra.isAbelian_iff.mp hA x.1 x.2 w.1 w.2
      have hx0 : x.1.vec 0 = 0 := by
        simpa [table3L2Spec, table3L2Mul, hu3, hx3] using
          congrArg (fun z : Table3L2 F ↦ z.vec 0) hxu
      have hx1 : x.1.vec 1 = 0 := by
        simpa [table3L2Spec, table3L2Mul, hw4] using
          congrArg (fun z : Table3L2 F ↦ z.vec 1) hxw
      have hx2 : x.1.vec 2 = 0 := by
        simpa [table3L2Spec, table3L2Mul, hu3, hu4, hx1] using
          congrArg (fun z : Table3L2 F ↦ z.vec 2) hxu
      rw [Submodule.mem_bot]
      apply Subtype.ext; ext i; fin_cases i <;> simp [hx0, hx1, hx2, hx3, hx4]
    rw [hker0, finrank_bot] at hrn
    omega

theorem alpha_eq : alpha F (Table3L2 F) = 2 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_two two_le_beta

theorem beta_eq : beta F (Table3L2 F) = 2 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_two two_le_beta

end Table3L2

/-- Bilinear bracket specification for Table 3 `L₄` (`main.tex:593-596`). -/
@[expose] def table3L4Mul (F : Type u) [Field F] (a b : Fin 5 → F) : Fin 5 → F :=
  ![a 0 * b 3 - a 3 * b 0,
    a 1 * b 4 - a 4 * b 1,
    a 0 * b 0 + 2 * (a 2 * b 3),
    0,
    0]

/-- `BracketSpec` for Table 3 `L₄`. -/
@[expose] def table3L4Spec (F : Type u) [Field F] : BracketSpec F 5 where
  mul := table3L4Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table3L4Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table3L4Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table3L4Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table3L4Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table3L4Mul] <;> ring

/-- Table 3 `L₄`: `5`-dimensional solvable right Leibniz algebra (`main.tex:593-596`). -/
abbrev Table3L4 (F : Type u) [Field F] := SpecAlgebra (table3L4Spec F)

namespace Table3L4

variable {F : Type u} [Field F]

theorem finrank_eq : Module.finrank F (Table3L4 F) = 5 := SpecAlgebra.finrank_eq

theorem isSolvable : IsSolvable F (Table3L4 F) := by
  refine SpecAlgebra.isSolvable_of_coord_support _ (fun i ↦ i = 3 ∨ i = 4) (fun i ↦ i ≠ 2)
    (fun _ _ _ hi ↦ by rcases hi with rfl | rfl <;> rfl) ?_ ?_
  · intro a b ha hb i hi; fin_cases i
    all_goals first | exact absurd rfl hi |
      simp [table3L4Spec, table3L4Mul, ha 3 (Or.inl rfl), ha 4 (Or.inr rfl),
        hb 3 (Or.inl rfl), hb 4 (Or.inr rfl)]
  · intro a b ha hb; ext i; fin_cases i <;>
      simp [table3L4Spec, table3L4Mul, ha 0 (by decide), ha 1 (by decide), ha 3 (by decide),
        ha 4 (by decide), hb 0 (by decide), hb 1 (by decide), hb 3 (by decide), hb 4 (by decide)]

private lemma two_le_beta : 2 ≤ beta F (Table3L4 F) := by
  refine le_trans (by decide) (SpecAlgebra.card_le_beta_of_coord_ideal _
    (fun i : Fin 5 ↦ i = 0 ∨ i = 3 ∨ i = 4) ?_ ?_ ?_)
  · intro a b ha i hi
    rcases hi with rfl | rfl | rfl <;>
      simp [table3L4Spec, table3L4Mul, ha 0 (Or.inl rfl), ha 3 (Or.inr (Or.inl rfl))]
  · intro a b hb i hi
    rcases hi with rfl | rfl | rfl <;>
      simp [table3L4Spec, table3L4Mul, hb 0 (Or.inl rfl), hb 3 (Or.inr (Or.inl rfl))]
  · intro a b ha hb; ext i; fin_cases i <;>
      simp [table3L4Spec, table3L4Mul, ha 0 (Or.inl rfl), ha 3 (Or.inr (Or.inl rfl)),
        ha 4 (Or.inr (Or.inr rfl)), hb 0 (Or.inl rfl), hb 3 (Or.inr (Or.inl rfl)),
        hb 4 (Or.inr (Or.inr rfl))]

private lemma alpha_le_two (h2 : (2 : F) ≠ 0) : alpha F (Table3L4 F) ≤ 2 := by
  have : FiniteDimensional F (Table3L4 F) := SpecAlgebra.finiteDimensional
  rw [alpha_le_iff]
  intro A hA
  have hx0_of_3 : ∀ x ∈ A, x.vec 3 = 0 → x.vec 0 = 0 := by
    intro x hx hx3
    have hxx := congrArg (fun z : Table3L4 F ↦ z.vec 2) (Subalgebra.isAbelian_iff.mp hA x hx x hx)
    simp only [SpecAlgebra.bracket_vec, table3L4Spec, table3L4Mul, hx3, mul_zero, add_zero,
      SpecAlgebra.zero_vec, Pi.zero_apply] at hxx
    exact mul_self_eq_zero.mp hxx
  let π : ↥A.toSubmodule →ₗ[F] (F × F) :=
    { toFun := fun x ↦ (x.1.vec 3, x.1.vec 4)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker π
  have hrange_le : Module.finrank F ↥(LinearMap.range π) ≤ 2 := by
    simpa [Module.finrank_prod, Module.finrank_self] using Submodule.finrank_le (LinearMap.range π)
  have hrc : Module.finrank F ↥(LinearMap.range π) = 0 ∨
      Module.finrank F ↥(LinearMap.range π) = 1 ∨
      Module.finrank F ↥(LinearMap.range π) = 2 := by omega
  rcases hrc with hr0 | hr1 | hr2
  · have hpi0 : π = 0 := by
      refine LinearMap.ext fun x ↦ ?_
      have hx : π x ∈ (⊥ : Submodule F (F × F)) :=
        Submodule.finrank_eq_zero.mp hr0 ▸ LinearMap.mem_range_self π x
      exact (Submodule.mem_bot F).mp hx
    let f : ↥A.toSubmodule →ₗ[F] (F × F) :=
      { toFun := fun x ↦ (x.1.vec 1, x.1.vec 2)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro x hx12
      obtain ⟨hx1, hx2⟩ := Prod.mk.inj hx12
      obtain ⟨hx3, hx4⟩ := Prod.mk.inj (LinearMap.congr_fun hpi0 x)
      apply Subtype.ext; ext i; fin_cases i <;>
        simp [hx0_of_3 x.1 x.2 hx3, hx1, hx2, hx3, hx4]
    calc Module.finrank F ↥A.toSubmodule
        ≤ Module.finrank F (F × F) := LinearMap.finrank_le_finrank_of_injective hinj
      _ = 2 := by rw [Module.finrank_prod, Module.finrank_self]
  · have hrange_ne : LinearMap.range π ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hr1; omega
    obtain ⟨p, ⟨u, hu⟩, hp_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hrange_ne
    have hker_le1 : Module.finrank F ↥(LinearMap.ker π) ≤ 1 := by
      have hu34 : u.1.vec 3 ≠ 0 ∨ u.1.vec 4 ≠ 0 := by
        by_contra hboth; push Not at hboth
        exact hp_ne (hu ▸ Prod.ext hboth.1 hboth.2)
      by_cases hu3 : u.1.vec 3 = 0
      · have hu4 : u.1.vec 4 ≠ 0 := hu34.resolve_left (not_not.mpr hu3)
        let f : ↥(LinearMap.ker π) →ₗ[F] F :=
          { toFun := fun x ↦ x.1.1.vec 2
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        have hinj : Function.Injective f := by
          rw [injective_iff_map_eq_zero]
          intro x hx2
          have hx2' : x.1.1.vec 2 = 0 := hx2
          obtain ⟨hx3, hx4⟩ := Prod.mk.inj (show (x.1.1.vec 3, x.1.1.vec 4) = (0, 0) from x.2)
          have hxu := Subalgebra.isAbelian_iff.mp hA x.1.1 x.1.2 u.1 u.2
          have hx1 : x.1.1.vec 1 = 0 := by
            have h1 := congrArg (fun z : Table3L4 F ↦ z.vec 1) hxu
            simp only [SpecAlgebra.bracket_vec, table3L4Spec, table3L4Mul, hx4, zero_mul,
              sub_zero, SpecAlgebra.zero_vec, Pi.zero_apply] at h1
            exact (mul_eq_zero.mp h1).resolve_right hu4
          apply Subtype.ext; apply Subtype.ext; ext i; fin_cases i <;>
            simp [hx0_of_3 x.1.1 x.1.2 hx3, hx1, hx2', hx3, hx4]
        exact (LinearMap.finrank_le_finrank_of_injective hinj).trans (by simp)
      · let f : ↥(LinearMap.ker π) →ₗ[F] F :=
          { toFun := fun x ↦ x.1.1.vec 1
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        have hinj : Function.Injective f := by
          rw [injective_iff_map_eq_zero]
          intro x hx1
          have hx1' : x.1.1.vec 1 = 0 := hx1
          obtain ⟨hx3, hx4⟩ := Prod.mk.inj (show (x.1.1.vec 3, x.1.1.vec 4) = (0, 0) from x.2)
          have hx0 := hx0_of_3 x.1.1 x.1.2 hx3
          have hxu := Subalgebra.isAbelian_iff.mp hA x.1.1 x.1.2 u.1 u.2
          have hx2 : x.1.1.vec 2 = 0 := by
            have h2c := congrArg (fun z : Table3L4 F ↦ z.vec 2) hxu
            simp only [SpecAlgebra.bracket_vec, table3L4Spec, table3L4Mul, hx0, zero_mul,
              zero_add, SpecAlgebra.zero_vec, Pi.zero_apply, Matrix.cons_val] at h2c
            have h2c' : (2 * u.1.vec 3) * x.1.1.vec 2 = 0 := by linear_combination h2c
            exact (mul_eq_zero.mp h2c').resolve_left (mul_ne_zero h2 hu3)
          apply Subtype.ext; apply Subtype.ext; ext i; fin_cases i <;>
            simp [hx0, hx1', hx2, hx3, hx4]
        exact (LinearMap.finrank_le_finrank_of_injective hinj).trans (by simp)
    omega
  · have htop : LinearMap.range π = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_prod, Module.finrank_self]; omega)
    obtain ⟨u, hu⟩ := (htop ▸ Submodule.mem_top : (1, (0 : F)) ∈ LinearMap.range π)
    obtain ⟨w, hw⟩ := (htop ▸ Submodule.mem_top : ((0 : F), 1) ∈ LinearMap.range π)
    obtain ⟨hu3, _⟩ := Prod.mk.inj hu
    obtain ⟨_, hw4⟩ := Prod.mk.inj hw
    have hker0 : LinearMap.ker π = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨hx3, hx4⟩ := Prod.mk.inj (show (x.1.vec 3, x.1.vec 4) = (0, 0) from hx)
      have hx0 := hx0_of_3 x.1 x.2 hx3
      have hxu := Subalgebra.isAbelian_iff.mp hA x.1 x.2 u.1 u.2
      have hxw := Subalgebra.isAbelian_iff.mp hA x.1 x.2 w.1 w.2
      have hx1 : x.1.vec 1 = 0 := by
        simpa [table3L4Spec, table3L4Mul, hw4, hx4] using
          congrArg (fun z : Table3L4 F ↦ z.vec 1) hxw
      have hx2 : x.1.vec 2 = 0 := by
        have h2c := congrArg (fun z : Table3L4 F ↦ z.vec 2) hxu
        simp only [SpecAlgebra.bracket_vec, table3L4Spec, table3L4Mul, hx0, zero_mul, zero_add,
          hu3, mul_one, SpecAlgebra.zero_vec, Pi.zero_apply] at h2c
        exact (mul_eq_zero.mp h2c).resolve_left h2
      rw [Submodule.mem_bot]
      apply Subtype.ext; ext i; fin_cases i <;> simp [hx0, hx1, hx2, hx3, hx4]
    rw [hker0, finrank_bot] at hrn
    omega

theorem alpha_eq (h2 : (2 : F) ≠ 0) : alpha F (Table3L4 F) = 2 :=
  SpecAlgebra.alpha_eq_of_bounds (alpha_le_two h2) two_le_beta

theorem beta_eq (h2 : (2 : F) ≠ 0) : beta F (Table3L4 F) = 2 :=
  SpecAlgebra.beta_eq_of_bounds (alpha_le_two h2) two_le_beta

end Table3L4

/-- Bilinear bracket specification for Table 3 `L₅^{μ₁,μ₂}` (`main.tex:598-602`). -/
@[expose] def table3L5Mul {F : Type u} [Field F] (μ₁ μ₂ : F) (a b : Fin 5 → F) : Fin 5 → F :=
  ![a 0 * b 3 - a 3 * b 0,
    a 1 * b 4 - a 4 * b 1,
    μ₁ * (a 2 * b 3 - a 3 * b 2) + μ₂ * (a 2 * b 4 - a 4 * b 2),
    0,
    0]

/-- `BracketSpec` for Table 3 `L₅^{μ₁,μ₂}`. -/
@[expose] def table3L5Spec (F : Type u) [Field F] (μ₁ μ₂ : F) : BracketSpec F 5 where
  mul := table3L5Mul μ₁ μ₂
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table3L5Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table3L5Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table3L5Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table3L5Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table3L5Mul] <;> ring

/-- Table 3 `L₅^{μ₁,μ₂}`: `5`-dimensional solvable right Leibniz algebra (`main.tex:598-602`). -/
abbrev Table3L5 (F : Type u) [Field F] (μ₁ μ₂ : F) := SpecAlgebra (table3L5Spec F μ₁ μ₂)

namespace Table3L5
variable {F : Type u} [Field F] {μ₁ μ₂ : F}
theorem finrank_eq : Module.finrank F (Table3L5 F μ₁ μ₂) = 5 := SpecAlgebra.finrank_eq
theorem isSolvable : IsSolvable F (Table3L5 F μ₁ μ₂) :=
  isSolvable_of_34_zero _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha3 ha4 hb3 hb4 ↦ by
      ext i; fin_cases i <;> simp [table3L5Spec, table3L5Mul, ha3, ha4, hb3, hb4])
private lemma three_le_beta : 3 ≤ beta F (Table3L5 F μ₁ μ₂) :=
  three_le_beta_of_34 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha3 ha4 hb3 hb4 ↦ by
      ext i; fin_cases i <;> simp [table3L5Spec, table3L5Mul, ha3, ha4, hb3, hb4])
private lemma alpha_le_three : alpha F (Table3L5 F μ₁ μ₂) ≤ 3 :=
  alpha_le_three_of_01 _ (fun v u hv3 hv4 ↦ ⟨
      by simp [table3L5Spec, table3L5Mul, hv3],
      by simp [table3L5Spec, table3L5Mul, hv4]⟩)
theorem alpha_eq : alpha F (Table3L5 F μ₁ μ₂) = 3 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_three three_le_beta
theorem beta_eq : beta F (Table3L5 F μ₁ μ₂) = 3 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_three three_le_beta
end Table3L5

/-- Bilinear bracket specification for Table 3 `L₆^{μ₁,μ₂}` (`main.tex:604-607`). -/
@[expose] def table3L6Mul {F : Type u} [Field F] (μ₁ μ₂ : F) (a b : Fin 5 → F) : Fin 5 → F :=
  ![a 0 * b 3 - a 3 * b 0,
    a 1 * b 4 - a 4 * b 1,
    μ₁ * (a 2 * b 3) + μ₂ * (a 2 * b 4),
    0,
    0]

/-- `BracketSpec` for Table 3 `L₆^{μ₁,μ₂}`. -/
@[expose] def table3L6Spec (F : Type u) [Field F] (μ₁ μ₂ : F) : BracketSpec F 5 where
  mul := table3L6Mul μ₁ μ₂
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table3L6Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table3L6Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table3L6Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table3L6Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table3L6Mul] <;> ring

/-- Table 3 `L₆^{μ₁,μ₂}`: `5`-dimensional solvable right Leibniz algebra (`main.tex:604-607`). -/
abbrev Table3L6 (F : Type u) [Field F] (μ₁ μ₂ : F) := SpecAlgebra (table3L6Spec F μ₁ μ₂)

namespace Table3L6
variable {F : Type u} [Field F] {μ₁ μ₂ : F}
theorem finrank_eq : Module.finrank F (Table3L6 F μ₁ μ₂) = 5 := SpecAlgebra.finrank_eq
theorem isSolvable : IsSolvable F (Table3L6 F μ₁ μ₂) :=
  isSolvable_of_34_zero _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha3 ha4 hb3 hb4 ↦ by
      ext i; fin_cases i <;> simp [table3L6Spec, table3L6Mul, ha3, ha4, hb3, hb4])
private lemma three_le_beta : 3 ≤ beta F (Table3L6 F μ₁ μ₂) :=
  three_le_beta_of_34 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha3 ha4 hb3 hb4 ↦ by
      ext i; fin_cases i <;> simp [table3L6Spec, table3L6Mul, ha3, ha4, hb3, hb4])
private lemma alpha_le_three : alpha F (Table3L6 F μ₁ μ₂) ≤ 3 :=
  alpha_le_three_of_01 _ (fun v u hv3 hv4 ↦ ⟨
      by simp [table3L6Spec, table3L6Mul, hv3],
      by simp [table3L6Spec, table3L6Mul, hv4]⟩)
theorem alpha_eq : alpha F (Table3L6 F μ₁ μ₂) = 3 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_three three_le_beta
theorem beta_eq : beta F (Table3L6 F μ₁ μ₂) = 3 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_three three_le_beta
end Table3L6

/-- Bilinear bracket specification for Table 3 `L₇^μ` (`main.tex:609-612`). -/
@[expose] def table3L7Mul {F : Type u} [Field F] (μ : F) (a b : Fin 5 → F) : Fin 5 → F :=
  ![a 0 * b 3,
    a 1 * b 4 - a 4 * b 1,
    μ * (a 2 * b 4 - a 4 * b 2),
    0,
    0]

/-- `BracketSpec` for Table 3 `L₇^μ`. -/
@[expose] def table3L7Spec (F : Type u) [Field F] (μ : F) : BracketSpec F 5 where
  mul := table3L7Mul μ
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table3L7Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table3L7Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table3L7Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table3L7Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table3L7Mul] <;> ring

/-- Table 3 `L₇^μ`: `5`-dimensional solvable right Leibniz algebra (`main.tex:609-612`). -/
abbrev Table3L7 (F : Type u) [Field F] (μ : F) := SpecAlgebra (table3L7Spec F μ)

namespace Table3L7
variable {F : Type u} [Field F] {μ : F}
theorem finrank_eq : Module.finrank F (Table3L7 F μ) = 5 := SpecAlgebra.finrank_eq
theorem isSolvable : IsSolvable F (Table3L7 F μ) :=
  isSolvable_of_34_zero _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b _ ha4 hb3 hb4 ↦ by
      ext i; fin_cases i <;> simp [table3L7Spec, table3L7Mul, ha4, hb3, hb4])
private lemma three_le_beta : 3 ≤ beta F (Table3L7 F μ) :=
  three_le_beta_of_34 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b _ ha4 hb3 hb4 ↦ by
      ext i; fin_cases i <;> simp [table3L7Spec, table3L7Mul, ha4, hb3, hb4])
private lemma alpha_le_three : alpha F (Table3L7 F μ) ≤ 3 :=
  alpha_le_three_of_01 _ (fun v u _ hv4 ↦ ⟨rfl, by simp [table3L7Spec, table3L7Mul, hv4]⟩)
theorem alpha_eq : alpha F (Table3L7 F μ) = 3 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_three three_le_beta
theorem beta_eq : beta F (Table3L7 F μ) = 3 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_three three_le_beta
end Table3L7

/-- Bilinear bracket specification for Table 3 `L₈^{μ₁,μ₂}` (`main.tex:614-617`). -/
@[expose] def table3L8Mul {F : Type u} [Field F] (μ₁ μ₂ : F) (a b : Fin 5 → F) : Fin 5 → F :=
  ![a 0 * b 3,
    a 1 * b 4 - a 4 * b 1,
    μ₁ * (a 2 * b 3) + μ₂ * (a 2 * b 4),
    0,
    0]

/-- `BracketSpec` for Table 3 `L₈^{μ₁,μ₂}`. -/
@[expose] def table3L8Spec (F : Type u) [Field F] (μ₁ μ₂ : F) : BracketSpec F 5 where
  mul := table3L8Mul μ₁ μ₂
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table3L8Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table3L8Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table3L8Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table3L8Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table3L8Mul] <;> ring

/-- Table 3 `L₈^{μ₁,μ₂}`: `5`-dimensional solvable right Leibniz algebra (`main.tex:614-617`). -/
abbrev Table3L8 (F : Type u) [Field F] (μ₁ μ₂ : F) := SpecAlgebra (table3L8Spec F μ₁ μ₂)

namespace Table3L8
variable {F : Type u} [Field F] {μ₁ μ₂ : F}
theorem finrank_eq : Module.finrank F (Table3L8 F μ₁ μ₂) = 5 := SpecAlgebra.finrank_eq
theorem isSolvable : IsSolvable F (Table3L8 F μ₁ μ₂) :=
  isSolvable_of_34_zero _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b _ ha4 hb3 hb4 ↦ by
      ext i; fin_cases i <;> simp [table3L8Spec, table3L8Mul, ha4, hb3, hb4])
private lemma three_le_beta : 3 ≤ beta F (Table3L8 F μ₁ μ₂) :=
  three_le_beta_of_34 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b _ ha4 hb3 hb4 ↦ by
      ext i; fin_cases i <;> simp [table3L8Spec, table3L8Mul, ha4, hb3, hb4])
private lemma alpha_le_three : alpha F (Table3L8 F μ₁ μ₂) ≤ 3 :=
  alpha_le_three_of_01 _ (fun v u _ hv4 ↦ ⟨rfl, by simp [table3L8Spec, table3L8Mul, hv4]⟩)
theorem alpha_eq : alpha F (Table3L8 F μ₁ μ₂) = 3 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_three three_le_beta
theorem beta_eq : beta F (Table3L8 F μ₁ μ₂) = 3 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_three three_le_beta
end Table3L8

/-- Bilinear bracket specification for Table 3 `L₉^{μ₁,μ₂}` (`main.tex:619-622`). -/
@[expose] def table3L9Mul {F : Type u} [Field F] (μ₁ μ₂ : F) (a b : Fin 5 → F) : Fin 5 → F :=
  ![a 0 * b 3,
    a 1 * b 4,
    μ₁ * (a 2 * b 3) + μ₂ * (a 2 * b 4),
    0,
    0]

/-- `BracketSpec` for Table 3 `L₉^{μ₁,μ₂}`. -/
@[expose] def table3L9Spec (F : Type u) [Field F] (μ₁ μ₂ : F) : BracketSpec F 5 where
  mul := table3L9Mul μ₁ μ₂
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table3L9Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table3L9Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table3L9Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table3L9Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table3L9Mul] <;> ring

/-- Table 3 `L₉^{μ₁,μ₂}`: `5`-dimensional solvable right Leibniz algebra (`main.tex:619-622`). -/
abbrev Table3L9 (F : Type u) [Field F] (μ₁ μ₂ : F) := SpecAlgebra (table3L9Spec F μ₁ μ₂)

namespace Table3L9
variable {F : Type u} [Field F] {μ₁ μ₂ : F}
theorem finrank_eq : Module.finrank F (Table3L9 F μ₁ μ₂) = 5 := SpecAlgebra.finrank_eq
theorem isSolvable : IsSolvable F (Table3L9 F μ₁ μ₂) :=
  isSolvable_of_34_zero _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha3 ha4 hb3 hb4 ↦ by ext i; fin_cases i <;> simp [table3L9Spec, table3L9Mul, hb3, hb4])
private lemma three_le_beta : 3 ≤ beta F (Table3L9 F μ₁ μ₂) :=
  three_le_beta_of_34 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha3 ha4 hb3 hb4 ↦ by ext i; fin_cases i <;> simp [table3L9Spec, table3L9Mul, hb3, hb4])
private lemma alpha_le_three : alpha F (Table3L9 F μ₁ μ₂) ≤ 3 :=
  alpha_le_three_of_01 _ (fun _ _ _ _ ↦ ⟨rfl, rfl⟩)
theorem alpha_eq : alpha F (Table3L9 F μ₁ μ₂) = 3 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_three three_le_beta
theorem beta_eq : beta F (Table3L9 F μ₁ μ₂) = 3 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_three three_le_beta
end Table3L9

/-- Bilinear bracket specification for Table 3 `L₁₀^{λ₁,λ₂,λ₃,λ₄}` (`main.tex:624-629`). -/
@[expose] def table3L10Mul {F : Type u} [Field F] (l₁ l₂ l₃ l₄ : F) (a b : Fin 5 → F) : Fin 5 → F :=
  ![a 0 * b 3 - a 3 * b 0,
    a 1 * b 4 - a 4 * b 1,
    l₁ * (a 3 * b 3) + l₂ * (a 4 * b 3) + l₃ * (a 3 * b 4) + l₄ * (a 4 * b 4),
    0,
    0]

/-- `BracketSpec` for Table 3 `L₁₀^{λ₁,λ₂,λ₃,λ₄}`. -/
@[expose] def table3L10Spec (F : Type u) [Field F] (l₁ l₂ l₃ l₄ : F) : BracketSpec F 5 where
  mul := table3L10Mul l₁ l₂ l₃ l₄
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table3L10Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table3L10Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table3L10Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table3L10Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table3L10Mul] <;> ring

/-- Table 3 `L₁₀^{λ₁,λ₂,λ₃,λ₄}`: `5`-dimensional solvable right Leibniz algebra
(`main.tex:624-629`). -/
abbrev Table3L10 (F : Type u) [Field F] (l₁ l₂ l₃ l₄ : F) :=
  SpecAlgebra (table3L10Spec F l₁ l₂ l₃ l₄)

namespace Table3L10
variable {F : Type u} [Field F] {l₁ l₂ l₃ l₄ : F}
theorem finrank_eq : Module.finrank F (Table3L10 F l₁ l₂ l₃ l₄) = 5 := SpecAlgebra.finrank_eq
theorem isSolvable : IsSolvable F (Table3L10 F l₁ l₂ l₃ l₄) :=
  isSolvable_of_34_zero _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha3 ha4 hb3 hb4 ↦ by
      ext i; fin_cases i <;> simp [table3L10Spec, table3L10Mul, ha3, ha4, hb3, hb4])
private lemma three_le_beta : 3 ≤ beta F (Table3L10 F l₁ l₂ l₃ l₄) :=
  three_le_beta_of_34 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha3 ha4 hb3 hb4 ↦ by
      ext i; fin_cases i <;> simp [table3L10Spec, table3L10Mul, ha3, ha4, hb3, hb4])
private lemma alpha_le_three : alpha F (Table3L10 F l₁ l₂ l₃ l₄) ≤ 3 :=
  alpha_le_three_of_01 _ (fun v u hv3 hv4 ↦ ⟨
      by simp [table3L10Spec, table3L10Mul, hv3],
      by simp [table3L10Spec, table3L10Mul, hv4]⟩)
theorem alpha_eq : alpha F (Table3L10 F l₁ l₂ l₃ l₄) = 3 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_three three_le_beta
theorem beta_eq : beta F (Table3L10 F l₁ l₂ l₃ l₄) = 3 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_three three_le_beta
end Table3L10

/-- Bilinear bracket specification for Table 3 `L₁₁^{λ₁,λ₂,λ₃,λ₄}` (`main.tex:631-636`). -/
@[expose] def table3L11Mul {F : Type u} [Field F] (l₁ l₂ l₃ l₄ : F) (a b : Fin 5 → F) : Fin 5 → F :=
  ![a 0 * b 3,
    a 1 * b 4 - a 4 * b 1,
    l₁ * (a 3 * b 3) + l₂ * (a 4 * b 3) + l₃ * (a 3 * b 4) + l₄ * (a 4 * b 4),
    0,
    0]

/-- `BracketSpec` for Table 3 `L₁₁^{λ₁,λ₂,λ₃,λ₄}`. -/
@[expose] def table3L11Spec (F : Type u) [Field F] (l₁ l₂ l₃ l₄ : F) : BracketSpec F 5 where
  mul := table3L11Mul l₁ l₂ l₃ l₄
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table3L11Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table3L11Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table3L11Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table3L11Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table3L11Mul] <;> ring

/-- Table 3 `L₁₁^{λ₁,λ₂,λ₃,λ₄}`: `5`-dimensional solvable right Leibniz algebra
(`main.tex:631-636`). -/
abbrev Table3L11 (F : Type u) [Field F] (l₁ l₂ l₃ l₄ : F) :=
  SpecAlgebra (table3L11Spec F l₁ l₂ l₃ l₄)

namespace Table3L11
variable {F : Type u} [Field F] {l₁ l₂ l₃ l₄ : F}
theorem finrank_eq : Module.finrank F (Table3L11 F l₁ l₂ l₃ l₄) = 5 := SpecAlgebra.finrank_eq
theorem isSolvable : IsSolvable F (Table3L11 F l₁ l₂ l₃ l₄) :=
  isSolvable_of_34_zero _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b _ ha4 hb3 hb4 ↦ by
      ext i; fin_cases i <;> simp [table3L11Spec, table3L11Mul, ha4, hb3, hb4])
private lemma three_le_beta : 3 ≤ beta F (Table3L11 F l₁ l₂ l₃ l₄) :=
  three_le_beta_of_34 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b _ ha4 hb3 hb4 ↦ by
      ext i; fin_cases i <;> simp [table3L11Spec, table3L11Mul, ha4, hb3, hb4])
private lemma alpha_le_three : alpha F (Table3L11 F l₁ l₂ l₃ l₄) ≤ 3 :=
  alpha_le_three_of_01 _ (fun v u _ hv4 ↦ ⟨rfl, by simp [table3L11Spec, table3L11Mul, hv4]⟩)
theorem alpha_eq : alpha F (Table3L11 F l₁ l₂ l₃ l₄) = 3 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_three three_le_beta
theorem beta_eq : beta F (Table3L11 F l₁ l₂ l₃ l₄) = 3 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_three three_le_beta
end Table3L11

/-- Bilinear bracket specification for Table 3 `L₁₂^{λ₁,λ₂,λ₃,λ₄}` (`main.tex:638-641`). -/
@[expose] def table3L12Mul {F : Type u} [Field F] (l₁ l₂ l₃ l₄ : F) (a b : Fin 5 → F) : Fin 5 → F :=
  ![a 0 * b 3,
    a 1 * b 4,
    l₁ * (a 3 * b 3) + l₂ * (a 4 * b 3) + l₃ * (a 3 * b 4) + l₄ * (a 4 * b 4),
    0,
    0]

/-- `BracketSpec` for Table 3 `L₁₂^{λ₁,λ₂,λ₃,λ₄}`. -/
@[expose] def table3L12Spec (F : Type u) [Field F] (l₁ l₂ l₃ l₄ : F) : BracketSpec F 5 where
  mul := table3L12Mul l₁ l₂ l₃ l₄
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table3L12Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table3L12Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table3L12Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table3L12Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table3L12Mul] <;> ring

/-- Table 3 `L₁₂^{λ₁,λ₂,λ₃,λ₄}`: `5`-dimensional solvable right Leibniz algebra
(`main.tex:638-641`). -/
abbrev Table3L12 (F : Type u) [Field F] (l₁ l₂ l₃ l₄ : F) :=
  SpecAlgebra (table3L12Spec F l₁ l₂ l₃ l₄)

namespace Table3L12
variable {F : Type u} [Field F] {l₁ l₂ l₃ l₄ : F}
theorem finrank_eq : Module.finrank F (Table3L12 F l₁ l₂ l₃ l₄) = 5 := SpecAlgebra.finrank_eq
theorem isSolvable : IsSolvable F (Table3L12 F l₁ l₂ l₃ l₄) :=
  isSolvable_of_34_zero _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b _ _ hb3 hb4 ↦ by
      ext i; fin_cases i <;> simp [table3L12Spec, table3L12Mul, hb3, hb4])
private lemma three_le_beta : 3 ≤ beta F (Table3L12 F l₁ l₂ l₃ l₄) :=
  three_le_beta_of_34 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b _ _ hb3 hb4 ↦ by
      ext i; fin_cases i <;> simp [table3L12Spec, table3L12Mul, hb3, hb4])
private lemma alpha_le_three : alpha F (Table3L12 F l₁ l₂ l₃ l₄) ≤ 3 :=
  alpha_le_three_of_01 _ (fun _ _ _ _ ↦ ⟨rfl, rfl⟩)
theorem alpha_eq : alpha F (Table3L12 F l₁ l₂ l₃ l₄) = 3 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_three three_le_beta
theorem beta_eq : beta F (Table3L12 F l₁ l₂ l₃ l₄) = 3 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_three three_le_beta
end Table3L12

/-- Bilinear bracket specification for Table 3 `L₁₃` (`main.tex:643-646`). -/
@[expose] def table3L13Mul (F : Type u) [Field F] (a b : Fin 5 → F) : Fin 5 → F :=
  ![a 0 * b 3 - a 3 * b 0,
    a 1 * b 4,
    a 2 * b 3 - a 4 * b 0,
    0,
    0]

/-- `BracketSpec` for Table 3 `L₁₃`. -/
@[expose] def table3L13Spec (F : Type u) [Field F] : BracketSpec F 5 where
  mul := table3L13Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table3L13Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table3L13Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table3L13Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table3L13Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table3L13Mul] <;> ring

/-- Table 3 `L₁₃`: `5`-dimensional solvable right Leibniz algebra (`main.tex:643-646`). -/
abbrev Table3L13 (F : Type u) [Field F] := SpecAlgebra (table3L13Spec F)

namespace Table3L13
variable {F : Type u} [Field F]
theorem finrank_eq : Module.finrank F (Table3L13 F) = 5 := SpecAlgebra.finrank_eq
theorem isSolvable : IsSolvable F (Table3L13 F) :=
  isSolvable_of_34_zero _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha3 ha4 hb3 hb4 ↦ by
      ext i; fin_cases i <;> simp [table3L13Spec, table3L13Mul, ha3, ha4, hb3, hb4])
private lemma three_le_beta : 3 ≤ beta F (Table3L13 F) :=
  three_le_beta_of_34 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha3 ha4 hb3 hb4 ↦ by
      ext i; fin_cases i <;> simp [table3L13Spec, table3L13Mul, ha3, ha4, hb3, hb4])
private lemma alpha_le_three : alpha F (Table3L13 F) ≤ 3 :=
  alpha_le_three_of_01 _ (fun v u hv3 _ ↦ ⟨by simp [table3L13Spec, table3L13Mul, hv3], rfl⟩)
theorem alpha_eq : alpha F (Table3L13 F) = 3 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_three three_le_beta
theorem beta_eq : beta F (Table3L13 F) = 3 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_three three_le_beta
end Table3L13

/-- Bilinear bracket specification for Table 3 `L₁₄` (`main.tex:648-651`). -/
@[expose] def table3L14Mul (F : Type u) [Field F] (a b : Fin 5 → F) : Fin 5 → F :=
  ![a 0 * b 3 - a 3 * b 0,
    a 1 * b 4 - a 4 * b 1,
    a 2 * b 3 + a 4 * b 0,
    0,
    0]

/-- `BracketSpec` for Table 3 `L₁₄`. -/
@[expose] def table3L14Spec (F : Type u) [Field F] : BracketSpec F 5 where
  mul := table3L14Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table3L14Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table3L14Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table3L14Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table3L14Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table3L14Mul] <;> ring

/-- Table 3 `L₁₄`: `5`-dimensional solvable right Leibniz algebra (`main.tex:648-651`). -/
abbrev Table3L14 (F : Type u) [Field F] := SpecAlgebra (table3L14Spec F)

namespace Table3L14
variable {F : Type u} [Field F]
theorem finrank_eq : Module.finrank F (Table3L14 F) = 5 := SpecAlgebra.finrank_eq
theorem isSolvable : IsSolvable F (Table3L14 F) :=
  isSolvable_of_34_zero _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha3 ha4 hb3 hb4 ↦ by
      ext i; fin_cases i <;> simp [table3L14Spec, table3L14Mul, ha3, ha4, hb3, hb4])
private lemma three_le_beta : 3 ≤ beta F (Table3L14 F) :=
  three_le_beta_of_34 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha3 ha4 hb3 hb4 ↦ by
      ext i; fin_cases i <;> simp [table3L14Spec, table3L14Mul, ha3, ha4, hb3, hb4])
private lemma alpha_le_three : alpha F (Table3L14 F) ≤ 3 :=
  alpha_le_three_of_01 _ (fun v u hv3 hv4 ↦ ⟨
      by simp [table3L14Spec, table3L14Mul, hv3],
      by simp [table3L14Spec, table3L14Mul, hv4]⟩)
theorem alpha_eq : alpha F (Table3L14 F) = 3 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_three three_le_beta
theorem beta_eq : beta F (Table3L14 F) = 3 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_three three_le_beta
end Table3L14

end Table3

section Table4

/-! ### Table 4 (`L₁₅`, `L₁₆`, `L₁₈`--`L₂₂`) -/

/-- Bilinear bracket specification for Table 4 `L₁₅` (`main.tex:665-668`). -/
@[expose] def table4L15Mul (F : Type u) [Field F] (a b : Fin 5 → F) : Fin 5 → F :=
  ![a 0 * b 3,
    a 1 * b 3 + a 0 * b 4,
    a 2 * b 4,
    0,
    0]

/-- `BracketSpec` for Table 4 `L₁₅`. -/
@[expose] def table4L15Spec (F : Type u) [Field F] : BracketSpec F 5 where
  mul := table4L15Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table4L15Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table4L15Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table4L15Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table4L15Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table4L15Mul] <;> ring

/-- Table 4 `L₁₅`: `5`-dimensional solvable right Leibniz algebra (`main.tex:665-668`). -/
abbrev Table4L15 (F : Type u) [Field F] := SpecAlgebra (table4L15Spec F)

namespace Table4L15
variable {F : Type u} [Field F]
theorem finrank_eq : Module.finrank F (Table4L15 F) = 5 := SpecAlgebra.finrank_eq
theorem isSolvable : IsSolvable F (Table4L15 F) :=
  isSolvable_of_34_zero _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b _ _ hb3 hb4 ↦ by ext i; fin_cases i <;> simp [table4L15Spec, table4L15Mul, hb3, hb4])
private lemma three_le_beta : 3 ≤ beta F (Table4L15 F) :=
  three_le_beta_of_34 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b _ _ hb3 hb4 ↦ by ext i; fin_cases i <;> simp [table4L15Spec, table4L15Mul, hb3, hb4])
private lemma alpha_le_three : alpha F (Table4L15 F) ≤ 3 :=
  alpha_le_three_of_02 _ (fun _ _ _ _ ↦ ⟨rfl, rfl⟩)
theorem alpha_eq : alpha F (Table4L15 F) = 3 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_three three_le_beta
theorem beta_eq : beta F (Table4L15 F) = 3 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_three three_le_beta
end Table4L15

/-- Bilinear bracket specification for Table 4 `L₁₆` (`main.tex:670-673`). -/
@[expose] def table4L16Mul (F : Type u) [Field F] (a b : Fin 5 → F) : Fin 5 → F :=
  ![a 0 * b 3,
    a 1 * b 3 + a 0 * b 4,
    a 2 * b 4 - a 4 * b 2,
    0,
    0]

/-- `BracketSpec` for Table 4 `L₁₆`. -/
@[expose] def table4L16Spec (F : Type u) [Field F] : BracketSpec F 5 where
  mul := table4L16Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table4L16Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table4L16Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table4L16Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table4L16Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table4L16Mul] <;> ring

/-- Table 4 `L₁₆`: `5`-dimensional solvable right Leibniz algebra (`main.tex:670-673`). -/
abbrev Table4L16 (F : Type u) [Field F] := SpecAlgebra (table4L16Spec F)

namespace Table4L16
variable {F : Type u} [Field F]
theorem finrank_eq : Module.finrank F (Table4L16 F) = 5 := SpecAlgebra.finrank_eq
theorem isSolvable : IsSolvable F (Table4L16 F) :=
  isSolvable_of_34_zero _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b _ ha4 hb3 hb4 ↦ by
      ext i; fin_cases i <;> simp [table4L16Spec, table4L16Mul, ha4, hb3, hb4])
private lemma three_le_beta : 3 ≤ beta F (Table4L16 F) :=
  three_le_beta_of_34 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b _ ha4 hb3 hb4 ↦ by
      ext i; fin_cases i <;> simp [table4L16Spec, table4L16Mul, ha4, hb3, hb4])
private lemma alpha_le_three : alpha F (Table4L16 F) ≤ 3 :=
  alpha_le_three_of_02 _ (fun v u _ hv4 ↦ ⟨rfl, by simp [table4L16Spec, table4L16Mul, hv4]⟩)
theorem alpha_eq : alpha F (Table4L16 F) = 3 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_three three_le_beta
theorem beta_eq : beta F (Table4L16 F) = 3 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_three three_le_beta
end Table4L16

/-- Bilinear bracket specification for Table 4 `L₁₈` (`main.tex:681-685`). -/
@[expose] def table4L18Mul (F : Type u) [Field F] (a b : Fin 5 → F) : Fin 5 → F :=
  ![a 0 * b 3 - a 3 * b 0,
    a 1 * b 3 + a 0 * b 4 - a 3 * b 1 - a 4 * b 0,
    a 2 * b 4 - a 4 * b 2,
    0,
    0]

/-- `BracketSpec` for Table 4 `L₁₈`. -/
@[expose] def table4L18Spec (F : Type u) [Field F] : BracketSpec F 5 where
  mul := table4L18Mul F
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table4L18Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table4L18Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table4L18Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table4L18Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table4L18Mul] <;> ring

/-- Table 4 `L₁₈`: `5`-dimensional solvable right Leibniz algebra (`main.tex:681-685`). -/
abbrev Table4L18 (F : Type u) [Field F] := SpecAlgebra (table4L18Spec F)

namespace Table4L18
variable {F : Type u} [Field F]
theorem finrank_eq : Module.finrank F (Table4L18 F) = 5 := SpecAlgebra.finrank_eq
theorem isSolvable : IsSolvable F (Table4L18 F) :=
  isSolvable_of_34_zero _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha3 ha4 hb3 hb4 ↦ by
      ext i; fin_cases i <;> simp [table4L18Spec, table4L18Mul, ha3, ha4, hb3, hb4])
private lemma three_le_beta : 3 ≤ beta F (Table4L18 F) :=
  three_le_beta_of_34 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha3 ha4 hb3 hb4 ↦ by
      ext i; fin_cases i <;> simp [table4L18Spec, table4L18Mul, ha3, ha4, hb3, hb4])
private lemma alpha_le_three : alpha F (Table4L18 F) ≤ 3 :=
  alpha_le_three_of_02 _ (fun v u hv3 hv4 ↦ ⟨
      by simp [table4L18Spec, table4L18Mul, hv3],
      by simp [table4L18Spec, table4L18Mul, hv4]⟩)
theorem alpha_eq : alpha F (Table4L18 F) = 3 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_three three_le_beta
theorem beta_eq : beta F (Table4L18 F) = 3 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_three three_le_beta
end Table4L18

/-- Bilinear bracket specification for Table 4 `L₁₉^μ` (`main.tex:687-690`). -/
@[expose] def table4L19Mul {F : Type u} [Field F] (μ : F) (a b : Fin 5 → F) : Fin 5 → F :=
  ![a 0 * b 3,
    a 0 * b 3 + a 1 * b 3 + μ * (a 0 * b 4),
    a 2 * b 4,
    0,
    0]

/-- `BracketSpec` for Table 4 `L₁₉^μ`. -/
@[expose] def table4L19Spec (F : Type u) [Field F] (μ : F) : BracketSpec F 5 where
  mul := table4L19Mul μ
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table4L19Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table4L19Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table4L19Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table4L19Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table4L19Mul] <;> ring

/-- Table 4 `L₁₉^μ`: `5`-dimensional solvable right Leibniz algebra (`main.tex:687-690`). -/
abbrev Table4L19 (F : Type u) [Field F] (μ : F) := SpecAlgebra (table4L19Spec F μ)

namespace Table4L19
variable {F : Type u} [Field F] {μ : F}
theorem finrank_eq : Module.finrank F (Table4L19 F μ) = 5 := SpecAlgebra.finrank_eq
theorem isSolvable : IsSolvable F (Table4L19 F μ) :=
  isSolvable_of_34_zero _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b _ _ hb3 hb4 ↦ by ext i; fin_cases i <;> simp [table4L19Spec, table4L19Mul, hb3, hb4])
private lemma three_le_beta : 3 ≤ beta F (Table4L19 F μ) :=
  three_le_beta_of_34 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b _ _ hb3 hb4 ↦ by ext i; fin_cases i <;> simp [table4L19Spec, table4L19Mul, hb3, hb4])
private lemma alpha_le_three : alpha F (Table4L19 F μ) ≤ 3 :=
  alpha_le_three_of_02 _ (fun _ _ _ _ ↦ ⟨rfl, rfl⟩)
theorem alpha_eq : alpha F (Table4L19 F μ) = 3 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_three three_le_beta
theorem beta_eq : beta F (Table4L19 F μ) = 3 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_three three_le_beta
end Table4L19

/-- Bilinear bracket specification for Table 4 `L₂₀^μ` (`main.tex:692-695`). -/
@[expose] def table4L20Mul {F : Type u} [Field F] (μ : F) (a b : Fin 5 → F) : Fin 5 → F :=
  ![a 0 * b 3,
    a 0 * b 3 + a 1 * b 3 + μ * (a 0 * b 4),
    a 2 * b 4 - a 4 * b 2,
    0,
    0]

/-- `BracketSpec` for Table 4 `L₂₀^μ`. -/
@[expose] def table4L20Spec (F : Type u) [Field F] (μ : F) : BracketSpec F 5 where
  mul := table4L20Mul μ
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table4L20Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table4L20Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table4L20Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table4L20Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table4L20Mul] <;> ring

/-- Table 4 `L₂₀^μ`: `5`-dimensional solvable right Leibniz algebra (`main.tex:692-695`). -/
abbrev Table4L20 (F : Type u) [Field F] (μ : F) := SpecAlgebra (table4L20Spec F μ)

namespace Table4L20
variable {F : Type u} [Field F] {μ : F}
theorem finrank_eq : Module.finrank F (Table4L20 F μ) = 5 := SpecAlgebra.finrank_eq
theorem isSolvable : IsSolvable F (Table4L20 F μ) :=
  isSolvable_of_34_zero _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b _ ha4 hb3 hb4 ↦ by
      ext i; fin_cases i <;> simp [table4L20Spec, table4L20Mul, ha4, hb3, hb4])
private lemma three_le_beta : 3 ≤ beta F (Table4L20 F μ) :=
  three_le_beta_of_34 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b _ ha4 hb3 hb4 ↦ by
      ext i; fin_cases i <;> simp [table4L20Spec, table4L20Mul, ha4, hb3, hb4])
private lemma alpha_le_three : alpha F (Table4L20 F μ) ≤ 3 :=
  alpha_le_three_of_02 _ (fun v u _ hv4 ↦ ⟨rfl, by simp [table4L20Spec, table4L20Mul, hv4]⟩)
theorem alpha_eq : alpha F (Table4L20 F μ) = 3 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_three three_le_beta
theorem beta_eq : beta F (Table4L20 F μ) = 3 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_three three_le_beta
end Table4L20

/-- Bilinear bracket specification for Table 4 `L₂₁^μ` (`main.tex:697-701`). -/
@[expose] def table4L21Mul {F : Type u} [Field F] (μ : F) (a b : Fin 5 → F) : Fin 5 → F :=
  ![a 0 * b 3 - a 3 * b 0,
    a 0 * b 3 - a 3 * b 0 + a 1 * b 3 - a 3 * b 1 + μ * (a 0 * b 4 - a 4 * b 0),
    a 2 * b 4,
    0,
    0]

/-- `BracketSpec` for Table 4 `L₂₁^μ`. -/
@[expose] def table4L21Spec (F : Type u) [Field F] (μ : F) : BracketSpec F 5 where
  mul := table4L21Mul μ
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table4L21Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table4L21Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table4L21Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table4L21Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table4L21Mul] <;> ring

/-- Table 4 `L₂₁^μ`: `5`-dimensional solvable right Leibniz algebra (`main.tex:697-701`). -/
abbrev Table4L21 (F : Type u) [Field F] (μ : F) := SpecAlgebra (table4L21Spec F μ)

namespace Table4L21
variable {F : Type u} [Field F] {μ : F}
theorem finrank_eq : Module.finrank F (Table4L21 F μ) = 5 := SpecAlgebra.finrank_eq
theorem isSolvable : IsSolvable F (Table4L21 F μ) :=
  isSolvable_of_34_zero _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha3 ha4 hb3 hb4 ↦ by
      ext i; fin_cases i <;> simp [table4L21Spec, table4L21Mul, ha3, ha4, hb3, hb4])
private lemma three_le_beta : 3 ≤ beta F (Table4L21 F μ) :=
  three_le_beta_of_34 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha3 ha4 hb3 hb4 ↦ by
      ext i; fin_cases i <;> simp [table4L21Spec, table4L21Mul, ha3, ha4, hb3, hb4])
private lemma alpha_le_three : alpha F (Table4L21 F μ) ≤ 3 :=
  alpha_le_three_of_02 _ (fun v u hv3 _ ↦ ⟨by simp [table4L21Spec, table4L21Mul, hv3], rfl⟩)
theorem alpha_eq : alpha F (Table4L21 F μ) = 3 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_three three_le_beta
theorem beta_eq : beta F (Table4L21 F μ) = 3 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_three three_le_beta
end Table4L21

/-- Bilinear bracket specification for Table 4 `L₂₂^μ` (`main.tex:703-707`). -/
@[expose] def table4L22Mul {F : Type u} [Field F] (μ : F) (a b : Fin 5 → F) : Fin 5 → F :=
  ![a 0 * b 3 - a 3 * b 0,
    a 0 * b 3 - a 3 * b 0 + a 1 * b 3 - a 3 * b 1 + μ * (a 0 * b 4 - a 4 * b 0),
    a 2 * b 4 - a 4 * b 2,
    0,
    0]

/-- `BracketSpec` for Table 4 `L₂₂^μ`. -/
@[expose] def table4L22Spec (F : Type u) [Field F] (μ : F) : BracketSpec F 5 where
  mul := table4L22Mul μ
  add_mul := by intro a b c; ext i; fin_cases i <;> simp [table4L22Mul] <;> ring
  mul_add := by intro a b c; ext i; fin_cases i <;> simp [table4L22Mul] <;> ring
  smul_mul := by intro r a b; ext i; fin_cases i <;> simp [table4L22Mul] <;> ring
  mul_smul := by intro r a b; ext i; fin_cases i <;> simp [table4L22Mul] <;> ring
  mul_leibniz := by intro a b c; ext i; fin_cases i <;> simp [table4L22Mul] <;> ring

/-- Table 4 `L₂₂^μ`: `5`-dimensional solvable right Leibniz algebra (`main.tex:703-707`). -/
abbrev Table4L22 (F : Type u) [Field F] (μ : F) := SpecAlgebra (table4L22Spec F μ)

namespace Table4L22
variable {F : Type u} [Field F] {μ : F}
theorem finrank_eq : Module.finrank F (Table4L22 F μ) = 5 := SpecAlgebra.finrank_eq
theorem isSolvable : IsSolvable F (Table4L22 F μ) :=
  isSolvable_of_34_zero _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha3 ha4 hb3 hb4 ↦ by
      ext i; fin_cases i <;> simp [table4L22Spec, table4L22Mul, ha3, ha4, hb3, hb4])
private lemma three_le_beta : 3 ≤ beta F (Table4L22 F μ) :=
  three_le_beta_of_34 _ (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun a b ha3 ha4 hb3 hb4 ↦ by
      ext i; fin_cases i <;> simp [table4L22Spec, table4L22Mul, ha3, ha4, hb3, hb4])
private lemma alpha_le_three : alpha F (Table4L22 F μ) ≤ 3 :=
  alpha_le_three_of_02 _ (fun v u hv3 hv4 ↦ ⟨
      by simp [table4L22Spec, table4L22Mul, hv3],
      by simp [table4L22Spec, table4L22Mul, hv4]⟩)
theorem alpha_eq : alpha F (Table4L22 F μ) = 3 :=
  SpecAlgebra.alpha_eq_of_bounds alpha_le_three three_le_beta
theorem beta_eq : beta F (Table4L22 F μ) = 3 :=
  SpecAlgebra.beta_eq_of_bounds alpha_le_three three_le_beta
end Table4L22

end Table4

end Papers.arxiv_2105_06797
