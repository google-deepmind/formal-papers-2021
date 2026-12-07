module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Alho, Simone Calogero, Astrid
   Liljenberg, "Self-gravitating static balls of power-law elastic matter", arXiv:2104.11131
   (v1), https://arxiv.org/abs/2104.11131. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11131.LameClassification

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Type `(2, 2, 2)` Formula, Figure 1 Degeneration Limits, and Realizability

Formalization of the explicit `(2, 2, 2)` determinant and unique coefficient formula (lines
318–329), the degeneration diagram in Figure 1 (``, lines 335–360, including the
Remark at line 355 and the `(1, 3) → (1, 1)` erratum at $\nu = 1/2$), and concrete realizability
witnesses for all five Lamé types of `arXiv:2104.11131v2`.

## Main declarations

- `det222`, `alpha222`, `alpha222_i1_eq_ratio`, `alpha222_solves_powerLawLinearSystem`,
  `powerLawLinearSystem_twoTwoTwo_iff`: explicit determinant $A_{(2,2,2)}$, cancelled coefficient
  formula avoiding division by $\beta_{2j} - \theta_j$, ratio identity (line 328), and unique
  solution characterization for type `(2, 2, 2)` (line 323).
- `collapseTwoBlockAlpha`, `twoBlock_collapse_powerLawLinearSystem`, `alpha222_limit_oneTwoTwo`,
  `alpha222_limit_twoOneTwo`, `alpha222_limit_twoTwoOne`, `alpha222_limit_oneTwoTwo_beta2`,
  `alpha222_limit_twoOneTwo_beta2`, `alpha222_limit_twoTwoOne_beta2`: general size-2-block
  collapse preserving `(2.1a)`–`(2.1b)` and `powerStoredEnergy`, plus explicit `(2, 2, 2)` entry
  vanishing for both $\beta_{1j} = \theta_j$ and $\beta_{2j} = \theta_j$.
- `fig1_twoTwoTwo_to_oneTwoTwo`, `fig1_twoTwoTwo_to_twoOneTwo`, `fig1_twoTwoTwo_to_twoTwoOne`,
  `fig1_twoTwoOne_to_oneTwoOne`, `fig1_twoTwoOne_to_twoOneOne`, `fig1_twoOneTwo_to_twoOneOne`,
  `fig1_twoOneTwo_to_oneOneTwo`, `fig1_oneTwoTwo_to_oneOneTwo`, `fig1_oneTwoTwo_to_oneTwoOne`,
  `fig1_twoThree_to_oneThree`, `fig1_threeTwo_to_threeOne`: all eleven size-2-block limiting
  reductions in Figure 1 (``), each parameterized by `k : Fin 2` to cover both
  $\beta_{1j} = \theta_j$ and $\beta_{2j} = \theta_j$ (Remark at line 355).
- `oneThree_limit_barotropic_at_half`, `threeOne_limit_barotropic_at_half`,
  `oneThree_at_half_not_barotropic_counterexample`: sharp repair (requiring $\exists k,
  \beta_{kj} = \theta_j$) and concrete counterexample to the unconditioned Figure 1 arrow
  `(1, 3) → (1, 1)` at $\nu = 1/2$.
- Non-vacuity witnesses realizing every Lamé type: `exists_isLameType_oneThree`,
  `exists_isLameType_twoThree`, `exists_isLameType_oneOneTwo`, `exists_isLameType_oneTwoTwo`,
  `exists_isLameType_twoTwoTwo`.

## Source correspondence

- `Power_law_revision.tex` (`arXiv:2104.11131v2`):
  ``, ``, lines 312–360.

## Formalization Notes

- Figure 1 (``, lines 349–353) depicts unconditioned limits `(1, 3) → (1, 1)` and
  `(3, 1) → (1, 1)` as $\nu \to 1/2$. Without the extra condition $\exists k, \beta_{kj} =
  \theta_j$ in the $3$-block, a Lamé-type `(1, 3)` model can have a unique solution at $\nu = 1/2$
  with all four coefficients nonzero (`oneThree_at_half_not_barotropic_counterexample`). Under
  $\exists k, \beta_{kj} = \theta_j$, the collapse to the `(1, 1)` barotropic fluid holds
  (`oneThree_limit_barotropic_at_half`, `threeOne_limit_barotropic_at_half`).
-/

public section

namespace Papers.arxiv_2104_11131

open Finset

/-! ### 1. Explicit Solution for Type `(2, 2, 2)` -/

/-- Determinant $A_{(2,2,2)}$ from lines 320–321 governing uniqueness of type `(2, 2, 2)`. -/
def det222 (θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃ : ℝ) : ℝ :=
  θ₁ * θ₂ * (θ₁ - θ₂) * (β₁₃ - θ₃) * (β₂₃ - θ₃) +
    θ₂ * θ₃ * (θ₂ - θ₃) * (β₁₁ - θ₁) * (β₂₁ - θ₁) +
    θ₁ * θ₃ * (θ₃ - θ₁) * (β₁₂ - θ₂) * (β₂₂ - θ₂)

theorem det222_def (θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃ : ℝ) :
    det222 θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃ =
      θ₁ * θ₂ * (θ₁ - θ₂) * (β₁₃ - θ₃) * (β₂₃ - θ₃) +
        θ₂ * θ₃ * (θ₂ - θ₃) * (β₁₁ - θ₁) * (β₂₁ - θ₁) +
        θ₁ * θ₃ * (θ₃ - θ₁) * (β₁₂ - θ₂) * (β₂₂ - θ₂) := by rfl

/-- Explicit coefficient formula (lines 325–328) for type `(2, 2, 2)`, written with the
$(\theta_j - \beta_{2j})$ factor cancelled in the $i = 1$ entries so the formula remains valid
without requiring $\beta_{2j} \ne \theta_j$. -/
noncomputable def alpha222 (θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃ ν : ℝ)
    (j : Fin 3) (i : Fin 2) : ℝ :=
  let A := det222 θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃
  let n0 := θ₂ * (β₂₃ - θ₃) * (β₁₃ - θ₃) - θ₃ * (β₂₂ - θ₂) * (β₁₂ - θ₂) +
      2 * θ₂ * θ₃ * (θ₃ - θ₂) * (1 - 2 * ν) / (1 + ν)
  let n1 := θ₁ * (β₂₃ - θ₃) * (β₁₃ - θ₃) - θ₃ * (β₂₁ - θ₁) * (β₁₁ - θ₁) +
      2 * θ₁ * θ₃ * (θ₃ - θ₁) * (1 - 2 * ν) / (1 + ν)
  let n2 := θ₁ * (β₂₂ - θ₂) * (β₁₂ - θ₂) - θ₂ * (β₂₁ - θ₁) * (β₁₁ - θ₁) +
      2 * θ₁ * θ₂ * (θ₂ - θ₁) * (1 - 2 * ν) / (1 + ν)
  match j.val, i.val with
  | 0, 0 => (θ₁ - β₂₁) / (A * (β₁₁ - β₂₁)) * n0
  | 0, _ => (β₁₁ - θ₁) / (A * (β₁₁ - β₂₁)) * n0
  | 1, 0 => (β₂₂ - θ₂) / (A * (β₁₂ - β₂₂)) * n1
  | 1, _ => (θ₂ - β₁₂) / (A * (β₁₂ - β₂₂)) * n1
  | _, 0 => (θ₃ - β₂₃) / (A * (β₁₃ - β₂₃)) * n2
  | _, _ => (β₁₃ - θ₃) / (A * (β₁₃ - β₂₃)) * n2

/-- Whenever $\beta_{2j} \ne \theta_j$, the second entry of `alpha222` satisfies the ratio formula
$\alpha_{2j} = -\frac{\beta_{1j} - \theta_j}{\beta_{2j} - \theta_j}\alpha_{1j}$ (line 328). -/
theorem alpha222_i1_eq_ratio (θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃ ν : ℝ) (j : Fin 3)
    (hne : ![β₂₁, β₂₂, β₂₃] j ≠ ![θ₁, θ₂, θ₃] j) :
    alpha222 θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃ ν j 1 =
      -((![β₁₁, β₁₂, β₁₃] j - ![θ₁, θ₂, θ₃] j) /
        (![β₂₁, β₂₂, β₂₃] j - ![θ₁, θ₂, θ₃] j)) *
        alpha222 θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃ ν j 0 := by
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hne ⊢
  · have hne' : β₂₁ - θ₁ ≠ 0 := sub_ne_zero.mpr hne
    simp only [alpha222, Fin.val_zero, Fin.val_one]; field_simp [hne']; ring
  · have hne' : β₂₂ - θ₂ ≠ 0 := sub_ne_zero.mpr hne
    simp only [alpha222, Fin.val_zero, Fin.val_one]; field_simp [hne']; ring
  · have hne' : β₂₃ - θ₃ ≠ 0 := sub_ne_zero.mpr hne
    simp only [alpha222, Fin.val_zero, Fin.val_one, Fin.val_two]; field_simp [hne']; ring

private lemma twoTwoTwo_block_sum_and_quad (θ β₁ β₂ α₁ α₂ : ℝ)
    (hiso : α₁ * (θ - β₁) + α₂ * (θ - β₂) = 0) :
    α₁ * β₁ ^ 2 + α₂ * β₂ ^ 2 =
      (α₁ + α₂) * (θ ^ 2 - (β₁ - θ) * (β₂ - θ)) := by
  linear_combination -(β₁ + β₂) * hiso

private lemma sum_fin_three_eq {M : Type*} [AddCommMonoid M] {m : ℕ} (hm : m = 3)
    (f : Fin m → M) :
    ∑ j : Fin m, f j = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  rw [← Equiv.sum_comp (finCongr hm).symm, Fin.sum_univ_three]
  rfl

private lemma sum_fin_two_eq {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : n = 2)
    (g : Fin n → M) :
    ∑ i : Fin n, g i = g ⟨0, by omega⟩ + g ⟨1, by omega⟩ := by
  rw [← Equiv.sum_comp (finCongr hn).symm, Fin.sum_univ_two]
  rfl

/-- For any exponent tuple of type `(2, 2, 2)` and Poisson ratio $\nu$ with $1 + \nu \ne 0$,
whenever $A_{(2,2,2)} \ne 0$, the explicit formula `alpha222` gives the unique solution of
`(2.1a)`–`(2.1b)`. -/
theorem alpha222_solves_powerLawLinearSystem (e : PowerLawExponents) (hm : e.m = 3)
    (hn : ∀ j : Fin e.m, e.n j = 2) {ν : ℝ} (hν : 1 + ν ≠ 0) :
    let j0 : Fin e.m := ⟨0, by omega⟩
    let j1 : Fin e.m := ⟨1, by omega⟩
    let j2 : Fin e.m := ⟨2, by omega⟩
    let i0 (j : Fin e.m) : Fin (e.n j) := ⟨0, by rw [hn j]; omega⟩
    let i1 (j : Fin e.m) : Fin (e.n j) := ⟨1, by rw [hn j]; omega⟩
    let θ₁ := e.θ j0; let θ₂ := e.θ j1; let θ₃ := e.θ j2
    let β₁₁ := e.β j0 (i0 j0); let β₂₁ := e.β j0 (i1 j0)
    let β₁₂ := e.β j1 (i0 j1); let β₂₂ := e.β j1 (i1 j1)
    let β₁₃ := e.β j2 (i0 j2); let β₂₃ := e.β j2 (i1 j2)
    det222 θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃ ≠ 0 →
    let αsol : (j : Fin e.m) → Fin (e.n j) → ℝ := fun j i ↦
      alpha222 θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃ ν
        ⟨j.val, by omega⟩ ⟨i.val, lt_of_lt_of_eq i.isLt (hn j)⟩
    PowerLawLinearSystem e ν αsol ∧ ∀ α', PowerLawLinearSystem e ν α' → α' = αsol := by
  intro j0 j1 j2 i0 i1 θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃ hA αsol
  let A := det222 θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃
  let p₁ := (β₁₁ - θ₁) * (β₂₁ - θ₁)
  let p₂ := (β₁₂ - θ₂) * (β₂₂ - θ₂)
  let p₃ := (β₁₃ - θ₃) * (β₂₃ - θ₃)
  have hA' : A ≠ 0 := hA
  have hb1 : β₁₁ - β₂₁ ≠ 0 := sub_ne_zero.mpr (e.hβ_mono j0 (by simp [i0, i1])).ne
  have hb2 : β₁₂ - β₂₂ ≠ 0 := sub_ne_zero.mpr (e.hβ_mono j1 (by simp [i0, i1])).ne
  have hb3 : β₁₃ - β₂₃ ≠ 0 := sub_ne_zero.mpr (e.hβ_mono j2 (by simp [i0, i1])).ne
  have hA_eq : A = θ₁ * θ₂ * (θ₁ - θ₂) * p₃ + θ₂ * θ₃ * (θ₂ - θ₃) * p₁ +
      θ₁ * θ₃ * (θ₃ - θ₁) * p₂ := by
    dsimp only [A, p₁, p₂, p₃]; rw [det222_def]; ring
  have hsum2 : ∀ (j : Fin e.m) (g : Fin (e.n j) → ℝ),
      (∑ i : Fin (e.n j), g i) = g (i0 j) + g (i1 j) := fun j g ↦ sum_fin_two_eq (hn j) g
  have hS0 : αsol j0 (i0 j0) + αsol j0 (i1 j0) =
      (θ₂ * p₃ - θ₃ * p₂ + 2 * θ₂ * θ₃ * (θ₃ - θ₂) * (1 - 2 * ν) / (1 + ν)) / A := by
    change alpha222 θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃ ν 0 0 +
      alpha222 θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃ ν 0 1 = _
    simp only [alpha222, Fin.val_zero, Fin.val_one, p₂, p₃, A]
    field_simp [hA, hb1, hν]; ring
  have hS1 : αsol j1 (i0 j1) + αsol j1 (i1 j1) =
      -(θ₁ * p₃ - θ₃ * p₁ + 2 * θ₁ * θ₃ * (θ₃ - θ₁) * (1 - 2 * ν) / (1 + ν)) / A := by
    change alpha222 θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃ ν 1 0 +
      alpha222 θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃ ν 1 1 = _
    simp only [alpha222, Fin.val_zero, Fin.val_one, p₁, p₃, A]
    field_simp [hA, hb2, hν]; ring
  have hS2 : αsol j2 (i0 j2) + αsol j2 (i1 j2) =
      (θ₁ * p₂ - θ₂ * p₁ + 2 * θ₁ * θ₂ * (θ₂ - θ₁) * (1 - 2 * ν) / (1 + ν)) / A := by
    change alpha222 θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃ ν 2 0 +
      alpha222 θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃ ν 2 1 = _
    simp only [alpha222, Fin.val_zero, Fin.val_one, Fin.val_two, p₁, p₂, A]
    field_simp [hA, hb3, hν]; ring
  have hiso0 : αsol j0 (i0 j0) * (θ₁ - β₁₁) + αsol j0 (i1 j0) * (θ₁ - β₂₁) = 0 := by
    change alpha222 θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃ ν 0 0 * (θ₁ - β₁₁) +
      alpha222 θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃ ν 0 1 * (θ₁ - β₂₁) = 0
    simp only [alpha222, Fin.val_zero, Fin.val_one]; ring
  have hiso1 : αsol j1 (i0 j1) * (θ₂ - β₁₂) + αsol j1 (i1 j1) * (θ₂ - β₂₂) = 0 := by
    change alpha222 θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃ ν 1 0 * (θ₂ - β₁₂) +
      alpha222 θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃ ν 1 1 * (θ₂ - β₂₂) = 0
    simp only [alpha222, Fin.val_zero, Fin.val_one]; ring
  have hiso2 : αsol j2 (i0 j2) * (θ₃ - β₁₃) + αsol j2 (i1 j2) * (θ₃ - β₂₃) = 0 := by
    change alpha222 θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃ ν 2 0 * (θ₃ - β₁₃) +
      alpha222 θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃ ν 2 1 * (θ₃ - β₂₃) = 0
    simp only [alpha222, Fin.val_zero, Fin.val_one, Fin.val_two]; ring
  have hsys_sol : PowerLawLinearSystem e ν αsol := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sum_fin_three_eq hm]; simp_rw [← Finset.sum_mul, hsum2]; rw [hS0, hS1, hS2]
      field_simp [hA', hν]; ring
    · rw [sum_fin_three_eq hm]; simp_rw [← Finset.sum_mul, hsum2]; rw [hS0, hS1, hS2]
      field_simp [hA', hν]; rw [hA_eq]; ring
    · rw [sum_fin_three_eq hm]; simp_rw [hsum2]
      rw [twoTwoTwo_block_sum_and_quad θ₁ β₁₁ β₂₁ _ _ hiso0,
        twoTwoTwo_block_sum_and_quad θ₂ β₁₂ β₂₂ _ _ hiso1,
        twoTwoTwo_block_sum_and_quad θ₃ β₁₃ β₂₃ _ _ hiso2, hS0, hS1, hS2]
      change _ * (θ₁ ^ 2 - p₁) + _ * (θ₂ ^ 2 - p₂) + _ * (θ₃ ^ 2 - p₃) = _
      field_simp [hA', hν]; rw [hA_eq]; ring
    · intro j
      have hj : j = j0 ∨ j = j1 ∨ j = j2 := by
        have : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
        rcases this with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      rcases hj with rfl | rfl | rfl <;> rw [hsum2]
      · exact hiso0
      · exact hiso1
      · exact hiso2
  refine ⟨hsys_sol, fun α' hα' ↦ ?_⟩
  let δ : (j : Fin e.m) → Fin (e.n j) → ℝ := fun j i ↦ α' j i - αsol j i
  let D0 := δ j0 (i0 j0) + δ j0 (i1 j0)
  let D1 := δ j1 (i0 j1) + δ j1 (i1 j1)
  let D2 := δ j2 (i0 j2) + δ j2 (i1 j2)
  have hst : D0 * θ₁ + D1 * θ₂ + D2 * θ₃ = 0 := by
    have ha := hα'.sum_theta; have hb := hsys_sol.sum_theta
    rw [sum_fin_three_eq hm] at ha hb; simp_rw [hsum2] at ha hb; linarith
  have hst2 : D0 * θ₁ ^ 2 + D1 * θ₂ ^ 2 + D2 * θ₃ ^ 2 = 0 := by
    have ha := hα'.sum_theta_sq; have hb := hsys_sol.sum_theta_sq
    rw [sum_fin_three_eq hm] at ha hb; simp_rw [hsum2] at ha hb; linarith
  have hsb : (δ j0 (i0 j0) * β₁₁ ^ 2 + δ j0 (i1 j0) * β₂₁ ^ 2) +
      (δ j1 (i0 j1) * β₁₂ ^ 2 + δ j1 (i1 j1) * β₂₂ ^ 2) +
      (δ j2 (i0 j2) * β₁₃ ^ 2 + δ j2 (i1 j2) * β₂₃ ^ 2) = 0 := by
    have ha := hα'.sum_beta_sq; have hb := hsys_sol.sum_beta_sq
    rw [sum_fin_three_eq hm] at ha hb; simp_rw [hsum2] at ha hb; linarith
  have hdiso0 : δ j0 (i0 j0) * (θ₁ - β₁₁) + δ j0 (i1 j0) * (θ₁ - β₂₁) = 0 := by
    have ha := hα'.iso_block j0; have hb := hsys_sol.iso_block j0
    rw [hsum2] at ha hb; linarith
  have hdiso1 : δ j1 (i0 j1) * (θ₂ - β₁₂) + δ j1 (i1 j1) * (θ₂ - β₂₂) = 0 := by
    have ha := hα'.iso_block j1; have hb := hsys_sol.iso_block j1
    rw [hsum2] at ha hb; linarith
  have hdiso2 : δ j2 (i0 j2) * (θ₃ - β₁₃) + δ j2 (i1 j2) * (θ₃ - β₂₃) = 0 := by
    have ha := hα'.iso_block j2; have hb := hsys_sol.iso_block j2
    rw [hsum2] at ha hb; linarith
  have hsp : D0 * p₁ + D1 * p₂ + D2 * p₃ = 0 := by
    rw [twoTwoTwo_block_sum_and_quad θ₁ β₁₁ β₂₁ _ _ hdiso0,
      twoTwoTwo_block_sum_and_quad θ₂ β₁₂ β₂₂ _ _ hdiso1,
      twoTwoTwo_block_sum_and_quad θ₃ β₁₃ β₂₃ _ _ hdiso2] at hsb
    linear_combination hst2 - hsb
  have hD0z : D0 = 0 := (mul_eq_zero.mp (by
    rw [hA_eq]; linear_combination (θ₃ ^ 2 * p₂ - θ₂ ^ 2 * p₃) * hst +
      (θ₂ * p₃ - θ₃ * p₂) * hst2 + θ₂ * θ₃ * (θ₂ - θ₃) * hsp)).resolve_left hA'
  have hD1z : D1 = 0 := (mul_eq_zero.mp (by
    rw [hA_eq]; linear_combination -(θ₃ ^ 2 * p₁ - θ₁ ^ 2 * p₃) * hst -
      (θ₁ * p₃ - θ₃ * p₁) * hst2 - θ₁ * θ₃ * (θ₁ - θ₃) * hsp)).resolve_left hA'
  have hD2z : D2 = 0 := (mul_eq_zero.mp (by
    rw [hA_eq]; linear_combination (θ₂ ^ 2 * p₁ - θ₁ ^ 2 * p₂) * hst +
      (θ₁ * p₂ - θ₂ * p₁) * hst2 + θ₁ * θ₂ * (θ₁ - θ₂) * hsp)).resolve_left hA'
  have h_blk : ∀ (j : Fin e.m), δ j (i0 j) + δ j (i1 j) = 0 →
      δ j (i0 j) * (e.θ j - e.β j (i0 j)) + δ j (i1 j) * (e.θ j - e.β j (i1 j)) = 0 →
      e.β j (i0 j) - e.β j (i1 j) ≠ 0 → δ j (i0 j) = 0 ∧ δ j (i1 j) = 0 := by
    intro j hs hi hdb
    have hm0 : δ j (i0 j) * (e.β j (i0 j) - e.β j (i1 j)) = 0 := by
      linear_combination (e.θ j - e.β j (i1 j)) * hs - hi
    have hd0 : δ j (i0 j) = 0 := (mul_eq_zero.mp hm0).resolve_right hdb
    exact ⟨hd0, by linarith⟩
  obtain ⟨h00, h01⟩ := h_blk j0 hD0z hdiso0 hb1
  obtain ⟨h10, h11⟩ := h_blk j1 hD1z hdiso1 hb2
  obtain ⟨h20, h21⟩ := h_blk j2 hD2z hdiso2 hb3
  ext j i
  have hji : α' j i - αsol j i = 0 := by
    have hj : j = j0 ∨ j = j1 ∨ j = j2 := by
      have : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
      rcases this with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    have hi : i = i0 j ∨ i = i1 j := by
      have hnj := hn j
      have : i.val = 0 ∨ i.val = 1 := by omega
      rcases this with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hj with rfl | rfl | rfl <;> rcases hi with rfl | rfl <;> assumption
  exact sub_eq_zero.mp hji

/-- When $m = 3$, $n = (2, 2, 2)$, and $1 + \nu \ne 0$, the system `(2.1a)`–`(2.1b)` has a unique
solution if and only if $A_{(2,2,2)} \ne 0$ (line 323), given explicitly by `alpha222`. -/
theorem powerLawLinearSystem_twoTwoTwo_iff (e : PowerLawExponents) (hm : e.m = 3)
    (hn : ∀ j : Fin e.m, e.n j = 2) {ν : ℝ} (hν : 1 + ν ≠ 0) :
    let j0 : Fin e.m := ⟨0, by omega⟩
    let j1 : Fin e.m := ⟨1, by omega⟩
    let j2 : Fin e.m := ⟨2, by omega⟩
    let i0 (j : Fin e.m) : Fin (e.n j) := ⟨0, by rw [hn j]; omega⟩
    let i1 (j : Fin e.m) : Fin (e.n j) := ⟨1, by rw [hn j]; omega⟩
    let θ₁ := e.θ j0; let θ₂ := e.θ j1; let θ₃ := e.θ j2
    let β₁₁ := e.β j0 (i0 j0); let β₂₁ := e.β j0 (i1 j0)
    let β₁₂ := e.β j1 (i0 j1); let β₂₂ := e.β j1 (i1 j1)
    let β₁₃ := e.β j2 (i0 j2); let β₂₃ := e.β j2 (i1 j2)
    det222 θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃ ≠ 0 ↔
      ∃! α : (j : Fin e.m) → Fin (e.n j) → ℝ, PowerLawLinearSystem e ν α := by
  intro j0 j1 j2 i0 i1 θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃
  constructor
  · intro hA
    exact ⟨_, alpha222_solves_powerLawLinearSystem e hm hn hν hA⟩
  · rintro ⟨α₀, hα₀, huniq⟩
    by_contra hA0
    let p₁ := (β₁₁ - θ₁) * (β₂₁ - θ₁)
    let p₂ := (β₁₂ - θ₂) * (β₂₂ - θ₂)
    let p₃ := (β₁₃ - θ₃) * (β₂₃ - θ₃)
    have h01' : j0 ≠ j1 := by intro h; exact absurd (congrArg Fin.val h) (by norm_num [j0, j1])
    have h02' : j0 ≠ j2 := by intro h; exact absurd (congrArg Fin.val h) (by norm_num [j0, j2])
    have h12' : j1 ≠ j2 := by intro h; exact absurd (congrArg Fin.val h) (by norm_num [j1, j2])
    have hsum2 : ∀ (j : Fin e.m) (g : Fin (e.n j) → ℝ),
        (∑ i : Fin (e.n j), g i) = g (i0 j) + g (i1 j) := fun j g ↦ sum_fin_two_eq (hn j) g
    have hb1' : β₂₁ - β₁₁ ≠ 0 := sub_ne_zero.mpr (e.hβ_mono j0 (by simp [i0, i1])).ne'
    have hb2' : β₂₂ - β₁₂ ≠ 0 := sub_ne_zero.mpr (e.hβ_mono j1 (by simp [i0, i1])).ne'
    have hb3' : β₂₃ - β₁₃ ≠ 0 := sub_ne_zero.mpr (e.hβ_mono j2 (by simp [i0, i1])).ne'
    have hA0' : θ₁ * θ₂ * (θ₁ - θ₂) * p₃ + θ₂ * θ₃ * (θ₂ - θ₃) * p₁ +
        θ₁ * θ₃ * (θ₃ - θ₁) * p₂ = 0 := by
      have hdet : det222 θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃ = 0 := hA0
      rw [det222_def] at hdet; dsimp only [p₁, p₂, p₃]; linear_combination hdet
    have hex_D : ∃ D0 D1 D2 : ℝ, (D0 ≠ 0 ∨ D1 ≠ 0 ∨ D2 ≠ 0) ∧
        D0 * θ₁ + D1 * θ₂ + D2 * θ₃ = 0 ∧
        D0 * θ₁ ^ 2 + D1 * θ₂ ^ 2 + D2 * θ₃ ^ 2 = 0 ∧
        D0 * p₁ + D1 * p₂ + D2 * p₃ = 0 := by
      have h12 : θ₁ < θ₂ := e.hθ_mono (by simp [j0, j1])
      have h23 : θ₂ < θ₃ := e.hθ_mono (by simp [j1, j2])
      have h13 : θ₁ < θ₃ := h12.trans h23
      by_cases hth1 : θ₁ = 0
      · refine ⟨1, 0, 0, Or.inl one_ne_zero, by simp [hth1], by simp [hth1], ?_⟩
        rw [hth1] at hA0'
        have hnz : θ₂ * θ₃ * (θ₂ - θ₃) ≠ 0 := by
          have h2 : θ₂ ≠ 0 := by linarith
          have h3 : θ₃ ≠ 0 := by linarith
          exact mul_ne_zero (mul_ne_zero h2 h3) (sub_ne_zero.mpr h23.ne)
        have hp1 : p₁ = 0 :=
          (mul_eq_zero.mp (show θ₂ * θ₃ * (θ₂ - θ₃) * p₁ = 0 by linarith)).resolve_left hnz
        simp [hp1]
      · refine ⟨θ₂ * θ₃ * (θ₃ - θ₂), θ₁ * θ₃ * (θ₁ - θ₃), θ₁ * θ₂ * (θ₂ - θ₁), ?_, ?_, ?_, ?_⟩
        · by_cases hth2 : θ₂ = 0
          · refine Or.inr (Or.inl ?_)
            have h3 : θ₃ ≠ 0 := by linarith
            exact mul_ne_zero (mul_ne_zero hth1 h3) (sub_ne_zero.mpr h13.ne)
          · refine Or.inr (Or.inr ?_)
            exact mul_ne_zero (mul_ne_zero hth1 hth2) (sub_ne_zero.mpr h12.ne')
        · ring
        · ring
        · linarith [hA0']
    obtain ⟨D0, D1, D2, hD_nz, hDt, hDt2, hDp⟩ := hex_D
    let δ : (j : Fin e.m) → Fin (e.n j) → ℝ := fun j i ↦
      if j = j0 then
        if i = i0 j then (β₂₁ - θ₁) / (β₂₁ - β₁₁) * D0
        else -((β₁₁ - θ₁) / (β₂₁ - β₁₁)) * D0
      else if j = j1 then
        if i = i0 j then (β₂₂ - θ₂) / (β₂₂ - β₁₂) * D1
        else -((β₁₂ - θ₂) / (β₂₂ - β₁₂)) * D1
      else
        if i = i0 j then (β₂₃ - θ₃) / (β₂₃ - β₁₃) * D2
        else -((β₁₃ - θ₃) / (β₂₃ - β₁₃)) * D2
    have hi01 : ∀ j, i0 j ≠ i1 j := fun j h ↦
      absurd (congrArg Fin.val h) (by norm_num [i0, i1])
    have hδ0_sum : δ j0 (i0 j0) + δ j0 (i1 j0) = D0 := by
      simp only [δ, ↓reduceIte, (hi01 j0).symm]; field_simp [hb1']; ring
    have hδ1_sum : δ j1 (i0 j1) + δ j1 (i1 j1) = D1 := by
      simp only [δ, h01'.symm, ↓reduceIte, (hi01 j1).symm]; field_simp [hb2']; ring
    have hδ2_sum : δ j2 (i0 j2) + δ j2 (i1 j2) = D2 := by
      simp only [δ, h02'.symm, h12'.symm, ↓reduceIte, (hi01 j2).symm]; field_simp [hb3']; ring
    have hδ0_iso : δ j0 (i0 j0) * (θ₁ - β₁₁) + δ j0 (i1 j0) * (θ₁ - β₂₁) = 0 := by
      simp only [δ, ↓reduceIte, (hi01 j0).symm]; field_simp [hb1']; ring
    have hδ1_iso : δ j1 (i0 j1) * (θ₂ - β₁₂) + δ j1 (i1 j1) * (θ₂ - β₂₂) = 0 := by
      simp only [δ, h01'.symm, ↓reduceIte, (hi01 j1).symm]; field_simp [hb2']; ring
    have hδ2_iso : δ j2 (i0 j2) * (θ₃ - β₁₃) + δ j2 (i1 j2) * (θ₃ - β₂₃) = 0 := by
      simp only [δ, h02'.symm, h12'.symm, ↓reduceIte, (hi01 j2).symm]; field_simp [hb3']; ring
    have hsol1 := powerLawLinearSystem_add_ker e ν hα₀
      (by
        rw [sum_fin_three_eq hm]; simp_rw [← Finset.sum_mul, hsum2]
        rw [hδ0_sum, hδ1_sum, hδ2_sum]; exact hDt)
      (by
        rw [sum_fin_three_eq hm]; simp_rw [← Finset.sum_mul, hsum2]
        rw [hδ0_sum, hδ1_sum, hδ2_sum]; exact hDt2)
      (by
        rw [sum_fin_three_eq hm]; simp_rw [hsum2]
        rw [twoTwoTwo_block_sum_and_quad θ₁ β₁₁ β₂₁ _ _ hδ0_iso,
          twoTwoTwo_block_sum_and_quad θ₂ β₁₂ β₂₂ _ _ hδ1_iso,
          twoTwoTwo_block_sum_and_quad θ₃ β₁₃ β₂₃ _ _ hδ2_iso,
          hδ0_sum, hδ1_sum, hδ2_sum]
        linear_combination hDt2 - hDp)
      (fun j ↦ by
        have hj : j = j0 ∨ j = j1 ∨ j = j2 := by
          have : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
          rcases this with h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Fin.ext h))
        rcases hj with rfl | rfl | rfl <;> rw [hsum2]
        · exact hδ0_iso
        · exact hδ1_iso
        · exact hδ2_iso) 1
    have heq := (huniq _ hsol1).trans (huniq _ hα₀).symm
    have hD0_eq : D0 = 0 := by
      have ha : α₀ j0 (i0 j0) + 1 * δ j0 (i0 j0) = α₀ j0 (i0 j0) :=
        congrFun (congrFun heq j0) (i0 j0)
      have hb : α₀ j0 (i1 j0) + 1 * δ j0 (i1 j0) = α₀ j0 (i1 j0) :=
        congrFun (congrFun heq j0) (i1 j0)
      linarith
    have hD1_eq : D1 = 0 := by
      have ha : α₀ j1 (i0 j1) + 1 * δ j1 (i0 j1) = α₀ j1 (i0 j1) :=
        congrFun (congrFun heq j1) (i0 j1)
      have hb : α₀ j1 (i1 j1) + 1 * δ j1 (i1 j1) = α₀ j1 (i1 j1) :=
        congrFun (congrFun heq j1) (i1 j1)
      linarith
    have hD2_eq : D2 = 0 := by
      have ha : α₀ j2 (i0 j2) + 1 * δ j2 (i0 j2) = α₀ j2 (i0 j2) :=
        congrFun (congrFun heq j2) (i0 j2)
      have hb : α₀ j2 (i1 j2) + 1 * δ j2 (i1 j2) = α₀ j2 (i1 j2) :=
        congrFun (congrFun heq j2) (i1 j2)
      linarith
    rcases hD_nz with h | h | h <;> contradiction

/-! ### 2. Figure 1 Degeneration Limits (``) -/

/-- Setting $\beta_{11} = \theta_1$ in `(2, 2, 2)` annihilates $\alpha_{21} = 0$, degenerating
`(2, 2, 2) → (1, 2, 2)`. -/
theorem alpha222_limit_oneTwoTwo {θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃ ν : ℝ}
    (h : β₁₁ = θ₁) :
    alpha222 θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃ ν 0 1 = 0 := by
  simp [alpha222, h]

/-- Setting $\beta_{12} = \theta_2$ in `(2, 2, 2)` annihilates $\alpha_{22} = 0$, degenerating
`(2, 2, 2) → (2, 1, 2)`. -/
theorem alpha222_limit_twoOneTwo {θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃ ν : ℝ}
    (h : β₁₂ = θ₂) :
    alpha222 θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃ ν 1 1 = 0 := by
  simp [alpha222, h]

/-- Setting $\beta_{13} = \theta_3$ in `(2, 2, 2)` annihilates $\alpha_{23} = 0$, degenerating
`(2, 2, 2) → (2, 2, 1)`. -/
theorem alpha222_limit_twoTwoOne {θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃ ν : ℝ}
    (h : β₁₃ = θ₃) :
    alpha222 θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃ ν 2 1 = 0 := by
  simp [alpha222, h]

/-- Remark (line 355): setting $\beta_{21} = \theta_1$ in `(2, 2, 2)` annihilates $\alpha_{11} =
0$, degenerating `(2, 2, 2) → (1, 2, 2)`. -/
theorem alpha222_limit_oneTwoTwo_beta2 {θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃ ν : ℝ}
    (h : β₂₁ = θ₁) :
    alpha222 θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃ ν 0 0 = 0 := by
  simp [alpha222, h]

/-- Remark (line 355): setting $\beta_{22} = \theta_2$ in `(2, 2, 2)` annihilates $\alpha_{12} =
0$, degenerating `(2, 2, 2) → (2, 1, 2)`. -/
theorem alpha222_limit_twoOneTwo_beta2 {θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃ ν : ℝ}
    (h : β₂₂ = θ₂) :
    alpha222 θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃ ν 1 0 = 0 := by
  simp [alpha222, h]

/-- Remark (line 355): setting $\beta_{23} = \theta_3$ in `(2, 2, 2)` annihilates $\alpha_{13} =
0$, degenerating `(2, 2, 2) → (2, 2, 1)`. -/
theorem alpha222_limit_twoTwoOne_beta2 {θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃ ν : ℝ}
    (h : β₂₃ = θ₃) :
    alpha222 θ₁ θ₂ θ₃ β₁₁ β₂₁ β₁₂ β₂₂ β₁₃ β₂₃ ν 2 0 = 0 := by
  simp [alpha222, h]

/-- Reduced coefficient family obtained by collapsing a size-2 block `j₀` (retaining entry `k`
and dropping entry `1 - k`) to a singleton block in `e'`. -/
def collapseTwoBlockAlpha (e e' : PowerLawExponents) (hm : e'.m = e.m) (j₀ : Fin e.m)
    (hn0 : e.n j₀ = 2)
    (hn_other : ∀ j : Fin e.m, j ≠ j₀ → e'.n ⟨j.val, by omega⟩ = e.n j)
    (k : Fin 2) (α : (j : Fin e.m) → Fin (e.n j) → ℝ)
    (j' : Fin e'.m) (i : Fin (e'.n j')) : ℝ :=
  if hj : (⟨j'.val, by omega⟩ : Fin e.m) = j₀ then
    α j₀ ⟨k.val, by omega⟩
  else
    α ⟨j'.val, by omega⟩ ⟨i.val, lt_of_lt_of_eq i.isLt (hn_other ⟨j'.val, by omega⟩ hj)⟩

theorem collapseTwoBlockAlpha_def (e e' : PowerLawExponents) (hm : e'.m = e.m) (j₀ : Fin e.m)
    (hn0 : e.n j₀ = 2)
    (hn_other : ∀ j : Fin e.m, j ≠ j₀ → e'.n ⟨j.val, by omega⟩ = e.n j)
    (k : Fin 2) (α : (j : Fin e.m) → Fin (e.n j) → ℝ)
    (j' : Fin e'.m) (i : Fin (e'.n j')) :
    collapseTwoBlockAlpha e e' hm j₀ hn0 hn_other k α j' i =
      if hj : (⟨j'.val, by omega⟩ : Fin e.m) = j₀ then
        α j₀ ⟨k.val, by omega⟩
      else
        α ⟨j'.val, by omega⟩ ⟨i.val, lt_of_lt_of_eq i.isLt (hn_other ⟨j'.val, by omega⟩ hj)⟩ := by
  rfl

/-- General size-2-block collapse theorem covering every non-$\nu$ arrow of Figure 1
(``, lines 335–360) and Remark (line 355): if block `j₀` has size $2$ and
$\beta_{k, j_0} = \theta_{j_0}$ (for either $k = 0$ or $k = 1$), then the complementary
coefficient $\alpha_{1-k, j_0}$ vanishes, the reduced coefficient family `collapseTwoBlockAlpha`
solves `(2.1a)`–`(2.1b)` for the collapsed exponent tuple `e'`, and the stored energy function
`powerStoredEnergy` is preserved identically on $(0, \infty)^2$. -/
theorem twoBlock_collapse_powerLawLinearSystem (e e' : PowerLawExponents) (hm : e'.m = e.m)
    (j₀ : Fin e.m) (hn0 : e.n j₀ = 2) (hn0' : e'.n ⟨j₀.val, by omega⟩ = 1)
    (hθ : ∀ j : Fin e.m, e'.θ ⟨j.val, by omega⟩ = e.θ j)
    (hn_other : ∀ j : Fin e.m, j ≠ j₀ → e'.n ⟨j.val, by omega⟩ = e.n j)
    (hβ_other : ∀ (j : Fin e.m) (hj : j ≠ j₀) (i : Fin (e'.n ⟨j.val, by omega⟩)),
      e'.β ⟨j.val, by omega⟩ i = e.β j ⟨i.val, lt_of_lt_of_eq i.isLt (hn_other j hj)⟩)
    {ν : ℝ} {α : (j : Fin e.m) → Fin (e.n j) → ℝ} (hsys : PowerLawLinearSystem e ν α)
    (k : Fin 2) (hβ_eq : e.β j₀ ⟨k.val, by omega⟩ = e.θ j₀) :
    let i_drop : Fin (e.n j₀) := ⟨1 - k.val, by omega⟩
    let α' := collapseTwoBlockAlpha e e' hm j₀ hn0 hn_other k α
    α j₀ i_drop = 0 ∧ PowerLawLinearSystem e' ν α' ∧
      ∀ κ δ η : ℝ, 0 < δ → 0 < η →
        powerStoredEnergy e κ α δ η = powerStoredEnergy e' κ α' δ η := by
  let i_keep : Fin (e.n j₀) := ⟨k.val, by omega⟩
  let i_drop : Fin (e.n j₀) := ⟨1 - k.val, by omega⟩
  let α' := collapseTwoBlockAlpha e e' hm j₀ hn0 hn_other k α
  have hkd : i_keep ≠ i_drop := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [i_keep, i_drop] at hv; omega
  have hfin_j0 : (Finset.univ : Finset (Fin (e.n j₀))) = {i_keep, i_drop} := by
    ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have : i.val = k.val ∨ i.val = 1 - k.val := by omega
    rcases this with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have hdrop : α j₀ i_drop = 0 := by
    have hiso := hsys.iso_block j₀
    rw [hfin_j0, Finset.sum_pair hkd] at hiso
    have hkeq : e.θ j₀ - e.β j₀ i_keep = 0 := by
      dsimp [i_keep]; rw [hβ_eq, sub_self]
    rw [hkeq, mul_zero, zero_add] at hiso
    have hdne : e.θ j₀ - e.β j₀ i_drop ≠ 0 := by
      rw [← hβ_eq]; exact sub_ne_zero.mpr ((e.hβ_mono j₀).injective.ne hkd)
    exact (mul_eq_zero.mp hiso).resolve_right hdne
  have hblock : ∀ (g : ℝ → ℝ → ℝ → ℝ), (∀ t b, g 0 t b = 0) → ∀ j : Fin e.m,
      ∑ i : Fin (e'.n ⟨j.val, by omega⟩),
        g (α' ⟨j.val, by omega⟩ i) (e'.θ ⟨j.val, by omega⟩) (e'.β ⟨j.val, by omega⟩ i) =
      ∑ i : Fin (e.n j), g (α j i) (e.θ j) (e.β j i) := by
    intro g hg0 j
    by_cases hj : j = j₀
    · subst hj
      let j' : Fin e'.m := ⟨j.val, by omega⟩
      have hfin1 : (Finset.univ : Finset (Fin (e'.n j'))) = {⟨0, e'.hn_pos j'⟩} := by
        ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq i.isLt hn0'))
      rw [hfin1, Finset.sum_singleton, hfin_j0, Finset.sum_pair hkd]
      have hαeq : α' j' ⟨0, e'.hn_pos j'⟩ = α j i_keep := by
        simp [α', collapseTwoBlockAlpha_def, j', i_keep]
      have hβeq' : e'.β j' ⟨0, e'.hn_pos j'⟩ = e.β j i_keep := by
        rw [e'.beta_eq_theta_of_n_eq_one hn0', hθ j]; exact hβ_eq.symm
      rw [hαeq, hθ j, hβeq', hdrop, hg0, add_zero]
    · let j' : Fin e'.m := ⟨j.val, by omega⟩
      have hnj := hn_other j hj
      rw [← Equiv.sum_comp (finCongr hnj).symm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hαeq : α' j' ((finCongr hnj).symm i) = α j i := by
        simp only [α', collapseTwoBlockAlpha_def, j', hj, ↓reduceDIte]
        congr 1
      have hβeq : e'.β j' ((finCongr hnj).symm i) = e.β j i := by
        rw [hβ_other j hj ((finCongr hnj).symm i)]
        congr 1
      rw [hαeq, hθ j, hβeq]
  have houter : ∀ (F : Fin e'.m → ℝ),
      ∑ j' : Fin e'.m, F j' = ∑ j : Fin e.m, F ⟨j.val, by omega⟩ := fun F ↦ by
    rw [← Equiv.sum_comp (finCongr hm).symm]; rfl
  have hsys' : PowerLawLinearSystem e' ν α' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [houter]; simp_rw [hblock (fun a t _ ↦ a * t) (fun _ _ ↦ zero_mul _)]
      exact hsys.sum_theta
    · rw [houter]; simp_rw [hblock (fun a t _ ↦ a * t ^ 2) (fun _ _ ↦ zero_mul _)]
      exact hsys.sum_theta_sq
    · rw [houter]; simp_rw [hblock (fun a _ b ↦ a * b ^ 2) (fun _ _ ↦ zero_mul _)]
      exact hsys.sum_beta_sq
    · intro j'
      have h := hblock (fun a t b ↦ a * (t - b)) (fun _ _ ↦ zero_mul _) ⟨j'.val, by omega⟩
      exact h.trans (hsys.iso_block ⟨j'.val, by omega⟩)
  refine ⟨hdrop, hsys', fun κ δ η _ _ ↦ ?_⟩
  rw [powerStoredEnergy_def, powerStoredEnergy_def, houter, houter]
  congr 1; congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hθ j, hblock (fun a _ b ↦ a * (δ / η) ^ b) (fun _ _ ↦ zero_mul _) j]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hblock (fun a _ _ ↦ a) (fun _ _ ↦ rfl) j]

/-- Conclusion of collapsing a size-2 block `j₀` (retaining entry `k` and dropping entry `1 - k`)
of `e` to a reduced exponent tuple `e'`: the complementary coefficient vanishes and there exists a
reduced coefficient family `α'` solving `(2.1a)`–`(2.1b)` for `e'` with identical stored energy on
$(0, \infty)^2$. -/
abbrev TwoBlockCollapsed (e e' : PowerLawExponents) (j₀ : Fin e.m) (hn : e.n j₀ = 2) (ν : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) (k : Fin 2) : Prop :=
  ∃ α' : (j' : Fin e'.m) → Fin (e'.n j') → ℝ,
    α j₀ ⟨1 - k.val, by omega⟩ = 0 ∧ PowerLawLinearSystem e' ν α' ∧
      ∀ κ δ η : ℝ, 0 < δ → 0 < η →
        powerStoredEnergy e κ α δ η = powerStoredEnergy e' κ α' δ η

private lemma fig1_m3_aux (e e' : PowerLawExponents) (hm_eq : e'.m = e.m)
    (j₀ j₁ j₂ : Fin e.m) (hpart : ∀ j : Fin e.m, j ≠ j₀ → j = j₁ ∨ j = j₂)
    (hn0 : e.n j₀ = 2) (hn0' : e'.n ⟨j₀.val, by omega⟩ = 1)
    (hn1 : e'.n ⟨j₁.val, by omega⟩ = e.n j₁) (hn2 : e'.n ⟨j₂.val, by omega⟩ = e.n j₂)
    (hθ : ∀ j : Fin e.m, e'.θ ⟨j.val, by omega⟩ = e.θ j)
    (hβ1 : ∀ i : Fin (e'.n ⟨j₁.val, by omega⟩),
      e'.β ⟨j₁.val, by omega⟩ i = e.β j₁ ⟨i.val, lt_of_lt_of_eq i.isLt hn1⟩)
    (hβ2 : ∀ i : Fin (e'.n ⟨j₂.val, by omega⟩),
      e'.β ⟨j₂.val, by omega⟩ i = e.β j₂ ⟨i.val, lt_of_lt_of_eq i.isLt hn2⟩)
    {ν : ℝ} {α : (j : Fin e.m) → Fin (e.n j) → ℝ} (hsys : PowerLawLinearSystem e ν α)
    (k : Fin 2) (hβ_eq : e.β j₀ ⟨k.val, by omega⟩ = e.θ j₀) :
    TwoBlockCollapsed e e' j₀ hn0 ν α k := by
  have hn_other : ∀ j : Fin e.m, j ≠ j₀ → e'.n ⟨j.val, by omega⟩ = e.n j := fun j hj ↦ by
    rcases hpart j hj with rfl | rfl
    · exact hn1
    · exact hn2
  refine ⟨collapseTwoBlockAlpha e e' hm_eq j₀ hn0 hn_other k α,
    twoBlock_collapse_powerLawLinearSystem e e' hm_eq j₀ hn0 hn0' hθ hn_other ?_
      hsys k hβ_eq⟩
  intro j hj i
  rcases hpart j hj with rfl | rfl
  · exact hβ1 i
  · exact hβ2 i

private lemma fig1_m2_aux (e e' : PowerLawExponents) (hm_eq : e'.m = e.m)
    (j₀ j₁ : Fin e.m) (hpart : ∀ j : Fin e.m, j ≠ j₀ → j = j₁)
    (hn0 : e.n j₀ = 2) (hn0' : e'.n ⟨j₀.val, by omega⟩ = 1)
    (hn1 : e'.n ⟨j₁.val, by omega⟩ = e.n j₁)
    (hθ : ∀ j : Fin e.m, e'.θ ⟨j.val, by omega⟩ = e.θ j)
    (hβ1 : ∀ i : Fin (e'.n ⟨j₁.val, by omega⟩),
      e'.β ⟨j₁.val, by omega⟩ i = e.β j₁ ⟨i.val, lt_of_lt_of_eq i.isLt hn1⟩)
    {ν : ℝ} {α : (j : Fin e.m) → Fin (e.n j) → ℝ} (hsys : PowerLawLinearSystem e ν α)
    (k : Fin 2) (hβ_eq : e.β j₀ ⟨k.val, by omega⟩ = e.θ j₀) :
    TwoBlockCollapsed e e' j₀ hn0 ν α k := by
  have hn_other : ∀ j : Fin e.m, j ≠ j₀ → e'.n ⟨j.val, by omega⟩ = e.n j := fun j hj ↦ by
    rw [hpart j hj]; exact hn1
  refine ⟨collapseTwoBlockAlpha e e' hm_eq j₀ hn0 hn_other k α,
    twoBlock_collapse_powerLawLinearSystem e e' hm_eq j₀ hn0 hn0' hθ hn_other ?_
      hsys k hβ_eq⟩
  intro j hj i
  rcases hpart j hj with rfl
  exact hβ1 i

private lemma fig1_m3_j0 (e e' : PowerLawExponents) (hm : e.m = 3) (hm' : e'.m = 3)
    (hn0 : e.n ⟨0, by omega⟩ = 2) (hn0' : e'.n ⟨0, by omega⟩ = 1)
    (hn1 : e'.n ⟨1, by omega⟩ = e.n ⟨1, by omega⟩)
    (hn2 : e'.n ⟨2, by omega⟩ = e.n ⟨2, by omega⟩)
    (hθ : ∀ j : Fin e.m, e'.θ ⟨j.val, by omega⟩ = e.θ j)
    (hβ1 : ∀ i : Fin (e'.n ⟨1, by omega⟩),
      e'.β ⟨1, by omega⟩ i = e.β ⟨1, by omega⟩ ⟨i.val, lt_of_lt_of_eq i.isLt hn1⟩)
    (hβ2 : ∀ i : Fin (e'.n ⟨2, by omega⟩),
      e'.β ⟨2, by omega⟩ i = e.β ⟨2, by omega⟩ ⟨i.val, lt_of_lt_of_eq i.isLt hn2⟩)
    {ν : ℝ} {α : (j : Fin e.m) → Fin (e.n j) → ℝ} (hsys : PowerLawLinearSystem e ν α)
    (k : Fin 2) (hβ_eq : e.β ⟨0, by omega⟩ ⟨k.val, by omega⟩ = e.θ ⟨0, by omega⟩) :
    TwoBlockCollapsed e e' ⟨0, by omega⟩ hn0 ν α k :=
  fig1_m3_aux e e' (hm'.trans hm.symm) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
    (fun j hj ↦ (show j.val = 1 ∨ j.val = 2 by
      have : j.val ≠ 0 := fun h ↦ hj (Fin.ext h); omega).imp Fin.ext Fin.ext)
    hn0 hn0' hn1 hn2 hθ hβ1 hβ2 hsys k hβ_eq

private lemma fig1_m3_j1 (e e' : PowerLawExponents) (hm : e.m = 3) (hm' : e'.m = 3)
    (hn1 : e.n ⟨1, by omega⟩ = 2) (hn1' : e'.n ⟨1, by omega⟩ = 1)
    (hn0 : e'.n ⟨0, by omega⟩ = e.n ⟨0, by omega⟩)
    (hn2 : e'.n ⟨2, by omega⟩ = e.n ⟨2, by omega⟩)
    (hθ : ∀ j : Fin e.m, e'.θ ⟨j.val, by omega⟩ = e.θ j)
    (hβ0 : ∀ i : Fin (e'.n ⟨0, by omega⟩),
      e'.β ⟨0, by omega⟩ i = e.β ⟨0, by omega⟩ ⟨i.val, lt_of_lt_of_eq i.isLt hn0⟩)
    (hβ2 : ∀ i : Fin (e'.n ⟨2, by omega⟩),
      e'.β ⟨2, by omega⟩ i = e.β ⟨2, by omega⟩ ⟨i.val, lt_of_lt_of_eq i.isLt hn2⟩)
    {ν : ℝ} {α : (j : Fin e.m) → Fin (e.n j) → ℝ} (hsys : PowerLawLinearSystem e ν α)
    (k : Fin 2) (hβ_eq : e.β ⟨1, by omega⟩ ⟨k.val, by omega⟩ = e.θ ⟨1, by omega⟩) :
    TwoBlockCollapsed e e' ⟨1, by omega⟩ hn1 ν α k :=
  fig1_m3_aux e e' (hm'.trans hm.symm) ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩
    (fun j hj ↦ (show j.val = 0 ∨ j.val = 2 by
      have : j.val ≠ 1 := fun h ↦ hj (Fin.ext h); omega).imp Fin.ext Fin.ext)
    hn1 hn1' hn0 hn2 hθ hβ0 hβ2 hsys k hβ_eq

private lemma fig1_m3_j2 (e e' : PowerLawExponents) (hm : e.m = 3) (hm' : e'.m = 3)
    (hn2 : e.n ⟨2, by omega⟩ = 2) (hn2' : e'.n ⟨2, by omega⟩ = 1)
    (hn0 : e'.n ⟨0, by omega⟩ = e.n ⟨0, by omega⟩)
    (hn1 : e'.n ⟨1, by omega⟩ = e.n ⟨1, by omega⟩)
    (hθ : ∀ j : Fin e.m, e'.θ ⟨j.val, by omega⟩ = e.θ j)
    (hβ0 : ∀ i : Fin (e'.n ⟨0, by omega⟩),
      e'.β ⟨0, by omega⟩ i = e.β ⟨0, by omega⟩ ⟨i.val, lt_of_lt_of_eq i.isLt hn0⟩)
    (hβ1 : ∀ i : Fin (e'.n ⟨1, by omega⟩),
      e'.β ⟨1, by omega⟩ i = e.β ⟨1, by omega⟩ ⟨i.val, lt_of_lt_of_eq i.isLt hn1⟩)
    {ν : ℝ} {α : (j : Fin e.m) → Fin (e.n j) → ℝ} (hsys : PowerLawLinearSystem e ν α)
    (k : Fin 2) (hβ_eq : e.β ⟨2, by omega⟩ ⟨k.val, by omega⟩ = e.θ ⟨2, by omega⟩) :
    TwoBlockCollapsed e e' ⟨2, by omega⟩ hn2 ν α k :=
  fig1_m3_aux e e' (hm'.trans hm.symm) ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩
    (fun j hj ↦ (show j.val = 0 ∨ j.val = 1 by
      have : j.val ≠ 2 := fun h ↦ hj (Fin.ext h); omega).imp Fin.ext Fin.ext)
    hn2 hn2' hn0 hn1 hθ hβ0 hβ1 hsys k hβ_eq

/-- Figure 1 (``, left diagram step 1): collapsing block `0` ($\beta_{11} =
\theta_1$ for `k = 0`, or $\beta_{21} = \theta_1$ for `k = 1`, Remark line 355) reduces type
`(2, 2, 2)` to `(1, 2, 2)`. -/
theorem fig1_twoTwoTwo_to_oneTwoTwo (e e' : PowerLawExponents) (hm : e.m = 3) (hm' : e'.m = 3)
    (hn0 : e.n ⟨0, by omega⟩ = 2) (hn1 : e.n ⟨1, by omega⟩ = 2) (hn2 : e.n ⟨2, by omega⟩ = 2)
    (hn0' : e'.n ⟨0, by omega⟩ = 1) (hn1' : e'.n ⟨1, by omega⟩ = 2) (hn2' : e'.n ⟨2, by omega⟩ = 2)
    (hθ : ∀ j : Fin e.m, e'.θ ⟨j.val, by omega⟩ = e.θ j)
    (hβ1 : ∀ i : Fin (e'.n ⟨1, by omega⟩),
      e'.β ⟨1, by omega⟩ i = e.β ⟨1, by omega⟩ ⟨i.val, by omega⟩)
    (hβ2 : ∀ i : Fin (e'.n ⟨2, by omega⟩),
      e'.β ⟨2, by omega⟩ i = e.β ⟨2, by omega⟩ ⟨i.val, by omega⟩)
    {ν : ℝ} {α : (j : Fin e.m) → Fin (e.n j) → ℝ} (hsys : PowerLawLinearSystem e ν α)
    (k : Fin 2) (hβ_eq : e.β ⟨0, by omega⟩ ⟨k.val, by omega⟩ = e.θ ⟨0, by omega⟩) :
    TwoBlockCollapsed e e' ⟨0, by omega⟩ hn0 ν α k :=
  fig1_m3_j0 e e' hm hm' hn0 hn0' (hn1'.trans hn1.symm) (hn2'.trans hn2.symm) hθ hβ1 hβ2 hsys k
    hβ_eq

/-- Figure 1 (``, left diagram step 1): collapsing block `1` ($\beta_{12} =
\theta_2$ for `k = 0`, or $\beta_{22} = \theta_2$ for `k = 1`, Remark line 355) reduces type
`(2, 2, 2)` to `(2, 1, 2)`. -/
theorem fig1_twoTwoTwo_to_twoOneTwo (e e' : PowerLawExponents) (hm : e.m = 3) (hm' : e'.m = 3)
    (hn0 : e.n ⟨0, by omega⟩ = 2) (hn1 : e.n ⟨1, by omega⟩ = 2) (hn2 : e.n ⟨2, by omega⟩ = 2)
    (hn0' : e'.n ⟨0, by omega⟩ = 2) (hn1' : e'.n ⟨1, by omega⟩ = 1) (hn2' : e'.n ⟨2, by omega⟩ = 2)
    (hθ : ∀ j : Fin e.m, e'.θ ⟨j.val, by omega⟩ = e.θ j)
    (hβ0 : ∀ i : Fin (e'.n ⟨0, by omega⟩),
      e'.β ⟨0, by omega⟩ i = e.β ⟨0, by omega⟩ ⟨i.val, by omega⟩)
    (hβ2 : ∀ i : Fin (e'.n ⟨2, by omega⟩),
      e'.β ⟨2, by omega⟩ i = e.β ⟨2, by omega⟩ ⟨i.val, by omega⟩)
    {ν : ℝ} {α : (j : Fin e.m) → Fin (e.n j) → ℝ} (hsys : PowerLawLinearSystem e ν α)
    (k : Fin 2) (hβ_eq : e.β ⟨1, by omega⟩ ⟨k.val, by omega⟩ = e.θ ⟨1, by omega⟩) :
    TwoBlockCollapsed e e' ⟨1, by omega⟩ hn1 ν α k :=
  fig1_m3_j1 e e' hm hm' hn1 hn1' (hn0'.trans hn0.symm) (hn2'.trans hn2.symm) hθ hβ0 hβ2 hsys k
    hβ_eq

/-- Figure 1 (``, left diagram step 1): collapsing block `2` ($\beta_{13} =
\theta_3$ for `k = 0`, or $\beta_{23} = \theta_3$ for `k = 1`, Remark line 355) reduces type
`(2, 2, 2)` to `(2, 2, 1)`. -/
theorem fig1_twoTwoTwo_to_twoTwoOne (e e' : PowerLawExponents) (hm : e.m = 3) (hm' : e'.m = 3)
    (hn0 : e.n ⟨0, by omega⟩ = 2) (hn1 : e.n ⟨1, by omega⟩ = 2) (hn2 : e.n ⟨2, by omega⟩ = 2)
    (hn0' : e'.n ⟨0, by omega⟩ = 2) (hn1' : e'.n ⟨1, by omega⟩ = 2) (hn2' : e'.n ⟨2, by omega⟩ = 1)
    (hθ : ∀ j : Fin e.m, e'.θ ⟨j.val, by omega⟩ = e.θ j)
    (hβ0 : ∀ i : Fin (e'.n ⟨0, by omega⟩),
      e'.β ⟨0, by omega⟩ i = e.β ⟨0, by omega⟩ ⟨i.val, by omega⟩)
    (hβ1 : ∀ i : Fin (e'.n ⟨1, by omega⟩),
      e'.β ⟨1, by omega⟩ i = e.β ⟨1, by omega⟩ ⟨i.val, by omega⟩)
    {ν : ℝ} {α : (j : Fin e.m) → Fin (e.n j) → ℝ} (hsys : PowerLawLinearSystem e ν α)
    (k : Fin 2) (hβ_eq : e.β ⟨2, by omega⟩ ⟨k.val, by omega⟩ = e.θ ⟨2, by omega⟩) :
    TwoBlockCollapsed e e' ⟨2, by omega⟩ hn2 ν α k :=
  fig1_m3_j2 e e' hm hm' hn2 hn2' (hn0'.trans hn0.symm) (hn1'.trans hn1.symm) hθ hβ0 hβ1 hsys k
    hβ_eq

/-- Figure 1 (``, left diagram step 2): collapsing block `0` ($\beta_{11} =
\theta_1$ for `k = 0`, or $\beta_{21} = \theta_1$ for `k = 1`, Remark line 355) reduces type
`(2, 2, 1)` to `(1, 2, 1)`. -/
theorem fig1_twoTwoOne_to_oneTwoOne (e e' : PowerLawExponents) (hm : e.m = 3) (hm' : e'.m = 3)
    (hn0 : e.n ⟨0, by omega⟩ = 2) (hn1 : e.n ⟨1, by omega⟩ = 2) (hn2 : e.n ⟨2, by omega⟩ = 1)
    (hn0' : e'.n ⟨0, by omega⟩ = 1) (hn1' : e'.n ⟨1, by omega⟩ = 2) (hn2' : e'.n ⟨2, by omega⟩ = 1)
    (hθ : ∀ j : Fin e.m, e'.θ ⟨j.val, by omega⟩ = e.θ j)
    (hβ1 : ∀ i : Fin (e'.n ⟨1, by omega⟩),
      e'.β ⟨1, by omega⟩ i = e.β ⟨1, by omega⟩ ⟨i.val, by omega⟩)
    (hβ2 : ∀ i : Fin (e'.n ⟨2, by omega⟩),
      e'.β ⟨2, by omega⟩ i = e.β ⟨2, by omega⟩ ⟨i.val, by omega⟩)
    {ν : ℝ} {α : (j : Fin e.m) → Fin (e.n j) → ℝ} (hsys : PowerLawLinearSystem e ν α)
    (k : Fin 2) (hβ_eq : e.β ⟨0, by omega⟩ ⟨k.val, by omega⟩ = e.θ ⟨0, by omega⟩) :
    TwoBlockCollapsed e e' ⟨0, by omega⟩ hn0 ν α k :=
  fig1_m3_j0 e e' hm hm' hn0 hn0' (hn1'.trans hn1.symm) (hn2'.trans hn2.symm) hθ hβ1 hβ2 hsys k
    hβ_eq

/-- Figure 1 (``, left diagram step 2): collapsing block `1` ($\beta_{12} =
\theta_2$ for `k = 0`, or $\beta_{22} = \theta_2$ for `k = 1`, Remark line 355) reduces type
`(2, 2, 1)` to `(2, 1, 1)`. -/
theorem fig1_twoTwoOne_to_twoOneOne (e e' : PowerLawExponents) (hm : e.m = 3) (hm' : e'.m = 3)
    (hn0 : e.n ⟨0, by omega⟩ = 2) (hn1 : e.n ⟨1, by omega⟩ = 2) (hn2 : e.n ⟨2, by omega⟩ = 1)
    (hn0' : e'.n ⟨0, by omega⟩ = 2) (hn1' : e'.n ⟨1, by omega⟩ = 1) (hn2' : e'.n ⟨2, by omega⟩ = 1)
    (hθ : ∀ j : Fin e.m, e'.θ ⟨j.val, by omega⟩ = e.θ j)
    (hβ0 : ∀ i : Fin (e'.n ⟨0, by omega⟩),
      e'.β ⟨0, by omega⟩ i = e.β ⟨0, by omega⟩ ⟨i.val, by omega⟩)
    (hβ2 : ∀ i : Fin (e'.n ⟨2, by omega⟩),
      e'.β ⟨2, by omega⟩ i = e.β ⟨2, by omega⟩ ⟨i.val, by omega⟩)
    {ν : ℝ} {α : (j : Fin e.m) → Fin (e.n j) → ℝ} (hsys : PowerLawLinearSystem e ν α)
    (k : Fin 2) (hβ_eq : e.β ⟨1, by omega⟩ ⟨k.val, by omega⟩ = e.θ ⟨1, by omega⟩) :
    TwoBlockCollapsed e e' ⟨1, by omega⟩ hn1 ν α k :=
  fig1_m3_j1 e e' hm hm' hn1 hn1' (hn0'.trans hn0.symm) (hn2'.trans hn2.symm) hθ hβ0 hβ2 hsys k
    hβ_eq

/-- Figure 1 (``, left diagram step 2): collapsing block `2` ($\beta_{13} =
\theta_3$ for `k = 0`, or $\beta_{23} = \theta_3$ for `k = 1`, Remark line 355) reduces type
`(2, 1, 2)` to `(2, 1, 1)`. -/
theorem fig1_twoOneTwo_to_twoOneOne (e e' : PowerLawExponents) (hm : e.m = 3) (hm' : e'.m = 3)
    (hn0 : e.n ⟨0, by omega⟩ = 2) (hn1 : e.n ⟨1, by omega⟩ = 1) (hn2 : e.n ⟨2, by omega⟩ = 2)
    (hn0' : e'.n ⟨0, by omega⟩ = 2) (hn1' : e'.n ⟨1, by omega⟩ = 1) (hn2' : e'.n ⟨2, by omega⟩ = 1)
    (hθ : ∀ j : Fin e.m, e'.θ ⟨j.val, by omega⟩ = e.θ j)
    (hβ0 : ∀ i : Fin (e'.n ⟨0, by omega⟩),
      e'.β ⟨0, by omega⟩ i = e.β ⟨0, by omega⟩ ⟨i.val, by omega⟩)
    (hβ1 : ∀ i : Fin (e'.n ⟨1, by omega⟩),
      e'.β ⟨1, by omega⟩ i = e.β ⟨1, by omega⟩ ⟨i.val, by omega⟩)
    {ν : ℝ} {α : (j : Fin e.m) → Fin (e.n j) → ℝ} (hsys : PowerLawLinearSystem e ν α)
    (k : Fin 2) (hβ_eq : e.β ⟨2, by omega⟩ ⟨k.val, by omega⟩ = e.θ ⟨2, by omega⟩) :
    TwoBlockCollapsed e e' ⟨2, by omega⟩ hn2 ν α k :=
  fig1_m3_j2 e e' hm hm' hn2 hn2' (hn0'.trans hn0.symm) (hn1'.trans hn1.symm) hθ hβ0 hβ1 hsys k
    hβ_eq

/-- Figure 1 (``, left diagram step 2): collapsing block `0` ($\beta_{11} =
\theta_1$ for `k = 0`, or $\beta_{21} = \theta_1$ for `k = 1`, Remark line 355) reduces type
`(2, 1, 2)` to `(1, 1, 2)`. -/
theorem fig1_twoOneTwo_to_oneOneTwo (e e' : PowerLawExponents) (hm : e.m = 3) (hm' : e'.m = 3)
    (hn0 : e.n ⟨0, by omega⟩ = 2) (hn1 : e.n ⟨1, by omega⟩ = 1) (hn2 : e.n ⟨2, by omega⟩ = 2)
    (hn0' : e'.n ⟨0, by omega⟩ = 1) (hn1' : e'.n ⟨1, by omega⟩ = 1) (hn2' : e'.n ⟨2, by omega⟩ = 2)
    (hθ : ∀ j : Fin e.m, e'.θ ⟨j.val, by omega⟩ = e.θ j)
    (hβ1 : ∀ i : Fin (e'.n ⟨1, by omega⟩),
      e'.β ⟨1, by omega⟩ i = e.β ⟨1, by omega⟩ ⟨i.val, by omega⟩)
    (hβ2 : ∀ i : Fin (e'.n ⟨2, by omega⟩),
      e'.β ⟨2, by omega⟩ i = e.β ⟨2, by omega⟩ ⟨i.val, by omega⟩)
    {ν : ℝ} {α : (j : Fin e.m) → Fin (e.n j) → ℝ} (hsys : PowerLawLinearSystem e ν α)
    (k : Fin 2) (hβ_eq : e.β ⟨0, by omega⟩ ⟨k.val, by omega⟩ = e.θ ⟨0, by omega⟩) :
    TwoBlockCollapsed e e' ⟨0, by omega⟩ hn0 ν α k :=
  fig1_m3_j0 e e' hm hm' hn0 hn0' (hn1'.trans hn1.symm) (hn2'.trans hn2.symm) hθ hβ1 hβ2 hsys k
    hβ_eq

/-- Figure 1 (``, left diagram step 2): collapsing block `1` ($\beta_{12} =
\theta_2$ for `k = 0`, or $\beta_{22} = \theta_2$ for `k = 1`, Remark line 355) reduces type
`(1, 2, 2)` to `(1, 1, 2)`. -/
theorem fig1_oneTwoTwo_to_oneOneTwo (e e' : PowerLawExponents) (hm : e.m = 3) (hm' : e'.m = 3)
    (hn0 : e.n ⟨0, by omega⟩ = 1) (hn1 : e.n ⟨1, by omega⟩ = 2) (hn2 : e.n ⟨2, by omega⟩ = 2)
    (hn0' : e'.n ⟨0, by omega⟩ = 1) (hn1' : e'.n ⟨1, by omega⟩ = 1) (hn2' : e'.n ⟨2, by omega⟩ = 2)
    (hθ : ∀ j : Fin e.m, e'.θ ⟨j.val, by omega⟩ = e.θ j)
    (hβ0 : ∀ i : Fin (e'.n ⟨0, by omega⟩),
      e'.β ⟨0, by omega⟩ i = e.β ⟨0, by omega⟩ ⟨i.val, by omega⟩)
    (hβ2 : ∀ i : Fin (e'.n ⟨2, by omega⟩),
      e'.β ⟨2, by omega⟩ i = e.β ⟨2, by omega⟩ ⟨i.val, by omega⟩)
    {ν : ℝ} {α : (j : Fin e.m) → Fin (e.n j) → ℝ} (hsys : PowerLawLinearSystem e ν α)
    (k : Fin 2) (hβ_eq : e.β ⟨1, by omega⟩ ⟨k.val, by omega⟩ = e.θ ⟨1, by omega⟩) :
    TwoBlockCollapsed e e' ⟨1, by omega⟩ hn1 ν α k :=
  fig1_m3_j1 e e' hm hm' hn1 hn1' (hn0'.trans hn0.symm) (hn2'.trans hn2.symm) hθ hβ0 hβ2 hsys k
    hβ_eq

/-- Figure 1 (``, left diagram step 2): collapsing block `2` ($\beta_{13} =
\theta_3$ for `k = 0`, or $\beta_{23} = \theta_3$ for `k = 1`, Remark line 355) reduces type
`(1, 2, 2)` to `(1, 2, 1)`. -/
theorem fig1_oneTwoTwo_to_oneTwoOne (e e' : PowerLawExponents) (hm : e.m = 3) (hm' : e'.m = 3)
    (hn0 : e.n ⟨0, by omega⟩ = 1) (hn1 : e.n ⟨1, by omega⟩ = 2) (hn2 : e.n ⟨2, by omega⟩ = 2)
    (hn0' : e'.n ⟨0, by omega⟩ = 1) (hn1' : e'.n ⟨1, by omega⟩ = 2) (hn2' : e'.n ⟨2, by omega⟩ = 1)
    (hθ : ∀ j : Fin e.m, e'.θ ⟨j.val, by omega⟩ = e.θ j)
    (hβ0 : ∀ i : Fin (e'.n ⟨0, by omega⟩),
      e'.β ⟨0, by omega⟩ i = e.β ⟨0, by omega⟩ ⟨i.val, by omega⟩)
    (hβ1 : ∀ i : Fin (e'.n ⟨1, by omega⟩),
      e'.β ⟨1, by omega⟩ i = e.β ⟨1, by omega⟩ ⟨i.val, by omega⟩)
    {ν : ℝ} {α : (j : Fin e.m) → Fin (e.n j) → ℝ} (hsys : PowerLawLinearSystem e ν α)
    (k : Fin 2) (hβ_eq : e.β ⟨2, by omega⟩ ⟨k.val, by omega⟩ = e.θ ⟨2, by omega⟩) :
    TwoBlockCollapsed e e' ⟨2, by omega⟩ hn2 ν α k :=
  fig1_m3_j2 e e' hm hm' hn2 hn2' (hn0'.trans hn0.symm) (hn1'.trans hn1.symm) hθ hβ0 hβ1 hsys k
    hβ_eq

/-- Figure 1 (``, right diagram step 1): collapsing block `0` ($\beta_{11} =
\theta_1$ for `k = 0`, or $\beta_{21} = \theta_1$ for `k = 1`, Remark line 355) reduces type
`(2, 3)` to `(1, 3)`. -/
theorem fig1_twoThree_to_oneThree (e e' : PowerLawExponents) (hm : e.m = 2) (hm' : e'.m = 2)
    (hn0 : e.n ⟨0, by omega⟩ = 2) (hn1 : e.n ⟨1, by omega⟩ = 3)
    (hn0' : e'.n ⟨0, by omega⟩ = 1) (hn1' : e'.n ⟨1, by omega⟩ = 3)
    (hθ : ∀ j : Fin e.m, e'.θ ⟨j.val, by omega⟩ = e.θ j)
    (hβ1 : ∀ i : Fin (e'.n ⟨1, by omega⟩),
      e'.β ⟨1, by omega⟩ i = e.β ⟨1, by omega⟩ ⟨i.val, by omega⟩)
    {ν : ℝ} {α : (j : Fin e.m) → Fin (e.n j) → ℝ} (hsys : PowerLawLinearSystem e ν α)
    (k : Fin 2) (hβ_eq : e.β ⟨0, by omega⟩ ⟨k.val, by omega⟩ = e.θ ⟨0, by omega⟩) :
    TwoBlockCollapsed e e' ⟨0, by omega⟩ hn0 ν α k :=
  fig1_m2_aux e e' (hm'.trans hm.symm) ⟨0, by omega⟩ ⟨1, by omega⟩
    (fun j hj ↦ Fin.ext (show j.val = 1 by have : j.val ≠ 0 := fun h ↦ hj (Fin.ext h); omega))
    hn0 hn0' (hn1'.trans hn1.symm) hθ hβ1 hsys k hβ_eq

/-- Figure 1 (``, right diagram step 1): collapsing block `1` ($\beta_{12} =
\theta_2$ for `k = 0`, or $\beta_{22} = \theta_2$ for `k = 1`, Remark line 355) reduces type
`(3, 2)` to `(3, 1)`. -/
theorem fig1_threeTwo_to_threeOne (e e' : PowerLawExponents) (hm : e.m = 2) (hm' : e'.m = 2)
    (hn0 : e.n ⟨0, by omega⟩ = 3) (hn1 : e.n ⟨1, by omega⟩ = 2)
    (hn0' : e'.n ⟨0, by omega⟩ = 3) (hn1' : e'.n ⟨1, by omega⟩ = 1)
    (hθ : ∀ j : Fin e.m, e'.θ ⟨j.val, by omega⟩ = e.θ j)
    (hβ0 : ∀ i : Fin (e'.n ⟨0, by omega⟩),
      e'.β ⟨0, by omega⟩ i = e.β ⟨0, by omega⟩ ⟨i.val, by omega⟩)
    {ν : ℝ} {α : (j : Fin e.m) → Fin (e.n j) → ℝ} (hsys : PowerLawLinearSystem e ν α)
    (k : Fin 2) (hβ_eq : e.β ⟨1, by omega⟩ ⟨k.val, by omega⟩ = e.θ ⟨1, by omega⟩) :
    TwoBlockCollapsed e e' ⟨1, by omega⟩ hn1 ν α k :=
  fig1_m2_aux e e' (hm'.trans hm.symm) ⟨1, by omega⟩ ⟨0, by omega⟩
    (fun j hj ↦ Fin.ext (show j.val = 0 by have : j.val ≠ 1 := fun h ↦ hj (Fin.ext h); omega))
    hn1 hn1' (hn0'.trans hn0.symm) hθ hβ0 hsys k hβ_eq

private lemma two_block_barotropic_limit_aux (e : PowerLawExponents) (hm : e.m = 2)
    (j0 j1 : Fin e.m) (hj_ne : j0 ≠ j1) (hn0 : e.n j0 = 1) (hn1 : e.n j1 = 3)
    {α : (j : Fin e.m) → Fin (e.n j) → ℝ} (hsys : PowerLawLinearSystem e (1 / 2) α)
    (hS0 : (∑ i : Fin (e.n j0), α j0 i) = (e.θ j0 * (e.θ j0 - e.θ j1))⁻¹)
    (hS1 : (∑ i : Fin (e.n j1), α j1 i) = (e.θ j1 * (e.θ j1 - e.θ j0))⁻¹)
    (k : Fin (e.n j1)) (hk : e.β j1 k = e.θ j1) :
    α j0 ⟨0, e.hn_pos j0⟩ = (e.θ j0 * (e.θ j0 - e.θ j1))⁻¹ ∧
      α j1 k = (e.θ j1 * (e.θ j1 - e.θ j0))⁻¹ ∧
      ∀ i : Fin (e.n j1), i ≠ k → α j1 i = 0 := by
  let i00 : Fin (e.n j0) := ⟨0, e.hn_pos j0⟩
  have hfin_pair : (Finset.univ : Finset (Fin e.m)) = {j0, j1} := by
    ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_contra hnot
    push Not at hnot
    have hsub : ({j0, j1, j} : Finset (Fin e.m)).card ≤ 2 := by
      simpa [hm] using Finset.card_le_univ ({j0, j1, j} : Finset (Fin e.m))
    have hcard3 : ({j0, j1, j} : Finset (Fin e.m)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hj_ne, hnot.1.symm]),
        Finset.card_pair hnot.2.symm]
    omega
  have hfin0 : (Finset.univ : Finset (Fin (e.n j0))) = {i00} := by
    ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (by have := lt_of_lt_of_eq i.isLt hn0; omega)
  have hS0' : α j0 i00 = (e.θ j0 * (e.θ j0 - e.θ j1))⁻¹ := by
    simpa [hfin0] using hS0
  have hdiff_sum : ∑ i ∈ Finset.univ.erase k, α j1 i * (e.β j1 i - e.θ j1) = 0 := by
    have hiso := hsys.iso_block j1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), hk, sub_self, mul_zero,
      zero_add] at hiso
    have : ∀ i, α j1 i * (e.β j1 i - e.θ j1) = -(α j1 i * (e.θ j1 - e.β j1 i)) := fun i ↦ by ring
    simp_rw [this, Finset.sum_neg_distrib, hiso, neg_zero]
  have hquad_sum : ∑ i ∈ Finset.univ.erase k, α j1 i * (e.β j1 i - e.θ j1) ^ 2 = 0 := by
    have hb := hsys.sum_beta_sq
    have hsum2 : ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i * e.β j i ^ 2 =
        α j0 i00 * e.θ j0 ^ 2 + ∑ i : Fin (e.n j1), α j1 i * e.β j1 i ^ 2 := by
      rw [hfin_pair, Finset.sum_pair hj_ne, hfin0, Finset.sum_singleton,
        e.beta_eq_theta_of_n_eq_one hn0]
    have hst := hsys.sum_theta_sq
    have hst' : α j0 i00 * e.θ j0 ^ 2 +
        (∑ i : Fin (e.n j1), α j1 i) * e.θ j1 ^ 2 = 1 := by
      rw [hfin_pair, Finset.sum_pair hj_ne, hfin0, Finset.sum_singleton, ← Finset.sum_mul] at hst
      exact hst
    have hν : (3 * (1 - (1 / 2 : ℝ)) / (1 + 1 / 2)) = 1 := by norm_num
    rw [hsum2, hν] at hb
    have hdiff_sq : ∑ i : Fin (e.n j1), α j1 i * (e.β j1 i - e.θ j1) ^ 2 = 0 := by
      have hid : ∀ i : Fin (e.n j1),
          α j1 i * (e.β j1 i - e.θ j1) ^ 2 =
            α j1 i * e.β j1 i ^ 2 - α j1 i * e.θ j1 ^ 2 +
              2 * e.θ j1 * (α j1 i * (e.θ j1 - e.β j1 i)) := fun i ↦ by ring
      simp_rw [hid, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hsys.iso_block j1, mul_zero, add_zero, ← Finset.sum_mul]
      linarith
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), hk, sub_self,
      zero_pow (by norm_num), mul_zero, zero_add] at hdiff_sq
    exact hdiff_sq
  have hvanish : ∀ i : Fin (e.n j1), i ≠ k → α j1 i = 0 := by
    let s := Finset.univ.erase k
    have hcard : s.card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin, hn1]
    obtain ⟨a, b, hab, hs_eq⟩ := Finset.card_eq_two.mp hcard
    change ∑ i ∈ s, α j1 i * (e.β j1 i - e.θ j1) = 0 at hdiff_sum
    change ∑ i ∈ s, α j1 i * (e.β j1 i - e.θ j1) ^ 2 = 0 at hquad_sum
    rw [hs_eq, Finset.sum_pair hab] at hdiff_sum hquad_sum
    have ha_ne : a ≠ k := (Finset.mem_erase.mp (hs_eq ▸ Finset.mem_insert_self a {b})).1
    have hb_ne : b ≠ k := (Finset.mem_erase.mp (hs_eq ▸ Finset.mem_insert_of_mem
      (Finset.mem_singleton_self b))).1
    have hda : e.β j1 a - e.θ j1 ≠ 0 := by
      rw [← hk]; exact sub_ne_zero.mpr ((e.hβ_mono j1).injective.ne ha_ne)
    have hdb : e.β j1 b - e.θ j1 ≠ 0 := by
      rw [← hk]; exact sub_ne_zero.mpr ((e.hβ_mono j1).injective.ne hb_ne)
    have hdab : e.β j1 a - e.β j1 b ≠ 0 := sub_ne_zero.mpr ((e.hβ_mono j1).injective.ne hab)
    have ha0 : α j1 a = 0 := by
      have hmul : α j1 a * (e.β j1 a - e.θ j1) * (e.β j1 a - e.β j1 b) = 0 := by
        linear_combination hquad_sum - (e.β j1 b - e.θ j1) * hdiff_sum
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdab)).resolve_right hda
    have hb0 : α j1 b = 0 := by
      rw [ha0, zero_mul, zero_add] at hdiff_sum
      exact (mul_eq_zero.mp hdiff_sum).resolve_right hdb
    intro i hik
    have hi_mem : i ∈ s := Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩
    rw [hs_eq] at hi_mem
    rcases Finset.mem_insert.mp hi_mem with rfl | hbmem
    · exact ha0
    · rw [Finset.mem_singleton.mp hbmem]; exact hb0
  have hSk : α j1 k = (e.θ j1 * (e.θ j1 - e.θ j0))⁻¹ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)] at hS1
    have hrest : ∑ i ∈ Finset.univ.erase k, α j1 i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ hvanish i (Finset.mem_erase.mp hi).1
    rw [hrest, add_zero] at hS1
    exact hS1
  exact ⟨hS0', hSk, hvanish⟩

/-- Sharp repair of Figure 1's `(1, 3) → (1, 1)` arrow at $\nu = 1/2$ (``, lines
349–353): requiring the extra condition $\exists k, \beta_{k2} = \theta_2$ in the $3$-block forces
the other two coefficients to vanish so the solution collapses to the `(1, 1)` barotropic fluid.
Without $\exists k, \beta_{k2} = \theta_2$, the unconditioned arrow fails
(`oneThree_at_half_not_barotropic_counterexample`). -/
theorem oneThree_limit_barotropic_at_half (e : PowerLawExponents) (hm : e.m = 2)
    (hn0 : e.n ⟨0, by omega⟩ = 1) (hn1 : e.n ⟨1, by omega⟩ = 3)
    {α : (j : Fin e.m) → Fin (e.n j) → ℝ} (hsys : PowerLawLinearSystem e (1 / 2) α)
    (k : Fin (e.n ⟨1, by omega⟩)) (hk : e.β ⟨1, by omega⟩ k = e.θ ⟨1, by omega⟩) :
    let j0 : Fin e.m := ⟨0, by omega⟩
    let j1 : Fin e.m := ⟨1, by omega⟩
    α j0 ⟨0, e.hn_pos j0⟩ = (e.θ j0 * (e.θ j0 - e.θ j1))⁻¹ ∧
      α j1 k = (e.θ j1 * (e.θ j1 - e.θ j0))⁻¹ ∧
      ∀ i : Fin (e.n j1), i ≠ k → α j1 i = 0 := by
  obtain ⟨_, _, hS0, hS1⟩ := two_block_blockSums_unique e hm hsys
  exact two_block_barotropic_limit_aux e hm ⟨0, by omega⟩ ⟨1, by omega⟩
    (by simp [Fin.ext_iff]) hn0 hn1 hsys hS0 hS1 k hk

/-- Sharp repair of Figure 1's `(3, 1) → (1, 1)` arrow at $\nu = 1/2$ (``, lines
349–353): symmetric counterpart of `oneThree_limit_barotropic_at_half`, requiring $\exists k,
\beta_{k1} = \theta_1$ in the $3$-block. -/
theorem threeOne_limit_barotropic_at_half (e : PowerLawExponents) (hm : e.m = 2)
    (hn0 : e.n ⟨0, by omega⟩ = 3) (hn1 : e.n ⟨1, by omega⟩ = 1)
    {α : (j : Fin e.m) → Fin (e.n j) → ℝ} (hsys : PowerLawLinearSystem e (1 / 2) α)
    (k : Fin (e.n ⟨0, by omega⟩)) (hk : e.β ⟨0, by omega⟩ k = e.θ ⟨0, by omega⟩) :
    let j0 : Fin e.m := ⟨0, by omega⟩
    let j1 : Fin e.m := ⟨1, by omega⟩
    α j0 k = (e.θ j0 * (e.θ j0 - e.θ j1))⁻¹ ∧
      α j1 ⟨0, e.hn_pos j1⟩ = (e.θ j1 * (e.θ j1 - e.θ j0))⁻¹ ∧
      ∀ i : Fin (e.n j0), i ≠ k → α j0 i = 0 := by
  obtain ⟨_, _, hS0, hS1⟩ := two_block_blockSums_unique e hm hsys
  obtain ⟨ha1, ha0, hvan⟩ := two_block_barotropic_limit_aux e hm ⟨1, by omega⟩ ⟨0, by omega⟩
    (by simp [Fin.ext_iff]) hn1 hn0 hsys hS1 hS0 k hk
  exact ⟨ha0, ha1, hvan⟩

private lemma isLameType_of_witness (e : PowerLawExponents) (V : Set ℝ)
    (hV : IsIntervalInPoissonRange V)
    (α : ℝ → (j : Fin e.m) → Fin (e.n j) → ℝ)
    (hsol : ∀ ν ∈ V, (∀ j i, α ν j i ≠ 0) ∧ PowerLawLinearSystem e ν (α ν) ∧
      (∀ α', PowerLawLinearSystem e ν α' → α' = α ν)) :
    IsLameType e := by
  rw [isLameType_def]
  exact ⟨isAdmissiblePowerLaw_iff.mpr ⟨V, hV, fun ν hν ↦ ⟨α ν, (hsol ν hν).1, (hsol ν hν).2.1⟩⟩,
    V, hV, fun ν hν ↦ ⟨α ν, ⟨(hsol ν hν).1, (hsol ν hν).2.1⟩,
      fun α' hα' ↦ (hsol ν hν).2.2 α' hα'.2⟩⟩

private abbrev counterexampleExp13 : PowerLawExponents where
  m := 2
  hm := le_rfl
  n := fun | 0 => 1 | 1 => 3
  hn_pos j := by fin_cases j <;> decide
  θ := ![-1, 1]
  hθ_mono a b hab := by fin_cases a <;> fin_cases b <;> simp_all
  β j := match j with | 0 => ![-1] | 1 => ![-2, 0, 2]
  hβ_mono j a b hab := by fin_cases j <;> fin_cases a <;> fin_cases b <;> simp_all
  h_singleton j hj := by
    fin_cases j
    · exact ⟨by norm_num, by simp⟩
    · simp at hj
  h_nontriv_β := ⟨1, 0, by simp, by simp⟩
  h_gt_one := ⟨1, by decide⟩

private noncomputable def counterexampleAlpha13 (ν : ℝ) :
    (j : Fin counterexampleExp13.m) → Fin (counterexampleExp13.n j) → ℝ
  | 0 => ![1 / 2]
  | 1 => ![(3 - 9 * ν) / (16 * (1 + ν)), (11 * ν - 1) / (8 * (1 + ν)),
      (7 - 5 * ν) / (16 * (1 + ν))]

/-- Counterexample to the unconditioned Figure 1 (``, lines 349–353) arrow
`(1, 3) → (1, 1)` at $\nu = 1/2$: taking $\theta = (-1, 1)$, $\beta_{\cdot 1} = (-1)$, and
$\beta_{\cdot 2} = (-2, 0, 2)$ yields a genuine Lamé-type `(1, 3)` model whose unique solution of
`(2.1a)`–`(2.1b)` at $\nu = 1/2$ has all four coefficients nonzero ($1/2, -1/16, 3/8, 3/16$), so
it does not collapse to a `(1, 1)` barotropic fluid. -/
theorem oneThree_at_half_not_barotropic_counterexample :
    ∃ e : PowerLawExponents, List.ofFn e.n = [1, 3] ∧ IsLameType e ∧
      ∃! α, PowerLawLinearSystem e (1 / 2) α ∧ (∀ j i, α j i ≠ 0) := by
  let V : Set ℝ := Set.Ioc (1 / 3 : ℝ) (1 / 2)
  have hV : IsIntervalInPoissonRange V :=
    isIntervalInPoissonRange_Ioc (by norm_num) (by norm_num) le_rfl
  have hsol : ∀ ν ∈ V, (∀ j i, counterexampleAlpha13 ν j i ≠ 0) ∧
      PowerLawLinearSystem counterexampleExp13 ν (counterexampleAlpha13 ν) ∧
      ∀ α', PowerLawLinearSystem counterexampleExp13 ν α' → α' = counterexampleAlpha13 ν := by
    rintro ν ⟨hν3, hν2⟩
    have h1ν : 1 + ν ≠ 0 := by linarith
    refine ⟨fun j i ↦ ?_, ⟨?_, ?_, ?_, ?_⟩, fun α' hα' ↦ ?_⟩
    · fin_cases j <;> fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, counterexampleAlpha13,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        exact div_ne_zero (by linarith) (by linarith)
    · simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_one, Fin.isValue,
        counterexampleAlpha13, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [h1ν]; ring
    · simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_one, Fin.isValue,
        counterexampleAlpha13, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [h1ν]; ring
    · simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_one, Fin.isValue,
        counterexampleAlpha13, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [h1ν]; ring
    · intro j; fin_cases j
      · simp [counterexampleAlpha13]
      · simp only [Fin.mk_one, Fin.sum_univ_three, Fin.isValue, counterexampleAlpha13,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp [h1ν]; ring
    · have h1 := hα'.sum_theta; have h2 := hα'.sum_theta_sq
      have h3 := hα'.sum_beta_sq; have h4 := hα'.iso_block 1
      simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3 h4
      have ha00 : α' 0 0 = 1 / 2 := by linarith
      have ha11 : α' 1 1 = 5 / 8 - (3 * (1 - ν) / (1 + ν)) / 4 := by linarith
      have ha10 : α' 1 0 = (1 / 2 - 2 * α' 1 1) / 4 := by linarith
      have ha12 : α' 1 2 = 1 / 2 - α' 1 1 - α' 1 0 := by linarith
      ext j i; fin_cases j <;> fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, counterexampleAlpha13,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · exact ha00
      · rw [ha10, ha11]; field_simp [h1ν]; ring
      · rw [ha11]; field_simp [h1ν]; ring
      · rw [ha12, ha10, ha11]; field_simp [h1ν]; ring
  have hhalf : (1 / 2 : ℝ) ∈ V := ⟨by norm_num, le_rfl⟩
  obtain ⟨hnz, hsys_half, huniq⟩ := hsol (1 / 2) hhalf
  exact ⟨counterexampleExp13, by simp [counterexampleExp13, List.ofFn_succ],
    isLameType_of_witness counterexampleExp13 V hV counterexampleAlpha13 hsol,
    ⟨counterexampleAlpha13 (1 / 2), ⟨hsys_half, hnz⟩, fun α' hα' ↦ huniq α' hα'.1⟩⟩

/-! ### 3. Non-Vacuity: Realizability of Every Lamé Type -/


private abbrev lameExp13 : PowerLawExponents where
  m := 2
  hm := le_rfl
  n := fun | 0 => 1 | 1 => 3
  hn_pos j := by fin_cases j <;> decide
  θ := ![-1, 1]
  hθ_mono a b hab := by fin_cases a <;> fin_cases b <;> simp_all
  β j := match j with | 0 => ![-1] | 1 => ![-1, 0, 1]
  hβ_mono j a b hab := by fin_cases j <;> fin_cases a <;> fin_cases b <;> simp_all
  h_singleton j hj := by
    fin_cases j
    · exact ⟨by norm_num, by simp⟩
    · simp at hj
  h_nontriv_β := ⟨1, 2, by simp, by simp; norm_num⟩
  h_gt_one := ⟨1, by decide⟩

private noncomputable def lameAlpha13 (ν : ℝ) : (j : Fin lameExp13.m) → Fin (lameExp13.n j) → ℝ
  | 0 => ![1 / 2]
  | 1 => ![(1 - 2 * ν) / (1 + ν), (4 * ν - 2) / (1 + ν), 3 * (1 - ν) / (2 * (1 + ν))]

/-- Realizability of Lamé type `(1, 3)`. -/
theorem exists_isLameType_oneThree :
    ∃ e : PowerLawExponents, IsLameType e ∧ List.ofFn e.n = [1, 3] := by
  let V : Set ℝ := Set.Ioo (0 : ℝ) (1 / 2)
  have hV : IsIntervalInPoissonRange V :=
    isIntervalInPoissonRange_Ioo (by norm_num) (by norm_num) le_rfl
  refine ⟨lameExp13, isLameType_of_witness lameExp13 V hV lameAlpha13 fun ν ⟨hν0, hν2⟩ ↦ ?_,
    by simp [lameExp13, List.ofFn_succ]⟩
  have h1ν : 1 + ν ≠ 0 := by linarith
  refine ⟨fun j i ↦ ?_, ⟨?_, ?_, ?_, ?_⟩, fun α' hα' ↦ ?_⟩
  · fin_cases j <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, lameAlpha13,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      exact div_ne_zero (by linarith) (by linarith)
  · simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_one, Fin.isValue, lameAlpha13,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; field_simp [h1ν]; ring
  · simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_one, Fin.isValue, lameAlpha13,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; field_simp [h1ν]; ring
  · simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_one, Fin.isValue, lameAlpha13,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; field_simp [h1ν]; ring
  · intro j; fin_cases j
    · simp [lameAlpha13]
    · simp only [Fin.mk_one, Fin.sum_univ_three, Fin.isValue, lameAlpha13, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; field_simp [h1ν]; ring
  · have h1 := hα'.sum_theta; have h2 := hα'.sum_theta_sq
    have h3 := hα'.sum_beta_sq; have h4 := hα'.iso_block 1
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3 h4
    have ha00 : α' 0 0 = 1 / 2 := by linarith
    have ha11 : α' 1 1 = 1 - 3 * (1 - ν) / (1 + ν) := by linarith
    have ha10 : α' 1 0 = (3 * (1 - ν) / (1 + ν) - 1) / 2 := by linarith
    have ha12 : α' 1 2 = (3 * (1 - ν) / (1 + ν)) / 2 := by linarith
    ext j i; fin_cases j <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, lameAlpha13,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · exact ha00
    · rw [ha10]; field_simp [h1ν]; ring
    · rw [ha11]; field_simp [h1ν]; ring
    · rw [ha12]; field_simp [h1ν]

private abbrev lameExp23 : PowerLawExponents where
  m := 2
  hm := le_rfl
  n := fun | 0 => 2 | 1 => 3
  hn_pos j := by fin_cases j <;> decide
  θ := ![1, 2]
  hθ_mono a b hab := by fin_cases a <;> fin_cases b <;> simp_all
  β j := match j with | 0 => ![0, 2] | 1 => ![0, 1, 3]
  hβ_mono j a b hab := by fin_cases j <;> fin_cases a <;> fin_cases b <;> simp_all
  h_singleton j hj := by fin_cases j <;> simp at hj
  h_nontriv_β := ⟨0, 1, by simp, by simp; norm_num⟩
  h_gt_one := ⟨0, by decide⟩

private noncomputable def lameAlpha23 (ν : ℝ) : (j : Fin lameExp23.m) → Fin (lameExp23.n j) → ℝ
  | 0 => ![-1 / 2, -1 / 2]
  | 1 => ![(5 - 7 * ν) / (6 * (1 + ν)), (2 * ν - 1) / (1 + ν), (2 - ν) / (3 * (1 + ν))]

/-- Realizability of Lamé type `(2, 3)`. -/
theorem exists_isLameType_twoThree :
    ∃ e : PowerLawExponents, IsLameType e ∧ List.ofFn e.n = [2, 3] := by
  let V : Set ℝ := Set.Ioo (0 : ℝ) (1 / 4)
  have hV : IsIntervalInPoissonRange V :=
    isIntervalInPoissonRange_Ioo (by norm_num) (by norm_num) (by norm_num)
  refine ⟨lameExp23, isLameType_of_witness lameExp23 V hV lameAlpha23 fun ν ⟨hν0, hν4⟩ ↦ ?_,
    by simp [lameExp23, List.ofFn_succ]⟩
  have h1ν : 1 + ν ≠ 0 := by linarith
  refine ⟨fun j i ↦ ?_, ⟨?_, ?_, ?_, ?_⟩, fun α' hα' ↦ ?_⟩
  · fin_cases j <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, lameAlpha23,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      exact div_ne_zero (by linarith) (by linarith)
  · simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, lameAlpha23,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; field_simp [h1ν]; ring
  · simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, lameAlpha23,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; field_simp [h1ν]; ring
  · simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, lameAlpha23,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; field_simp [h1ν]; ring
  · intro j; fin_cases j
    · simp only [Fin.zero_eta, Fin.sum_univ_two, Fin.isValue, lameAlpha23, Matrix.cons_val_zero,
        Matrix.cons_val_one]; ring
    · simp only [Fin.mk_one, Fin.sum_univ_three, Fin.isValue, lameAlpha23, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; field_simp [h1ν]; ring
  · have h1 := hα'.sum_theta; have h2 := hα'.sum_theta_sq; have h3 := hα'.sum_beta_sq
    have h4 := hα'.iso_block 0; have h5 := hα'.iso_block 1
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3 h4 h5
    have ha00 : α' 0 0 = -1 / 2 := by linarith
    have ha01 : α' 0 1 = -1 / 2 := by linarith
    have ha10 : α' 1 0 = (3 * (1 - ν) / (1 + ν) - 1 / 2) / 3 := by linarith
    have ha11 : α' 1 1 = 1 / 4 - 3 * α' 1 0 / 2 := by linarith
    have ha12 : α' 1 2 = 1 / 4 + α' 1 0 / 2 := by linarith
    ext j i; fin_cases j <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, lameAlpha23,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · exact ha00
    · exact ha01
    · rw [ha10]; field_simp [h1ν]; ring
    · rw [ha11, ha10]; field_simp [h1ν]; ring
    · rw [ha12, ha10]; field_simp [h1ν]; ring

private abbrev lameExp112 : PowerLawExponents where
  m := 3
  hm := by decide
  n := fun | 0 => 1 | 1 => 1 | 2 => 2
  hn_pos j := by fin_cases j <;> decide
  θ := ![-1, 1, 2]
  hθ_mono a b hab := by fin_cases a <;> fin_cases b <;> simp_all; norm_num
  β j := match j with | 0 => ![-1] | 1 => ![1] | 2 => ![0, 3]
  hβ_mono j a b hab := by fin_cases j <;> fin_cases a <;> fin_cases b <;> simp_all
  h_singleton j hj := by
    fin_cases j
    · exact ⟨by norm_num, by simp⟩
    · exact ⟨by norm_num, by simp⟩
    · simp at hj
  h_nontriv_β := ⟨2, 1, by simp, by simp; norm_num⟩
  h_gt_one := ⟨2, by decide⟩

private noncomputable def lameAlpha112 (ν : ℝ) :
    (j : Fin lameExp112.m) → Fin (lameExp112.n j) → ℝ
  | 0 => ![(5 * ν - 1) / (2 * (1 + ν))]
  | 1 => ![(13 * ν - 5) / (2 * (1 + ν))]
  | 2 => ![(1 - 2 * ν) / (3 * (1 + ν)), 2 * (1 - 2 * ν) / (3 * (1 + ν))]

private lemma sum_fin_three {β : Type*} [AddCommMonoid β] {m : ℕ} (hm : m = 3)
    (f : Fin m → β) :
    ∑ j : Fin m, f j = f ⟨0, hm ▸ by decide⟩ + f ⟨1, hm ▸ by decide⟩ + f ⟨2, hm ▸ by decide⟩ := by
  rw [← Equiv.sum_comp (finCongr hm).symm, Fin.sum_univ_three]
  change f ⟨0, _⟩ + f ⟨1, _⟩ + f ⟨2, _⟩ = _
  rfl

private lemma threeBlock_sums_eq (e : PowerLawExponents) (hm : e.m = 3) (ν : ℝ)
    {α : (j : Fin e.m) → Fin (e.n j) → ℝ}
    (h1 : ∑ i, α ⟨0, hm ▸ by decide⟩ i * e.θ ⟨0, hm ▸ by decide⟩ +
      ∑ i, α ⟨1, hm ▸ by decide⟩ i * e.θ ⟨1, hm ▸ by decide⟩ +
      ∑ i, α ⟨2, hm ▸ by decide⟩ i * e.θ ⟨2, hm ▸ by decide⟩ = 0)
    (h2 : ∑ i, α ⟨0, hm ▸ by decide⟩ i * e.θ ⟨0, hm ▸ by decide⟩ ^ 2 +
      ∑ i, α ⟨1, hm ▸ by decide⟩ i * e.θ ⟨1, hm ▸ by decide⟩ ^ 2 +
      ∑ i, α ⟨2, hm ▸ by decide⟩ i * e.θ ⟨2, hm ▸ by decide⟩ ^ 2 = 1)
    (h3 : ∑ i, α ⟨0, hm ▸ by decide⟩ i * e.β ⟨0, hm ▸ by decide⟩ i ^ 2 +
      ∑ i, α ⟨1, hm ▸ by decide⟩ i * e.β ⟨1, hm ▸ by decide⟩ i ^ 2 +
      ∑ i, α ⟨2, hm ▸ by decide⟩ i * e.β ⟨2, hm ▸ by decide⟩ i ^ 2 =
      3 * (1 - ν) / (1 + ν))
    (h4 : ∀ j, ∑ i, α j i * (e.θ j - e.β j i) = 0) :
    PowerLawLinearSystem e ν α where
  sum_theta := by rw [sum_fin_three hm]; exact h1
  sum_theta_sq := by rw [sum_fin_three hm]; exact h2
  sum_beta_sq := by rw [sum_fin_three hm]; exact h3
  iso_block := h4

/-- Realizability of Lamé type `(1, 1, 2)`. -/
theorem exists_isLameType_oneOneTwo :
    ∃ e : PowerLawExponents, IsLameType e ∧ List.ofFn e.n = [1, 1, 2] := by
  let V : Set ℝ := Set.Ioo (1 / 4 : ℝ) (1 / 3)
  have hV : IsIntervalInPoissonRange V :=
    isIntervalInPoissonRange_Ioo (by norm_num) (by norm_num) (by norm_num)
  refine ⟨lameExp112, isLameType_of_witness lameExp112 V hV lameAlpha112 fun ν ⟨hν0, hν3⟩ ↦ ?_,
    by simp [lameExp112, List.ofFn_succ]⟩
  have h1ν : 1 + ν ≠ 0 := by linarith
  refine ⟨fun j i ↦ ?_, threeBlock_sums_eq lameExp112 rfl ν ?_ ?_ ?_ ?_, fun α' hα' ↦ ?_⟩
  · fin_cases j <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, lameAlpha112,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      exact div_ne_zero (by linarith) (by linarith)
  · simp [lameAlpha112, Fin.sum_univ_two]; field_simp [h1ν]; ring
  · simp [lameAlpha112, Fin.sum_univ_two]; field_simp [h1ν]; ring
  · simp [lameAlpha112, Fin.sum_univ_two]; field_simp [h1ν]; ring
  · intro j; fin_cases j
    · simp [lameAlpha112]
    · simp [lameAlpha112]
    · simp [lameAlpha112, Fin.sum_univ_two]; field_simp [h1ν]; ring
  · have h1 := hα'.sum_theta; have h2 := hα'.sum_theta_sq
    have h3 := hα'.sum_beta_sq; have h4 := hα'.iso_block 2
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3 h4
    have ha20 : α' 2 0 = (3 * (1 - ν) / (1 + ν) - 1) / 6 := by linarith
    have ha21 : α' 2 1 = 2 * α' 2 0 := by linarith
    have ha00 : α' 0 0 = (1 - 6 * α' 2 0) / 2 := by linarith
    have ha10 : α' 1 0 = (1 - 18 * α' 2 0) / 2 := by linarith
    ext j i; fin_cases j <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, lameAlpha112,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    · rw [ha00, ha20]; field_simp [h1ν]; ring
    · rw [ha10, ha20]; field_simp [h1ν]; ring
    · rw [ha20]; field_simp [h1ν]; ring
    · rw [ha21, ha20]; field_simp [h1ν]; ring

private abbrev lameExp122 : PowerLawExponents where
  m := 3
  hm := by decide
  n := fun | 0 => 1 | 1 => 2 | 2 => 2
  hn_pos j := by fin_cases j <;> decide
  θ := ![-1, 1, 2]
  hθ_mono a b hab := by fin_cases a <;> fin_cases b <;> simp_all; norm_num
  β j := match j with | 0 => ![-1] | 1 => ![0, 2] | 2 => ![0, 3]
  hβ_mono j a b hab := by fin_cases j <;> fin_cases a <;> fin_cases b <;> simp_all
  h_singleton j hj := by
    fin_cases j
    · exact ⟨by norm_num, by simp⟩
    · simp at hj
    · simp at hj
  h_nontriv_β := ⟨1, 1, by simp, by simp; norm_num⟩
  h_gt_one := ⟨1, by decide⟩

private noncomputable def lameAlpha122 (ν : ℝ) :
    (j : Fin lameExp122.m) → Fin (lameExp122.n j) → ℝ
  | 0 => ![(2 - 4 * ν) / (1 + ν)]
  | 1 => ![(5 - 13 * ν) / (2 * (1 + ν)), (5 - 13 * ν) / (2 * (1 + ν))]
  | 2 => ![(3 * ν - 1) / (2 * (1 + ν)), (3 * ν - 1) / (1 + ν)]

/-- Realizability of Lamé type `(1, 2, 2)`. -/
theorem exists_isLameType_oneTwoTwo :
    ∃ e : PowerLawExponents, IsLameType e ∧ List.ofFn e.n = [1, 2, 2] := by
  let V : Set ℝ := Set.Ioo (0 : ℝ) (1 / 4)
  have hV : IsIntervalInPoissonRange V :=
    isIntervalInPoissonRange_Ioo (by norm_num) (by norm_num) (by norm_num)
  refine ⟨lameExp122, isLameType_of_witness lameExp122 V hV lameAlpha122 fun ν ⟨hν0, hν4⟩ ↦ ?_,
    by simp [lameExp122, List.ofFn_succ]⟩
  have h1ν : 1 + ν ≠ 0 := by linarith
  refine ⟨fun j i ↦ ?_, threeBlock_sums_eq lameExp122 rfl ν ?_ ?_ ?_ ?_, fun α' hα' ↦ ?_⟩
  · fin_cases j <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, lameAlpha122,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      exact div_ne_zero (by linarith) (by linarith)
  · simp [lameAlpha122, Fin.sum_univ_two]; field_simp [h1ν]; ring
  · simp [lameAlpha122, Fin.sum_univ_two]; field_simp [h1ν]; ring
  · simp [lameAlpha122, Fin.sum_univ_two]; field_simp [h1ν]; ring
  · intro j; fin_cases j
    · simp [lameAlpha122]
    · simp [lameAlpha122, Fin.sum_univ_two]; ring
    · simp [lameAlpha122, Fin.sum_univ_two]; field_simp [h1ν]; ring
  · have h1 := hα'.sum_theta; have h2 := hα'.sum_theta_sq; have h3 := hα'.sum_beta_sq
    have h4 := hα'.iso_block 1; have h5 := hα'.iso_block 2
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3 h4 h5
    have ha00 : α' 0 0 = 3 * (1 - ν) / (1 + ν) - 1 := by linarith
    have ha20 : α' 2 0 = (1 - 2 * α' 0 0) / 6 := by linarith
    have ha21 : α' 2 1 = 2 * α' 2 0 := by linarith
    have ha10 : α' 1 0 = (α' 0 0 - 6 * α' 2 0) / 2 := by linarith
    have ha11 : α' 1 1 = α' 1 0 := by linarith
    ext j i; fin_cases j <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, lameAlpha122,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    · rw [ha00]; field_simp [h1ν]; ring
    · rw [ha10, ha20, ha00]; field_simp [h1ν]; ring
    · rw [ha11, ha10, ha20, ha00]; field_simp [h1ν]; ring
    · rw [ha20, ha00]; field_simp [h1ν]; ring
    · rw [ha21, ha20, ha00]; field_simp [h1ν]; ring

private abbrev lameExp222 : PowerLawExponents where
  m := 3
  hm := by decide
  n := fun _ ↦ 2
  hn_pos _ := by decide
  θ := ![-1, 1, 2]
  hθ_mono a b hab := by fin_cases a <;> fin_cases b <;> simp_all; norm_num
  β j := match j with | 0 => ![-2, 0] | 1 => ![0, 2] | 2 => ![0, 3]
  hβ_mono j a b hab := by fin_cases j <;> fin_cases a <;> fin_cases b <;> simp_all
  h_singleton _ hj := by omega
  h_nontriv_β := ⟨0, 0, by simp, by simp⟩
  h_gt_one := ⟨0, by decide⟩

private noncomputable def lameAlpha222 (ν : ℝ) :
    (j : Fin lameExp222.m) → Fin (lameExp222.n j) → ℝ
  | 0 => ![(1 - 2 * ν) / (2 * (1 + ν)), (1 - 2 * ν) / (2 * (1 + ν))]
  | 1 => ![(2 - 7 * ν) / (2 * (1 + ν)), (2 - 7 * ν) / (2 * (1 + ν))]
  | 2 => ![(5 * ν - 1) / (6 * (1 + ν)), (5 * ν - 1) / (3 * (1 + ν))]

/-- Realizability of Lamé type `(2, 2, 2)`. -/
theorem exists_isLameType_twoTwoTwo :
    ∃ e : PowerLawExponents, IsLameType e ∧ List.ofFn e.n = [2, 2, 2] := by
  let V : Set ℝ := Set.Ioo (-1 / 2 : ℝ) 0
  have hV : IsIntervalInPoissonRange V :=
    isIntervalInPoissonRange_Ioo (by norm_num) (by norm_num) (by norm_num)
  refine ⟨lameExp222, isLameType_of_witness lameExp222 V hV lameAlpha222 fun ν ⟨hν0, hν1⟩ ↦ ?_,
    by simp [lameExp222, List.ofFn_succ]⟩
  have h1ν : 1 + ν ≠ 0 := by linarith
  refine ⟨fun j i ↦ ?_, threeBlock_sums_eq lameExp222 rfl ν ?_ ?_ ?_ ?_, fun α' hα' ↦ ?_⟩
  · fin_cases j <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, lameAlpha222,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      exact div_ne_zero (by linarith) (by linarith)
  · simp [lameAlpha222, Fin.sum_univ_two]; field_simp [h1ν]; ring
  · simp [lameAlpha222, Fin.sum_univ_two]; field_simp [h1ν]; ring
  · simp [lameAlpha222, Fin.sum_univ_two]; field_simp [h1ν]; ring
  · intro j; fin_cases j
    · simp [lameAlpha222, Fin.sum_univ_two]; ring
    · simp [lameAlpha222, Fin.sum_univ_two]; ring
    · simp [lameAlpha222, Fin.sum_univ_two]; field_simp [h1ν]; ring
  · have h1 := hα'.sum_theta; have h2 := hα'.sum_theta_sq; have h3 := hα'.sum_beta_sq
    have h4 := hα'.iso_block 0; have h5 := hα'.iso_block 1; have h6 := hα'.iso_block 2
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3 h4 h5 h6
    have ha20 : α' 2 0 = (2 - 3 * (1 - ν) / (1 + ν)) / 6 := by linarith
    have ha21 : α' 2 1 = 2 * α' 2 0 := by linarith
    have ha10 : α' 1 0 = (1 - 18 * α' 2 0) / 4 := by linarith
    have ha11 : α' 1 1 = α' 1 0 := by linarith
    have ha00 : α' 0 0 = α' 1 0 + 3 * α' 2 0 := by linarith
    have ha01 : α' 0 1 = α' 0 0 := by linarith
    ext j i; fin_cases j <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, lameAlpha222,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    · rw [ha00, ha10, ha20]; field_simp [h1ν]; ring
    · rw [ha01, ha00, ha10, ha20]; field_simp [h1ν]; ring
    · rw [ha10, ha20]; field_simp [h1ν]; ring
    · rw [ha11, ha10, ha20]; field_simp [h1ν]; ring
    · rw [ha20]; field_simp [h1ν]; ring
    · rw [ha21, ha20]; field_simp [h1ν]; ring

end Papers.arxiv_2104_11131
