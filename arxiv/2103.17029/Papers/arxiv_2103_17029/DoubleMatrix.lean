/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Dohyun Kim, Hansol Park,
   "Existence and emergent dynamics of quadratically separable states to the Lohe tensor model",
   arXiv:2103.17029, https://arxiv.org/abs/2103.17029, DOI: https://doi.org/10.1137/21m1409664.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2103_17029.LoheTensor
public import Papers.arxiv_2103_17029.MultiMatrix
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Double Matrix (DM) Model, Tensor Equivalence & Potential (`arXiv:2103.17029` §3.1–§3.2)

Formalization of Sections 3.1 and 3.2 of `main.tex`
(`ll. 354–583`): the double matrix (DM) model (`Eq. (1.2)`, `Eq. (3.5)`), Frobenius norm
conservation, global forward existence and uniqueness, lifted rank-8 frequency equivalence
(`Eq. (3.9)`, Repaired Proposition 3.1), the gradient-flow potential (`Eq. (3.11)`), and
exact energy dissipation (`Lemma 3.1`).

## Main declarations

- **DM model (`Eq. (3.5)`)**: `dmApplyRank4`, `dmRhsU`, `dmRhsV`, `IsDMSol`, `dmDimFst`,
  `dmDimSnd`, `dmPackMat`, `dmPackB`, `isDMSol_iff_isMMSol`, `norm_eq_of_isDMSol`,
  `existsUnique_isDMSol`.
- **Tensor equivalence (`Prop 3.1`)**: `dmLiftFreqTensor`, `prop3_1_tensorProd_sol`, `prop3_1_qss`,
  `prop3_1_converse`.
- **Gradient-flow potential (`Lemma 3.1`)**: `dmPotential`,
  `lemma3_1_dmPotential_hasDerivWithinAt`, `lemma3_1_dmPotential_antitone`.

## Source correspondence

- `Eq. (1.2)`, `Eq. (3.5)`, `Eq. (3.9)` (`ll. 160–175`, `455–502`): `dmRhsU`,
  `dmRhsV`, `IsDMSol`, `dmLiftFreqTensor`.
- Repaired `Prop 3.1` (`ll. 505–521`): `prop3_1_tensorProd_sol`, `prop3_1_qss`, `prop3_1_converse`.
- `Eq. (3.11)` & `Lemma 3.1` (`ll. 552–566`): `dmPotential`,
  `lemma3_1_dmPotential_hasDerivWithinAt`, `lemma3_1_dmPotential_antitone`.

## Formalization Notes

1. `Prop 3.1(1)` omits unit-norm initial data `‖U₀ i‖ = 1`, `‖V₀ i‖ = 1` for `Def 1.1` QSS.
2. `Lemma 3.1` assumes `κ₁, κ₂ ≥ 0` implicitly (from `Eq. (1.1)`) for non-increasing potential.
-/

public section

namespace Papers.arxiv_2103_17029

open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Frobenius

universe u

/-! ### 1. Double Matrix (DM) Vector Field and Solution Predicate -/

section DoubleMatrixModel

variable {N : ℕ} {d₁ d₂ d₃ d₄ : Type u}
  [Fintype d₁] [Fintype d₂] [Fintype d₃] [Fintype d₄]

/-- Rank-4 linear contraction `[B j X]_{a b} = ∑ c d, B j (a, b) (c, d) * X c d`. -/
def dmApplyRank4 (B : Fin N → Matrix (d₁ × d₂) (d₁ × d₂) ℂ) (j : Fin N)
    (X : Matrix d₁ d₂ ℂ) : Matrix d₁ d₂ ℂ :=
  Matrix.of fun a b ↦ ∑ c : d₁, ∑ d : d₂, B j (a, b) (c, d) * X c d

theorem dmApplyRank4_apply (B : Fin N → Matrix (d₁ × d₂) (d₁ × d₂) ℂ) (j : Fin N)
    (X : Matrix d₁ d₂ ℂ) (a : d₁) (b : d₂) :
    dmApplyRank4 B j X a b = ∑ c : d₁, ∑ d : d₂, B j (a, b) (c, d) * X c d := by
  unfold dmApplyRank4; rfl

private lemma dmApplyRank4_zero (j : Fin N) (X : Matrix d₁ d₂ ℂ) :
    dmApplyRank4 (fun _ : Fin N ↦ (0 : Matrix (d₁ × d₂) (d₁ × d₂) ℂ)) j X = 0 := by
  ext; simp [dmApplyRank4_apply]

/-- Right-hand side of the DM model `Eq. (3.5)` for `U j`. -/
noncomputable def dmRhsU (B : Fin N → Matrix (d₁ × d₂) (d₁ × d₂) ℂ) (κ₁ κ₂ : ℝ)
    (U : Fin N → Matrix d₁ d₂ ℂ) (V : Fin N → Matrix d₃ d₄ ℂ) (j : Fin N) : Matrix d₁ d₂ ℂ :=
  dmApplyRank4 B j (U j) +
    (κ₁ : ℂ) • (((N : ℂ)⁻¹) • ∑ k : Fin N,
      (⟪V j, V k⟫_ℂ • (U k * (U j)ᴴ * U j) - ⟪V k, V j⟫_ℂ • (U j * (U k)ᴴ * U j))) +
    (κ₂ : ℂ) • (((N : ℂ)⁻¹) • ∑ k : Fin N,
      (⟪V j, V k⟫_ℂ • (U j * (U j)ᴴ * U k) - ⟪V k, V j⟫_ℂ • (U j * (U k)ᴴ * U j)))

/-- Definitional equation for `dmRhsU`. -/
theorem dmRhsU_def (B : Fin N → Matrix (d₁ × d₂) (d₁ × d₂) ℂ) (κ₁ κ₂ : ℝ)
    (U : Fin N → Matrix d₁ d₂ ℂ) (V : Fin N → Matrix d₃ d₄ ℂ) (j : Fin N) :
    dmRhsU B κ₁ κ₂ U V j = dmApplyRank4 B j (U j) +
      (κ₁ : ℂ) • (((N : ℂ)⁻¹) • ∑ k : Fin N,
        (⟪V j, V k⟫_ℂ • (U k * (U j)ᴴ * U j) - ⟪V k, V j⟫_ℂ • (U j * (U k)ᴴ * U j))) +
      (κ₂ : ℂ) • (((N : ℂ)⁻¹) • ∑ k : Fin N,
        (⟪V j, V k⟫_ℂ • (U j * (U j)ᴴ * U k) - ⟪V k, V j⟫_ℂ • (U j * (U k)ᴴ * U j))) := by
  unfold dmRhsU; rfl

theorem dmRhsU_apply (B : Fin N → Matrix (d₁ × d₂) (d₁ × d₂) ℂ) (κ₁ κ₂ : ℝ)
    (U : Fin N → Matrix d₁ d₂ ℂ) (V : Fin N → Matrix d₃ d₄ ℂ) (j : Fin N) (a : d₁) (b : d₂) :
    dmRhsU B κ₁ κ₂ U V j a b = dmApplyRank4 B j (U j) a b +
      (κ₁ : ℂ) * ((N : ℂ)⁻¹ * ∑ k : Fin N,
        (⟪V j, V k⟫_ℂ * (U k * (U j)ᴴ * U j) a b -
          ⟪V k, V j⟫_ℂ * (U j * (U k)ᴴ * U j) a b)) +
      (κ₂ : ℂ) * ((N : ℂ)⁻¹ * ∑ k : Fin N,
        (⟪V j, V k⟫_ℂ * (U j * (U j)ᴴ * U k) a b -
          ⟪V k, V j⟫_ℂ * (U j * (U k)ᴴ * U j) a b)) := by
  simp [dmRhsU, Matrix.sum_apply]

/-- Right-hand side of the DM model `Eq. (3.5)` for `V j`. -/
noncomputable def dmRhsV (C : Fin N → Matrix (d₃ × d₄) (d₃ × d₄) ℂ) (κ₁ κ₂ : ℝ)
    (U : Fin N → Matrix d₁ d₂ ℂ) (V : Fin N → Matrix d₃ d₄ ℂ) (j : Fin N) : Matrix d₃ d₄ ℂ :=
  dmRhsU C κ₁ κ₂ V U j

/-- Definitional equation for `dmRhsV`. -/
theorem dmRhsV_def (C : Fin N → Matrix (d₃ × d₄) (d₃ × d₄) ℂ) (κ₁ κ₂ : ℝ)
    (U : Fin N → Matrix d₁ d₂ ℂ) (V : Fin N → Matrix d₃ d₄ ℂ) (j : Fin N) :
    dmRhsV C κ₁ κ₂ U V j = dmRhsU C κ₁ κ₂ V U j := by
  unfold dmRhsV; rfl

/-- Forward solution predicate on `[0, ∞)` for the DM model `Eq. (3.5)` with skew-Hermitian
rank-4 frequency tensors `(B j)ᴴ = -B j`, `(C j)ᴴ = -C j`. -/
def IsDMSol (B : Fin N → Matrix (d₁ × d₂) (d₁ × d₂) ℂ)
    (C : Fin N → Matrix (d₃ × d₄) (d₃ × d₄) ℂ) (κ₁ κ₂ : ℝ)
    (U : ℝ → Fin N → Matrix d₁ d₂ ℂ) (V : ℝ → Fin N → Matrix d₃ d₄ ℂ) : Prop :=
  (∀ j, (B j)ᴴ = -B j) ∧ (∀ j, (C j)ᴴ = -C j) ∧
    ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt U (fun j ↦ dmRhsU B κ₁ κ₂ (U t) (V t) j) (Set.Ici 0) t ∧
      HasDerivWithinAt V (fun j ↦ dmRhsV C κ₁ κ₂ (U t) (V t) j) (Set.Ici 0) t

theorem isDMSol_iff (B : Fin N → Matrix (d₁ × d₂) (d₁ × d₂) ℂ)
    (C : Fin N → Matrix (d₃ × d₄) (d₃ × d₄) ℂ) (κ₁ κ₂ : ℝ)
    (U : ℝ → Fin N → Matrix d₁ d₂ ℂ) (V : ℝ → Fin N → Matrix d₃ d₄ ℂ) :
    IsDMSol B C κ₁ κ₂ U V ↔ (∀ j, (B j)ᴴ = -B j) ∧ (∀ j, (C j)ᴴ = -C j) ∧
      ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt U (fun j ↦ dmRhsU B κ₁ κ₂ (U t) (V t) j) (Set.Ici 0) t ∧
        HasDerivWithinAt V (fun j ↦ dmRhsV C κ₁ κ₂ (U t) (V t) j) (Set.Ici 0) t := by
  unfold IsDMSol; rfl

end DoubleMatrixModel

/-! ### 2. `Fin 2` Multi-Matrix Packing, Global Flow, and Proposition 3.1 -/

section DMPack

/-- First-axis dimension pair `![d₁, d₃]` on `Fin 2` for packing DM into `MM`. -/
abbrev dmDimFst (d₁ d₃ : Type u) (p : Fin 2) : Type u :=
  Nat.casesOn p.val d₁ fun _ ↦ d₃

/-- Second-axis dimension pair `![d₂, d₄]` on `Fin 2` for packing DM into `MM`. -/
abbrev dmDimSnd (d₂ d₄ : Type u) (p : Fin 2) : Type u :=
  Nat.casesOn p.val d₂ fun _ ↦ d₄

/-- `Fintype` instance for `dmDimFst d₁ d₃ p`. -/
scoped instance instFintypeDmDimFst {d₁ d₃ : Type u} [Fintype d₁] [Fintype d₃] :
    ∀ p : Fin 2, Fintype (dmDimFst d₁ d₃ p) := fun p ↦
  Nat.casesOn (motive := fun k ↦ Fintype (Nat.casesOn k d₁ fun _ ↦ d₃))
    p.val ‹Fintype d₁› fun _ ↦ ‹Fintype d₃›

/-- `Fintype` instance for `dmDimSnd d₂ d₄ p`. -/
scoped instance instFintypeDmDimSnd {d₂ d₄ : Type u} [Fintype d₂] [Fintype d₄] :
    ∀ p : Fin 2, Fintype (dmDimSnd d₂ d₄ p) := fun p ↦
  Nat.casesOn (motive := fun k ↦ Fintype (Nat.casesOn k d₂ fun _ ↦ d₄))
    p.val ‹Fintype d₂› fun _ ↦ ‹Fintype d₄›

/-- `DecidableEq` instance for `dmDimFst d₁ d₃ p`. -/
scoped instance instDecidableEqDmDimFst {d₁ d₃ : Type u} [DecidableEq d₁] [DecidableEq d₃] :
    ∀ p : Fin 2, DecidableEq (dmDimFst d₁ d₃ p) := fun p ↦
  Nat.casesOn (motive := fun k ↦ DecidableEq (Nat.casesOn k d₁ fun _ ↦ d₃))
    p.val ‹DecidableEq d₁› fun _ ↦ ‹DecidableEq d₃›

/-- `DecidableEq` instance for `dmDimSnd d₂ d₄ p`. -/
scoped instance instDecidableEqDmDimSnd {d₂ d₄ : Type u} [DecidableEq d₂] [DecidableEq d₄] :
    ∀ p : Fin 2, DecidableEq (dmDimSnd d₂ d₄ p) := fun p ↦
  Nat.casesOn (motive := fun k ↦ DecidableEq (Nat.casesOn k d₂ fun _ ↦ d₄))
    p.val ‹DecidableEq d₂› fun _ ↦ ‹DecidableEq d₄›

/-- Pack two matrix ensembles `(U, V)` into a `Fin 2`-indexed `MM` matrix tuple. -/
def dmPackMat {N : ℕ} {d₁ d₂ d₃ d₄ : Type u}
    (U : Fin N → Matrix d₁ d₂ ℂ) (V : Fin N → Matrix d₃ d₄ ℂ) :
    Fin N → (p : Fin 2) → Matrix (dmDimFst d₁ d₃ p) (dmDimSnd d₂ d₄ p) ℂ
  | j, ⟨0, _⟩ => U j
  | j, ⟨1, _⟩ => V j

/-- Pack two rank-4 frequency families `(B, C)` into a `Fin 2`-indexed `MM` frequency tuple. -/
def dmPackB {N : ℕ} {d₁ d₂ d₃ d₄ : Type u}
    (B : Fin N → Matrix (d₁ × d₂) (d₁ × d₂) ℂ) (C : Fin N → Matrix (d₃ × d₄) (d₃ × d₄) ℂ) :
    Fin N → (p : Fin 2) →
      Matrix (dmDimFst d₁ d₃ p × dmDimSnd d₂ d₄ p) (dmDimFst d₁ d₃ p × dmDimSnd d₂ d₄ p) ℂ
  | j, ⟨0, _⟩ => B j
  | j, ⟨1, _⟩ => C j

@[simp, grind =] theorem dmPackMat_zero {N : ℕ} {d₁ d₂ d₃ d₄ : Type u}
    (U : Fin N → Matrix d₁ d₂ ℂ) (V : Fin N → Matrix d₃ d₄ ℂ) (j : Fin N) :
    dmPackMat U V j 0 = U j := by
  unfold dmPackMat; rfl

@[simp, grind =] theorem dmPackMat_one {N : ℕ} {d₁ d₂ d₃ d₄ : Type u}
    (U : Fin N → Matrix d₁ d₂ ℂ) (V : Fin N → Matrix d₃ d₄ ℂ) (j : Fin N) :
    dmPackMat U V j 1 = V j := by
  unfold dmPackMat; rfl

@[simp, grind =] theorem dmPackB_zero {N : ℕ} {d₁ d₂ d₃ d₄ : Type u}
    (B : Fin N → Matrix (d₁ × d₂) (d₁ × d₂) ℂ) (C : Fin N → Matrix (d₃ × d₄) (d₃ × d₄) ℂ)
    (j : Fin N) : dmPackB B C j 0 = B j := by
  unfold dmPackB; rfl

@[simp, grind =] theorem dmPackB_one {N : ℕ} {d₁ d₂ d₃ d₄ : Type u}
    (B : Fin N → Matrix (d₁ × d₂) (d₁ × d₂) ℂ) (C : Fin N → Matrix (d₃ × d₄) (d₃ × d₄) ℂ)
    (j : Fin N) : dmPackB B C j 1 = C j := by
  unfold dmPackB; rfl

private lemma fin2_erase_zero : Finset.univ.erase (0 : Fin 2) = {1} := by decide
private lemma fin2_erase_one : Finset.univ.erase (1 : Fin 2) = {0} := by decide

private lemma dmRhs_eq_mmRhs {N : ℕ} {d₁ d₂ d₃ d₄ : Type u}
    [Fintype d₁] [Fintype d₂] [Fintype d₃] [Fintype d₄]
    (B : Fin N → Matrix (d₁ × d₂) (d₁ × d₂) ℂ) (C : Fin N → Matrix (d₃ × d₄) (d₃ × d₄) ℂ)
    (κ₁ κ₂ : ℝ) (U : Fin N → Matrix d₁ d₂ ℂ) (V : Fin N → Matrix d₃ d₄ ℂ) :
    mmRhs (dmPackB B C) κ₁ κ₂ (dmPackMat U V) =
      dmPackMat (dmRhsU B κ₁ κ₂ U V) (dmRhsV C κ₁ κ₂ U V) := by
  ext j p a b
  rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1) with rfl | rfl
  · simp only [mmRhs_apply, dmPackMat_zero, dmRhsU_apply, applyRank4_apply, dmApplyRank4_apply,
      dmPackB_zero, fin2_erase_zero, Finset.prod_singleton, dmPackMat_one]; rfl
  · simp only [mmRhs_apply, dmPackMat_one, dmRhsV_def, dmRhsU_apply, applyRank4_apply,
      dmApplyRank4_apply, dmPackB_one, fin2_erase_one, Finset.prod_singleton, dmPackMat_zero]; rfl

private noncomputable def dmPackCLM {N : ℕ} {d₁ d₂ d₃ d₄ : Type u} :
    ((Fin N → Matrix d₁ d₂ ℂ) × (Fin N → Matrix d₃ d₄ ℂ)) →L[ℝ]
      (Fin N → (p : Fin 2) → Matrix (dmDimFst d₁ d₃ p) (dmDimSnd d₂ d₄ p) ℂ) :=
  ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.pi fun p ↦ match p with
    | ⟨0, _⟩ => (ContinuousLinearMap.proj (R := ℝ) j).comp
        (ContinuousLinearMap.fst ℝ (Fin N → Matrix d₁ d₂ ℂ) (Fin N → Matrix d₃ d₄ ℂ))
    | ⟨1, _⟩ => (ContinuousLinearMap.proj (R := ℝ) j).comp
        (ContinuousLinearMap.snd ℝ (Fin N → Matrix d₁ d₂ ℂ) (Fin N → Matrix d₃ d₄ ℂ))

private lemma dmPackCLM_apply {N : ℕ} {d₁ d₂ d₃ d₄ : Type u}
    (U : Fin N → Matrix d₁ d₂ ℂ) (V : Fin N → Matrix d₃ d₄ ℂ) :
    dmPackCLM (U, V) = dmPackMat U V := by
  ext j p a b
  rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1) with rfl | rfl <;> rfl

/-- Packing `(U, V)` into `dmPackMat U V` identifies DM solutions with `Fin 2` MM solutions. -/
theorem isDMSol_iff_isMMSol {N : ℕ} {d₁ d₂ d₃ d₄ : Type u}
    [Fintype d₁] [Fintype d₂] [Fintype d₃] [Fintype d₄]
    (B : Fin N → Matrix (d₁ × d₂) (d₁ × d₂) ℂ) (C : Fin N → Matrix (d₃ × d₄) (d₃ × d₄) ℂ)
    (κ₁ κ₂ : ℝ) (U : ℝ → Fin N → Matrix d₁ d₂ ℂ) (V : ℝ → Fin N → Matrix d₃ d₄ ℂ) :
    IsDMSol B C κ₁ κ₂ U V ↔ IsMMSol (dmPackB B C) κ₁ κ₂ (fun t ↦ dmPackMat (U t) (V t)) := by
  rw [isDMSol_iff, isMMSol_iff]
  have hBC : ((∀ j, (B j)ᴴ = -B j) ∧ ∀ j, (C j)ᴴ = -C j) ↔
      ∀ j (p : Fin 2), (dmPackB B C j p)ᴴ = -dmPackB B C j p :=
    ⟨fun h j p ↦ by
        rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1) with rfl | rfl
        · exact h.1 j
        · exact h.2 j,
      fun h ↦ ⟨fun j ↦ h j 0, fun j ↦ h j 1⟩⟩
  have hderiv : (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt U (fun j ↦ dmRhsU B κ₁ κ₂ (U t) (V t) j) (Set.Ici 0) t ∧
        HasDerivWithinAt V (fun j ↦ dmRhsV C κ₁ κ₂ (U t) (V t) j) (Set.Ici 0) t) ↔
      ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt (fun s ↦ dmPackMat (U s) (V s))
          (mmRhs (dmPackB B C) κ₁ κ₂ (dmPackMat (U t) (V t))) (Set.Ici 0) t := by
    refine forall₂_congr fun t _ ↦ ⟨fun ⟨hU, hV⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [dmRhs_eq_mmRhs]
      have hd := dmPackCLM.hasFDerivAt.comp_hasDerivWithinAt t (hU.prodMk hV)
      exact (hd.congr (fun s _ ↦ (dmPackCLM_apply (U s) (V s)).symm)
        (dmPackCLM_apply (U t) (V t)).symm).congr_deriv (dmPackCLM_apply _ _)
    · constructor
      · refine hasDerivWithinAt_pi.mpr fun j ↦ ?_
        have hj := (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp h j) 0)
        rwa [dmRhs_eq_mmRhs] at hj
      · refine hasDerivWithinAt_pi.mpr fun j ↦ ?_
        have hj := (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp h j) 1)
        rwa [dmRhs_eq_mmRhs] at hj
  rw [← and_assoc, hBC, hderiv]

/-- Frobenius norm conservation `‖U t j‖ = ‖U 0 j‖` and `‖V t j‖ = ‖V 0 j‖` along any DM
solution. -/
theorem norm_eq_of_isDMSol {N : ℕ} {d₁ d₂ d₃ d₄ : Type u}
    [Fintype d₁] [Fintype d₂] [Fintype d₃] [Fintype d₄]
    {B : Fin N → Matrix (d₁ × d₂) (d₁ × d₂) ℂ} {C : Fin N → Matrix (d₃ × d₄) (d₃ × d₄) ℂ}
    {κ₁ κ₂ : ℝ} {U : ℝ → Fin N → Matrix d₁ d₂ ℂ} {V : ℝ → Fin N → Matrix d₃ d₄ ℂ}
    (hUV : IsDMSol B C κ₁ κ₂ U V) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) (j : Fin N) :
    ‖U t j‖ = ‖U 0 j‖ ∧ ‖V t j‖ = ‖V 0 j‖ := by
  have hmm := (isDMSol_iff_isMMSol B C κ₁ κ₂ U V).mp hUV
  exact ⟨norm_eq_of_isMMSol hmm ht j 0, norm_eq_of_isMMSol hmm ht j 1⟩

/-- Global forward existence and uniqueness on `[0, ∞)` for the DM model `Eq. (3.5)`. -/
theorem existsUnique_isDMSol {N : ℕ} {d₁ d₂ d₃ d₄ : Type u}
    [Fintype d₁] [Fintype d₂] [Fintype d₃] [Fintype d₄]
    {B : Fin N → Matrix (d₁ × d₂) (d₁ × d₂) ℂ} (hB : ∀ j, (B j)ᴴ = -B j)
    {C : Fin N → Matrix (d₃ × d₄) (d₃ × d₄) ℂ} (hC : ∀ j, (C j)ᴴ = -C j)
    (κ₁ κ₂ : ℝ) (U₀ : Fin N → Matrix d₁ d₂ ℂ) (V₀ : Fin N → Matrix d₃ d₄ ℂ) :
    ∃ (U : ℝ → Fin N → Matrix d₁ d₂ ℂ) (V : ℝ → Fin N → Matrix d₃ d₄ ℂ),
      U 0 = U₀ ∧ V 0 = V₀ ∧ IsDMSol B C κ₁ κ₂ U V ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt U (fun j ↦ dmRhsU B κ₁ κ₂ (U t) (V t) j) t ∧
        HasDerivAt V (fun j ↦ dmRhsV C κ₁ κ₂ (U t) (V t) j) t) ∧
      ∀ (U' : ℝ → Fin N → Matrix d₁ d₂ ℂ) (V' : ℝ → Fin N → Matrix d₃ d₄ ℂ),
        U' 0 = U₀ → V' 0 = V₀ → IsDMSol B C κ₁ κ₂ U' V' →
          Set.EqOn U' U (Set.Ici 0) ∧ Set.EqOn V' V (Set.Ici 0) := by
  have hBC : ∀ j (p : Fin 2), (dmPackB B C j p)ᴴ = -dmPackB B C j p := fun j p ↦ by
    rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1) with rfl | rfl
    · exact hB j
    · exact hC j
  obtain ⟨W, hW0, hW_sol, hW_deriv, hW_uniq⟩ :=
    existsUnique_isMMSol hBC κ₁ κ₂ (dmPackMat U₀ V₀)
  let U : ℝ → Fin N → Matrix d₁ d₂ ℂ := fun t j ↦ W t j 0
  let V : ℝ → Fin N → Matrix d₃ d₄ ℂ := fun t j ↦ W t j 1
  have hW_pack : (fun t ↦ dmPackMat (U t) (V t)) = W := by
    ext t j p a b
    rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1) with rfl | rfl <;> rfl
  have hUV_sol : IsDMSol B C κ₁ κ₂ U V :=
    (isDMSol_iff_isMMSol B C κ₁ κ₂ U V).mpr (hW_pack ▸ hW_sol)
  have hUV_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt U (fun j ↦ dmRhsU B κ₁ κ₂ (U t) (V t) j) t ∧
      HasDerivAt V (fun j ↦ dmRhsV C κ₁ κ₂ (U t) (V t) j) t := fun t ht ↦ by
    have hd := hW_deriv t ht
    rw [← hW_pack, dmRhs_eq_mmRhs] at hd
    exact ⟨hasDerivAt_pi.mpr fun j ↦ hasDerivAt_pi.mp (hasDerivAt_pi.mp hd j) 0,
      hasDerivAt_pi.mpr fun j ↦ hasDerivAt_pi.mp (hasDerivAt_pi.mp hd j) 1⟩
  refine ⟨U, V, funext fun j ↦ congrFun (congrFun hW0 j) 0,
    funext fun j ↦ congrFun (congrFun hW0 j) 1, hUV_sol, hUV_deriv, fun U' V' hU'0 hV'0 h' ↦ ?_⟩
  have hW'0 : (fun t ↦ dmPackMat (U' t) (V' t)) 0 = dmPackMat U₀ V₀ := by
    ext j p a b
    rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1) with rfl | rfl
    · exact congrFun (congrFun (congrFun hU'0 j) a) b
    · exact congrFun (congrFun (congrFun hV'0 j) a) b
  have heq := hW_uniq (fun t ↦ dmPackMat (U' t) (V' t)) hW'0
    ((isDMSol_iff_isMMSol B C κ₁ κ₂ U' V').mp h')
  exact ⟨fun t ht ↦ funext fun j ↦ congrFun (congrFun (heq ht) j) 0,
    fun t ht ↦ funext fun j ↦ congrFun (congrFun (heq ht) j) 1⟩

/-- Lifted rank-8 frequency tensor `Eq. (3.9)` induced by `B` and `C`. -/
def dmLiftFreqTensor {N : ℕ} {d₁ d₂ d₃ d₄ : Type u}
    [DecidableEq d₁] [DecidableEq d₂] [DecidableEq d₃] [DecidableEq d₄]
    (B : Fin N → Matrix (d₁ × d₂) (d₁ × d₂) ℂ) (C : Fin N → Matrix (d₃ × d₄) (d₃ × d₄) ℂ)
    (j : Fin N) :
    Matrix ((r : Fin 4) → mmDim (dmDimFst d₁ d₃) (dmDimSnd d₂ d₄) r)
      ((r : Fin 4) → mmDim (dmDimFst d₁ d₃) (dmDimSnd d₂ d₄) r) ℂ :=
  mmLiftFreqTensor (dmPackB B C) j

/-- Repaired Proposition 3.1(1a): every DM solution lifts to an unnormalized rank-4 tensor
solution `T t i = tensorProdMatrices (dmPackMat (U t) (V t) i)` of the Lohe tensor model
`Eq. (1.1)` with lifted frequencies `Eq. (3.9)` and couplings `mmKappa (m := 2) κ₁ κ₂`. -/
theorem prop3_1_tensorProd_sol {N : ℕ} {d₁ d₂ d₃ d₄ : Type u}
    [Fintype d₁] [Fintype d₂] [Fintype d₃] [Fintype d₄]
    [DecidableEq d₁] [DecidableEq d₂] [DecidableEq d₃] [DecidableEq d₄]
    {B : Fin N → Matrix (d₁ × d₂) (d₁ × d₂) ℂ} {C : Fin N → Matrix (d₃ × d₄) (d₃ × d₄) ℂ}
    {κ₁ κ₂ : ℝ} {U : ℝ → Fin N → Matrix d₁ d₂ ℂ} {V : ℝ → Fin N → Matrix d₃ d₄ ℂ}
    (hUV : IsDMSol B C κ₁ κ₂ U V) :
    IsLoheTensorSol (dmLiftFreqTensor B C) (mmKappa (m := 2) κ₁ κ₂)
      (fun t i ↦ tensorProdMatrices (dmPackMat (U t) (V t) i)) :=
  isLoheTensorSol_tensorProdMatrices_of_isMMSol ((isDMSol_iff_isMMSol B C κ₁ κ₂ U V).mp hUV)

/-- Repaired Proposition 3.1(1b): under unit-norm initial data `‖U 0 i‖ = 1` and `‖V 0 i‖ = 1`,
the tensor product `tensorProdMatrices (dmPackMat (U t) (V t) i)` solves `Eq. (1.1)` and is a
`Def 1.1` quadratically separable state for all `t ≥ 0`. -/
theorem prop3_1_qss {N : ℕ} {d₁ d₂ d₃ d₄ : Type u}
    [Fintype d₁] [Fintype d₂] [Fintype d₃] [Fintype d₄]
    [DecidableEq d₁] [DecidableEq d₂] [DecidableEq d₃] [DecidableEq d₄]
    {B : Fin N → Matrix (d₁ × d₂) (d₁ × d₂) ℂ} {C : Fin N → Matrix (d₃ × d₄) (d₃ × d₄) ℂ}
    {κ₁ κ₂ : ℝ} {U : ℝ → Fin N → Matrix d₁ d₂ ℂ} {V : ℝ → Fin N → Matrix d₃ d₄ ℂ}
    (hUV : IsDMSol B C κ₁ κ₂ U V) (hU₀ : ∀ i, ‖U 0 i‖ = 1) (hV₀ : ∀ i, ‖V 0 i‖ = 1) :
    IsLoheTensorSol (dmLiftFreqTensor B C) (mmKappa (m := 2) κ₁ κ₂)
        (fun t i ↦ tensorProdMatrices (dmPackMat (U t) (V t) i)) ∧
      ∀ t ∈ Set.Ici (0 : ℝ),
        IsQuadraticallySeparable (m := 2) (d₁ := dmDimFst d₁ d₃) (d₂ := dmDimSnd d₂ d₄)
          (fun i ↦ tensorProdMatrices (dmPackMat (U t) (V t) i)) :=
  isQuadraticallySeparable_of_isMMSol (m := 2) (d₁ := dmDimFst d₁ d₃) (d₂ := dmDimSnd d₂ d₄)
      ((isDMSol_iff_isMMSol B C κ₁ κ₂ U V).mp hUV)
    fun i p ↦ by
      rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1) with rfl | rfl
      · exact hU₀ i
      · exact hV₀ i

/-- Repaired Proposition 3.1(2): every forward rank-4 Lohe tensor solution `T` with lifted
frequency `dmLiftFreqTensor B C`, coupling `mmKappa (m := 2) κ₁ κ₂`, and unit-norm factorized
initial data `T 0 i = tensorProdMatrices (dmPackMat U₀ V₀ i)` remains factorized for all `t ≥ 0`
along a unique DM solution `(U, V)` starting at `(U₀, V₀)`. -/
theorem prop3_1_converse {N : ℕ} {d₁ d₂ d₃ d₄ : Type u}
    [Fintype d₁] [Fintype d₂] [Fintype d₃] [Fintype d₄]
    [DecidableEq d₁] [DecidableEq d₂] [DecidableEq d₃] [DecidableEq d₄]
    {B : Fin N → Matrix (d₁ × d₂) (d₁ × d₂) ℂ} (hB : ∀ j, (B j)ᴴ = -B j)
    {C : Fin N → Matrix (d₃ × d₄) (d₃ × d₄) ℂ} (hC : ∀ j, (C j)ᴴ = -C j)
    {κ₁ κ₂ : ℝ}
    {T : ℝ → Fin N → EuclideanSpace ℂ ((r : Fin 4) → mmDim (dmDimFst d₁ d₃) (dmDimSnd d₂ d₄) r)}
    (hT : IsLoheTensorSol (dmLiftFreqTensor B C) (mmKappa (m := 2) κ₁ κ₂) T)
    {U₀ : Fin N → Matrix d₁ d₂ ℂ} {V₀ : Fin N → Matrix d₃ d₄ ℂ}
    (hU₀ : ∀ i, ‖U₀ i‖ = 1) (hV₀ : ∀ i, ‖V₀ i‖ = 1)
    (hT₀ : ∀ i, T 0 i = tensorProdMatrices (dmPackMat U₀ V₀ i)) :
    ∃ (U : ℝ → Fin N → Matrix d₁ d₂ ℂ) (V : ℝ → Fin N → Matrix d₃ d₄ ℂ),
      U 0 = U₀ ∧ V 0 = V₀ ∧ IsDMSol B C κ₁ κ₂ U V ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ i, ‖U t i‖ = 1 ∧ ‖V t i‖ = 1) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ i, T t i = tensorProdMatrices (dmPackMat (U t) (V t) i)) ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        IsQuadraticallySeparable (m := 2) (d₁ := dmDimFst d₁ d₃) (d₂ := dmDimSnd d₂ d₄)
          (T t)) := by
  obtain ⟨U, V, hU_init, hV_init, hUV_sol, _, _⟩ := existsUnique_isDMSol hB hC κ₁ κ₂ U₀ V₀
  have hT'_sol := (isLoheTensorSol_iff _ _ _).mp (prop3_1_tensorProd_sol hUV_sol)
  have hT_sol := (isLoheTensorSol_iff _ _ _).mp hT
  have hT'_0 : (fun t i ↦ tensorProdMatrices (dmPackMat (U t) (V t) i)) 0 = T 0 :=
    funext fun i ↦ by
      have hpack : dmPackMat (U 0) (V 0) i = dmPackMat U₀ V₀ i := by
        ext p a b
        rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1) with rfl | rfl
        · exact congrFun (congrFun (congrFun hU_init i) a) b
        · exact congrFun (congrFun (congrFun hV_init i) a) b
      simpa only [hpack] using (hT₀ i).symm
  have heq := eqOn_Ici_of_hasDerivWithinAt_loheTensorRhs hT'_sol.2 hT_sol.2 hT'_0
  refine ⟨U, V, hU_init, hV_init, hUV_sol, fun t ht i ↦ ?_,
    fun t ht i ↦ (congrFun (heq ht) i).symm,
    fun t ht ↦ (isQuadraticallySeparable_iff (m := 2) (d₁ := dmDimFst d₁ d₃)
      (d₂ := dmDimSnd d₂ d₄) (T t)).mpr ?_⟩
  · have hnorm := norm_eq_of_isDMSol hUV_sol ht i
    rw [hnorm.1, hnorm.2, hU_init, hV_init]; exact ⟨hU₀ i, hV₀ i⟩
  · refine ⟨fun i ↦ dmPackMat (U t) (V t) i, fun i p ↦ ?_,
      fun i ↦ (congrFun (heq ht) i).symm⟩
    dsimp only
    have hnorm := norm_eq_of_isDMSol hUV_sol ht i
    rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1) with rfl | rfl
    · rw [dmPackMat_zero, hnorm.1, hU_init]; exact hU₀ i
    · rw [dmPackMat_one, hnorm.2, hV_init]; exact hV₀ i

end DMPack

/-! ### 3. Gradient-Flow Potential `Eq. (3.11)` and Lemma 3.1 -/

section DMPotential

variable {N : ℕ} {d₁ d₂ d₃ d₄ : Type u}
  [Fintype d₁] [Fintype d₂] [Fintype d₃] [Fintype d₄]

/-- Analytical coupling potential `Eq. (3.11)`:
`1 - N⁻² ∑ i j, Re (⟪U i, U j⟫_ℂ * ⟪V i, V j⟫_ℂ)`. -/
noncomputable def dmPotential (U : Fin N → Matrix d₁ d₂ ℂ) (V : Fin N → Matrix d₃ d₄ ℂ) : ℝ :=
  1 - ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, (⟪U i, U j⟫_ℂ * ⟪V i, V j⟫_ℂ).re

private lemma frobenius_norm_sq_sub_eq_two_re_inner_κ₁ {α β : Type*} [Fintype α] [Fintype β]
    (P X : Matrix α β ℂ) :
    ‖P * Xᴴ - X * Pᴴ‖ ^ 2 = 2 * (⟪P, P * Xᴴ * X - X * Pᴴ * X⟫_ℂ).re := by
  have h1 : ((‖P * Xᴴ - X * Pᴴ‖ ^ 2 : ℝ) : ℂ) =
      ((P * Xᴴ - X * Pᴴ)ᴴ * (P * Xᴴ - X * Pᴴ)).trace := by
    rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  have h2 : (2 * (⟪P, P * Xᴴ * X - X * Pᴴ * X⟫_ℂ).re : ℂ) =
      ⟪P, P * Xᴴ * X - X * Pᴴ * X⟫_ℂ + star (⟪P, P * Xᴴ * X - X * Pᴴ * X⟫_ℂ) := by
    rw [Complex.star_def, Complex.add_conj]; push_cast; ring
  apply Complex.ofReal_injective
  have hcoe : ((2 * (⟪P, P * Xᴴ * X - X * Pᴴ * X⟫_ℂ).re : ℝ) : ℂ) =
      2 * (⟪P, P * Xᴴ * X - X * Pᴴ * X⟫_ℂ).re := by push_cast; rfl
  rw [h1, hcoe, h2, Complex.star_def, inner_conj_symm,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  have hL : ((P * Xᴴ - X * Pᴴ)ᴴ * (P * Xᴴ - X * Pᴴ)).trace =
      (X * Pᴴ * P * Xᴴ).trace - (X * Pᴴ * X * Pᴴ).trace -
        (P * Xᴴ * P * Xᴴ).trace + (P * Xᴴ * X * Pᴴ).trace := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub,
      Matrix.mul_assoc]
    ring
  have hR1 : (Pᴴ * (P * Xᴴ * X - X * Pᴴ * X)).trace =
      (Pᴴ * P * Xᴴ * X).trace - (Pᴴ * X * Pᴴ * X).trace := by
    simp only [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
  have hR2 : ((P * Xᴴ * X - X * Pᴴ * X)ᴴ * P).trace =
      (Xᴴ * X * Pᴴ * P).trace - (Xᴴ * P * Xᴴ * P).trace := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc]
  rw [hL, hR1, hR2]
  have hc1 : (X * Pᴴ * P * Xᴴ).trace = (Xᴴ * X * Pᴴ * P).trace := by
    rw [Matrix.trace_mul_comm (X * Pᴴ * P) Xᴴ]; simp only [Matrix.mul_assoc]
  have hc2 : (P * Xᴴ * X * Pᴴ).trace = (Pᴴ * P * Xᴴ * X).trace := by
    rw [Matrix.trace_mul_comm (P * Xᴴ * X) Pᴴ]; simp only [Matrix.mul_assoc]
  have hc3 : (P * Xᴴ * P * Xᴴ).trace = (Xᴴ * P * Xᴴ * P).trace := by
    rw [Matrix.trace_mul_comm (P * Xᴴ * P) Xᴴ]; simp only [Matrix.mul_assoc]
  have hc4 : (X * Pᴴ * X * Pᴴ).trace = (Pᴴ * X * Pᴴ * X).trace := by
    rw [Matrix.trace_mul_comm (X * Pᴴ * X) Pᴴ]; simp only [Matrix.mul_assoc]
  rw [hc1, hc2, hc3, hc4]; ring

private lemma frobenius_norm_sq_sub_eq_two_re_inner_κ₂ {α β : Type*} [Fintype α] [Fintype β]
    (P X : Matrix α β ℂ) :
    ‖Xᴴ * P - Pᴴ * X‖ ^ 2 = 2 * (⟪P, X * Xᴴ * P - X * Pᴴ * X⟫_ℂ).re := by
  have h1 : ((‖Xᴴ * P - Pᴴ * X‖ ^ 2 : ℝ) : ℂ) =
      ((Xᴴ * P - Pᴴ * X)ᴴ * (Xᴴ * P - Pᴴ * X)).trace := by
    rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  have h2 : (2 * (⟪P, X * Xᴴ * P - X * Pᴴ * X⟫_ℂ).re : ℂ) =
      ⟪P, X * Xᴴ * P - X * Pᴴ * X⟫_ℂ + star (⟪P, X * Xᴴ * P - X * Pᴴ * X⟫_ℂ) := by
    rw [Complex.star_def, Complex.add_conj]; push_cast; ring
  apply Complex.ofReal_injective
  have hcoe : ((2 * (⟪P, X * Xᴴ * P - X * Pᴴ * X⟫_ℂ).re : ℝ) : ℂ) =
      2 * (⟪P, X * Xᴴ * P - X * Pᴴ * X⟫_ℂ).re := by push_cast; rfl
  rw [h1, hcoe, h2, Complex.star_def, inner_conj_symm,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  have hL : ((Xᴴ * P - Pᴴ * X)ᴴ * (Xᴴ * P - Pᴴ * X)).trace =
      (Pᴴ * X * Xᴴ * P).trace - (Pᴴ * X * Pᴴ * X).trace -
        (Xᴴ * P * Xᴴ * P).trace + (Xᴴ * P * Pᴴ * X).trace := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub,
      Matrix.mul_assoc]
    ring
  have hR1 : (Pᴴ * (X * Xᴴ * P - X * Pᴴ * X)).trace =
      (Pᴴ * X * Xᴴ * P).trace - (Pᴴ * X * Pᴴ * X).trace := by
    simp only [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
  have hR2 : ((X * Xᴴ * P - X * Pᴴ * X)ᴴ * P).trace =
      (Pᴴ * X * Xᴴ * P).trace - (Xᴴ * P * Xᴴ * P).trace := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc]
  rw [hL, hR1, hR2]
  have hc : (Xᴴ * P * Pᴴ * X).trace = (Pᴴ * X * Xᴴ * P).trace := by
    rw [Matrix.mul_assoc (Xᴴ * P) Pᴴ X, Matrix.trace_mul_comm (Xᴴ * P) (Pᴴ * X)]
    simp only [Matrix.mul_assoc]
  rw [hc]; ring

private lemma dm_frobenius_inner_add_right {α β : Type*} [Fintype α] [Fintype β]
    (A B C : Matrix α β ℂ) : ⟪A, B + C⟫_ℂ = ⟪A, B⟫_ℂ + ⟪A, C⟫_ℂ := by
  simp only [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.mul_add, Matrix.trace_add]

private lemma dm_frobenius_inner_smul_right {α β : Type*} [Fintype α] [Fintype β]
    (r : ℂ) (A B : Matrix α β ℂ) : ⟪A, r • B⟫_ℂ = r * ⟪A, B⟫_ℂ := by
  simp only [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul]

private lemma dm_frobenius_inner_sum_left {α β : Type*} [Fintype α] [Fintype β]
    (f : Fin N → Matrix α β ℂ) (B : Matrix α β ℂ) :
    ⟪∑ i : Fin N, f i, B⟫_ℂ = ∑ i : Fin N, ⟪f i, B⟫_ℂ := by
  simp only [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_sum,
    Matrix.sum_mul, Matrix.trace_sum]

private lemma dm_sum_inner_deriv_symm {α β : Type*} [Fintype α] [Fintype β]
    (a a' : Fin N → Matrix α β ℂ) (c : Fin N → Fin N → ℂ)
    (hc : ∀ i j, star (c i j) = c j i) :
    ∑ i : Fin N, ∑ j : Fin N, ((⟪a' i, a j⟫_ℂ + ⟪a i, a' j⟫_ℂ) * c i j).re =
      2 * ∑ j : Fin N, (⟪∑ i : Fin N, c j i • a i, a' j⟫_ℂ).re := by
  have hswap : ∑ i : Fin N, ∑ j : Fin N, (⟪a' i, a j⟫_ℂ * c i j).re =
      ∑ i : Fin N, ∑ j : Fin N, (⟪a i, a' j⟫_ℂ * c i j).re := by
    calc _ = ∑ j : Fin N, ∑ i : Fin N, (⟪a' i, a j⟫_ℂ * c i j).re := Finset.sum_comm
      _ = ∑ i : Fin N, ∑ j : Fin N, (⟪a' j, a i⟫_ℂ * c j i).re := rfl
      _ = ∑ i : Fin N, ∑ j : Fin N, (⟪a i, a' j⟫_ℂ * c i j).re := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Complex.conj_re, map_mul, inner_conj_symm, Complex.star_def.symm, hc j i]
  calc ∑ i : Fin N, ∑ j : Fin N, ((⟪a' i, a j⟫_ℂ + ⟪a i, a' j⟫_ℂ) * c i j).re
      = ∑ i : Fin N, ∑ j : Fin N, ((⟪a' i, a j⟫_ℂ * c i j).re + (⟪a i, a' j⟫_ℂ * c i j).re) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [add_mul, Complex.add_re]
    _ = 2 * ∑ i : Fin N, ∑ j : Fin N, (⟪a i, a' j⟫_ℂ * c i j).re := by
          simp_rw [Finset.sum_add_distrib, hswap, two_mul]
    _ = 2 * ∑ j : Fin N, ∑ i : Fin N, (⟪a i, a' j⟫_ℂ * c i j).re := by rw [Finset.sum_comm]
    _ = 2 * ∑ j : Fin N, (⟪∑ i : Fin N, c j i • a i, a' j⟫_ℂ).re := by
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [dm_frobenius_inner_sum_left, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.frobenius_inner_smul_left, ← Complex.star_def, hc j i, mul_comm]

/-- Exact energy dissipation identity (`Lemma 3.1`, `Eq. (3.11)`) for zero-frequency DM
trajectories `(B j, C j) = (0, 0)`. -/
theorem lemma3_1_dmPotential_hasDerivWithinAt [NeZero N] {κ₁ κ₂ : ℝ}
    {U : ℝ → Fin N → Matrix d₁ d₂ ℂ} {V : ℝ → Fin N → Matrix d₃ d₄ ℂ}
    (hUV : IsDMSol (fun _ ↦ 0) (fun _ ↦ 0) κ₁ κ₂ U V) :
    ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ dmPotential (U s) (V s))
      (-(κ₁ / (N : ℝ)) * ∑ j : Fin N,
          ‖((N : ℂ)⁻¹) • ∑ i : Fin N,
            (⟪V t j, V t i⟫_ℂ • (U t i * (U t j)ᴴ) - ⟪V t i, V t j⟫_ℂ • (U t j * (U t i)ᴴ))‖ ^ 2 -
        (κ₁ / (N : ℝ)) * ∑ j : Fin N,
          ‖((N : ℂ)⁻¹) • ∑ i : Fin N,
            (⟪U t j, U t i⟫_ℂ • (V t i * (V t j)ᴴ) - ⟪U t i, U t j⟫_ℂ • (V t j * (V t i)ᴴ))‖ ^ 2 -
        (κ₂ / (N : ℝ)) * ∑ j : Fin N,
          ‖((N : ℂ)⁻¹) • ∑ i : Fin N,
            (⟪V t j, V t i⟫_ℂ • ((U t j)ᴴ * U t i) - ⟪V t i, V t j⟫_ℂ • ((U t i)ᴴ * U t j))‖ ^ 2 -
        (κ₂ / (N : ℝ)) * ∑ j : Fin N,
          ‖((N : ℂ)⁻¹) • ∑ i : Fin N,
            (⟪U t j, U t i⟫_ℂ • ((V t j)ᴴ * V t i) - ⟪U t i, U t j⟫_ℂ • ((V t i)ᴴ * V t j))‖ ^ 2)
      (Set.Ici 0) t := by
  intro t ht
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let U' := fun j ↦ dmRhsU (fun _ ↦ 0) κ₁ κ₂ (U t) (V t) j
  let V' := fun j ↦ dmRhsV (fun _ ↦ 0) κ₁ κ₂ (U t) (V t) j
  have hU_der := (hUV.2.2 t ht).1
  have hV_der := (hUV.2.2 t ht).2
  have hd_prod : HasDerivWithinAt
      (fun s ↦ 1 - ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        (⟪U s i, U s j⟫_ℂ * ⟪V s i, V s j⟫_ℂ).re)
      (0 - ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        ((⟪U' i, U t j⟫_ℂ + ⟪U t i, U' j⟫_ℂ) * ⟪V t i, V t j⟫_ℂ +
          ⟪U t i, U t j⟫_ℂ * (⟪V' i, V t j⟫_ℂ + ⟪V t i, V' j⟫_ℂ)).re) (Set.Ici 0) t := by
    refine (hasDerivWithinAt_const t (Set.Ici 0) (1 : ℝ)).sub
      ((HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦ ?_).const_mul
        ((N : ℝ) ^ 2)⁻¹)
    have hdU := (hasDerivWithinAt_pi.mp hU_der i).inner ℂ (hasDerivWithinAt_pi.mp hU_der j)
    have hdV := (hasDerivWithinAt_pi.mp hV_der i).inner ℂ (hasDerivWithinAt_pi.mp hV_der j)
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (hdU.mul hdV)).congr_deriv
      (by simp only [Complex.reCLM_apply]; congr 1; ring)
  refine hd_prod.congr_deriv ?_
  let PU : Fin N → Matrix d₁ d₂ ℂ := fun j ↦ ((N : ℂ)⁻¹) • ∑ i : Fin N, ⟪V t j, V t i⟫_ℂ • U t i
  let PV : Fin N → Matrix d₃ d₄ ℂ := fun j ↦ ((N : ℂ)⁻¹) • ∑ i : Fin N, ⟪U t j, U t i⟫_ℂ • V t i
  have hPU_def : ∀ j, (∑ i : Fin N, ⟪V t j, V t i⟫_ℂ • U t i) = (N : ℂ) • PU j := fun j ↦ by
    simp only [PU, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N) : (N : ℂ) ≠ 0),
      one_smul]
  have hPV_def : ∀ j, (∑ i : Fin N, ⟪U t j, U t i⟫_ℂ • V t i) = (N : ℂ) • PV j := fun j ↦ by
    simp only [PV, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N) : (N : ℂ) ≠ 0),
      one_smul]
  have hPU_conj : ∀ j, (PU j)ᴴ =
      ((N : ℂ)⁻¹) • ∑ i : Fin N, ⟪V t i, V t j⟫_ℂ • (U t i)ᴴ := fun j ↦ by
    simp only [PU, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, RCLike.star_def,
      map_inv₀, Complex.conj_natCast, inner_conj_symm]
  have hPV_conj : ∀ j, (PV j)ᴴ =
      ((N : ℂ)⁻¹) • ∑ i : Fin N, ⟪U t i, U t j⟫_ℂ • (V t i)ᴴ := fun j ↦ by
    simp only [PV, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, RCLike.star_def,
      map_inv₀, Complex.conj_natCast, inner_conj_symm]
  have hU'_eq : ∀ j, U' j =
      (κ₁ : ℂ) • (PU j * (U t j)ᴴ * U t j - U t j * (PU j)ᴴ * U t j) +
      (κ₂ : ℂ) • (U t j * (U t j)ᴴ * PU j - U t j * (PU j)ᴴ * U t j) := fun j ↦ by
    simp only [U', dmRhsU_def, dmApplyRank4_zero, zero_add]
    congr 1 <;> congr 1
    · simp only [PU, hPU_conj, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum,
        smul_sub, Finset.sum_sub_distrib, Matrix.mul_assoc]
    · simp only [PU, hPU_conj, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum,
        smul_sub, Finset.sum_sub_distrib, Matrix.mul_assoc]
  have hV'_eq : ∀ j, V' j =
      (κ₁ : ℂ) • (PV j * (V t j)ᴴ * V t j - V t j * (PV j)ᴴ * V t j) +
      (κ₂ : ℂ) • (V t j * (V t j)ᴴ * PV j - V t j * (PV j)ᴴ * V t j) := fun j ↦ by
    simp only [V', dmRhsV_def, dmRhsU_def, dmApplyRank4_zero, zero_add]
    congr 1 <;> congr 1
    · simp only [PV, hPV_conj, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum,
        smul_sub, Finset.sum_sub_distrib, Matrix.mul_assoc]
    · simp only [PV, hPV_conj, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum,
        smul_sub, Finset.sum_sub_distrib, Matrix.mul_assoc]
  have hPU_norm₁ : ∀ j, ‖PU j * (U t j)ᴴ - U t j * (PU j)ᴴ‖ ^ 2 =
      ‖((N : ℂ)⁻¹) • ∑ i : Fin N,
        (⟪V t j, V t i⟫_ℂ • (U t i * (U t j)ᴴ) - ⟪V t i, V t j⟫_ℂ • (U t j * (U t i)ᴴ))‖ ^ 2 :=
    fun j ↦ by
      congr 1
      simp only [PU, hPU_conj, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum,
        ← smul_sub, ← Finset.sum_sub_distrib]
  have hPU_norm₂ : ∀ j, ‖(U t j)ᴴ * PU j - (PU j)ᴴ * U t j‖ ^ 2 =
      ‖((N : ℂ)⁻¹) • ∑ i : Fin N,
        (⟪V t j, V t i⟫_ℂ • ((U t j)ᴴ * U t i) - ⟪V t i, V t j⟫_ℂ • ((U t i)ᴴ * U t j))‖ ^ 2 :=
    fun j ↦ by
      congr 1
      simp only [PU, hPU_conj, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum,
        ← smul_sub, ← Finset.sum_sub_distrib]
  have hPV_norm₁ : ∀ j, ‖PV j * (V t j)ᴴ - V t j * (PV j)ᴴ‖ ^ 2 =
      ‖((N : ℂ)⁻¹) • ∑ i : Fin N,
        (⟪U t j, U t i⟫_ℂ • (V t i * (V t j)ᴴ) - ⟪U t i, U t j⟫_ℂ • (V t j * (V t i)ᴴ))‖ ^ 2 :=
    fun j ↦ by
      congr 1
      simp only [PV, hPV_conj, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum,
        ← smul_sub, ← Finset.sum_sub_distrib]
  have hPV_norm₂ : ∀ j, ‖(V t j)ᴴ * PV j - (PV j)ᴴ * V t j‖ ^ 2 =
      ‖((N : ℂ)⁻¹) • ∑ i : Fin N,
        (⟪U t j, U t i⟫_ℂ • ((V t j)ᴴ * V t i) - ⟪U t i, U t j⟫_ℂ • ((V t i)ᴴ * V t j))‖ ^ 2 :=
    fun j ↦ by
      congr 1
      simp only [PV, hPV_conj, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum,
        ← smul_sub, ← Finset.sum_sub_distrib]
  have hsplit_sum : (∑ i : Fin N, ∑ j : Fin N,
      ((⟪U' i, U t j⟫_ℂ + ⟪U t i, U' j⟫_ℂ) * ⟪V t i, V t j⟫_ℂ +
        ⟪U t i, U t j⟫_ℂ * (⟪V' i, V t j⟫_ℂ + ⟪V t i, V' j⟫_ℂ)).re) =
      2 * (N : ℝ) * (∑ j : Fin N, (⟪PU j, U' j⟫_ℂ).re + ∑ j : Fin N, (⟪PV j, V' j⟫_ℂ).re) := by
    have hsum1 := dm_sum_inner_deriv_symm (fun i ↦ U t i) U' (fun i j ↦ ⟪V t i, V t j⟫_ℂ)
      (fun i j ↦ inner_conj_symm _ _)
    have hsum2 := dm_sum_inner_deriv_symm (fun i ↦ V t i) V' (fun i j ↦ ⟪U t i, U t j⟫_ℂ)
      (fun i j ↦ inner_conj_symm _ _)
    have h1' : ∑ j : Fin N, (⟪∑ i : Fin N, ⟪V t j, V t i⟫_ℂ • U t i, U' j⟫_ℂ).re =
        (N : ℝ) * ∑ j : Fin N, (⟪PU j, U' j⟫_ℂ).re := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hPU_def, Matrix.frobenius_inner_smul_left]; simp
    have h2' : ∑ j : Fin N, (⟪∑ i : Fin N, ⟪U t j, U t i⟫_ℂ • V t i, V' j⟫_ℂ).re =
        (N : ℝ) * ∑ j : Fin N, (⟪PV j, V' j⟫_ℂ).re := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hPV_def, Matrix.frobenius_inner_smul_left]; simp
    simp_rw [Complex.add_re, Finset.sum_add_distrib]
    have hcomm : ∑ i : Fin N, ∑ j : Fin N, (⟪U t i, U t j⟫_ℂ * (⟪V' i, V t j⟫_ℂ +
        ⟪V t i, V' j⟫_ℂ)).re =
        ∑ i : Fin N, ∑ j : Fin N, ((⟪V' i, V t j⟫_ℂ + ⟪V t i, V' j⟫_ℂ) * ⟪U t i, U t j⟫_ℂ).re :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
    rw [hsum1, hcomm, hsum2, h1', h2']; ring
  have hPU_re : ∀ j, 2 * (⟪PU j, U' j⟫_ℂ).re =
      κ₁ * ‖PU j * (U t j)ᴴ - U t j * (PU j)ᴴ‖ ^ 2 +
      κ₂ * ‖(U t j)ᴴ * PU j - (PU j)ᴴ * U t j‖ ^ 2 := fun j ↦ by
    rw [hU'_eq, dm_frobenius_inner_add_right, dm_frobenius_inner_smul_right,
      dm_frobenius_inner_smul_right, Complex.add_re]
    have hc1 : ((κ₁ : ℂ) * ⟪PU j, PU j * (U t j)ᴴ * U t j - U t j * (PU j)ᴴ * U t j⟫_ℂ).re =
        κ₁ * (⟪PU j, PU j * (U t j)ᴴ * U t j - U t j * (PU j)ᴴ * U t j⟫_ℂ).re := by simp
    have hc2 : ((κ₂ : ℂ) * ⟪PU j, U t j * (U t j)ᴴ * PU j - U t j * (PU j)ᴴ * U t j⟫_ℂ).re =
        κ₂ * (⟪PU j, U t j * (U t j)ᴴ * PU j - U t j * (PU j)ᴴ * U t j⟫_ℂ).re := by simp
    rw [hc1, hc2, mul_add, ← mul_assoc, mul_comm (2 : ℝ) κ₁, mul_assoc,
      ← frobenius_norm_sq_sub_eq_two_re_inner_κ₁, ← mul_assoc, mul_comm (2 : ℝ) κ₂, mul_assoc,
      ← frobenius_norm_sq_sub_eq_two_re_inner_κ₂]
  have hPV_re : ∀ j, 2 * (⟪PV j, V' j⟫_ℂ).re =
      κ₁ * ‖PV j * (V t j)ᴴ - V t j * (PV j)ᴴ‖ ^ 2 +
      κ₂ * ‖(V t j)ᴴ * PV j - (PV j)ᴴ * V t j‖ ^ 2 := fun j ↦ by
    rw [hV'_eq, dm_frobenius_inner_add_right, dm_frobenius_inner_smul_right,
      dm_frobenius_inner_smul_right, Complex.add_re]
    have hc1 : ((κ₁ : ℂ) * ⟪PV j, PV j * (V t j)ᴴ * V t j - V t j * (PV j)ᴴ * V t j⟫_ℂ).re =
        κ₁ * (⟪PV j, PV j * (V t j)ᴴ * V t j - V t j * (PV j)ᴴ * V t j⟫_ℂ).re := by simp
    have hc2 : ((κ₂ : ℂ) * ⟪PV j, V t j * (V t j)ᴴ * PV j - V t j * (PV j)ᴴ * V t j⟫_ℂ).re =
        κ₂ * (⟪PV j, V t j * (V t j)ᴴ * PV j - V t j * (PV j)ᴴ * V t j⟫_ℂ).re := by simp
    rw [hc1, hc2, mul_add, ← mul_assoc, mul_comm (2 : ℝ) κ₁, mul_assoc,
      ← frobenius_norm_sq_sub_eq_two_re_inner_κ₁, ← mul_assoc, mul_comm (2 : ℝ) κ₂, mul_assoc,
      ← frobenius_norm_sq_sub_eq_two_re_inner_κ₂]
  rw [hsplit_sum, zero_sub]
  simp_rw [← hPU_norm₁, ← hPU_norm₂, ← hPV_norm₁, ← hPV_norm₂]
  have hsumU : 2 * (∑ j : Fin N, (⟪PU j, U' j⟫_ℂ).re) =
      κ₁ * ∑ j : Fin N, ‖PU j * (U t j)ᴴ - U t j * (PU j)ᴴ‖ ^ 2 +
      κ₂ * ∑ j : Fin N, ‖(U t j)ᴴ * PU j - (PU j)ᴴ * U t j‖ ^ 2 := by
    rw [Finset.mul_sum]; simp_rw [hPU_re, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsumV : 2 * (∑ j : Fin N, (⟪PV j, V' j⟫_ℂ).re) =
      κ₁ * ∑ j : Fin N, ‖PV j * (V t j)ᴴ - V t j * (PV j)ᴴ‖ ^ 2 +
      κ₂ * ∑ j : Fin N, ‖(V t j)ᴴ * PV j - (PV j)ᴴ * V t j‖ ^ 2 := by
    rw [Finset.mul_sum]; simp_rw [hPV_re, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcombine : 2 * (N : ℝ) *
      (∑ j : Fin N, (⟪PU j, U' j⟫_ℂ).re + ∑ j : Fin N, (⟪PV j, V' j⟫_ℂ).re) =
      (N : ℝ) * (2 * ∑ j : Fin N, (⟪PU j, U' j⟫_ℂ).re +
        2 * ∑ j : Fin N, (⟪PV j, V' j⟫_ℂ).re) := by ring
  rw [hcombine, hsumU, hsumV]; field_simp [hN]; ring

/-- Non-increasing monotonicity of `dmPotential` along zero-frequency DM trajectories when
`0 ≤ κ₁` and `0 ≤ κ₂`. -/
theorem lemma3_1_dmPotential_antitone [NeZero N] {κ₁ κ₂ : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂)
    {U : ℝ → Fin N → Matrix d₁ d₂ ℂ} {V : ℝ → Fin N → Matrix d₃ d₄ ℂ}
    (hUV : IsDMSol (fun _ ↦ 0) (fun _ ↦ 0) κ₁ κ₂ U V) :
    AntitoneOn (fun t ↦ dmPotential (U t) (V t)) (Set.Ici 0) := by
  have hderiv := lemma3_1_dmPotential_hasDerivWithinAt hUV
  intro a ha b _ hab; rcases hab.eq_or_lt with rfl | hlt; · exact le_rfl
  simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    (fun s hs ↦ (hderiv s (ha.trans hs.1)).continuousWithinAt.mono fun _ hr ↦ ha.trans hr.1)
    (fun s hs ↦ (hderiv s (ha.trans hs.1)).mono (Set.Ici_subset_Ici.mpr (ha.trans hs.1)))
    (fun _ _ ↦ by
      rw [neg_zero, zero_mul]
      have hsub : ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → -a - b - c - d ≤ 0 :=
        fun _ _ _ _ ha hb hc hd ↦ by linarith
      have hk1 : 0 ≤ κ₁ / (N : ℝ) := div_nonneg hκ₁ (Nat.cast_nonneg N)
      have hk2 : 0 ≤ κ₂ / (N : ℝ) := div_nonneg hκ₂ (Nat.cast_nonneg N)
      rw [neg_mul]
      refine hsub _ _ _ _
        (mul_nonneg hk1 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        (mul_nonneg hk1 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        (mul_nonneg hk2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        (mul_nonneg hk2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    (Set.right_mem_Icc.mpr hlt.le)

end DMPotential

end Papers.arxiv_2103_17029
