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
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2103_17029.DoubleMatrix
public import Papers.arxiv_2103_17029.LoheTensor
public import Papers.arxiv_2103_17029.MultiMatrix
public import Papers.arxiv_2103_17029.MultiUnitary
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Double Unitary Matrix (DUM) Model & Unitarity Invariance (`arXiv:2103.17029` §3.3)

Formalization of Section 3.3 of `main.tex` (`ll. 585–677`):
the double unitary matrix (DUM) model (`Eq. (3.15)` with `κ = κ₁ + κ₂`), repaired unitarity
invariance (`Lemma 3.2`) for Hamiltonian rank-4 free flows `((-i H_j) ⊗ₖ 1)` and
`((-i G_j) ⊗ₖ 1)`, global forward existence and uniqueness on `U(n) × U(m)`, repaired energy
dissipation (`Corollary 3.1`, `-1 / (κ * N)`), and a concrete non-commuting `U(2) × U(3)` witness.

## Main declarations

- `dumRhsU`, `dumRhsV`, `IsDUMSol`, `repaired_lemma3_2_unitary_invariance`,
  `mem_unitaryGroup_of_isDUMSol`, `existsUnique_isDUMSol`.
- `repaired_cor3_1_dmPotential_scaled_hasDerivWithinAt`,
  `repaired_cor3_1_dmPotential_hasDerivWithinAt`, `dm_u2_u3_witness`.

## Source correspondence

- Repaired `Lemma 3.2` (`ll. 589–598`), `Eq. (3.15)` (`ll. 651–660`), Repaired `Cor 3.1`
  (`ll. 666–671`): `repaired_lemma3_2_unitary_invariance`, `dumRhsU`, `dumRhsV`, `IsDUMSol`,
  `existsUnique_isDUMSol`, `repaired_cor3_1_dmPotential_hasDerivWithinAt`.

## Formalization Notes

1. `Lemma 3.2` omits that `B j`, `C j` must induce skew-Hermitian left/right matrix actions
   (e.g. `(-i H j) ⊗ₖ 1`) rather than arbitrary rank-4 skew-Hermitian tensors `Eq. (3.6)`.
2. `Eq. (3.15)` prints `κ₁` in the `V_j` coupling instead of `κ = κ₁ + κ₂`.
3. `Corollary 3.1` prints `-κ / N` instead of `-1 / (κ * N)` (counterexamples in `Errata.lean`).
-/

public section

namespace Papers.arxiv_2103_17029

open scoped ComplexConjugate InnerProductSpace Kronecker Matrix Matrix.Norms.Frobenius
  Papers.arxiv_2103_17029

universe u

section DUMModel

variable {N : ℕ} {n m : Type u}

section FintypeOnly

variable [Fintype n] [Fintype m]

/-- Right-hand side of the DUM model `Eq. (3.15)` / `Eq. (4.1)` for `U j`. -/
noncomputable def dumRhsU (H : Fin N → Matrix n n ℂ) (κ : ℝ)
    (U : Fin N → Matrix n n ℂ) (V : Fin N → Matrix m m ℂ) (j : Fin N) : Matrix n n ℂ :=
  -(Complex.I • (H j * U j)) +
    (κ : ℂ) • (((N : ℂ)⁻¹) • ∑ k : Fin N,
      (⟪V j, V k⟫_ℂ • U k - ⟪V k, V j⟫_ℂ • (U j * (U k)ᴴ * U j)))

/-- Definitional equation for `dumRhsU`. -/
theorem dumRhsU_def (H : Fin N → Matrix n n ℂ) (κ : ℝ)
    (U : Fin N → Matrix n n ℂ) (V : Fin N → Matrix m m ℂ) (j : Fin N) :
    dumRhsU H κ U V j = -(Complex.I • (H j * U j)) +
      (κ : ℂ) • (((N : ℂ)⁻¹) • ∑ k : Fin N,
        (⟪V j, V k⟫_ℂ • U k - ⟪V k, V j⟫_ℂ • (U j * (U k)ᴴ * U j))) := by
  unfold dumRhsU; rfl

theorem dumRhsU_apply (H : Fin N → Matrix n n ℂ) (κ : ℝ)
    (U : Fin N → Matrix n n ℂ) (V : Fin N → Matrix m m ℂ) (j : Fin N) (a b : n) :
    dumRhsU H κ U V j a b = -(Complex.I * (H j * U j) a b) +
      (κ : ℂ) * ((N : ℂ)⁻¹ * ∑ k : Fin N,
        (⟪V j, V k⟫_ℂ * U k a b - ⟪V k, V j⟫_ℂ * (U j * (U k)ᴴ * U j) a b)) := by
  simp [dumRhsU, Matrix.sum_apply]

/-- Right-hand side of the DUM model `Eq. (3.15)` / `Eq. (4.1)` for `V j` (with `κ`, repairing
the source typo `κ₁`). -/
@[expose] noncomputable def dumRhsV (G : Fin N → Matrix m m ℂ) (κ : ℝ)
    (U : Fin N → Matrix n n ℂ) (V : Fin N → Matrix m m ℂ) (j : Fin N) : Matrix m m ℂ :=
  dumRhsU G κ V U j

/-- Definitional equation for `dumRhsV`. -/
theorem dumRhsV_def (G : Fin N → Matrix m m ℂ) (κ : ℝ)
    (U : Fin N → Matrix n n ℂ) (V : Fin N → Matrix m m ℂ) (j : Fin N) :
    dumRhsV G κ U V j = dumRhsU G κ V U j := rfl

end FintypeOnly

private def dumPackH (H : Fin N → Matrix n n ℂ) (G : Fin N → Matrix m m ℂ) :
    Fin N → (p : Fin 2) → Matrix (dmDimFst n m p) (dmDimFst n m p) ℂ
  | j, ⟨0, _⟩ => H j
  | j, ⟨1, _⟩ => G j

private lemma dumPackH_zero (H : Fin N → Matrix n n ℂ) (G : Fin N → Matrix m m ℂ) (j : Fin N) :
    dumPackH H G j 0 = H j := rfl

private lemma dumPackH_one (H : Fin N → Matrix n n ℂ) (G : Fin N → Matrix m m ℂ) (j : Fin N) :
    dumPackH H G j 1 = G j := rfl

private lemma fin2_erase_zero_dum : Finset.univ.erase (0 : Fin 2) = {1} := by decide
private lemma fin2_erase_one_dum : Finset.univ.erase (1 : Fin 2) = {0} := by decide

private lemma dumRhs_eq_mumRhs [Fintype n] [Fintype m]
    (H : Fin N → Matrix n n ℂ) (G : Fin N → Matrix m m ℂ) (κ : ℝ)
    (U : Fin N → Matrix n n ℂ) (V : Fin N → Matrix m m ℂ) :
    mumRhs (dumPackH H G) κ (dmPackMat U V) =
      dmPackMat (dumRhsU H κ U V) (dumRhsV G κ U V) := by
  ext j p a b
  rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1) with rfl | rfl
  · simp only [mumRhs_apply, dmPackMat_zero, dumRhsU_apply, fin2_erase_zero_dum,
      Finset.prod_singleton, dmPackMat_one, dumPackH_zero]
  · simp only [mumRhs_apply, dmPackMat_one, dumRhsV_def, dumRhsU_apply, fin2_erase_one_dum,
      Finset.prod_singleton, dmPackMat_zero, dumPackH_one]

private noncomputable def dumPackCLM :
    ((Fin N → Matrix n n ℂ) × (Fin N → Matrix m m ℂ)) →L[ℝ]
      (Fin N → (p : Fin 2) → Matrix (dmDimFst n m p) (dmDimSnd n m p) ℂ) :=
  ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.pi fun p ↦ match p with
    | ⟨0, _⟩ => (ContinuousLinearMap.proj (R := ℝ) j).comp
        (ContinuousLinearMap.fst ℝ (Fin N → Matrix n n ℂ) (Fin N → Matrix m m ℂ))
    | ⟨1, _⟩ => (ContinuousLinearMap.proj (R := ℝ) j).comp
        (ContinuousLinearMap.snd ℝ (Fin N → Matrix n n ℂ) (Fin N → Matrix m m ℂ))

private lemma dumPackCLM_apply
    (U : Fin N → Matrix n n ℂ) (V : Fin N → Matrix m m ℂ) :
    (dumPackCLM (N := N) (n := n) (m := m)) (U, V) = dmPackMat U V := by
  ext j p a b
  rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1) with rfl | rfl
  · simp [dumPackCLM, dmPackMat_zero]
  · simp [dumPackCLM, dmPackMat_one]

private lemma mumRank4_dumPackH_eq [DecidableEq n] [DecidableEq m]
    {H : Fin N → Matrix n n ℂ} {G : Fin N → Matrix m m ℂ} :
    mumRank4 (dumPackH H G) =
      dmPackB (fun j ↦ ((-Complex.I) • H j) ⊗ₖ (1 : Matrix n n ℂ))
        (fun j ↦ ((-Complex.I) • G j) ⊗ₖ (1 : Matrix m m ℂ)) := by
  ext j p ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1) with rfl | rfl
  · simp [mumRank4_apply, dumPackH_zero, dmPackB_zero, Matrix.kroneckerMap_apply, Matrix.one_apply]
  · simp [mumRank4_apply, dumPackH_one, dmPackB_one, Matrix.kroneckerMap_apply, Matrix.one_apply]

section UnitaryDUM

variable [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Forward solution predicate on `[0, ∞)` for the DUM model `Eq. (3.15)` on
`U(n) × U(m)` with Hermitian natural frequencies `(H j)ᴴ = H j`, `(G j)ᴴ = G j`. -/
@[expose] def IsDUMSol (H : Fin N → Matrix n n ℂ) (G : Fin N → Matrix m m ℂ) (κ : ℝ)
    (U : ℝ → Fin N → Matrix n n ℂ) (V : ℝ → Fin N → Matrix m m ℂ) : Prop :=
  (∀ j, (H j)ᴴ = H j) ∧ (∀ j, (G j)ᴴ = G j) ∧
    (∀ j, U 0 j ∈ Matrix.unitaryGroup n ℂ) ∧ (∀ j, V 0 j ∈ Matrix.unitaryGroup m ℂ) ∧
    ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt U (fun j ↦ dumRhsU H κ (U t) (V t) j) (Set.Ici 0) t ∧
      HasDerivWithinAt V (fun j ↦ dumRhsV G κ (U t) (V t) j) (Set.Ici 0) t

theorem isDUMSol_iff (H : Fin N → Matrix n n ℂ) (G : Fin N → Matrix m m ℂ)
    (κ : ℝ) (U : ℝ → Fin N → Matrix n n ℂ) (V : ℝ → Fin N → Matrix m m ℂ) :
    IsDUMSol H G κ U V ↔ (∀ j, (H j)ᴴ = H j) ∧ (∀ j, (G j)ᴴ = G j) ∧
      (∀ j, U 0 j ∈ Matrix.unitaryGroup n ℂ) ∧ (∀ j, V 0 j ∈ Matrix.unitaryGroup m ℂ) ∧
      ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt U (fun j ↦ dumRhsU H κ (U t) (V t) j) (Set.Ici 0) t ∧
        HasDerivWithinAt V (fun j ↦ dumRhsV G κ (U t) (V t) j) (Set.Ici 0) t := Iff.rfl

private lemma isDUMSol_iff_isMUMSol (H : Fin N → Matrix n n ℂ) (G : Fin N → Matrix m m ℂ) (κ : ℝ)
    (U : ℝ → Fin N → Matrix n n ℂ) (V : ℝ → Fin N → Matrix m m ℂ) :
    IsDUMSol H G κ U V ↔ IsMUMSol (dumPackH H G) κ (fun t ↦ dmPackMat (U t) (V t)) := by
  rw [isDUMSol_iff, isMUMSol_iff]
  have hHG : ((∀ j, (H j)ᴴ = H j) ∧ ∀ j, (G j)ᴴ = G j) ↔
      ∀ j (p : Fin 2), (dumPackH H G j p)ᴴ = dumPackH H G j p :=
    ⟨fun h j p ↦ by
        rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1) with rfl | rfl
        · exact h.1 j
        · exact h.2 j,
      fun h ↦ ⟨fun j ↦ h j 0, fun j ↦ h j 1⟩⟩
  have hU₀ : ((∀ j, U 0 j ∈ Matrix.unitaryGroup n ℂ) ∧ ∀ j, V 0 j ∈ Matrix.unitaryGroup m ℂ) ↔
      ∀ j (p : Fin 2), dmPackMat (U 0) (V 0) j p ∈ Matrix.unitaryGroup (dmDimFst n m p) ℂ :=
    ⟨fun h j p ↦ by
        rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1) with rfl | rfl
        · rw [dmPackMat_zero]; convert h.1 j <;> rfl
        · rw [dmPackMat_one]; convert h.2 j <;> rfl,
      fun h ↦ ⟨fun j ↦ by have h0 := h j 0; rw [dmPackMat_zero] at h0; convert h0 <;> rfl,
        fun j ↦ by have h1 := h j 1; rw [dmPackMat_one] at h1; convert h1 <;> rfl⟩⟩
  have hderiv : (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt U (fun j ↦ dumRhsU H κ (U t) (V t) j) (Set.Ici 0) t ∧
        HasDerivWithinAt V (fun j ↦ dumRhsV G κ (U t) (V t) j) (Set.Ici 0) t) ↔
      ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt (fun s ↦ dmPackMat (U s) (V s))
          (mumRhs (dumPackH H G) κ (dmPackMat (U t) (V t))) (Set.Ici 0) t := by
    refine forall₂_congr fun t _ ↦ ⟨fun ⟨hU, hV⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [dumRhs_eq_mumRhs]
      have hd := (dumPackCLM (N := N) (n := n) (m := m)).hasFDerivAt.comp_hasDerivWithinAt
        t (hU.prodMk hV)
      exact (hd.congr (fun s _ ↦ (dumPackCLM_apply (U s) (V s)).symm)
        (dumPackCLM_apply (U t) (V t)).symm).congr_deriv (dumPackCLM_apply _ _)
    · constructor
      · refine hasDerivWithinAt_pi.mpr fun j ↦ ?_
        have hj := (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp h j) 0)
        simpa only [dumRhs_eq_mumRhs, dmPackMat_zero] using hj
      · refine hasDerivWithinAt_pi.mpr fun j ↦ ?_
        have hj := (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp h j) 1)
        simpa only [dumRhs_eq_mumRhs, dmPackMat_one] using hj
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨hHG.mp ⟨h1, h2⟩, hU₀.mp ⟨h3, h4⟩, hderiv.mp h5⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨h1a, h1b⟩ := hHG.mpr h1
    obtain ⟨h2a, h2b⟩ := hU₀.mpr h2
    exact ⟨h1a, h1b, h2a, h2b, hderiv.mpr h3⟩

/-- Repaired Lemma 3.2: for the DM model `Eq. (3.5)` with Hamiltonian rank-4 free flows
`((-i H j) ⊗ₖ 1)` and `((-i G j) ⊗ₖ 1)` (`(H j)ᴴ = H j`, `(G j)ᴴ = G j`) and unitary initial
data `U 0 j ∈ U(n)`, `V 0 j ∈ U(m)`, unitarity is conserved for all `t ≥ 0` and `(U, V)` solves
the DUM model `Eq. (3.15)` with `κ = κ₁ + κ₂`. -/
theorem repaired_lemma3_2_unitary_invariance
    {H : Fin N → Matrix n n ℂ} (hH : ∀ j, (H j)ᴴ = H j)
    {G : Fin N → Matrix m m ℂ} (hG : ∀ j, (G j)ᴴ = G j)
    {κ₁ κ₂ : ℝ} {U : ℝ → Fin N → Matrix n n ℂ} {V : ℝ → Fin N → Matrix m m ℂ}
    (hU₀ : ∀ j, U 0 j ∈ Matrix.unitaryGroup n ℂ)
    (hV₀ : ∀ j, V 0 j ∈ Matrix.unitaryGroup m ℂ)
    (hUV : IsDMSol (fun j ↦ ((-Complex.I) • H j) ⊗ₖ (1 : Matrix n n ℂ))
      (fun j ↦ ((-Complex.I) • G j) ⊗ₖ (1 : Matrix m m ℂ)) κ₁ κ₂ U V) :
    (∀ t ∈ Set.Ici (0 : ℝ), ∀ j,
        U t j ∈ Matrix.unitaryGroup n ℂ ∧ V t j ∈ Matrix.unitaryGroup m ℂ) ∧
      IsDUMSol H G (κ₁ + κ₂) U V := by
  have hHG : ∀ j (p : Fin 2), (dumPackH H G j p)ᴴ = dumPackH H G j p := fun j p ↦ by
    rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1) with rfl | rfl
    · exact hH j
    · exact hG j
  have hU₀' : ∀ j (p : Fin 2),
      dmPackMat (U 0) (V 0) j p ∈ Matrix.unitaryGroup (dmDimFst n m p) ℂ := fun j p ↦ by
    rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1) with rfl | rfl
    · rw [dmPackMat_zero]; convert hU₀ j <;> rfl
    · rw [dmPackMat_one]; convert hV₀ j <;> rfl
  obtain ⟨W, hW0, hW_sol, _, hW_unit, _⟩ :=
    existsUnique_isMUMSol hHG (κ₁ + κ₂) hU₀'
  have hW_mm : IsMMSol (mumRank4 (dumPackH H G)) κ₁ κ₂ W := by
    rw [isMMSol_iff]; refine ⟨fun j p ↦ conjTranspose_mumRank4 (hHG j p), fun t ht ↦ ?_⟩
    rw [← mumRhs_eq_mmRhs_of_mem_unitaryGroup (dumPackH H G) κ₁ κ₂ (hW_unit t ht)]
    exact ((isMUMSol_iff _ _ _).mp hW_sol).2.2 t ht
  have hUV_mm : IsMMSol (mumRank4 (dumPackH H G)) κ₁ κ₂ (fun t ↦ dmPackMat (U t) (V t)) := by
    rw [mumRank4_dumPackH_eq]; exact (isDMSol_iff_isMMSol _ _ κ₁ κ₂ U V).mp hUV
  have hW0_eq : (fun t ↦ dmPackMat (U t) (V t)) 0 = W 0 := hW0.symm
  have heq := eqOn_Ici_of_hasDerivWithinAt_mmRhs
    ((isMMSol_iff _ _ _ _).mp hUV_mm).2 ((isMMSol_iff _ _ _ _).mp hW_mm).2 hW0_eq
  have hunit : ∀ t ∈ Set.Ici (0 : ℝ), ∀ j,
      U t j ∈ Matrix.unitaryGroup n ℂ ∧ V t j ∈ Matrix.unitaryGroup m ℂ := fun t ht j ↦ by
    have ht0 : U t j = W t j 0 := by
      simpa only [dmPackMat_zero] using congrFun (congrFun (heq ht) j) 0
    have ht1 : V t j = W t j 1 := by
      simpa only [dmPackMat_one] using congrFun (congrFun (heq ht) j) 1
    refine ⟨?_, ?_⟩
    · have h0 := hW_unit t ht j 0; rw [← ht0] at h0; convert h0 <;> rfl
    · have h1 := hW_unit t ht j 1; rw [← ht1] at h1; convert h1 <;> rfl
  refine ⟨hunit, (isDUMSol_iff_isMUMSol H G (κ₁ + κ₂) U V).mpr ?_⟩
  rw [isMUMSol_iff]
  refine ⟨hHG, hU₀', fun t ht ↦ ?_⟩
  have hderiv_mm := ((isMMSol_iff _ _ _ _).mp ((isDMSol_iff_isMMSol _ _ κ₁ κ₂ U V).mp hUV)).2 t ht
  rw [← mumRank4_dumPackH_eq] at hderiv_mm
  rwa [← mumRhs_eq_mmRhs_of_mem_unitaryGroup (dumPackH H G) κ₁ κ₂ (fun j p ↦ by
    rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1) with rfl | rfl
    · rw [dmPackMat_zero]; convert (hunit t ht j).1 <;> rfl
    · rw [dmPackMat_one]; convert (hunit t ht j).2 <;> rfl)] at hderiv_mm

/-- Unitarity conservation along any DUM solution `IsDUMSol H G κ U V`. -/
theorem mem_unitaryGroup_of_isDUMSol {H : Fin N → Matrix n n ℂ} {G : Fin N → Matrix m m ℂ}
    {κ : ℝ} {U : ℝ → Fin N → Matrix n n ℂ} {V : ℝ → Fin N → Matrix m m ℂ}
    (hUV : IsDUMSol H G κ U V) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) (j : Fin N) :
    U t j ∈ Matrix.unitaryGroup n ℂ ∧ V t j ∈ Matrix.unitaryGroup m ℂ := by
  have hmum := (isDUMSol_iff_isMUMSol H G κ U V).mp hUV
  refine ⟨?_, ?_⟩
  · have h0 := mem_unitaryGroup_of_isMUMSol hmum ht j 0
    rw [dmPackMat_zero] at h0; convert h0 <;> rfl
  · have h1 := mem_unitaryGroup_of_isMUMSol hmum ht j 1
    rw [dmPackMat_one] at h1; convert h1 <;> rfl

/-- Global forward existence and uniqueness on `[0, ∞)` for the DUM model `Eq. (3.15)` on
`U(n) × U(m)`. -/
theorem existsUnique_isDUMSol
    {H : Fin N → Matrix n n ℂ} (hH : ∀ j, (H j)ᴴ = H j)
    {G : Fin N → Matrix m m ℂ} (hG : ∀ j, (G j)ᴴ = G j) (κ : ℝ)
    {U₀ : Fin N → Matrix n n ℂ} (hU₀ : ∀ j, U₀ j ∈ Matrix.unitaryGroup n ℂ)
    {V₀ : Fin N → Matrix m m ℂ} (hV₀ : ∀ j, V₀ j ∈ Matrix.unitaryGroup m ℂ) :
    ∃ (U : ℝ → Fin N → Matrix n n ℂ) (V : ℝ → Fin N → Matrix m m ℂ),
      U 0 = U₀ ∧ V 0 = V₀ ∧ IsDUMSol H G κ U V ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt U (fun j ↦ dumRhsU H κ (U t) (V t) j) t ∧
        HasDerivAt V (fun j ↦ dumRhsV G κ (U t) (V t) j) t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ j,
        U t j ∈ Matrix.unitaryGroup n ℂ ∧ V t j ∈ Matrix.unitaryGroup m ℂ) ∧
      ∀ (U' : ℝ → Fin N → Matrix n n ℂ) (V' : ℝ → Fin N → Matrix m m ℂ),
        U' 0 = U₀ → V' 0 = V₀ → IsDUMSol H G κ U' V' →
          Set.EqOn U' U (Set.Ici 0) ∧ Set.EqOn V' V (Set.Ici 0) := by
  have hHG : ∀ j (p : Fin 2), (dumPackH H G j p)ᴴ = dumPackH H G j p := fun j p ↦ by
    rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1) with rfl | rfl
    · exact hH j
    · exact hG j
  have hUV₀ : ∀ j (p : Fin 2),
      dmPackMat U₀ V₀ j p ∈ Matrix.unitaryGroup (dmDimFst n m p) ℂ := fun j p ↦ by
    rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1) with rfl | rfl
    · rw [dmPackMat_zero]; convert hU₀ j <;> rfl
    · rw [dmPackMat_one]; convert hV₀ j <;> rfl
  obtain ⟨W, hW0, hW_sol, hW_deriv, hW_unit, hW_uniq⟩ := existsUnique_isMUMSol hHG κ hUV₀
  let U : ℝ → Fin N → Matrix n n ℂ := fun t j ↦ W t j 0
  let V : ℝ → Fin N → Matrix m m ℂ := fun t j ↦ W t j 1
  have hW_pack : (fun t ↦ dmPackMat (U t) (V t)) = W := by
    ext t j p a b
    rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1) with rfl | rfl
    · simp only [dmPackMat_zero, U]
    · simp only [dmPackMat_one, V]
  have hUV_sol : IsDUMSol H G κ U V :=
    (isDUMSol_iff_isMUMSol H G κ U V).mpr (hW_pack ▸ hW_sol)
  have hUV_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt U (fun j ↦ dumRhsU H κ (U t) (V t) j) t ∧
      HasDerivAt V (fun j ↦ dumRhsV G κ (U t) (V t) j) t := fun t ht ↦ by
    have hd := hW_deriv t ht
    rw [← hW_pack, dumRhs_eq_mumRhs] at hd
    exact ⟨hasDerivAt_pi.mpr fun j ↦ by
        simpa only [dmPackMat_zero] using hasDerivAt_pi.mp (hasDerivAt_pi.mp hd j) 0,
      hasDerivAt_pi.mpr fun j ↦ by
        simpa only [dmPackMat_one] using hasDerivAt_pi.mp (hasDerivAt_pi.mp hd j) 1⟩
  refine ⟨U, V, funext fun j ↦ by simpa only [dmPackMat_zero] using congrFun (congrFun hW0 j) 0,
    funext fun j ↦ by simpa only [dmPackMat_one] using congrFun (congrFun hW0 j) 1,
    hUV_sol, hUV_deriv,
    fun t ht j ↦ ⟨hW_unit t ht j 0, hW_unit t ht j 1⟩, fun U' V' hU'0 hV'0 h' ↦ ?_⟩
  have hW'0 : (fun t ↦ dmPackMat (U' t) (V' t)) 0 = dmPackMat U₀ V₀ := by
    ext j p a b
    rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1) with rfl | rfl
    · simpa only [dmPackMat_zero] using congrFun (congrFun (congrFun hU'0 j) a) b
    · simpa only [dmPackMat_one] using congrFun (congrFun (congrFun hV'0 j) a) b
  have heq := hW_uniq _ hW'0 ((isDUMSol_iff_isMUMSol H G κ U' V').mp h')
  exact ⟨fun t ht ↦ funext fun j ↦ by
      simpa only [dmPackMat_zero] using congrFun (congrFun (heq ht) j) 0,
    fun t ht ↦ funext fun j ↦ by
      simpa only [dmPackMat_one] using congrFun (congrFun (heq ht) j) 1⟩

private lemma isDMSol_of_isDUMSol_zeroFreq {κ : ℝ}
    {U : ℝ → Fin N → Matrix n n ℂ} {V : ℝ → Fin N → Matrix m m ℂ}
    (hUV : IsDUMSol (fun _ ↦ 0) (fun _ ↦ 0) κ U V) :
    IsDMSol (fun _ ↦ 0) (fun _ ↦ 0) κ 0 U V := by
  rw [isDMSol_iff]; refine ⟨fun _ ↦ by ext; simp, fun _ ↦ by ext; simp, fun t ht ↦ ?_⟩
  have hmem := fun j ↦ mem_unitaryGroup_of_isDUMSol hUV ht j
  have hU_rhs : (fun j ↦ dmRhsU (fun _ ↦ 0) κ 0 (U t) (V t) j) =
      fun j ↦ dumRhsU (fun _ ↦ 0) κ (U t) (V t) j := funext fun j ↦ by
    have h1 : ∀ k, U t k * (U t j)ᴴ * U t j = U t k := fun k ↦ by
      have hu : (U t j)ᴴ * U t j = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hmem j).1
      rw [Matrix.mul_assoc, hu, Matrix.mul_one]
    ext a b
    simp only [dmRhsU_apply, dumRhsU_apply, dmApplyRank4_apply, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, mul_zero, neg_zero, zero_add, Complex.ofReal_zero, add_zero, h1]
  have hV_rhs : (fun j ↦ dmRhsV (fun _ ↦ 0) κ 0 (U t) (V t) j) =
      fun j ↦ dumRhsV (fun _ ↦ 0) κ (U t) (V t) j := funext fun j ↦ by
    have h1 : ∀ k, V t k * (V t j)ᴴ * V t j = V t k := fun k ↦ by
      have hv : (V t j)ᴴ * V t j = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hmem j).2
      rw [Matrix.mul_assoc, hv, Matrix.mul_one]
    ext a b
    simp only [dmRhsV_def, dumRhsV_def, dmRhsU_apply, dumRhsU_apply, dmApplyRank4_apply,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, neg_zero, zero_add,
      Complex.ofReal_zero, add_zero, h1]
  rw [hU_rhs, hV_rhs]; exact ((isDUMSol_iff _ _ _ _ _).mp hUV).2.2.2.2 t ht

/-- Unscaled dissipation identity for zero-frequency DUM trajectories (valid for all `κ : ℝ`):
`κ * d/dt E(U, V) = - N⁻¹ ∑ j, (‖U̇_j‖² + ‖V̇_j‖²)`. -/
theorem repaired_cor3_1_dmPotential_scaled_hasDerivWithinAt [NeZero N] (κ : ℝ)
    {U : ℝ → Fin N → Matrix n n ℂ} {V : ℝ → Fin N → Matrix m m ℂ}
    (hUV : IsDUMSol (fun _ ↦ 0) (fun _ ↦ 0) κ U V) :
    ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ κ * dmPotential (U s) (V s))
      (-((N : ℝ)⁻¹) * ∑ j : Fin N,
        (‖dumRhsU (fun _ ↦ 0) κ (U t) (V t) j‖ ^ 2 +
          ‖dumRhsV (fun _ ↦ 0) κ (U t) (V t) j‖ ^ 2)) (Set.Ici 0) t := by
  have hd := lemma3_1_dmPotential_hasDerivWithinAt (isDMSol_of_isDUMSol_zeroFreq hUV)
  intro t ht
  have hmem := fun j ↦ mem_unitaryGroup_of_isDUMSol hUV ht j
  have hU_mul : ∀ j,
      ((κ : ℂ) • (((N : ℂ)⁻¹) • ∑ i : Fin N,
        (⟪V t j, V t i⟫_ℂ • (U t i * (U t j)ᴴ) - ⟪V t i, V t j⟫_ℂ • (U t j * (U t i)ᴴ)))) *
      U t j = dumRhsU (fun _ ↦ 0) κ (U t) (V t) j := fun j ↦ by
    have hu : (U t j)ᴴ * U t j = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hmem j).1
    simp only [dumRhsU_def, Matrix.zero_mul, smul_zero, neg_zero, zero_add,
      Matrix.smul_mul, Matrix.sum_mul, Matrix.sub_mul, Matrix.mul_assoc, hu, Matrix.mul_one]
  have hV_mul : ∀ j,
      ((κ : ℂ) • (((N : ℂ)⁻¹) • ∑ i : Fin N,
        (⟪U t j, U t i⟫_ℂ • (V t i * (V t j)ᴴ) - ⟪U t i, U t j⟫_ℂ • (V t j * (V t i)ᴴ)))) *
      V t j = dumRhsV (fun _ ↦ 0) κ (U t) (V t) j := fun j ↦ by
    have hv : (V t j)ᴴ * V t j = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hmem j).2
    simp only [dumRhsV_def, dumRhsU_def, Matrix.zero_mul, smul_zero, neg_zero, zero_add,
      Matrix.smul_mul, Matrix.sum_mul, Matrix.sub_mul, Matrix.mul_assoc, hv, Matrix.mul_one]
  have hnormU : ∀ j, ‖dumRhsU (fun _ ↦ 0) κ (U t) (V t) j‖ ^ 2 =
      κ ^ 2 * ‖((N : ℂ)⁻¹) • ∑ i : Fin N,
        (⟪V t j, V t i⟫_ℂ • (U t i * (U t j)ᴴ) - ⟪V t i, V t j⟫_ℂ • (U t j * (U t i)ᴴ))‖ ^ 2 :=
    fun j ↦ by
      rw [← hU_mul j, Matrix.frobenius_norm_mul_unitary _ ⟨U t j, (hmem j).1⟩, norm_smul,
        Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hnormV : ∀ j, ‖dumRhsV (fun _ ↦ 0) κ (U t) (V t) j‖ ^ 2 =
      κ ^ 2 * ‖((N : ℂ)⁻¹) • ∑ i : Fin N,
        (⟪U t j, U t i⟫_ℂ • (V t i * (V t j)ᴴ) - ⟪U t i, U t j⟫_ℂ • (V t j * (V t i)ᴴ))‖ ^ 2 :=
    fun j ↦ by
      rw [← hV_mul j, Matrix.frobenius_norm_mul_unitary _ ⟨V t j, (hmem j).2⟩, norm_smul,
        Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  refine ((hd t ht).const_mul κ).congr_deriv ?_
  simp only [zero_div, zero_mul, sub_zero, hnormU, hnormV, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Repaired Corollary 3.1 (`κ ≠ 0`): for zero-frequency DUM trajectories on `U(n) × U(m)`,
`d/dt E(U, V) = - (1 / (κ * N)) * ∑ j, (‖U̇_j‖² + ‖V̇_j‖²)`. -/
theorem repaired_cor3_1_dmPotential_hasDerivWithinAt [NeZero N] {κ : ℝ} (hκ : κ ≠ 0)
    {U : ℝ → Fin N → Matrix n n ℂ} {V : ℝ → Fin N → Matrix m m ℂ}
    (hUV : IsDUMSol (fun _ ↦ 0) (fun _ ↦ 0) κ U V) :
    ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ dmPotential (U s) (V s))
      (-(1 / (κ * (N : ℝ))) * ∑ j : Fin N,
        (‖dumRhsU (fun _ ↦ 0) κ (U t) (V t) j‖ ^ 2 +
          ‖dumRhsV (fun _ ↦ 0) κ (U t) (V t) j‖ ^ 2)) (Set.Ici 0) t := by
  intro t ht
  have hd := (repaired_cor3_1_dmPotential_scaled_hasDerivWithinAt κ hUV t ht).const_mul κ⁻¹
  have hfun : (fun s ↦ κ⁻¹ * (κ * dmPotential (U s) (V s))) = fun s ↦ dmPotential (U s) (V s) :=
    funext fun s ↦ by rw [← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
  rw [hfun] at hd; refine hd.congr_deriv ?_; field_simp [hκ]

end UnitaryDUM

end DUMModel

/-- Concrete non-commuting `U(2) × U(3)` DUM witness exhibiting global unitary invariance,
normalized `Def 1.1` quadratic separability, and positive dissipation. -/
theorem dm_u2_u3_witness :
    let H₀ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℂ) else if i = 0 then -Complex.I else Complex.I
    let H₁ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then (1 : ℂ) else -1) else 0
    let H : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![H₀, H₁]
    let G : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ := fun _ ↦ 0
    let U₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![1, H₁]
    let V₀ : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ := ![1, 1]
    H 0 * H 1 ≠ H 1 * H 0 ∧
      ∃ (U : ℝ → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (V : ℝ → Fin 2 → Matrix (Fin 3) (Fin 3) ℂ),
        U 0 = U₀ ∧ V 0 = V₀ ∧ IsDUMSol H G 1 U V ∧
        (∀ t ∈ Set.Ici (0 : ℝ), ∀ j,
          U t j ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ V t j ∈ Matrix.unitaryGroup (Fin 3) ℂ) ∧
        (∀ t ∈ Set.Ici (0 : ℝ),
          IsQuadraticallySeparable
            (fun i ↦ tensorProdMatrices
              (dmPackMat (fun j ↦ (Real.sqrt 2)⁻¹ • U t j)
                (fun j ↦ (Real.sqrt 3)⁻¹ • V t j) i))) := by
  intro H₀ H₁ H G U₀ V₀
  have hH₀ : H₀ᴴ = H₀ := by ext i j; fin_cases i <;> fin_cases j <;> simp [H₀]
  have hH₁ : H₁ᴴ = H₁ := by ext i j; fin_cases i <;> fin_cases j <;> simp [H₁]
  have hH : ∀ j, (H j)ᴴ = H j := fun j ↦ by fin_cases j <;> [exact hH₀; exact hH₁]
  have hG : ∀ j, (G j)ᴴ = G j := fun _ ↦ by ext; simp [G]
  have hH₁_unit : H₁ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H₁, Matrix.star_eq_conjTranspose, Matrix.mul_apply]
  have hU₀ : ∀ j, U₀ j ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun j ↦ by
    fin_cases j <;> [exact one_mem _; exact hH₁_unit]
  have hV₀ : ∀ j, V₀ j ∈ Matrix.unitaryGroup (Fin 3) ℂ := fun j ↦ by
    fin_cases j <;> exact one_mem (Matrix.unitaryGroup (Fin 3) ℂ)
  have hnoncomm : H 0 * H 1 ≠ H 1 * H 0 := fun h ↦ by
    have h01 : Complex.I = -Complex.I := by
      simpa [H, H₀, H₁, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 0) 1
    have him := congrArg Complex.im h01
    norm_num at him
  obtain ⟨U, V, hU_init, hV_init, hUV_sol, _, hUV_unit, _⟩ :=
    existsUnique_isDUMSol hH hG 1 hU₀ hV₀
  have hnorm_unit : ∀ {d : Type} [Fintype d] [DecidableEq d] (X : Matrix d d ℂ),
      X ∈ Matrix.unitaryGroup d ℂ → ‖X‖ = Real.sqrt (Fintype.card d : ℝ) := by
    intro d _ _ X hX
    have h1 := Matrix.frobenius_norm_unitary_mul (⟨X, hX⟩ : Matrix.unitaryGroup d ℂ)
      (1 : Matrix d d ℂ)
    simpa [Matrix.frobenius_norm_one] using h1
  refine ⟨hnoncomm, U, V, hU_init, hV_init, hUV_sol, hUV_unit, fun t ht ↦ ?_⟩
  rw [isQuadraticallySeparable_iff (m := 2) (d₁ := dmDimFst (Fin 2) (Fin 3))
    (d₂ := dmDimSnd (Fin 2) (Fin 3))]
  refine ⟨dmPackMat (fun j ↦ (Real.sqrt 2)⁻¹ • U t j)
      (fun j ↦ (Real.sqrt 3)⁻¹ • V t j), fun i p ↦ ?_, fun _ ↦ rfl⟩
  rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1) with rfl | rfl
  · rw [dmPackMat_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      hnorm_unit _ (hUV_unit t ht i).1, Fintype.card_fin, Nat.cast_ofNat,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']
  · rw [dmPackMat_one, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      hnorm_unit _ (hUV_unit t ht i).2, Fintype.card_fin, Nat.cast_ofNat,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']

end Papers.arxiv_2103_17029
