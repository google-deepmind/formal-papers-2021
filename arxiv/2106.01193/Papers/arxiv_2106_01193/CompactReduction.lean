module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Lal Bera, Sergi Julià-Farré, Maciej
   Lewenstein, Manabendra Nath Bera, "Quantum Heat Engines with Carnot Efficiency at Maximum
   Power", arXiv:2106.01193 (v3), https://arxiv.org/abs/2106.01193, DOI:
   https://doi.org/10.1103/PhysRevResearch.4.013157. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2106_01193.OneStepCycle

/-!
# Compact Working+Battery Reduction, SLTO Lifting, and Appendices B–C

This module formalizes the reduction of the four-qubit working-plus-battery system
`S₁ S₂ S_{W₁} S_{W₂}` to a compact two-level system `S`, its isometric lifting into 6-body
semi-local thermal operations (SLTOs), and Appendices B and C of `arXiv:2106.01193v3` under
standard Lean axioms.

## Main declarations

- **Compact two-level reduction & 4-qubit isometry**: `qubitHamiltonian`,
  `compactSystemHamiltonian`, `qubitKetBra`, `initWorkBatIdx`, `finalWorkBatIdx`,
  `initWorkBatState`, `finalWorkBatState`, `compactSystemIsometry`,
  `compactSystemIsometry_conjTranspose_mul_self`, `compactSystemIsometry_conj_qubitKetBra_zero`,
  `compactSystemIsometry_conj_qubitKetBra_one`, `compactSystemIsometry_intertwine_hamiltonian`,
  `compactSystemIsometry_mul_weightedHamiltonian`.
- **Appendix B reversible engine operation & SLTO lift**: `pureStateFreeEntropyDist`,
  `sixBody_block_clausius_and_carnot_work`, `compactTotalHamiltonian`,
  `compactBathWeightedHamiltonian`, `liftCompactUnitaryToSLTO`,
  `liftCompactUnitaryToSLTO_mem_unitaryGroup`, `isSLTOUnitary_liftCompactUnitaryToSLTO`,
  `sltoChannel_liftCompactUnitaryToSLTO`, `liftCompactUnitaryToSLTO_conj_initWorkBatState`.
- **Appendix C microcanonical degeneracy conservation & counterexample**:
  `microcanonical_degeneracy_eq_iff_weighted_energy`, `microcanonical_positive_work_compatible`,
  `exists_degeneracy_eq_not_same_beta_sum`.

## Source correspondence

`QuantSup_PowerEff_PRR_V22.tex` (`arXiv:2106.01193v3`):
- Section III, `\label{eq:OverAllST}`.
- Appendix B (`\label{eq:OveralAllTrans}`–`\label{eq:maxWork}`) & Appendix C.

## Formalization Notes

In Appendix C (lines 385–387), the unnumbered display preceding the final weighted-energy
balance writes `\beta_1 (E_2' - E_2)` instead of `\beta_2 (E_2' - E_2)`. Theorem
`exists_degeneracy_eq_not_same_beta_sum` exhibits a `HasExpDegeneracyScaling` counterexample, and
`microcanonical_degeneracy_eq_iff_weighted_energy` proves the sharp `\beta_2` equivalence.
-/

public section

namespace Papers.arxiv_2106_01193

noncomputable section

open scoped ComplexOrder Kronecker Matrix

/-! ### 1. Four-Qubit Reduction, SLTO Lifting, and Appendices B–C -/

section CompactReductionAndAppendices

/-- Qubit Hamiltonian `a |1⟩⟨1|` on `Fin 2`. -/
def qubitHamiltonian (a : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i : Fin 2 ↦ if i = 1 then (a : ℂ) else 0
theorem qubitHamiltonian_def (a : ℝ) : qubitHamiltonian a =
    Matrix.diagonal fun i : Fin 2 ↦ if i = 1 then (a : ℂ) else 0 := by rfl
@[simp, grind =] theorem qubitHamiltonian_apply (a : ℝ) (i j : Fin 2) : qubitHamiltonian a i j =
    if i = j then (if i = 1 then (a : ℂ) else 0) else 0 := by
  rw [qubitHamiltonian_def, Matrix.diagonal_apply]
theorem isHermitian_qubitHamiltonian (a : ℝ) : (qubitHamiltonian a).IsHermitian :=
  Matrix.isHermitian_diagonal_iff.mpr fun i ↦ by split_ifs <;> simp [IsSelfAdjoint]

/-- Compact two-level working-system Hamiltonian `a₀ |0⟩⟨0| + a₁ |1⟩⟨1|` on `Fin 2`. -/
def compactSystemHamiltonian (a₀ a₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (a₀ : ℂ) else (a₁ : ℂ)
theorem compactSystemHamiltonian_def (a₀ a₁ : ℝ) : compactSystemHamiltonian a₀ a₁ =
    Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (a₀ : ℂ) else (a₁ : ℂ) := by rfl
@[simp, grind =] theorem compactSystemHamiltonian_apply (a₀ a₁ : ℝ) (i j : Fin 2) :
    compactSystemHamiltonian a₀ a₁ i j =
      if i = j then (if i = 0 then (a₀ : ℂ) else (a₁ : ℂ)) else 0 := by
  rw [compactSystemHamiltonian_def, Matrix.diagonal_apply]
theorem isHermitian_compactSystemHamiltonian (a₀ a₁ : ℝ) :
    (compactSystemHamiltonian a₀ a₁).IsHermitian :=
  Matrix.isHermitian_diagonal_iff.mpr fun i ↦ by split_ifs <;> simp [IsSelfAdjoint]

/-- Computational-basis projector `|i⟩⟨i| = Matrix.single i i 1` on `Fin 2`. -/
def qubitKetBra (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single i i 1
theorem qubitKetBra_def (i : Fin 2) : qubitKetBra i = Matrix.single i i 1 := by rfl
@[simp, grind =] theorem qubitKetBra_apply (i j k : Fin 2) :
    qubitKetBra i j k = if i = j ∧ i = k then 1 else 0 := by
  rw [qubitKetBra_def, Matrix.single_apply]
@[simp, grind =] theorem qubitKetBra_conjTranspose (i : Fin 2) :
    (qubitKetBra i)ᴴ = qubitKetBra i := by ext j k; simp [and_comm]
theorem isHermitian_qubitKetBra (i : Fin 2) : (qubitKetBra i).IsHermitian :=
  qubitKetBra_conjTranspose i
@[simp, grind =] theorem qubitKetBra_mul_self (i : Fin 2) :
    qubitKetBra i * qubitKetBra i = qubitKetBra i := by
  rw [qubitKetBra_def, Matrix.single_mul_single_same, mul_one]
theorem qubitKetBra_mul_of_ne {i j : Fin 2} (h : i ≠ j) : qubitKetBra i * qubitKetBra j = 0 := by
  ext a b; fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp_all [Matrix.mul_apply]
@[simp, grind =] theorem trace_qubitKetBra (i : Fin 2) : (qubitKetBra i).trace = 1 := by
  rw [Matrix.trace, Fintype.sum_eq_single i] <;> simp [eq_comm]
theorem posSemidef_qubitKetBra (i : Fin 2) : (qubitKetBra i).PosSemidef := by
  simpa [qubitKetBra_conjTranspose, mul_one, qubitKetBra_mul_self] using
    (Matrix.PosSemidef.one : (1 : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef).mul_mul_conjTranspose_same
      (qubitKetBra i)
/-- Projectors `|0⟩⟨0|` and `|1⟩⟨1|` are density matrices. -/
theorem isDensityMatrix_qubitKetBra (i : Fin 2) : (qubitKetBra i).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_qubitKetBra i, trace_qubitKetBra i⟩
@[simp, grind =] theorem trace_qubitKetBra_zero_mul_compactSystemHamiltonian (a₀ a₁ : ℝ) :
    (qubitKetBra 0 * compactSystemHamiltonian a₀ a₁).trace = (a₀ : ℂ) := by
  rw [Matrix.trace, Fin.sum_univ_two]; simp [Matrix.mul_apply]
@[simp, grind =] theorem trace_qubitKetBra_one_mul_compactSystemHamiltonian (a₀ a₁ : ℝ) :
    (qubitKetBra 1 * compactSystemHamiltonian a₀ a₁).trace = (a₁ : ℂ) := by
  rw [Matrix.trace, Fin.sum_univ_two]; simp [Matrix.mul_apply]

/-- Initial 4-qubit working-plus-battery basis index `|0, 1, 0, 0⟩`. -/
def initWorkBatIdx : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) := ((0, 1), (0, 0))
theorem initWorkBatIdx_def : initWorkBatIdx = ((0, 1), (0, 0)) := by rfl
/-- Final 4-qubit working-plus-battery basis index `|1, 0, 1, 1⟩`. -/
def finalWorkBatIdx : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) := ((1, 0), (1, 1))
theorem finalWorkBatIdx_def : finalWorkBatIdx = ((1, 0), (1, 1)) := by rfl
/-- Initial 4-qubit state `(|0⟩⟨0| ⊗ |1⟩⟨1|) ⊗ (|0⟩⟨0| ⊗ |0⟩⟨0|)`. -/
def initWorkBatState :
    Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  (qubitKetBra 0 ⊗ₖ qubitKetBra 1) ⊗ₖ (qubitKetBra 0 ⊗ₖ qubitKetBra 0)
theorem initWorkBatState_def : initWorkBatState =
    (qubitKetBra 0 ⊗ₖ qubitKetBra 1) ⊗ₖ (qubitKetBra 0 ⊗ₖ qubitKetBra 0) := by rfl
/-- Final 4-qubit state `(|1⟩⟨1| ⊗ |0⟩⟨0|) ⊗ (|1⟩⟨1| ⊗ |1⟩⟨1|)`. -/
def finalWorkBatState :
    Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  (qubitKetBra 1 ⊗ₖ qubitKetBra 0) ⊗ₖ (qubitKetBra 1 ⊗ₖ qubitKetBra 1)
theorem finalWorkBatState_def : finalWorkBatState =
    (qubitKetBra 1 ⊗ₖ qubitKetBra 0) ⊗ₖ (qubitKetBra 1 ⊗ₖ qubitKetBra 1) := by rfl

/-- Isometric embedding `V : ℂ² → (ℂ² ⊗ ℂ²) ⊗ (ℂ² ⊗ ℂ²)` sending `|0⟩ ↦ |0,1,0,0⟩`,
`|1⟩ ↦ |1,0,1,1⟩`. -/
def compactSystemIsometry : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (Fin 2) ℂ :=
  Matrix.of fun w i ↦
    if i = 0 then (if w = initWorkBatIdx then 1 else 0) else (if w = finalWorkBatIdx then 1 else 0)
theorem compactSystemIsometry_def : compactSystemIsometry = Matrix.of fun w i ↦
    if i = 0 then (if w = initWorkBatIdx then 1 else 0)
    else (if w = finalWorkBatIdx then 1 else 0) := by rfl
@[simp, grind =] theorem compactSystemIsometry_apply
    (w : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (i : Fin 2) : compactSystemIsometry w i =
      if i = 0 then (if w = initWorkBatIdx then 1 else 0)
      else (if w = finalWorkBatIdx then 1 else 0) := by rfl

private lemma initWorkBatIdx_ne_finalWorkBatIdx : initWorkBatIdx ≠ finalWorkBatIdx := by decide

/-- `compactSystemIsometry` is an isometry: `Vᴴ * V = 1`. -/
@[simp, grind =] theorem compactSystemIsometry_conjTranspose_mul_self :
    compactSystemIsometryᴴ * compactSystemIsometry = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]; fin_cases i <;> fin_cases j
  · rw [Fintype.sum_eq_single initWorkBatIdx] <;> simp +contextual
  · exact Finset.sum_eq_zero fun w _ ↦ by
      by_cases hw : w = initWorkBatIdx <;> simp [hw, initWorkBatIdx_ne_finalWorkBatIdx]
  · exact Finset.sum_eq_zero fun w _ ↦ by
      by_cases hw : w = initWorkBatIdx <;> simp [hw, initWorkBatIdx_ne_finalWorkBatIdx]
  · rw [Fintype.sum_eq_single finalWorkBatIdx] <;> simp +contextual

private lemma compactSystemIsometry_conj_single (i : Fin 2)
    (idx : (Fin 2 × Fin 2) × (Fin 2 × Fin 2))
    (hidx : ∀ w, compactSystemIsometry w i = if w = idx then 1 else 0) :
    compactSystemIsometry * qubitKetBra i * compactSystemIsometryᴴ = Matrix.single idx idx 1 := by
  ext w w'; rw [Matrix.mul_apply, Fintype.sum_eq_single i]
  · rw [Matrix.mul_apply, Fintype.sum_eq_single i]
    · simp only [qubitKetBra_apply, and_self, ↓reduceIte, mul_one, Matrix.conjTranspose_apply,
        hidx, Matrix.single_apply]
      by_cases hw : w = idx <;> by_cases hw' : w' = idx <;> simp [hw, hw', Ne.symm]
    · intro k hk; simp [hk.symm]
  · intro k hk; rw [Matrix.mul_apply]
    exact mul_eq_zero_of_left (Finset.sum_eq_zero fun _ _ ↦ by simp [hk.symm]) _

/-- Conjugating `|0⟩⟨0|` by `compactSystemIsometry` recovers `initWorkBatState`. -/
theorem compactSystemIsometry_conj_qubitKetBra_zero :
    compactSystemIsometry * qubitKetBra 0 * compactSystemIsometryᴴ = initWorkBatState := by
  rw [compactSystemIsometry_conj_single 0 initWorkBatIdx (fun _ ↦ by simp)]
  ext ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩
  simp [initWorkBatState_def, initWorkBatIdx_def, Matrix.kroneckerMap_apply,
    Matrix.single_apply, Prod.ext_iff]; grind

/-- Conjugating `|1⟩⟨1|` by `compactSystemIsometry` recovers `finalWorkBatState`. -/
theorem compactSystemIsometry_conj_qubitKetBra_one :
    compactSystemIsometry * qubitKetBra 1 * compactSystemIsometryᴴ = finalWorkBatState := by
  rw [compactSystemIsometry_conj_single 1 finalWorkBatIdx (fun _ ↦ by simp)]
  ext ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩
  simp [finalWorkBatState_def, finalWorkBatIdx_def, Matrix.kroneckerMap_apply,
    Matrix.single_apply, Prod.ext_iff]; grind

private lemma kroneckerSum_diagonal_local {m n : Type*} [DecidableEq m] [DecidableEq n]
    (d₁ : m → ℂ) (d₂ : n → ℂ) : Matrix.kroneckerSum (Matrix.diagonal d₁) (Matrix.diagonal d₂) =
      Matrix.diagonal fun ij : m × n ↦ d₁ ij.1 + d₂ ij.2 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  by_cases h₁ : i₁ = j₁ <;> by_cases h₂ : i₂ = j₂ <;>
    simp [Matrix.kroneckerSum_apply, Prod.ext_iff, h₁, h₂]

private lemma smul_diagonal_real_local {m : Type*} [DecidableEq m] (c : ℝ) (d : m → ℂ) :
    c • Matrix.diagonal d = Matrix.diagonal fun i ↦ c • d i := by
  ext i j; simp [Matrix.diagonal_apply, apply_ite (c • ·)]

/-- Exact operator intertwining of the 4-qubit working+battery Hamiltonian with
`compactSystemHamiltonian a (a + EW₁ + EW₂)`. -/
theorem compactSystemIsometry_mul_hamiltonian (a EW₁ EW₂ : ℝ) :
    Matrix.kroneckerSum (Matrix.kroneckerSum (qubitHamiltonian a) (qubitHamiltonian a))
        (Matrix.kroneckerSum (qubitHamiltonian EW₁) (qubitHamiltonian EW₂)) *
      compactSystemIsometry =
    compactSystemIsometry * compactSystemHamiltonian a (a + EW₁ + EW₂) := by
  simp only [qubitHamiltonian_def, compactSystemHamiltonian_def, kroneckerSum_diagonal_local]
  ext w j; rw [Matrix.diagonal_mul, Matrix.mul_diagonal]; fin_cases j
  · by_cases hw : w = ((0, 1), (0, 0))
    · subst hw; simp [initWorkBatIdx_def]
    · simp [initWorkBatIdx_def, hw]
  · by_cases hw : w = ((1, 0), (1, 1))
    · subst hw; simp [finalWorkBatIdx_def, add_assoc]
    · simp [finalWorkBatIdx_def, hw]

/-- Isometric compression of the 4-qubit working+battery Hamiltonian recovers
`compactSystemHamiltonian a (a + EW₁ + EW₂)`. -/
theorem compactSystemIsometry_intertwine_hamiltonian (a EW₁ EW₂ : ℝ) :
    compactSystemIsometryᴴ *
      Matrix.kroneckerSum (Matrix.kroneckerSum (qubitHamiltonian a) (qubitHamiltonian a))
        (Matrix.kroneckerSum (qubitHamiltonian EW₁) (qubitHamiltonian EW₂)) *
      compactSystemIsometry = compactSystemHamiltonian a (a + EW₁ + EW₂) := by
  rw [Matrix.mul_assoc, compactSystemIsometry_mul_hamiltonian, ← Matrix.mul_assoc,
    compactSystemIsometry_conjTranspose_mul_self, one_mul]

/-- Under `(β₂ - β₁) * a = β₁ * EW₁ + β₂ * EW₂`, `compactSystemIsometry` maps into the `(β₂ * a)`
eigenspace of the 4-qubit weighted Hamiltonian. -/
theorem compactSystemIsometry_mul_weightedHamiltonian {β₁ β₂ a EW₁ EW₂ : ℝ}
    (hrev : (β₂ - β₁) * a = β₁ * EW₁ + β₂ * EW₂) :
    Matrix.kroneckerSum
        (Matrix.kroneckerSum (β₁ • qubitHamiltonian a) (β₂ • qubitHamiltonian a))
        (Matrix.kroneckerSum (β₁ • qubitHamiltonian EW₁) (β₂ • qubitHamiltonian EW₂)) *
      compactSystemIsometry =
    compactSystemIsometry * ((β₂ * a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hbalC : (β₁ : ℂ) * (a : ℂ) + ((β₁ : ℂ) * (EW₁ : ℂ) + (β₂ : ℂ) * (EW₂ : ℂ)) =
      (β₂ : ℂ) * (a : ℂ) := by
    simpa [Complex.ofReal_add, Complex.ofReal_mul] using
      congrArg Complex.ofReal (by linarith : β₁ * a + (β₁ * EW₁ + β₂ * EW₂) = β₂ * a)
  simp only [qubitHamiltonian_def, smul_diagonal_real_local, kroneckerSum_diagonal_local]
  ext w j; rw [Matrix.diagonal_mul, Matrix.mul_smul, Matrix.mul_one]; fin_cases j
  · by_cases hw : w = ((0, 1), (0, 0))
    · subst hw; simp [initWorkBatIdx_def, Complex.real_smul]
    · simp [initWorkBatIdx_def, hw]
  · by_cases hw : w = ((1, 0), (1, 1))
    · subst hw; simpa [finalWorkBatIdx_def, Complex.real_smul, add_assoc] using hbalC
    · simp [finalWorkBatIdx_def, hw]

/-- Pure-state free-entropy distance `S_d(ρ_{S₁₂} → σ_{S₁₂}) = (β₂ - β₁) a`. -/
def pureStateFreeEntropyDist (β₁ β₂ a : ℝ) : ℝ := (β₂ - β₁) * a
theorem pureStateFreeEntropyDist_def (β₁ β₂ a : ℝ) :
    pureStateFreeEntropyDist β₁ β₂ a = (β₂ - β₁) * a := by rfl
@[simp, grind =] theorem pureStateFreeEntropyDist_apply (β₁ β₂ a : ℝ) :
    pureStateFreeEntropyDist β₁ β₂ a = (β₂ - β₁) * a := by rfl
theorem pureStateFreeEntropyDist_pos {β₁ β₂ a : ℝ} (hβ : β₁ < β₂) (ha : 0 < a) :
    0 < pureStateFreeEntropyDist β₁ β₂ a := by
  rw [pureStateFreeEntropyDist_def]; exact mul_pos (sub_pos.mpr hβ) ha

/-- **Appendix B block conservation, Clausius equality, and Carnot work equivalence**. -/
theorem sixBody_block_clausius_and_carnot_work
    {β₁ β₂ a EB₁ EB₂ EB₁' EB₂' EW₁ EW₂ : ℝ}
    (hrev : pureStateFreeEntropyDist β₁ β₂ a = β₁ * EW₁ + β₂ * EW₂) :
    (β₁ * EB₁ + β₂ * (EB₂ + a) = β₁ * ((EB₁' + a) + EW₁) + β₂ * (EB₂' + EW₂) ↔
      β₁ * (EB₁ - EB₁') + β₂ * (EB₂ - EB₂') = 0) ∧
    (EB₁ + (EB₂ + a) = (EB₁' + a) + EB₂' + EW₁ + EW₂ ↔
      EW₁ + EW₂ = (EB₁ - EB₁') + (EB₂ - EB₂')) ∧
    (0 < β₁ → β₁ < β₂ → 0 < EW₁ + EW₂ →
      β₁ * EB₁ + β₂ * (EB₂ + a) = β₁ * ((EB₁' + a) + EW₁) + β₂ * (EB₂' + EW₂) →
      EB₁ + (EB₂ + a) = (EB₁' + a) + EB₂' + EW₁ + EW₂ →
      0 < EB₁ - EB₁' ∧ (EW₁ + EW₂) / (EB₁ - EB₁') = carnotEfficiency β₁ β₂) := by
  rw [pureStateFreeEntropyDist_def] at hrev
  refine ⟨⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩,
    ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩, fun hβ₁ hβ hW hwt heng ↦ ?_⟩
  have hβ₂ : 0 < β₂ := hβ₁.trans hβ
  have hQ₁_pos : 0 < EB₁ - EB₁' := pos_of_mul_pos_right
    ((by nlinarith : (β₂ - β₁) * (EB₁ - EB₁') = β₂ * (EW₁ + EW₂)) ▸ mul_pos hβ₂ hW)
    (sub_pos.mpr hβ).le
  refine ⟨hQ₁_pos, ?_⟩; rw [carnotEfficiency_def]; field_simp [hQ₁_pos.ne', hβ₂.ne']; nlinarith

section CompactHamiltoniansAndLift

variable {B₁ B₂ : Type*} [DecidableEq B₁] [DecidableEq B₂]

/-- Total Hamiltonian `H_{B₁} + H_{B₂} + H_S` on `(B₁ × B₂) × Fin 2`. -/
def compactTotalHamiltonian (HB₁ : Matrix B₁ B₁ ℂ) (HB₂ : Matrix B₂ B₂ ℂ) (a₀ a₁ : ℝ) :
    Matrix ((B₁ × B₂) × Fin 2) ((B₁ × B₂) × Fin 2) ℂ :=
  Matrix.kroneckerSum (Matrix.kroneckerSum HB₁ HB₂) (compactSystemHamiltonian a₀ a₁)
theorem compactTotalHamiltonian_def (HB₁ : Matrix B₁ B₁ ℂ) (HB₂ : Matrix B₂ B₂ ℂ) (a₀ a₁ : ℝ) :
    compactTotalHamiltonian HB₁ HB₂ a₀ a₁ =
      Matrix.kroneckerSum (Matrix.kroneckerSum HB₁ HB₂) (compactSystemHamiltonian a₀ a₁) := by rfl
theorem isHermitian_compactTotalHamiltonian {HB₁ : Matrix B₁ B₁ ℂ} {HB₂ : Matrix B₂ B₂ ℂ}
    (hHB₁ : HB₁.IsHermitian) (hHB₂ : HB₂.IsHermitian) (a₀ a₁ : ℝ) :
    (compactTotalHamiltonian HB₁ HB₂ a₀ a₁).IsHermitian :=
  (hHB₁.kroneckerSum hHB₂).kroneckerSum (isHermitian_compactSystemHamiltonian a₀ a₁)

/-- Bath weighted-energy Hamiltonian `(β₁ H_{B₁} + β₂ H_{B₂}) ⊗ 1_S` on `(B₁ × B₂) × Fin 2`. -/
def compactBathWeightedHamiltonian (HB₁ : Matrix B₁ B₁ ℂ) (HB₂ : Matrix B₂ B₂ ℂ) (β₁ β₂ : ℝ) :
    Matrix ((B₁ × B₂) × Fin 2) ((B₁ × B₂) × Fin 2) ℂ :=
  Matrix.kroneckerSum (β₁ • HB₁) (β₂ • HB₂) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
theorem compactBathWeightedHamiltonian_def (HB₁ : Matrix B₁ B₁ ℂ) (HB₂ : Matrix B₂ B₂ ℂ)
    (β₁ β₂ : ℝ) : compactBathWeightedHamiltonian HB₁ HB₂ β₁ β₂ =
      Matrix.kroneckerSum (β₁ • HB₁) (β₂ • HB₂) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by rfl
theorem isHermitian_compactBathWeightedHamiltonian {HB₁ : Matrix B₁ B₁ ℂ} {HB₂ : Matrix B₂ B₂ ℂ}
    (hHB₁ : HB₁.IsHermitian) (hHB₂ : HB₂.IsHermitian) (β₁ β₂ : ℝ) :
    (compactBathWeightedHamiltonian HB₁ HB₂ β₁ β₂).IsHermitian :=
  ((hHB₁.smul (IsSelfAdjoint.all β₁)).kroneckerSum
    (hHB₂.smul (IsSelfAdjoint.all β₂))).kronecker Matrix.isHermitian_one

/-- Isometric lifting of a compact unitary `U` to the full 6-body SLTO space. -/
def liftCompactUnitaryToSLTO [Fintype B₁] [Fintype B₂]
    (U : Matrix ((B₁ × B₂) × Fin 2) ((B₁ × B₂) × Fin 2) ℂ) :
    Matrix ((B₁ × B₂) × ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)))
      ((B₁ × B₂) × ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))) ℂ :=
  ((1 : Matrix (B₁ × B₂) (B₁ × B₂) ℂ) ⊗ₖ compactSystemIsometry) * U *
      ((1 : Matrix (B₁ × B₂) (B₁ × B₂) ℂ) ⊗ₖ compactSystemIsometryᴴ) +
    (1 - ((1 : Matrix (B₁ × B₂) (B₁ × B₂) ℂ) ⊗ₖ
      (compactSystemIsometry * compactSystemIsometryᴴ)))
theorem liftCompactUnitaryToSLTO_def [Fintype B₁] [Fintype B₂]
    (U : Matrix ((B₁ × B₂) × Fin 2) ((B₁ × B₂) × Fin 2) ℂ) :
    liftCompactUnitaryToSLTO U =
      ((1 : Matrix (B₁ × B₂) (B₁ × B₂) ℂ) ⊗ₖ compactSystemIsometry) * U *
          ((1 : Matrix (B₁ × B₂) (B₁ × B₂) ℂ) ⊗ₖ compactSystemIsometryᴴ) +
        (1 - ((1 : Matrix (B₁ × B₂) (B₁ × B₂) ℂ) ⊗ₖ
          (compactSystemIsometry * compactSystemIsometryᴴ))) := by rfl

section FiniteLift

variable [Fintype B₁] [Fintype B₂]

private lemma lift_V_rels :
    let Vf := (1 : Matrix (B₁ × B₂) (B₁ × B₂) ℂ) ⊗ₖ compactSystemIsometry
    let Vfh := (1 : Matrix (B₁ × B₂) (B₁ × B₂) ℂ) ⊗ₖ compactSystemIsometryᴴ
    let Pf := (1 : Matrix (B₁ × B₂) (B₁ × B₂) ℂ) ⊗ₖ
      (compactSystemIsometry * compactSystemIsometryᴴ)
    Vfᴴ = Vfh ∧ Vfhᴴ = Vf ∧ Vfh * Vf = 1 ∧ Vf * Vfh = Pf ∧ Pfᴴ = Pf ∧
      Pf * Pf = Pf ∧ (1 - Pf) * Vf = 0 ∧ Vfh * (1 - Pf) = 0 := by
  intro Vf Vfh Pf
  have h1 : Vfᴴ = Vfh := by rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  have h2 : Vfhᴴ = Vf := by rw [← h1, Matrix.conjTranspose_conjTranspose]
  have h3 : Vfh * Vf = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, compactSystemIsometry_conjTranspose_mul_self,
      Matrix.one_kronecker_one]
  have h4 : Vf * Vfh = Pf := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have h5 : Pf * Vf = Vf := by rw [← h4, Matrix.mul_assoc Vf Vfh Vf, h3, Matrix.mul_one]
  have h6 : Vfh * Pf = Vfh := by rw [← h4, ← Matrix.mul_assoc Vfh Vf Vfh, h3, Matrix.one_mul]
  refine ⟨h1, h2, h3, h4, by rw [← h4, Matrix.conjTranspose_mul, h2, h1],
    by rw [← h4, Matrix.mul_assoc Vf Vfh (Vf * Vfh), ← Matrix.mul_assoc Vfh Vf Vfh, h3,
      Matrix.one_mul],
    by rw [Matrix.sub_mul, Matrix.one_mul, h5, sub_self],
    by rw [Matrix.mul_sub, Matrix.mul_one, h6, sub_self]⟩

private lemma lift_conj_sub_adj (U : Matrix ((B₁ × B₂) × Fin 2) ((B₁ × B₂) × Fin 2) ℂ) :
    let Vf := (1 : Matrix (B₁ × B₂) (B₁ × B₂) ℂ) ⊗ₖ compactSystemIsometry
    let Vfh := (1 : Matrix (B₁ × B₂) (B₁ × B₂) ℂ) ⊗ₖ compactSystemIsometryᴴ
    let Pf := (1 : Matrix (B₁ × B₂) (B₁ × B₂) ℂ) ⊗ₖ
      (compactSystemIsometry * compactSystemIsometryᴴ)
    (Vf * U * Vfh + (1 - Pf))ᴴ = Vf * Uᴴ * Vfh + (1 - Pf) := by
  intro Vf Vfh Pf
  obtain ⟨h1, h2, _, _, h5, _⟩ := lift_V_rels (B₁ := B₁) (B₂ := B₂)
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, h5,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, h2, h1, Matrix.mul_assoc]

/-- Unitarity of `liftCompactUnitaryToSLTO U` for unitary `U`. -/
theorem liftCompactUnitaryToSLTO_mem_unitaryGroup
    {U : Matrix ((B₁ × B₂) × Fin 2) ((B₁ × B₂) × Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup ((B₁ × B₂) × Fin 2) ℂ) :
    liftCompactUnitaryToSLTO U ∈
      Matrix.unitaryGroup ((B₁ × B₂) × ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, liftCompactUnitaryToSLTO_def]
  obtain ⟨_, _, hVfh_Vf, hVf_Vfh, _, hPf_idem, h0L, h0R⟩ :=
    lift_V_rels (B₁ := B₁) (B₂ := B₂)
  let Vf := (1 : Matrix (B₁ × B₂) (B₁ × B₂) ℂ) ⊗ₖ compactSystemIsometry
  let Vfh := (1 : Matrix (B₁ × B₂) (B₁ × B₂) ℂ) ⊗ₖ compactSystemIsometryᴴ
  let Pf := (1 : Matrix (B₁ × B₂) (B₁ × B₂) ℂ) ⊗ₖ
    (compactSystemIsometry * compactSystemIsometryᴴ)
  rw [lift_conj_sub_adj, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  have h11 : (Vf * Uᴴ * Vfh) * (Vf * U * Vfh) = Pf := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vfh Vf (U * Vfh), hVfh_Vf, Matrix.one_mul,
      ← Matrix.mul_assoc Uᴴ U Vfh, show Uᴴ * U = 1 from hU.1, Matrix.one_mul, hVf_Vfh]
  have h12 : (Vf * Uᴴ * Vfh) * (1 - Pf) = 0 := by
    rw [Matrix.mul_assoc (Vf * Uᴴ) Vfh (1 - Pf), h0R, Matrix.mul_zero]
  have h21 : (1 - Pf) * (Vf * U * Vfh) = 0 := by
    rw [← Matrix.mul_assoc (1 - Pf) (Vf * U) Vfh, ← Matrix.mul_assoc (1 - Pf) Vf U, h0L,
      Matrix.zero_mul, Matrix.zero_mul]
  have h22 : (1 - Pf) * (1 - Pf) = 1 - Pf := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hPf_idem, sub_self, sub_zero]
  rw [h11, h12, h21, h22, add_zero, zero_add, add_sub_cancel]

private lemma commute_lift_of_intertwine
    {U : Matrix ((B₁ × B₂) × Fin 2) ((B₁ × B₂) × Fin 2) ℂ}
    {AB : Matrix (B₁ × B₂) (B₁ × B₂) ℂ}
    {AW : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ}
    {AS : Matrix (Fin 2) (Fin 2) ℂ} (hAW : AW.IsHermitian) (hAS : AS.IsHermitian)
    (hint : AW * compactSystemIsometry = compactSystemIsometry * AS)
    (hcomm : Commute U (Matrix.kroneckerSum AB AS)) :
    Commute (liftCompactUnitaryToSLTO U) (Matrix.kroneckerSum AB AW) := by
  rw [Commute, SemiconjBy, liftCompactUnitaryToSLTO_def]
  let Vf := (1 : Matrix (B₁ × B₂) (B₁ × B₂) ℂ) ⊗ₖ compactSystemIsometry
  let Vfh := (1 : Matrix (B₁ × B₂) (B₁ × B₂) ℂ) ⊗ₖ compactSystemIsometryᴴ
  let Pf := (1 : Matrix (B₁ × B₂) (B₁ × B₂) ℂ) ⊗ₖ
    (compactSystemIsometry * compactSystemIsometryᴴ)
  have hint_h : compactSystemIsometryᴴ * AW = AS * compactSystemIsometryᴴ := by
    have h := congrArg Matrix.conjTranspose hint
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hAW.eq, hAS.eq] at h
  have hAW_proj : AW * (compactSystemIsometry * compactSystemIsometryᴴ) =
      (compactSystemIsometry * compactSystemIsometryᴴ) * AW := by
    rw [← Matrix.mul_assoc AW compactSystemIsometry compactSystemIsometryᴴ, hint,
      Matrix.mul_assoc compactSystemIsometry AS compactSystemIsometryᴴ, ← hint_h,
      ← Matrix.mul_assoc]
  have htot_Vf : Matrix.kroneckerSum AB AW * Vf = Vf * Matrix.kroneckerSum AB AS := by
    simp only [Vf, Matrix.kroneckerSum_def, Matrix.add_mul, Matrix.mul_add,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hint]
  have hVfh_tot : Vfh * Matrix.kroneckerSum AB AW = Matrix.kroneckerSum AB AS * Vfh := by
    simp only [Vfh, Matrix.kroneckerSum_def, Matrix.mul_add, Matrix.add_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hint_h]
  have hPf_comm : Pf * Matrix.kroneckerSum AB AW = Matrix.kroneckerSum AB AW * Pf := by
    simp only [Pf, Matrix.kroneckerSum_def, Matrix.mul_add, Matrix.add_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hAW_proj]
  have hmain : (Vf * U * Vfh) * Matrix.kroneckerSum AB AW =
      Matrix.kroneckerSum AB AW * (Vf * U * Vfh) := by
    simp only [Matrix.mul_assoc, hVfh_tot]
    rw [← Matrix.mul_assoc U (Matrix.kroneckerSum AB AS) Vfh, hcomm.eq,
      Matrix.mul_assoc (Matrix.kroneckerSum AB AS) U Vfh,
      ← Matrix.mul_assoc Vf (Matrix.kroneckerSum AB AS) (U * Vfh), ← htot_Vf]
    simp only [Matrix.mul_assoc]
  rw [add_mul, mul_add, hmain, sub_mul, mul_sub, one_mul, mul_one, hPf_comm]

/-- **6-Body SLTO Lifting Theorem**: any compact unitary `U` commuting with
`compactTotalHamiltonian HB₁ HB₂ a (a + EW₁ + EW₂)` and
`compactBathWeightedHamiltonian HB₁ HB₂ β₁ β₂` under `(β₂ - β₁) * a = β₁ * EW₁ + β₂ * EW₂`
lifts to a 6-body `IsSLTOUnitary`. -/
theorem isSLTOUnitary_liftCompactUnitaryToSLTO
    {HB₁ : Matrix B₁ B₁ ℂ} {HB₂ : Matrix B₂ B₂ ℂ} {β₁ β₂ a EW₁ EW₂ : ℝ}
    {U : Matrix ((B₁ × B₂) × Fin 2) ((B₁ × B₂) × Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup ((B₁ × B₂) × Fin 2) ℂ)
    (hcommH : Commute U (compactTotalHamiltonian HB₁ HB₂ a (a + EW₁ + EW₂)))
    (hcommK : Commute U (compactBathWeightedHamiltonian HB₁ HB₂ β₁ β₂))
    (hrev : (β₂ - β₁) * a = β₁ * EW₁ + β₂ * EW₂) :
    IsSLTOUnitary HB₁ HB₂ (qubitHamiltonian a) (qubitHamiltonian a)
      (qubitHamiltonian EW₁) (qubitHamiltonian EW₂) β₁ β₂ (liftCompactUnitaryToSLTO U) := by
  rw [isSLTOUnitary_iff]; refine ⟨liftCompactUnitaryToSLTO_mem_unitaryGroup hU, ?_, ?_⟩
  · rw [totalEngineHamiltonian_def]
    exact commute_lift_of_intertwine
      (((isHermitian_qubitHamiltonian a).kroneckerSum
        (isHermitian_qubitHamiltonian a)).kroneckerSum
        ((isHermitian_qubitHamiltonian EW₁).kroneckerSum (isHermitian_qubitHamiltonian EW₂)))
      (isHermitian_compactSystemHamiltonian a (a + EW₁ + EW₂))
      (compactSystemIsometry_mul_hamiltonian a EW₁ EW₂) (by rwa [← compactTotalHamiltonian_def])
  · rw [weightedEngineHamiltonian_def]
    have hKWB := (((isHermitian_qubitHamiltonian a).smul (IsSelfAdjoint.all β₁)).kroneckerSum
      ((isHermitian_qubitHamiltonian a).smul (IsSelfAdjoint.all β₂))).kroneckerSum
      (((isHermitian_qubitHamiltonian EW₁).smul (IsSelfAdjoint.all β₁)).kroneckerSum
        ((isHermitian_qubitHamiltonian EW₂).smul (IsSelfAdjoint.all β₂)))
    have hKS : (((β₂ * a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))).IsHermitian := by
      ext i j; by_cases hij : i = j <;> simp [hij, eq_comm]
    have hcommK' : Commute U (Matrix.kroneckerSum (Matrix.kroneckerSum (β₁ • HB₁) (β₂ • HB₂))
        ((β₂ * a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
      rw [Matrix.kroneckerSum_def, ← compactBathWeightedHamiltonian_def, Matrix.kronecker_smul,
        Matrix.one_kronecker_one]
      exact hcommK.add_right ((Commute.one_right U).smul_right _)
    exact commute_lift_of_intertwine hKWB hKS
      (compactSystemIsometry_mul_weightedHamiltonian hrev) hcommK'

/-- Unitary conjugation identity for `liftCompactUnitaryToSLTO`. -/
theorem liftCompactUnitaryToSLTO_conj_kronecker
    (U : Matrix ((B₁ × B₂) × Fin 2) ((B₁ × B₂) × Fin 2) ℂ)
    (ρB : Matrix (B₁ × B₂) (B₁ × B₂) ℂ) (σ : Matrix (Fin 2) (Fin 2) ℂ) :
    liftCompactUnitaryToSLTO U *
        (ρB ⊗ₖ (compactSystemIsometry * σ * compactSystemIsometryᴴ)) *
        (liftCompactUnitaryToSLTO U)ᴴ =
      ((1 : Matrix (B₁ × B₂) (B₁ × B₂) ℂ) ⊗ₖ compactSystemIsometry) *
        (U * (ρB ⊗ₖ σ) * Uᴴ) *
        ((1 : Matrix (B₁ × B₂) (B₁ × B₂) ℂ) ⊗ₖ compactSystemIsometryᴴ) := by
  rw [liftCompactUnitaryToSLTO_def, lift_conj_sub_adj]
  obtain ⟨_, _, hVfh_Vf, _, _, _, h0L, h0R⟩ := lift_V_rels (B₁ := B₁) (B₂ := B₂)
  let Vf := (1 : Matrix (B₁ × B₂) (B₁ × B₂) ℂ) ⊗ₖ compactSystemIsometry
  let Vfh := (1 : Matrix (B₁ × B₂) (B₁ × B₂) ℂ) ⊗ₖ compactSystemIsometryᴴ
  let Pf := (1 : Matrix (B₁ × B₂) (B₁ × B₂) ℂ) ⊗ₖ
    (compactSystemIsometry * compactSystemIsometryᴴ)
  have hstate : ρB ⊗ₖ (compactSystemIsometry * σ * compactSystemIsometryᴴ) =
      Vf * (ρB ⊗ₖ σ) * Vfh := by
    simp only [Vf, Vfh, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have h1 : (Vf * U * Vfh) * (Vf * (ρB ⊗ₖ σ) * Vfh) = Vf * U * (ρB ⊗ₖ σ) * Vfh := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vfh Vf ((ρB ⊗ₖ σ) * Vfh), hVfh_Vf, Matrix.one_mul]
  have h2 : (1 - Pf) * (Vf * (ρB ⊗ₖ σ) * Vfh) = 0 := by
    rw [← Matrix.mul_assoc (1 - Pf) (Vf * (ρB ⊗ₖ σ)) Vfh,
      ← Matrix.mul_assoc (1 - Pf) Vf (ρB ⊗ₖ σ), h0L, Matrix.zero_mul, Matrix.zero_mul]
  have h3 : (Vf * U * (ρB ⊗ₖ σ) * Vfh) * (Vf * Uᴴ * Vfh) =
      Vf * (U * (ρB ⊗ₖ σ) * Uᴴ) * Vfh := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vfh Vf (Uᴴ * Vfh), hVfh_Vf, Matrix.one_mul]
  have h4 : (Vf * U * (ρB ⊗ₖ σ) * Vfh) * (1 - Pf) = 0 := by
    rw [Matrix.mul_assoc (Vf * U * (ρB ⊗ₖ σ)) Vfh (1 - Pf), h0R, Matrix.mul_zero]
  rw [hstate, Matrix.add_mul, h1, h2, add_zero, Matrix.mul_add, h3, h4, add_zero]

private lemma partialTraceLeft_isometry_conj
    (X : Matrix ((B₁ × B₂) × Fin 2) ((B₁ × B₂) × Fin 2) ℂ) :
    Matrix.partialTraceLeft
        (((1 : Matrix (B₁ × B₂) (B₁ × B₂) ℂ) ⊗ₖ compactSystemIsometry) * X *
          ((1 : Matrix (B₁ × B₂) (B₁ × B₂) ℂ) ⊗ₖ compactSystemIsometryᴴ)) =
      compactSystemIsometry * Matrix.partialTraceLeft X * compactSystemIsometryᴴ := by
  ext w w'; rw [Matrix.partialTraceLeft_apply]
  have hentry : ∀ b : B₁ × B₂,
      (((1 : Matrix (B₁ × B₂) (B₁ × B₂) ℂ) ⊗ₖ compactSystemIsometry) * X *
        ((1 : Matrix (B₁ × B₂) (B₁ × B₂) ℂ) ⊗ₖ compactSystemIsometryᴴ)) (b, w) (b, w') =
      ∑ j : Fin 2, ∑ i : Fin 2,
        compactSystemIsometry w i * X (b, i) (b, j) * compactSystemIsometryᴴ j w' := fun b ↦ by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single b]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single b]
      · simp [Matrix.kroneckerMap_apply, add_mul, ite_mul, zero_mul]
      · intro b' hb'; simp [Matrix.kroneckerMap_apply, hb'.symm]
    · intro b' hb'; simp [Matrix.kroneckerMap_apply, hb']
  simp_rw [hentry]; rw [Finset.sum_comm]
  simp only [Matrix.mul_apply, Matrix.partialTraceLeft_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm

/-- **SLTO Channel Intertwining**: `sltoChannel` of `liftCompactUnitaryToSLTO U` on embedded
states intertwines with `sltoChannel` of `U`. -/
theorem sltoChannel_liftCompactUnitaryToSLTO
    (HB₁ : Matrix B₁ B₁ ℂ) (HB₂ : Matrix B₂ B₂ ℂ) (β₁ β₂ : ℝ)
    (U : Matrix ((B₁ × B₂) × Fin 2) ((B₁ × B₂) × Fin 2) ℂ) (σ : Matrix (Fin 2) (Fin 2) ℂ) :
    sltoChannel HB₁ HB₂ β₁ β₂ (liftCompactUnitaryToSLTO U)
        (compactSystemIsometry * σ * compactSystemIsometryᴴ) =
      compactSystemIsometry * sltoChannel HB₁ HB₂ β₁ β₂ U σ * compactSystemIsometryᴴ := by
  rw [sltoChannel_def, sltoChannel_def, liftCompactUnitaryToSLTO_conj_kronecker,
    partialTraceLeft_isometry_conj]

/-- When `U` maps `|0⟩⟨0|` to `|1⟩⟨1|` under `sltoChannel`, `liftCompactUnitaryToSLTO U` maps
`initWorkBatState` to `finalWorkBatState`. -/
theorem sltoChannel_liftCompactUnitaryToSLTO_initWorkBatState
    (HB₁ : Matrix B₁ B₁ ℂ) (HB₂ : Matrix B₂ B₂ ℂ) (β₁ β₂ : ℝ)
    {U : Matrix ((B₁ × B₂) × Fin 2) ((B₁ × B₂) × Fin 2) ℂ}
    (hch : sltoChannel HB₁ HB₂ β₁ β₂ U (qubitKetBra 0) = qubitKetBra 1) :
    sltoChannel HB₁ HB₂ β₁ β₂ (liftCompactUnitaryToSLTO U) initWorkBatState =
      finalWorkBatState := by
  rw [← compactSystemIsometry_conj_qubitKetBra_zero, sltoChannel_liftCompactUnitaryToSLTO, hch,
    compactSystemIsometry_conj_qubitKetBra_one]

/-- When `U * (ρB ⊗ₖ |0⟩⟨0|) * Uᴴ = τB ⊗ₖ |1⟩⟨1|`, `liftCompactUnitaryToSLTO U` maps
`ρB ⊗ₖ initWorkBatState` to `τB ⊗ₖ finalWorkBatState`. -/
theorem liftCompactUnitaryToSLTO_conj_initWorkBatState
    {U : Matrix ((B₁ × B₂) × Fin 2) ((B₁ × B₂) × Fin 2) ℂ}
    {ρB τB : Matrix (B₁ × B₂) (B₁ × B₂) ℂ}
    (hU : U * (ρB ⊗ₖ qubitKetBra 0) * Uᴴ = τB ⊗ₖ qubitKetBra 1) :
    liftCompactUnitaryToSLTO U * (ρB ⊗ₖ initWorkBatState) * (liftCompactUnitaryToSLTO U)ᴴ =
      τB ⊗ₖ finalWorkBatState := by
  rw [← compactSystemIsometry_conj_qubitKetBra_zero, liftCompactUnitaryToSLTO_conj_kronecker, hU,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one,
    compactSystemIsometry_conj_qubitKetBra_one]

end FiniteLift

end CompactHamiltoniansAndLift

/-- **Appendix C (Repaired Microcanonical Degeneracy Conservation)**. -/
theorem microcanonical_degeneracy_eq_iff_weighted_energy
    {gB : ℝ × ℝ → ℝ} {β₁ β₂ : ℝ} {ℰ : Set (ℝ × ℝ)}
    (hg : HasExpDegeneracyScaling gB β₁ β₂ ℰ)
    {EB₁ ES₁ EB₂ ES₂ EB₁' ES₁' EB₂' ES₂' : ℝ}
    (hE : (EB₁ + ES₁, EB₂ + ES₂) ∈ ℰ) (hE' : (EB₁' + ES₁', EB₂' + ES₂') ∈ ℰ) :
    gB (EB₁ + ES₁, EB₂ + ES₂) = gB (EB₁' + ES₁', EB₂' + ES₂') ↔
      β₁ * ((EB₁' - EB₁) + (ES₁' - ES₁)) + β₂ * ((EB₂' - EB₂) + (ES₂' - ES₂)) = 0 := by
  have h1 : EB₁' + ES₁' = (EB₁ + ES₁) + ((EB₁' - EB₁) + (ES₁' - ES₁)) := by ring
  have h2 : EB₂' + ES₂' = (EB₂ + ES₂) + ((EB₂' - EB₂) + (ES₂' - ES₂)) := by ring
  rw [eq_comm, h1, h2]
  exact degeneracy_eq_iff_weighted_energy_eq_zero hg hE (by rwa [← h1, ← h2])

/-- Compatibility of microcanonical degeneracy conservation with strictly positive extracted work
`W_ext = -((E₁' - E₁) + (E₂' - E₂)) > 0` whenever `0 < β₁ < β₂` and `E₁' < E₁`. -/
theorem microcanonical_positive_work_compatible
    {gB : ℝ × ℝ → ℝ} {β₁ β₂ : ℝ} {ℰ : Set (ℝ × ℝ)}
    (hg : HasExpDegeneracyScaling gB β₁ β₂ ℰ) (hβ₁ : 0 < β₁) (hβ : β₁ < β₂)
    {E₁ E₂ E₁' E₂' : ℝ} (hE : (E₁, E₂) ∈ ℰ) (hE' : (E₁', E₂') ∈ ℰ)
    (hdeg : gB (E₁, E₂) = gB (E₁', E₂')) (hdrop : E₁' < E₁) :
    0 < -((E₁' - E₁) + (E₂' - E₂)) := by
  have h1 : E₁' = E₁ + (E₁' - E₁) := by ring
  have h2 : E₂' = E₂ + (E₂' - E₂) := by ring
  have hw : β₁ * (E₁' - E₁) + β₂ * (E₂' - E₂) = 0 :=
    (degeneracy_eq_iff_weighted_energy_eq_zero hg hE (by rwa [← h1, ← h2])).mp
      (by rw [← h1, ← h2]; exact hdeg.symm)
  exact pos_of_mul_pos_right ((by linarith :
    β₂ * (-((E₁' - E₁) + (E₂' - E₂))) = (β₂ - β₁) * (E₁ - E₁')) ▸
    mul_pos (sub_pos.mpr hβ) (sub_pos.mpr hdrop)) (hβ₁.trans hβ).le

/-- **Counterexample to Appendix C unnumbered `\beta_1` exponent typo**. -/
theorem exists_degeneracy_eq_not_same_beta_sum :
    ∃ (gB : ℝ × ℝ → ℝ) (β₁ β₂ E₁ E₂ E₁' E₂' : ℝ) (ℰ : Set (ℝ × ℝ)),
      0 < β₁ ∧ β₁ < β₂ ∧ HasExpDegeneracyScaling gB β₁ β₂ ℰ ∧
      (E₁, E₂) ∈ ℰ ∧ (E₁', E₂') ∈ ℰ ∧ gB (E₁, E₂) = gB (E₁', E₂') ∧
      0 < -((E₁' - E₁) + (E₂' - E₂)) ∧
      β₁ * (E₁' - E₁) + β₁ * (E₂' - E₂) ≠ 0 := by
  refine ⟨fun p ↦ Real.exp (1 * p.1 + 2 * p.2), 1, 2, 2, 0, 0, 1, Set.univ,
    by norm_num, by norm_num, ?_, trivial, trivial, by norm_num, by norm_num, by norm_num⟩
  rw [hasExpDegeneracyScaling_iff]
  exact ⟨fun _ _ ↦ Real.exp_pos _, fun a b d₁ d₂ _ _ ↦ by rw [← Real.exp_add]; ring_nf⟩

end CompactReductionAndAppendices

end

end Papers.arxiv_2106_01193
