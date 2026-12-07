module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Michał Białończyk, Fernando Javier Gómez-Ruiz, Adolfo del Campo,
"Uhlmann Fidelity and Fidelity Susceptibility for Integrable Spin Chains at Finite
Temperature: Exact Results", arXiv:2105.05055 (v2), https://arxiv.org/abs/2105.05055,
New J. Phys. 23, 093033 (2021), https://doi.org/10.1088/1367-2630/ac23f0.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05055.SectorHamiltonians
public import Papers.arxiv_2105_05055.ThermalFidelity
public import Papers.arxiv_2105_05055.ThermalSusceptibility

import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Full Spin-Chain Diagonalization, Canonical Gibbs State, and Uhlmann Fidelity Bridge

This module closes the end-to-end operator-theoretic bridge between the literal periodic XY spin
Hamiltonian `xySpinHamiltonian (2 * m) γ g` on `Fin (2 * m) → Fin 2` and the closed-form
partition-function, thermal Uhlmann fidelity, and fidelity susceptibility formulas derived in
Sections 2–5 of Białończyk, Gómez-Ruiz, and del Campo, *Uhlmann Fidelity and Fidelity
Susceptibility for Integrable Spin Chains at Finite Temperature: Exact Results*,
New J. Phys. 23, 093033 (2021) (`arXiv:2105.05055v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_05055.exp_conj_of_unitary`,
  `Papers.arxiv_2105_05055.commute_exp_of_commute`,
  `Papers.arxiv_2105_05055.mul_exp_eq_of_proj`: matrix exponential conjugation by a unitary,
  commutation inheritance, and equality of parity-projected exponentials.
* `Papers.arxiv_2105_05055.uhlmannFidelity_eq_add_of_commute_spinChainParity`: exact
  direct-sum decomposition of `uhlmannFidelity` across the positive and negative eigenspaces of
  `spinChainParity N`.
* `Papers.arxiv_2105_05055.posSpinFockUnitary`,
  `Papers.arxiv_2105_05055.negSpinFockUnitary`,
  `Papers.arxiv_2105_05055.posSpinFockUnitary_conj_posSpinProj_exp`,
  `Papers.arxiv_2105_05055.negSpinFockUnitary_conj_negSpinProj_exp`: Fock-basis unitary
  equivalences mapping the parity-projected spin-chain Gibbs operators onto
  `xyPosSectorUnnormGibbs` and `xyNegSectorUnnormGibbs`.
* `Papers.arxiv_2105_05055.trace_exp_xySpinHamiltonian`,
  `Papers.arxiv_2105_05055.uhlmannFidelity_gibbsDensity_xySpinHamiltonian`,
  `Papers.arxiv_2105_05055.gibbsDensity_xySpinHamiltonian_same_hamiltonian`,
  `Papers.arxiv_2105_05055.fieldFidelitySusceptibility_gibbsDensity_xySpinHamiltonian`,
  `Papers.arxiv_2105_05055.thermalFidelitySusceptibility_gibbsDensity_xySpinHamiltonian`:
  exact evaluation of the partition function (``), canonical `Matrix.gibbsDensity`
  Uhlmann fidelity (`` and ``), and exact field and thermal
  fidelity susceptibilities (``, ``, ``)
  directly on the spin-chain Hamiltonian `xySpinHamiltonian (2 * m) γ g`.

## Source correspondence

* Section 3, Example 1 (``, ``):
  `posSpinFockUnitary_conj_posSpinProj_exp`, `negSpinFockUnitary_conj_negSpinProj_exp`,
  `trace_exp_xySpinHamiltonian`, `re_trace_exp_neg_smul_xySpinHamiltonian`.
* Section 4 (``, ``, ``):
  `uhlmannFidelity_eq_add_of_commute_spinChainParity`,
  `uhlmannFidelity_exp_xySpinHamiltonian`, `uhlmannFidelity_gibbsDensity_xySpinHamiltonian`,
  `gibbsDensity_xySpinHamiltonian_same_hamiltonian`.
* Section 5 (``, ``, ``) and Section 5.2:
  `fieldFidelitySusceptibility_gibbsDensity_xySpinHamiltonian`,
  `thermalFidelitySusceptibility_gibbsDensity_xySpinHamiltonian`,
  `fieldFidelitySusceptibility_gibbsDensity_xySpinHamiltonian_zero`,
  `tendsto_fieldFidelitySusceptibility_gibbsDensity_xySpinHamiltonian_zero`.

## Formalization Notes

None in this module (the sector Hamiltonians and fidelity formulas used here already incorporate
the verified errata fixes from `JordanWigner`, `SectorHamiltonians`, `XYGibbsState`,
`ModeThermalFidelity`, and `ThermalFidelity`).
-/

public section
noncomputable section

open Filter NormedSpace
open scoped ComplexOrder Matrix MatrixOrder Topology

namespace Papers.arxiv_2105_05055

/-! ### 1. Matrix Exponential Conjugation, Commutation, and Block-Diagonal Fidelity -/

section ExponentialAndBlockHelpers

private lemma mul_exp_eq_exp_mul_of_forall_pow {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (L : Matrix m n ℂ) (A : Matrix n n ℂ)
    (B : Matrix m m ℂ) (R : Matrix m n ℂ) (hpow : ∀ k : ℕ, L * A ^ k = B ^ k * R) :
    L * exp A = exp B * R := by
  ext i j
  have h1 : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((L * A ^ k) i j)) ((L * exp A) i j) := by
    have hsum : ∀ x : n,
        HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (L i x * (A ^ k) x j))
          (L i x * exp A x j) := by
      intro x
      have hx := (Matrix.exp_series_hasSum_exp_apply A x j).mul_left (L i x)
      have heq : (fun k : ℕ ↦ L i x * ((k.factorial⁻¹ : ℚ) • (A ^ k) x j)) =
          fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (L i x * (A ^ k) x j) :=
        funext fun k ↦ mul_smul_comm (k.factorial⁻¹ : ℚ) (L i x) ((A ^ k) x j)
      rwa [heq] at hx
    have htot := hasSum_sum fun x (_ : x ∈ (Finset.univ : Finset n)) ↦ hsum x
    have heq2 : (fun k : ℕ ↦ ∑ x : n, (k.factorial⁻¹ : ℚ) • (L i x * (A ^ k) x j)) =
        fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((L * A ^ k) i j) :=
      funext fun k ↦ by rw [← Finset.smul_sum, ← Matrix.mul_apply]
    rwa [heq2, ← Matrix.mul_apply] at htot
  have h2 : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((B ^ k * R) i j)) ((exp B * R) i j) := by
    have hsum : ∀ y : m,
        HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((B ^ k) i y * R y j))
          (exp B i y * R y j) := by
      intro y
      have hy := (Matrix.exp_series_hasSum_exp_apply B i y).mul_right (R y j)
      have heq : (fun k : ℕ ↦ ((k.factorial⁻¹ : ℚ) • (B ^ k) i y) * R y j) =
          fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((B ^ k) i y * R y j) :=
        funext fun k ↦ smul_mul_assoc (k.factorial⁻¹ : ℚ) ((B ^ k) i y) (R y j)
      rwa [heq] at hy
    have htot := hasSum_sum fun y (_ : y ∈ (Finset.univ : Finset m)) ↦ hsum y
    have heq2 : (fun k : ℕ ↦ ∑ y : m, (k.factorial⁻¹ : ℚ) • ((B ^ k) i y * R y j)) =
        fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((B ^ k * R) i j) :=
      funext fun k ↦ by rw [← Finset.smul_sum, ← Matrix.mul_apply]
    rwa [heq2, ← Matrix.mul_apply] at htot
  have heq_pow : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((L * A ^ k) i j)) =
      fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((B ^ k * R) i j) :=
    funext fun k ↦ by rw [hpow k]
  rw [heq_pow] at h1
  exact h1.unique h2

/-- Unitary conjugation commutes with the matrix exponential across compatible finite index
types. -/
theorem exp_conj_of_unitary {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {U : Matrix m n ℂ} (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1) (A : Matrix n n ℂ) :
    exp (U * A * Uᴴ) = U * exp A * Uᴴ := by
  have hpow : ∀ k : ℕ, U * A ^ k = (U * A * Uᴴ) ^ k * U := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        calc U * A ^ (k + 1)
            = (U * A ^ k) * A := by rw [pow_succ, Matrix.mul_assoc]
          _ = ((U * A * Uᴴ) ^ k * U) * A := by rw [ih]
          _ = (U * A * Uᴴ) ^ k * (U * A) := by rw [Matrix.mul_assoc]
          _ = (U * A * Uᴴ) ^ k * ((U * A) * (Uᴴ * U)) := by rw [hU₂, Matrix.mul_one]
          _ = ((U * A * Uᴴ) ^ k * (U * A * Uᴴ)) * U := by simp only [Matrix.mul_assoc]
          _ = (U * A * Uᴴ) ^ (k + 1) * U := by rw [← pow_succ]
  calc exp (U * A * Uᴴ) = exp (U * A * Uᴴ) * (U * Uᴴ) := by rw [hU₁, Matrix.mul_one]
    _ = (exp (U * A * Uᴴ) * U) * Uᴴ := by rw [Matrix.mul_assoc (exp _)]
    _ = (U * exp A) * Uᴴ := by rw [← mul_exp_eq_exp_mul_of_forall_pow U A (U * A * Uᴴ) U hpow]

/-- If two matrices commute, then the matrix exponential of the first commutes with the second. -/
theorem commute_exp_of_commute {n : Type*} [Fintype n] [DecidableEq n]
    {A P : Matrix n n ℂ} (h : Commute A P) : Commute (exp A) P := by
  rw [Commute, SemiconjBy]
  exact (mul_exp_eq_exp_mul_of_forall_pow P A A P fun k ↦ (h.pow_left k).symm).symm

/-- If `P` commutes with `B` and `P * A = P * B`, then `P * exp A = P * exp B`. -/
theorem mul_exp_eq_of_proj {n : Type*} [Fintype n] [DecidableEq n] {P A B : Matrix n n ℂ}
    (hPB : Commute P B) (hAB : P * A = P * B) :
    P * exp A = P * exp B := by
  have hpow : ∀ k : ℕ, P * A ^ k = B ^ k * P := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        calc P * A ^ (k + 1)
            = (P * A ^ k) * A := by rw [pow_succ, Matrix.mul_assoc]
          _ = (B ^ k * P) * A := by rw [ih]
          _ = B ^ k * (P * A) := by rw [Matrix.mul_assoc]
          _ = B ^ k * (P * B) := by rw [hAB]
          _ = (B ^ k * P) * B := by rw [← Matrix.mul_assoc]
          _ = (P * B ^ k) * B := by rw [← (hPB.pow_right k).eq]
          _ = P * B ^ (k + 1) := by rw [Matrix.mul_assoc, ← pow_succ]
          _ = B ^ (k + 1) * P := (hPB.pow_right (k + 1)).eq
  rw [mul_exp_eq_exp_mul_of_forall_pow P A B P hpow, (commute_exp_of_commute hPB.symm).eq]

/-- Padding positive semidefinite matrices by a zero top-left block preserves Uhlmann fidelity. -/
theorem uhlmannFidelity_fromBlocks_zero_left {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    uhlmannFidelity (Matrix.fromBlocks (0 : Matrix m m ℂ) 0 0 ρ)
        (Matrix.fromBlocks (0 : Matrix m m ℂ) 0 0 σ) =
      uhlmannFidelity ρ σ := by
  rw [uhlmannFidelity_fromBlocks_zero Matrix.PosSemidef.zero hρ Matrix.PosSemidef.zero hσ,
    uhlmannFidelity_self Matrix.PosSemidef.zero, Matrix.trace_zero, map_zero, zero_add]

private def permMatrix {α n : Type*} [DecidableEq α] (e : n ≃ α) : Matrix α n ℂ :=
  Matrix.of fun a x ↦ if a = e x then 1 else 0

private lemma permMatrix_mul_conjTranspose {α n : Type*} [DecidableEq α] [Fintype n]
    (e : n ≃ α) :
    permMatrix e * (permMatrix e)ᴴ = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [permMatrix, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single (e.symm a)]
    · simp
    · intro x _ hx
      have hne : a ≠ e x := by intro h; apply hx; subst h; simp
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : a = e x
    · subst hx
      have hne : b ≠ e x := Ne.symm hab
      simp [hne]
    · simp [hx]

private lemma permMatrix_conjTranspose_mul {α n : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq n] (e : n ≃ α) :
    (permMatrix e)ᴴ * permMatrix e = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [permMatrix, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single (e x)]
    · simp
    · intro a _ ha
      simp [ha]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [hxy, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases ha : a = e x
    · subst ha; simp [e.injective.ne hxy]
    · simp [ha]

private lemma permMatrix_conj_eq_reindex {α n : Type*} [DecidableEq α] [Fintype n]
    (e : n ≃ α) (M : Matrix n n ℂ) :
    permMatrix e * M * (permMatrix e)ᴴ = M.reindex e e := by
  ext a b
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  have hL : ∀ y : n, (permMatrix e * M) a y = M (e.symm a) y := by
    intro y
    rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm a)]
    · simp [permMatrix]
    · intro x _ hx
      have hne : a ≠ e x := by intro h; apply hx; subst h; simp
      simp [permMatrix, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hL, Matrix.conjTranspose_apply, permMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (e.symm b)]
  · simp
  · intro y _ hy
    have hne : b ≠ e y := by intro h; apply hy; subst h; simp
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Reindexing square matrices by a common equivalence preserves Uhlmann fidelity. -/
theorem uhlmannFidelity_reindex {α n : Type*} [Fintype α] [DecidableEq α]
    [Fintype n] [DecidableEq n] (e : n ≃ α) {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    uhlmannFidelity (ρ.reindex e e) (σ.reindex e e) = uhlmannFidelity ρ σ := by
  rw [← permMatrix_conj_eq_reindex e ρ, ← permMatrix_conj_eq_reindex e σ]
  exact uhlmannFidelity_conj_of_unitary (permMatrix_conjTranspose_mul e) hρ hσ

end ExponentialAndBlockHelpers

/-! ### 2. Spin-Chain Parity Block-Diagonalization of Uhlmann Fidelity -/

section ParityBlockDecomposition

private def spinParityBool (N : ℕ) (x : Fin N → Fin 2) : Bool :=
  decide ((∏ i : Fin N, if x i = 0 then (1 : ℤ) else -1) = 1)

private lemma int_prod_pm_one_mem {N : ℕ} (x : Fin N → Fin 2) :
    (∏ i : Fin N, if x i = 0 then (1 : ℤ) else -1) ∈ ({(1 : ℤ), -1} : Set ℤ) := by
  let f : Fin N → ℤ := fun i ↦ if x i = 0 then 1 else -1
  refine Finset.univ.prod_induction f (fun z ↦ z ∈ ({(1 : ℤ), -1} : Set ℤ))
    (fun {a b} ha hb ↦ ?_) (Or.inl rfl) fun i _ ↦ ?_
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  · dsimp only [f]; split_ifs <;> simp

private lemma spinChainParity_diag_eq_if (N : ℕ) (x : Fin N → Fin 2) :
    spinChainParity N x x = if spinParityBool N x then 1 else -1 := by
  have hcast : spinChainParity N x x =
      ((∏ i : Fin N, if x i = 0 then (1 : ℤ) else -1 : ℤ) : ℂ) := by
    simp only [spinChainParity_apply, ↓reduceIte, Int.cast_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  rw [hcast]
  rcases int_prod_pm_one_mem x with hp | hp
  · have hb : spinParityBool N x = true := decide_eq_true_iff.mpr hp
    rw [hp, hb]; simp
  · have hb : spinParityBool N x = false :=
      decide_eq_false_iff_not.mpr (by rw [hp]; norm_num)
    rw [hp, hb]; simp

private lemma posSpinParityProj_mul_apply (N : ℕ) (A : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
    (x y : Fin N → Fin 2) :
    (posSpinParityProj N * A) x y = if spinParityBool N x then A x y else 0 := by
  have hmul : (spinChainParity N * A) x y = spinChainParity N x x * A x y := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_single x (fun z _ hz ↦ ?_) (fun h ↦ (h (Finset.mem_univ x)).elim)
    simp [spinChainParity_apply, Ne.symm hz]
  rw [posSpinParityProj_def, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul]
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hmul, spinChainParity_diag_eq_if]
  cases spinParityBool N x <;> simp; ring

private lemma negSpinParityProj_mul_apply (N : ℕ) (A : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
    (x y : Fin N → Fin 2) :
    (negSpinParityProj N * A) x y = if spinParityBool N x then 0 else A x y := by
  have hmul : (spinChainParity N * A) x y = spinChainParity N x x * A x y := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_single x (fun z _ hz ↦ ?_) (fun h ↦ (h (Finset.mem_univ x)).elim)
    simp [spinChainParity_apply, Ne.symm hz]
  rw [negSpinParityProj_def, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul]
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, hmul, spinChainParity_diag_eq_if]
  cases spinParityBool N x <;> simp; ring

private lemma apply_eq_zero_of_commute_spinChainParity {N : ℕ}
    {A : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ} (hA : Commute A (spinChainParity N))
    {x y : Fin N → Fin 2} (hne : spinParityBool N x ≠ spinParityBool N y) :
    A x y = 0 := by
  have hentry := congr_fun₂ hA.eq x y
  rw [Matrix.mul_apply, Matrix.mul_apply] at hentry
  have hL : (∑ z, A x z * spinChainParity N z y) = A x y * spinChainParity N y y := by
    refine Finset.sum_eq_single y (fun z _ hz ↦ ?_) (fun h ↦ (h (Finset.mem_univ y)).elim)
    simp [spinChainParity_apply, hz]
  have hR : (∑ z, spinChainParity N x z * A z y) = spinChainParity N x x * A x y := by
    refine Finset.sum_eq_single x (fun z _ hz ↦ ?_) (fun h ↦ (h (Finset.mem_univ x)).elim)
    simp [spinChainParity_apply, Ne.symm hz]
  rw [hL, hR, spinChainParity_diag_eq_if, spinChainParity_diag_eq_if] at hentry
  cases hx : spinParityBool N x <;> cases hy : spinParityBool N y
  · rw [hx, hy] at hne; exact False.elim (hne rfl)
  · rw [hx, hy] at hentry
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one, neg_mul, one_mul] at hentry
    have h2 : (2 : ℂ) * A x y = 0 := by linear_combination hentry
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  · rw [hx, hy] at hentry
    simp only [Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one, one_mul] at hentry
    have h2 : (2 : ℂ) * A x y = 0 := by linear_combination -hentry
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  · rw [hx, hy] at hne; exact False.elim (hne rfl)

private def paritySplitEquiv (N : ℕ) :
    (Fin N → Fin 2) ≃
      {x : Fin N → Fin 2 // spinParityBool N x = true} ⊕
        {x : Fin N → Fin 2 // spinParityBool N x = false} where
  toFun x := if hx : spinParityBool N x = true then Sum.inl ⟨x, hx⟩
    else Sum.inr ⟨x, Bool.eq_false_iff.mpr hx⟩
  invFun
    | Sum.inl x => x.1
    | Sum.inr x => x.1
  left_inv x := by by_cases hx : spinParityBool N x = true <;> simp [hx]
  right_inv y := by
    rcases y with ⟨x, hx⟩ | ⟨x, hx⟩
    · simp [hx]
    · simp [hx]

private lemma reindex_paritySplitEquiv_eq_fromBlocks {N : ℕ}
    {A : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ} (hA : Commute A (spinChainParity N)) :
    A.reindex (paritySplitEquiv N) (paritySplitEquiv N) =
      Matrix.fromBlocks (A.submatrix Subtype.val Subtype.val) 0 0
        (A.submatrix Subtype.val Subtype.val) := by
  ext (x | x) (y | y) <;>
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, paritySplitEquiv, Equiv.coe_fn_symm_mk]
  · exact apply_eq_zero_of_commute_spinChainParity hA (by simp [x.2, y.2])
  · exact apply_eq_zero_of_commute_spinChainParity hA (by simp [x.2, y.2])

private lemma reindex_paritySplitEquiv_posSpinParityProj_mul {N : ℕ}
    {A : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ} (hA : Commute A (spinChainParity N)) :
    (posSpinParityProj N * A).reindex (paritySplitEquiv N) (paritySplitEquiv N) =
      Matrix.fromBlocks (A.submatrix Subtype.val Subtype.val) 0 0 0 := by
  ext (x | x) (y | y) <;>
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, paritySplitEquiv, Equiv.coe_fn_symm_mk, posSpinParityProj_mul_apply]
  · simp [x.2]
  · simp only [x.2, ↓reduceIte]
    exact apply_eq_zero_of_commute_spinChainParity hA (by simp [x.2, y.2])
  · simp [x.2]
  · simp [x.2]

private lemma reindex_paritySplitEquiv_negSpinParityProj_mul {N : ℕ}
    {A : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ} (hA : Commute A (spinChainParity N)) :
    (negSpinParityProj N * A).reindex (paritySplitEquiv N) (paritySplitEquiv N) =
      Matrix.fromBlocks 0 0 0 (A.submatrix Subtype.val Subtype.val) := by
  ext (x | x) (y | y) <;>
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, paritySplitEquiv, Equiv.coe_fn_symm_mk, negSpinParityProj_mul_apply]
  · simp [x.2]
  · simp [x.2]
  · simp only [x.2, Bool.false_eq_true, ↓reduceIte]
    exact apply_eq_zero_of_commute_spinChainParity hA (by simp [x.2, y.2])
  · simp [x.2]

/-- If `A` is positive semidefinite and commutes with `spinChainParity N`, then
`posSpinParityProj N * A` is positive semidefinite. -/
theorem posSemidef_posSpinParityProj_mul {N : ℕ}
    {A : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ}
    (hcomm : Commute A (spinChainParity N)) (hA : A.PosSemidef) :
    (posSpinParityProj N * A).PosSemidef := by
  have hP : Commute A (posSpinParityProj N) := by
    rw [posSpinParityProj_def]
    exact ((Commute.one_right A).add_right hcomm).smul_right _
  have hconj : posSpinParityProj N * A = (posSpinParityProj N)ᴴ * A * posSpinParityProj N := by
    rw [posSpinParityProj_conjTranspose, Matrix.mul_assoc, hP.eq, ← Matrix.mul_assoc,
      posSpinParityProj_mul_self]
  rw [hconj]
  exact hA.conjTranspose_mul_mul_same (posSpinParityProj N)

/-- If `A` is positive semidefinite and commutes with `spinChainParity N`, then
`negSpinParityProj N * A` is positive semidefinite. -/
theorem posSemidef_negSpinParityProj_mul {N : ℕ}
    {A : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ}
    (hcomm : Commute A (spinChainParity N)) (hA : A.PosSemidef) :
    (negSpinParityProj N * A).PosSemidef := by
  have hP : Commute A (negSpinParityProj N) := by
    rw [negSpinParityProj_def]
    exact ((Commute.one_right A).sub_right hcomm).smul_right _
  have hconj : negSpinParityProj N * A = (negSpinParityProj N)ᴴ * A * negSpinParityProj N := by
    rw [negSpinParityProj_conjTranspose, Matrix.mul_assoc, hP.eq, ← Matrix.mul_assoc,
      negSpinParityProj_mul_self]
  rw [hconj]
  exact hA.conjTranspose_mul_mul_same (negSpinParityProj N)

/-- Exact parity-sector additivity of Uhlmann fidelity on `Fin N → Fin 2`: for any two positive
semidefinite matrices `A, B` commuting with `spinChainParity N`,
`uhlmannFidelity A B = uhlmannFidelity (posSpinParityProj N * A) (posSpinParityProj N * B) +`
`uhlmannFidelity (negSpinParityProj N * A) (negSpinParityProj N * B)`. -/
theorem uhlmannFidelity_eq_add_of_commute_spinChainParity {N : ℕ}
    {A B : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ}
    (hA : Commute A (spinChainParity N)) (hB : Commute B (spinChainParity N))
    (hA_psd : A.PosSemidef) (hB_psd : B.PosSemidef) :
    uhlmannFidelity A B =
      uhlmannFidelity (posSpinParityProj N * A) (posSpinParityProj N * B) +
        uhlmannFidelity (negSpinParityProj N * A) (negSpinParityProj N * B) := by
  let e := paritySplitEquiv N
  have hA1 : (A.submatrix (Subtype.val : {x // spinParityBool N x = true} → _)
      Subtype.val).PosSemidef := hA_psd.submatrix _
  have hA2 : (A.submatrix (Subtype.val : {x // spinParityBool N x = false} → _)
      Subtype.val).PosSemidef := hA_psd.submatrix _
  have hB1 : (B.submatrix (Subtype.val : {x // spinParityBool N x = true} → _)
      Subtype.val).PosSemidef := hB_psd.submatrix _
  have hB2 : (B.submatrix (Subtype.val : {x // spinParityBool N x = false} → _)
      Subtype.val).PosSemidef := hB_psd.submatrix _
  have hfull : uhlmannFidelity A B =
      uhlmannFidelity
          (A.submatrix (Subtype.val : {x // spinParityBool N x = true} → Fin N → Fin 2)
            Subtype.val)
          (B.submatrix (Subtype.val : {x // spinParityBool N x = true} → Fin N → Fin 2)
            Subtype.val) +
        uhlmannFidelity
          (A.submatrix (Subtype.val : {x // spinParityBool N x = false} → Fin N → Fin 2)
            Subtype.val)
          (B.submatrix (Subtype.val : {x // spinParityBool N x = false} → Fin N → Fin 2)
            Subtype.val) := by
    rw [← uhlmannFidelity_reindex e hA_psd hB_psd, reindex_paritySplitEquiv_eq_fromBlocks hA,
      reindex_paritySplitEquiv_eq_fromBlocks hB, uhlmannFidelity_fromBlocks_zero hA1 hA2 hB1 hB2]
  have hpos : uhlmannFidelity (posSpinParityProj N * A) (posSpinParityProj N * B) =
      uhlmannFidelity
        (A.submatrix (Subtype.val : {x // spinParityBool N x = true} → Fin N → Fin 2) Subtype.val)
        (B.submatrix (Subtype.val : {x // spinParityBool N x = true} → Fin N → Fin 2)
          Subtype.val) := by
    rw [← uhlmannFidelity_reindex e (posSemidef_posSpinParityProj_mul hA hA_psd)
        (posSemidef_posSpinParityProj_mul hB hB_psd),
      reindex_paritySplitEquiv_posSpinParityProj_mul hA,
      reindex_paritySplitEquiv_posSpinParityProj_mul hB,
      uhlmannFidelity_fromBlocks_zero_right hA1 hB1]
  have hneg : uhlmannFidelity (negSpinParityProj N * A) (negSpinParityProj N * B) =
      uhlmannFidelity
        (A.submatrix (Subtype.val : {x // spinParityBool N x = false} → Fin N → Fin 2)
          Subtype.val)
        (B.submatrix (Subtype.val : {x // spinParityBool N x = false} → Fin N → Fin 2)
          Subtype.val) := by
    rw [← uhlmannFidelity_reindex e (posSemidef_negSpinParityProj_mul hA hA_psd)
        (posSemidef_negSpinParityProj_mul hB hB_psd),
      reindex_paritySplitEquiv_negSpinParityProj_mul hA,
      reindex_paritySplitEquiv_negSpinParityProj_mul hB,
      uhlmannFidelity_fromBlocks_zero_left hA2 hB2]
  rw [hpos, hneg]
  exact hfull

end ParityBlockDecomposition

/-! ### 3. Spin-Chain-to-Fock-Sector Diagonalization Bridges -/

section SpinFockBridge

/-- Positive-parity momentum-mode Fock basis unitary for the XY spin chain of length `2 * m`. -/
def posSpinFockUnitary (m : ℕ) [NeZero m] :
    Matrix (ParityTensorIdx (fun _ : Fin m ↦ Fin 2) (fun _ : Fin m ↦ Fin 2))
      (Fin (2 * m) → Fin 2) ℂ :=
  posFockUnitary m (isCARFamily_posMomentumFermion m (NeZero.pos m))
    (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])

/-- Definitional expansion of `posSpinFockUnitary`. -/
theorem posSpinFockUnitary_def (m : ℕ) [NeZero m] :
    posSpinFockUnitary m =
      posFockUnitary m (isCARFamily_posMomentumFermion m (NeZero.pos m))
        (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]) := by rfl

/-- Unitarity of `posSpinFockUnitary m`. -/
theorem posSpinFockUnitary_unitary (m : ℕ) [NeZero m] :
    posSpinFockUnitary m * (posSpinFockUnitary m)ᴴ = 1 ∧
      (posSpinFockUnitary m)ᴴ * posSpinFockUnitary m = 1 :=
  posFockUnitary_unitary m _ _

/-- Negative-parity momentum-mode Fock basis unitary for the XY spin chain of length `2 * m`. -/
def negSpinFockUnitary (m : ℕ) [NeZero m] :
    Matrix (ParityTensorIdx (NegModeDim m) (NegModeDim m)) (Fin (2 * m) → Fin 2) ℂ :=
  negFockUnitary m (NeZero.pos m) (isCARFamily_negMomentumFermion m (NeZero.pos m))
    (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])

/-- Definitional expansion of `negSpinFockUnitary`. -/
theorem negSpinFockUnitary_def (m : ℕ) [NeZero m] :
    negSpinFockUnitary m =
      negFockUnitary m (NeZero.pos m) (isCARFamily_negMomentumFermion m (NeZero.pos m))
        (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]) := by rfl

/-- Unitarity of `negSpinFockUnitary m`. -/
theorem negSpinFockUnitary_unitary (m : ℕ) [NeZero m] :
    negSpinFockUnitary m * (negSpinFockUnitary m)ᴴ = 1 ∧
      (negSpinFockUnitary m)ᴴ * negSpinFockUnitary m = 1 :=
  negFockUnitary_unitary m (NeZero.pos m) _ _

/-- Conjugating `posSpinParityProj (2 * m)` by `posSpinFockUnitary m` yields `posParityProj`. -/
theorem posSpinFockUnitary_conj_posSpinParityProj (m : ℕ) [NeZero m] :
    posSpinFockUnitary m * posSpinParityProj (2 * m) * (posSpinFockUnitary m)ᴴ =
      posParityProj := by
  have hu := (posSpinFockUnitary_unitary m).1
  rw [posSpinParityProj_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, hu, ← carTotalParity_posMomentumFermion m (NeZero.pos m),
    posSpinFockUnitary_def, posFockUnitary_conj_carTotalParity, posParityProj_eq_half_smul]
  push_cast; rfl

/-- Conjugating `negSpinParityProj (2 * m)` by `negSpinFockUnitary m` yields `negParityProj`. -/
theorem negSpinFockUnitary_conj_negSpinParityProj (m : ℕ) [NeZero m] :
    negSpinFockUnitary m * negSpinParityProj (2 * m) * (negSpinFockUnitary m)ᴴ =
      negParityProj := by
  have hu := (negSpinFockUnitary_unitary m).1
  rw [negSpinParityProj_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, hu, ← carTotalParity_negMomentumFermion m (NeZero.pos m),
    negSpinFockUnitary_def, negFockUnitary_conj_carTotalParity, negParityProj_eq_half_smul]
  push_cast; rfl

/-- Unitary Fock-basis equivalence of the positive-parity projected unnormalized Gibbs operator
`posSpinParityProj (2 * m) * exp (-(β : ℂ) • xySpinHamiltonian (2 * m) γ g)` with
`xyPosSectorUnnormGibbs m β γ g`. -/
theorem posSpinFockUnitary_conj_posSpinProj_exp (m : ℕ) [NeZero m] (β γ g : ℝ) :
    posSpinFockUnitary m *
        (posSpinParityProj (2 * m) * exp (-(β : ℂ) • xySpinHamiltonian (2 * m) γ g)) *
        (posSpinFockUnitary m)ᴴ =
      xyPosSectorUnnormGibbs m β γ g := by
  have hcomm_ferm :
      Commute (posSpinParityProj (2 * m))
        (-(β : ℂ) • posFermionHamiltonian m γ g (posMomentumFermion m)) :=
    (commute_posSpinParityProj_posFermionHamiltonian m γ g).smul_right (-(β : ℂ))
  have hmul_eq :
      posSpinParityProj (2 * m) * (-(β : ℂ) • xySpinHamiltonian (2 * m) γ g) =
        posSpinParityProj (2 * m) *
          (-(β : ℂ) • posFermionHamiltonian m γ g (posMomentumFermion m)) := by
    rw [Matrix.mul_smul, Matrix.mul_smul, posSpinParityProj_mul_xySpinHamiltonian]
  have hexp_eq :
      posSpinParityProj (2 * m) * exp (-(β : ℂ) • xySpinHamiltonian (2 * m) γ g) =
        posSpinParityProj (2 * m) *
          exp (-(β : ℂ) • posFermionHamiltonian m γ g (posMomentumFermion m)) :=
    mul_exp_eq_of_proj hcomm_ferm hmul_eq
  have hu := posSpinFockUnitary_unitary m
  rw [hexp_eq]
  calc posSpinFockUnitary m *
        (posSpinParityProj (2 * m) *
          exp (-(β : ℂ) • posFermionHamiltonian m γ g (posMomentumFermion m))) *
        (posSpinFockUnitary m)ᴴ
      = (posSpinFockUnitary m * posSpinParityProj (2 * m) * (posSpinFockUnitary m)ᴴ) *
          (posSpinFockUnitary m *
            exp (-(β : ℂ) • posFermionHamiltonian m γ g (posMomentumFermion m)) *
            (posSpinFockUnitary m)ᴴ) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (posSpinFockUnitary m)ᴴ (posSpinFockUnitary m), hu.2,
            Matrix.one_mul]
    _ = posParityProj *
          exp (posSpinFockUnitary m *
            (-(β : ℂ) • posFermionHamiltonian m γ g (posMomentumFermion m)) *
            (posSpinFockUnitary m)ᴴ) := by
          rw [posSpinFockUnitary_conj_posSpinParityProj, exp_conj_of_unitary hu.1 hu.2]
    _ = posParityProj * exp (-(β : ℂ) • xyPosSectorHamiltonian m γ g) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, posSpinFockUnitary_def,
            posFockUnitary_conj_posFermionHamiltonian]
    _ = xyPosSectorUnnormGibbs m β γ g := posParityProj_mul_exp_xyPosSectorHamiltonian m β γ g

/-- Unitary Fock-basis equivalence of the negative-parity projected unnormalized Gibbs operator
`negSpinParityProj (2 * m) * exp (-(β : ℂ) • xySpinHamiltonian (2 * m) γ g)` with
`xyNegSectorUnnormGibbs m β γ g`. -/
theorem negSpinFockUnitary_conj_negSpinProj_exp (m : ℕ) [NeZero m] (β γ g : ℝ) :
    negSpinFockUnitary m *
        (negSpinParityProj (2 * m) * exp (-(β : ℂ) • xySpinHamiltonian (2 * m) γ g)) *
        (negSpinFockUnitary m)ᴴ =
      xyNegSectorUnnormGibbs m β γ g := by
  have hcomm_ferm :
      Commute (negSpinParityProj (2 * m))
        (-(β : ℂ) • negFermionHamiltonian m γ g (negMomentumFermion m)) :=
    (commute_negSpinParityProj_negFermionHamiltonian m γ g).smul_right (-(β : ℂ))
  have hmul_eq :
      negSpinParityProj (2 * m) * (-(β : ℂ) • xySpinHamiltonian (2 * m) γ g) =
        negSpinParityProj (2 * m) *
          (-(β : ℂ) • negFermionHamiltonian m γ g (negMomentumFermion m)) := by
    rw [Matrix.mul_smul, Matrix.mul_smul, negSpinParityProj_mul_xySpinHamiltonian]
  have hexp_eq :
      negSpinParityProj (2 * m) * exp (-(β : ℂ) • xySpinHamiltonian (2 * m) γ g) =
        negSpinParityProj (2 * m) *
          exp (-(β : ℂ) • negFermionHamiltonian m γ g (negMomentumFermion m)) :=
    mul_exp_eq_of_proj hcomm_ferm hmul_eq
  have hu := negSpinFockUnitary_unitary m
  rw [hexp_eq]
  calc negSpinFockUnitary m *
        (negSpinParityProj (2 * m) *
          exp (-(β : ℂ) • negFermionHamiltonian m γ g (negMomentumFermion m))) *
        (negSpinFockUnitary m)ᴴ
      = (negSpinFockUnitary m * negSpinParityProj (2 * m) * (negSpinFockUnitary m)ᴴ) *
          (negSpinFockUnitary m *
            exp (-(β : ℂ) • negFermionHamiltonian m γ g (negMomentumFermion m)) *
            (negSpinFockUnitary m)ᴴ) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (negSpinFockUnitary m)ᴴ (negSpinFockUnitary m), hu.2,
            Matrix.one_mul]
    _ = negParityProj *
          exp (negSpinFockUnitary m *
            (-(β : ℂ) • negFermionHamiltonian m γ g (negMomentumFermion m)) *
            (negSpinFockUnitary m)ᴴ) := by
          rw [negSpinFockUnitary_conj_negSpinParityProj, exp_conj_of_unitary hu.1 hu.2]
    _ = negParityProj * exp (-(β : ℂ) • xyNegSectorHamiltonian m γ g) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, negSpinFockUnitary_def,
            negFockUnitary_conj_negFermionHamiltonian]
    _ = xyNegSectorUnnormGibbs m β γ g := negParityProj_mul_exp_xyNegSectorHamiltonian m β γ g

end SpinFockBridge

/-! ### 4. Headline Spin-Chain Partition Function, Uhlmann Fidelity, and Susceptibilities -/

section HeadlineXYSpinChainTheorems

private lemma neg_real_smul_eq_coe_smul {n : Type*} (β : ℝ) (M : Matrix n n ℂ) :
    -(β • M) = -(β : ℂ) • M := by
  ext i j; simp [Complex.real_smul]

private lemma posSemidef_exp_neg_smul_xySpinHamiltonian (N : ℕ) [NeZero N] (β γ g : ℝ) :
    (exp (-(β : ℂ) • xySpinHamiltonian N γ g)).PosSemidef := by
  have hK : (-(β • xySpinHamiltonian N γ g)).IsHermitian :=
    ((isHermitian_xySpinHamiltonian N γ g).smul (IsSelfAdjoint.all β)).neg
  rw [← neg_real_smul_eq_coe_smul]
  exact hK.posDef_exp.posSemidef

/-- Exact partition function trace theorem (``) directly for the periodic XY
spin-chain Hamiltonian `xySpinHamiltonian (2 * m) γ g`:
$\mathrm{Tr}\,\exp(-\beta H(\gamma, g)) = Z(\beta, \gamma, g)$. -/
theorem trace_exp_xySpinHamiltonian (m : ℕ) [NeZero m] (β γ g : ℝ) :
    (exp (-(β : ℂ) • xySpinHamiltonian (2 * m) γ g)).trace =
      (xyPartitionFunction m β γ g : ℂ) := by
  have hsplit : exp (-(β : ℂ) • xySpinHamiltonian (2 * m) γ g) =
      posSpinParityProj (2 * m) * exp (-(β : ℂ) • xySpinHamiltonian (2 * m) γ g) +
        negSpinParityProj (2 * m) * exp (-(β : ℂ) • xySpinHamiltonian (2 * m) γ g) := by
    rw [← Matrix.add_mul, posSpinParityProj_add_negSpinParityProj, Matrix.one_mul]
  have hpos :
      (posSpinParityProj (2 * m) * exp (-(β : ℂ) • xySpinHamiltonian (2 * m) γ g)).trace =
        (xyPosSectorUnnormGibbs m β γ g).trace := by
    rw [← Matrix.trace_conj_of_conjTranspose_mul_self (posSpinFockUnitary_unitary m).2,
      posSpinFockUnitary_conj_posSpinProj_exp]
  have hneg :
      (negSpinParityProj (2 * m) * exp (-(β : ℂ) • xySpinHamiltonian (2 * m) γ g)).trace =
        (xyNegSectorUnnormGibbs m β γ g).trace := by
    rw [← Matrix.trace_conj_of_conjTranspose_mul_self (negSpinFockUnitary_unitary m).2,
      negSpinFockUnitary_conj_negSpinProj_exp]
  have htr : (xyPosSectorUnnormGibbs m β γ g).trace + (xyNegSectorUnnormGibbs m β γ g).trace =
      (Matrix.fromBlocks (xyPosSectorUnnormGibbs m β γ g) 0 0
        (xyNegSectorUnnormGibbs m β γ g)).trace := by
    simp [Matrix.trace]
  rw [hsplit, Matrix.trace_add, hpos, hneg, htr, ← xyUnnormGibbs_def, trace_xyUnnormGibbs]

/-- Real-valued trace of `exp (-(β • xySpinHamiltonian (2 * m) γ g))` equals
`xyPartitionFunction m β γ g`. -/
theorem re_trace_exp_neg_smul_xySpinHamiltonian (m : ℕ) [NeZero m] (β γ g : ℝ) :
    RCLike.re (exp (-(β • xySpinHamiltonian (2 * m) γ g))).trace =
      xyPartitionFunction m β γ g := by
  rw [neg_real_smul_eq_coe_smul, trace_exp_xySpinHamiltonian]
  rfl

/-- Unnormalized Gibbs Uhlmann fidelity directly on the periodic XY spin-chain Hamiltonian
`xySpinHamiltonian (2 * m) γ g`:
$F(\exp(-\beta_1 H(\gamma_1, g_1)), \exp(-\beta_2 H(\gamma_2, g_2))) =
F^+(\tilde\rho, \tilde\sigma) + F^-(\tilde\rho, \tilde\sigma)$. -/
theorem uhlmannFidelity_exp_xySpinHamiltonian (m : ℕ) [NeZero m] (β₁ γ₁ g₁ β₂ γ₂ g₂ : ℝ) :
    uhlmannFidelity (exp (-(β₁ : ℂ) • xySpinHamiltonian (2 * m) γ₁ g₁))
        (exp (-(β₂ : ℂ) • xySpinHamiltonian (2 * m) γ₂ g₂)) =
      xyFidelityPosUnnorm m β₁ γ₁ g₁ β₂ γ₂ g₂ + xyFidelityNegUnnorm m β₁ γ₁ g₁ β₂ γ₂ g₂ := by
  have hcomm1 :
      Commute (exp (-(β₁ : ℂ) • xySpinHamiltonian (2 * m) γ₁ g₁)) (spinChainParity (2 * m)) :=
    commute_exp_of_commute
      ((commute_xySpinHamiltonian_spinChainParity (2 * m) γ₁ g₁).smul_left (-(β₁ : ℂ)))
  have hcomm2 :
      Commute (exp (-(β₂ : ℂ) • xySpinHamiltonian (2 * m) γ₂ g₂)) (spinChainParity (2 * m)) :=
    commute_exp_of_commute
      ((commute_xySpinHamiltonian_spinChainParity (2 * m) γ₂ g₂).smul_left (-(β₂ : ℂ)))
  have hpsd1 := posSemidef_exp_neg_smul_xySpinHamiltonian (2 * m) β₁ γ₁ g₁
  have hpsd2 := posSemidef_exp_neg_smul_xySpinHamiltonian (2 * m) β₂ γ₂ g₂
  have hpos_psd1 : (posSpinParityProj (2 * m) *
      exp (-(β₁ : ℂ) • xySpinHamiltonian (2 * m) γ₁ g₁)).PosSemidef :=
    posSemidef_posSpinParityProj_mul hcomm1 hpsd1
  have hpos_psd2 : (posSpinParityProj (2 * m) *
      exp (-(β₂ : ℂ) • xySpinHamiltonian (2 * m) γ₂ g₂)).PosSemidef :=
    posSemidef_posSpinParityProj_mul hcomm2 hpsd2
  have hneg_psd1 : (negSpinParityProj (2 * m) *
      exp (-(β₁ : ℂ) • xySpinHamiltonian (2 * m) γ₁ g₁)).PosSemidef :=
    posSemidef_negSpinParityProj_mul hcomm1 hpsd1
  have hneg_psd2 : (negSpinParityProj (2 * m) *
      exp (-(β₂ : ℂ) • xySpinHamiltonian (2 * m) γ₂ g₂)).PosSemidef :=
    posSemidef_negSpinParityProj_mul hcomm2 hpsd2
  have hpos :
      uhlmannFidelity
          (posSpinParityProj (2 * m) * exp (-(β₁ : ℂ) • xySpinHamiltonian (2 * m) γ₁ g₁))
          (posSpinParityProj (2 * m) * exp (-(β₂ : ℂ) • xySpinHamiltonian (2 * m) γ₂ g₂)) =
        xyFidelityPosUnnorm m β₁ γ₁ g₁ β₂ γ₂ g₂ := by
    rw [← uhlmannFidelity_conj_of_unitary (posSpinFockUnitary_unitary m).2 hpos_psd1 hpos_psd2,
      posSpinFockUnitary_conj_posSpinProj_exp, posSpinFockUnitary_conj_posSpinProj_exp,
      uhlmannFidelity_xyPosSectorUnnormGibbs]
  have hneg :
      uhlmannFidelity
          (negSpinParityProj (2 * m) * exp (-(β₁ : ℂ) • xySpinHamiltonian (2 * m) γ₁ g₁))
          (negSpinParityProj (2 * m) * exp (-(β₂ : ℂ) • xySpinHamiltonian (2 * m) γ₂ g₂)) =
        xyFidelityNegUnnorm m β₁ γ₁ g₁ β₂ γ₂ g₂ := by
    rw [← uhlmannFidelity_conj_of_unitary (negSpinFockUnitary_unitary m).2 hneg_psd1 hneg_psd2,
      negSpinFockUnitary_conj_negSpinProj_exp, negSpinFockUnitary_conj_negSpinProj_exp,
      uhlmannFidelity_xyNegSectorUnnormGibbs]
  rw [uhlmannFidelity_eq_add_of_commute_spinChainParity hcomm1 hcomm2 hpsd1 hpsd2, hpos, hneg]

/-- Exact normalized Gibbs Uhlmann fidelity theorem (``,
``, ``) directly for the canonical PaperLib
Gibbs states `Matrix.gibbsDensity (xySpinHamiltonian (2 * m) γ₁ g₁) β₁⁻¹` and
`Matrix.gibbsDensity (xySpinHamiltonian (2 * m) γ₂ g₂) β₂⁻¹`. -/
theorem uhlmannFidelity_gibbsDensity_xySpinHamiltonian (m : ℕ) [NeZero m]
    (β₁ γ₁ g₁ β₂ γ₂ g₂ : ℝ) :
    uhlmannFidelity
        (Matrix.gibbsDensity (xySpinHamiltonian (2 * m) γ₁ g₁) β₁⁻¹)
        (Matrix.gibbsDensity (xySpinHamiltonian (2 * m) γ₂ g₂) β₂⁻¹) =
      xyFidelity m β₁ γ₁ g₁ β₂ γ₂ g₂ := by
  have hgibbs (β γ g : ℝ) :
      Matrix.gibbsDensity (xySpinHamiltonian (2 * m) γ g) β⁻¹ =
        ((xyPartitionFunction m β γ g : ℂ)⁻¹) •
          exp (-(β : ℂ) • xySpinHamiltonian (2 * m) γ g) := by
    rw [Matrix.gibbsDensity_def, inv_inv, re_trace_exp_neg_smul_xySpinHamiltonian,
      neg_real_smul_eq_coe_smul]
    ext i j
    simp [Complex.real_smul]
  rw [hgibbs β₁ γ₁ g₁, hgibbs β₂ γ₂ g₂,
    uhlmannFidelity_inv_smul (xyPartitionFunction_pos m β₁ γ₁ g₁)
      (xyPartitionFunction_pos m β₂ γ₂ g₂)
      (posSemidef_exp_neg_smul_xySpinHamiltonian (2 * m) β₁ γ₁ g₁)
      (posSemidef_exp_neg_smul_xySpinHamiltonian (2 * m) β₂ γ₂ g₂),
    uhlmannFidelity_exp_xySpinHamiltonian, xyFidelity_def]

/-- Commuting equal-Hamiltonian Gibbs Uhlmann fidelity (``) evaluated directly on
`Matrix.gibbsDensity (xySpinHamiltonian (2 * m) γ g) β⁻¹`. -/
theorem gibbsDensity_xySpinHamiltonian_same_hamiltonian (m : ℕ) [NeZero m]
    (β₁ β₂ γ g : ℝ) :
    uhlmannFidelity
        (Matrix.gibbsDensity (xySpinHamiltonian (2 * m) γ g) β₁⁻¹)
        (Matrix.gibbsDensity (xySpinHamiltonian (2 * m) γ g) β₂⁻¹) =
      xyPartitionFunction m ((β₁ + β₂) / 2) γ g /
        Real.sqrt (xyPartitionFunction m β₁ γ g * xyPartitionFunction m β₂ γ g) := by
  rw [uhlmannFidelity_gibbsDensity_xySpinHamiltonian, xyFidelity_same_hamiltonian]

/-- Exact Ising ($\gamma = 1$) field fidelity susceptibility (``,
``) evaluated directly on `Matrix.gibbsDensity (xySpinHamiltonian ...)`
coincides with `xyIsingFieldSusceptibility m β g`. -/
theorem fieldFidelitySusceptibility_gibbsDensity_xySpinHamiltonian (m : ℕ) [NeZero m]
    (β g : ℝ) :
    fieldFidelitySusceptibility
        (fun b₁ x₁ b₂ x₂ ↦
          uhlmannFidelity
            (Matrix.gibbsDensity (xySpinHamiltonian (2 * m) 1 x₁) b₁⁻¹)
            (Matrix.gibbsDensity (xySpinHamiltonian (2 * m) 1 x₂) b₂⁻¹))
        β g =
      xyIsingFieldSusceptibility m β g := by
  rw [fieldFidelitySusceptibility_def, xyIsingFieldSusceptibility_def,
    fieldFidelitySusceptibility_def]
  simp_rw [uhlmannFidelity_gibbsDensity_xySpinHamiltonian]

/-- Exact thermal fidelity susceptibility (``) evaluated directly on
`Matrix.gibbsDensity (xySpinHamiltonian ...)` coincides with `xyThermalSusceptibility m β γ g`.
-/
theorem thermalFidelitySusceptibility_gibbsDensity_xySpinHamiltonian (m : ℕ) [NeZero m]
    (β γ g : ℝ) :
    thermalFidelitySusceptibility
        (fun b₁ x₁ b₂ x₂ ↦
          uhlmannFidelity
            (Matrix.gibbsDensity (xySpinHamiltonian (2 * m) γ x₁) b₁⁻¹)
            (Matrix.gibbsDensity (xySpinHamiltonian (2 * m) γ x₂) b₂⁻¹))
        β g =
      xyThermalSusceptibility m β γ g := by
  rw [thermalFidelitySusceptibility_def, xyThermalSusceptibility_def,
    thermalFidelitySusceptibility_def]
  simp_rw [uhlmannFidelity_gibbsDensity_xySpinHamiltonian]

/-- Exact infinite-temperature ($\beta = 0$) vanishing of the Ising field fidelity susceptibility
(``) directly on `Matrix.gibbsDensity (xySpinHamiltonian (2 * m) 1 x) β⁻¹`. -/
theorem fieldFidelitySusceptibility_gibbsDensity_xySpinHamiltonian_zero (m : ℕ) [NeZero m]
    (g : ℝ) :
    fieldFidelitySusceptibility
        (fun b₁ x₁ b₂ x₂ ↦
          uhlmannFidelity
            (Matrix.gibbsDensity (xySpinHamiltonian (2 * m) 1 x₁) b₁⁻¹)
            (Matrix.gibbsDensity (xySpinHamiltonian (2 * m) 1 x₂) b₂⁻¹))
        0 g = 0 := by
  rw [fieldFidelitySusceptibility_gibbsDensity_xySpinHamiltonian,
    xyIsingFieldSusceptibility_zero]

/-- Exact high-temperature limit $\lim_{\beta \to 0} \chi_{\mathrm{Exact}}(\beta) = 0$
(``) directly on `Matrix.gibbsDensity (xySpinHamiltonian (2 * m) 1 x) β⁻¹`. -/
theorem tendsto_fieldFidelitySusceptibility_gibbsDensity_xySpinHamiltonian_zero (m : ℕ) [NeZero m]
    (g : ℝ) :
    Filter.Tendsto
        (fun β ↦ fieldFidelitySusceptibility
          (fun b₁ x₁ b₂ x₂ ↦
            uhlmannFidelity
              (Matrix.gibbsDensity (xySpinHamiltonian (2 * m) 1 x₁) b₁⁻¹)
              (Matrix.gibbsDensity (xySpinHamiltonian (2 * m) 1 x₂) b₂⁻¹))
          β g)
        (nhds 0) (nhds 0) := by
  simp_rw [fieldFidelitySusceptibility_gibbsDensity_xySpinHamiltonian]
  exact tendsto_xyIsingFieldSusceptibility_zero m g

end HeadlineXYSpinChainTheorems

end Papers.arxiv_2105_05055
