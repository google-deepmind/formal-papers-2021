module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daryus Chandra, Marcello Caleffi, Angela
   Sara Cacciapuoti, "The Entanglement-Assisted Communication Capacity over Quantum
   Trajectories", arXiv:2110.08078 (v2), https://arxiv.org/abs/2110.08078. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.Choi
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Quantum States, Mixtures, and Operator-Sum Kraus Channels

This module formalizes the general quantum-state and Kraus-channel foundations in Section III.A
of `arXiv:2110.08078v2` under standard Lean axioms:

1. **Pure states and statistical mixtures**: pure state normalization (`IsPureStateVector`),
   rank-one outer-product density matrices (`pureStateDensity`), statistical mixtures
   (`mixedStateDensity`), and preservation of `Matrix.IsDensityMatrix`.
2. **Quantum channels (operator-sum representation)**: Kraus channel action (`krausApply`),
   completeness criterion (`IsKrausComplete`), trace preservation, complete positivity (both via
   ancilla extensions `extendedKrausApply` and via `CStarMatrix.krausMap`), random unitary
   channels (`randomUnitaryApply`, `randomUnitaryKraus`), and bipartite extensions
   (`extendedKrausOp`, `extendedKrausApply`).

## Main declarations

- `Papers.arxiv_2110_08078.IsPureStateVector`,
  `Papers.arxiv_2110_08078.pureStateDensity`,
  `Papers.arxiv_2110_08078.mixedStateDensity`.
- `Papers.arxiv_2110_08078.krausApply`,
  `Papers.arxiv_2110_08078.IsKrausComplete`,
  `Papers.arxiv_2110_08078.ofMatrix_symm_krausMap_eq_krausApply`,
  `Papers.arxiv_2110_08078.randomUnitaryApply`,
  `Papers.arxiv_2110_08078.randomUnitaryKraus`,
  `Papers.arxiv_2110_08078.extendedKrausOp`,
  `Papers.arxiv_2110_08078.extendedKrausApply`.

## Source correspondence

In `main.tex` (`` / ``,
Section III.A, lines 125–171):
- Eqs. (1)–(2): `IsPureStateVector`, `pureStateDensity`, `mixedStateDensity`.
- Definition 1 (``, ``, Eqs. (3)–(4)):
  `krausApply`, `IsKrausComplete`, `IsKrausComplete.trace_krausApply`,
  `IsKrausComplete.isDensityMatrix_krausApply`, `posSemidef_extendedKrausApply`,
  `ofMatrix_symm_krausMap_eq_krausApply`.
- Eq. (5) (``): `randomUnitaryApply`, `randomUnitaryKraus`,
  `krausApply_randomUnitaryKraus`, `isKrausComplete_randomUnitaryKraus`.
- Eq. (7) (``): `extendedKrausOp`, `extendedKrausApply`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ComplexOrder Kronecker Matrix

namespace Papers.arxiv_2110_08078

section PureAndMixedStates
variable {ι m n : Type*}

/-- Normalization predicate $\sum_i \|\psi_i\|^2 = 1$ for a pure quantum state vector. -/
def IsPureStateVector [Fintype n] (ψ : n → ℂ) : Prop := ∑ i : n, ‖ψ i‖ ^ 2 = 1

/-- Definitional unfolding of `IsPureStateVector`. -/
lemma isPureStateVector_def [Fintype n] (ψ : n → ℂ) :
    IsPureStateVector ψ = (∑ i : n, ‖ψ i‖ ^ 2 = 1) := by rfl

/-- Equivalence characterization of `IsPureStateVector`. -/
@[simp, grind =] theorem isPureStateVector_iff [Fintype n] {ψ : n → ℂ} :
    IsPureStateVector ψ ↔ ∑ i : n, ‖ψ i‖ ^ 2 = 1 := by exact Iff.rfl

/-- Rank-one outer-product density matrix $|\psi\rangle\langle\psi|$ of a state vector $\psi$. -/
def pureStateDensity (ψ : n → ℂ) : Matrix n n ℂ := Matrix.of fun i j ↦ ψ i * star (ψ j)

/-- Definitional unfolding of `pureStateDensity`. -/
lemma pureStateDensity_def (ψ : n → ℂ) :
    pureStateDensity ψ = Matrix.of fun i j ↦ ψ i * star (ψ j) := by rfl

/-- Pointwise evaluation of `pureStateDensity ψ`. -/
@[simp, grind =] theorem pureStateDensity_apply (ψ : n → ℂ) (i j : n) :
    pureStateDensity ψ i j = ψ i * star (ψ j) := by rfl

/-- Identification of `pureStateDensity ψ` with `Matrix.vecMulVec ψ (star ψ)`. -/
theorem pureStateDensity_eq_vecMulVec (ψ : n → ℂ) :
    pureStateDensity ψ = Matrix.vecMulVec ψ (star ψ) := by rfl

/-- Scaling a state vector by $c \in \mathbb{C}$ scales `pureStateDensity` by $c \bar{c}$. -/
theorem pureStateDensity_smul (c : ℂ) (ψ : n → ℂ) :
    pureStateDensity (c • ψ) = (c * star c) • pureStateDensity ψ := by
  ext i j; simp [pureStateDensity_apply]; ring

/-- Negating a state vector leaves its rank-one density matrix invariant. -/
@[simp, grind =] theorem pureStateDensity_neg (ψ : n → ℂ) :
    pureStateDensity (-ψ) = pureStateDensity ψ := by ext i j; simp [pureStateDensity_apply]

/-- Every rank-one outer-product matrix `pureStateDensity ψ` is positive semidefinite. -/
theorem posSemidef_pureStateDensity [Finite n] (ψ : n → ℂ) : (pureStateDensity ψ).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star ψ

/-- Every rank-one outer-product matrix `pureStateDensity ψ` is Hermitian. -/
theorem isHermitian_pureStateDensity (ψ : n → ℂ) : (pureStateDensity ψ).IsHermitian := by
  ext i j; simp [pureStateDensity_apply, mul_comm]

/-- Conjugate transpose of `pureStateDensity ψ` equals `pureStateDensity ψ`. -/
@[simp, grind =] theorem conjTranspose_pureStateDensity (ψ : n → ℂ) :
    (pureStateDensity ψ)ᴴ = pureStateDensity ψ := isHermitian_pureStateDensity ψ

/-- The trace of `pureStateDensity ψ` equals $\sum_i \|\psi_i\|^2$ cast to $\mathbb{C}$. -/
@[simp, grind =] theorem trace_pureStateDensity [Fintype n] (ψ : n → ℂ) :
    (pureStateDensity ψ).trace = ∑ i : n, ((‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, pureStateDensity_apply, RCLike.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Conjugating `pureStateDensity ψ` by a matrix $A$ yields `pureStateDensity (A *ᵥ ψ)`. -/
theorem mul_pureStateDensity_mul_conjTranspose [Fintype n] (A : Matrix m n ℂ) (ψ : n → ℂ) :
    A * pureStateDensity ψ * Aᴴ = pureStateDensity (A *ᵥ ψ) := by
  ext i j
  simp only [Matrix.mul_apply, pureStateDensity_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Entrywise formula for `pureStateDensity φ * pureStateDensity ψ`. -/
theorem pureStateDensity_mul_pureStateDensity_apply [Fintype n] (φ ψ : n → ℂ) (i j : n) :
    (pureStateDensity φ * pureStateDensity ψ) i j =
      (∑ k : n, star (φ k) * ψ k) * (φ i * star (ψ j)) := by
  simp only [Matrix.mul_apply, pureStateDensity_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Trace of `pureStateDensity φ * pureStateDensity ψ` equals $|\langle\varphi, \psi\rangle|^2$. -/
theorem trace_pureStateDensity_mul [Fintype n] (φ ψ : n → ℂ) :
    (pureStateDensity φ * pureStateDensity ψ).trace =
      (∑ k : n, star (φ k) * ψ k) * (∑ j : n, φ j * star (ψ j)) := by
  simp only [Matrix.trace, Matrix.diag, pureStateDensity_mul_pureStateDensity_apply,
    ← Finset.mul_sum]

/-- `pureStateDensity ψ` is a density matrix if and only if `IsPureStateVector ψ`. -/
@[simp, grind =] theorem isDensityMatrix_pureStateDensity_iff [Fintype n] (ψ : n → ℂ) :
    (pureStateDensity ψ).IsDensityMatrix ↔ IsPureStateVector ψ := by
  rw [Matrix.isDensityMatrix_iff, isPureStateVector_iff, trace_pureStateDensity,
    ← Complex.ofReal_sum, ← Complex.ofReal_one, Complex.ofReal_inj]
  exact and_iff_right (posSemidef_pureStateDensity ψ)

/-- A normalized pure state vector induces a valid quantum density matrix. -/
theorem IsPureStateVector.isDensityMatrix_pureStateDensity [Fintype n] {ψ : n → ℂ}
    (hψ : IsPureStateVector ψ) : (pureStateDensity ψ).IsDensityMatrix :=
  (isDensityMatrix_pureStateDensity_iff ψ).mpr hψ

/-- Statistical mixture $\rho = \sum_i p_i |\psi_i\rangle\langle\psi_i|$ of pure quantum states. -/
def mixedStateDensity [Fintype ι] (p : ι → ℝ) (ψ : ι → n → ℂ) : Matrix n n ℂ :=
  ∑ i : ι, (p i : ℂ) • pureStateDensity (ψ i)

/-- Definitional unfolding of `mixedStateDensity`. -/
lemma mixedStateDensity_def [Fintype ι] (p : ι → ℝ) (ψ : ι → n → ℂ) :
    mixedStateDensity p ψ = ∑ i : ι, (p i : ℂ) • pureStateDensity (ψ i) := by rfl

/-- Pointwise evaluation of `mixedStateDensity p ψ`. -/
@[simp, grind =] theorem mixedStateDensity_apply [Fintype ι] (p : ι → ℝ) (ψ : ι → n → ℂ)
    (a b : n) : mixedStateDensity p ψ a b = ∑ i : ι, (p i : ℂ) * (ψ i a * star (ψ i b)) := by
  simp [mixedStateDensity_def, Matrix.sum_apply]

/-- For nonnegative weights $p_i \ge 0$, `mixedStateDensity p ψ` is positive semidefinite. -/
theorem posSemidef_mixedStateDensity [Fintype ι] [Finite n] {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (ψ : ι → n → ℂ) : (mixedStateDensity p ψ).PosSemidef := by
  rw [mixedStateDensity_def]
  refine Matrix.posSemidef_sum _ fun i _ ↦ ?_
  have hsmul : (p i : ℂ) • pureStateDensity (ψ i) = p i • pureStateDensity (ψ i) := by
    ext a b; simp [Complex.real_smul]
  rw [hsmul]; exact (posSemidef_pureStateDensity (ψ i)).smul (hp i)

/-- For nonnegative weights $p_i \ge 0$, `mixedStateDensity p ψ` is Hermitian. -/
theorem isHermitian_mixedStateDensity [Fintype ι] {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (ψ : ι → n → ℂ) : (mixedStateDensity p ψ).IsHermitian := by
  rw [mixedStateDensity_def]
  refine isSelfAdjoint_sum _ fun i _ ↦ ?_
  have hsmul : (p i : ℂ) • pureStateDensity (ψ i) = p i • pureStateDensity (ψ i) := by
    ext a b; simp [Complex.real_smul]
  rw [hsmul]; exact IsSelfAdjoint.smul (.of_nonneg (hp i)) (isHermitian_pureStateDensity (ψ i))

/-- When every $\psi_i$ is normalized, the trace of `mixedStateDensity p ψ` equals $\sum_i p_i$. -/
theorem trace_mixedStateDensity [Fintype ι] [Fintype n] (p : ι → ℝ) {ψ : ι → n → ℂ}
    (hψ : ∀ i, IsPureStateVector (ψ i)) :
    (mixedStateDensity p ψ).trace = ((∑ i : ι, p i : ℝ) : ℂ) := by
  rw [mixedStateDensity_def, Matrix.trace_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.trace_smul, (hψ i).isDensityMatrix_pureStateDensity.trace, smul_eq_mul, mul_one]

/-- A statistical mixture of normalized pure states with $p_i \ge 0$ and $\sum_i p_i = 1$ is a
density matrix. -/
theorem isDensityMatrix_mixedStateDensity [Fintype ι] [Fintype n] {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i : ι, p i = 1) {ψ : ι → n → ℂ}
    (hψ : ∀ i, IsPureStateVector (ψ i)) : (mixedStateDensity p ψ).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff, trace_mixedStateDensity p hψ, hp1, Complex.ofReal_one]
  exact ⟨posSemidef_mixedStateDensity hp0 ψ, rfl⟩

end PureAndMixedStates

section KrausChannels
variable {ι m n : Type*}

/-- Operator-sum (Kraus) action $\mathcal{N}(\rho) = \sum_i N_i \rho N_i^\dagger$. -/
def krausApply [Fintype ι] [Fintype n] (N : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    Matrix n n ℂ := ∑ i : ι, N i * ρ * (N i)ᴴ

/-- Definitional unfolding of `krausApply`. -/
lemma krausApply_def [Fintype ι] [Fintype n] (N : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    krausApply N ρ = ∑ i : ι, N i * ρ * (N i)ᴴ := by rfl

/-- `krausApply N` maps the zero matrix to zero. -/
@[simp, grind =] theorem krausApply_zero [Fintype ι] [Fintype n] (N : ι → Matrix n n ℂ) :
    krausApply N 0 = 0 := by simp [krausApply_def]

/-- `krausApply N` is additive in the input matrix $\rho$. -/
theorem krausApply_add [Fintype ι] [Fintype n] (N : ι → Matrix n n ℂ) (ρ₁ ρ₂ : Matrix n n ℂ) :
    krausApply N (ρ₁ + ρ₂) = krausApply N ρ₁ + krausApply N ρ₂ := by
  simp only [krausApply_def, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

/-- `krausApply N` is homogeneous with respect to complex scalar multiplication. -/
theorem krausApply_smul [Fintype ι] [Fintype n] (N : ι → Matrix n n ℂ) (c : ℂ)
    (ρ : Matrix n n ℂ) : krausApply N (c • ρ) = c • krausApply N ρ := by
  simp only [krausApply_def, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- `krausApply N` preserves Hermiticity. -/
theorem IsHermitian.krausApply [Fintype ι] [Fintype n] (N : ι → Matrix n n ℂ)
    {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) : (krausApply N ρ).IsHermitian := by
  rw [krausApply_def]
  refine isSelfAdjoint_sum _ fun i _ ↦ ?_
  change (N i * ρ * (N i)ᴴ)ᴴ = N i * ρ * (N i)ᴴ
  simp [Matrix.conjTranspose_mul, hρ.eq, Matrix.mul_assoc]

/-- `krausApply N` preserves positive semidefiniteness. -/
theorem PosSemidef.krausApply [Fintype ι] [Fintype n] (N : ι → Matrix n n ℂ)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) : (krausApply N ρ).PosSemidef :=
  Matrix.posSemidef_sum _ fun i _ ↦ hρ.mul_mul_conjTranspose_same (N i)

/-- Identification of `krausApply N` with `CStarMatrix.krausMap` (complete positivity in
`CStarMatrix`). -/
theorem ofMatrix_symm_krausMap_eq_krausApply [Fintype ι] [Fintype n] (N : ι → Matrix n n ℂ)
    (ρ : Matrix n n ℂ) :
    CStarMatrix.ofMatrix.symm
        (CStarMatrix.krausMap (fun i ↦ CStarMatrix.ofMatrix (N i)ᴴ) (CStarMatrix.ofMatrix ρ)) =
      krausApply N ρ := by
  ext a b
  rw [CStarMatrix.krausMap_apply, krausApply_def, CStarMatrix.ofMatrix_symm_apply,
    CStarMatrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm : CStarMatrix.ofMatrix.symm
      ((CStarMatrix.ofMatrix (N i)ᴴ).conjTranspose * CStarMatrix.ofMatrix ρ *
        CStarMatrix.ofMatrix (N i)ᴴ) = N i * ρ * (N i)ᴴ := by
    rw [← CStarMatrix.star_eq_conjTranspose, CStarMatrix.ofMatrix_symm_mul,
      CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.conjTranspose_conjTranspose]
  exact congrArg (fun M ↦ M a b) hterm

/-- Trace identity $\mathrm{tr}(\mathcal{N}(\rho)) = \mathrm{tr}((\sum_i N_i^\dagger N_i)\rho)$. -/
theorem trace_krausApply [Fintype ι] [Fintype n] (N : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    (krausApply N ρ).trace = ((∑ i : ι, (N i)ᴴ * N i) * ρ).trace := by
  rw [krausApply_def, Matrix.trace_sum, Finset.sum_mul, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Matrix.trace_mul_cycle (N i) ρ (N i)ᴴ, Matrix.mul_assoc]

/-- Kraus completeness criterion $\sum_i N_i^\dagger N_i = I$. -/
def IsKrausComplete [Fintype ι] [Fintype n] [DecidableEq n] (N : ι → Matrix n n ℂ) : Prop :=
  ∑ i : ι, (N i)ᴴ * N i = 1

/-- Definitional unfolding of `IsKrausComplete`. -/
lemma isKrausComplete_def [Fintype ι] [Fintype n] [DecidableEq n] (N : ι → Matrix n n ℂ) :
    IsKrausComplete N = (∑ i : ι, (N i)ᴴ * N i = 1) := by rfl

/-- Equivalence characterization of `IsKrausComplete`. -/
@[simp, grind =] theorem isKrausComplete_iff [Fintype ι] [Fintype n] [DecidableEq n]
    {N : ι → Matrix n n ℂ} : IsKrausComplete N ↔ ∑ i : ι, (N i)ᴴ * N i = 1 := by exact Iff.rfl

/-- Under `IsKrausComplete N`, `krausApply N` is trace-preserving. -/
theorem IsKrausComplete.trace_krausApply [Fintype ι] [Fintype n] [DecidableEq n]
    {N : ι → Matrix n n ℂ} (hN : IsKrausComplete N) (ρ : Matrix n n ℂ) :
    (krausApply N ρ).trace = ρ.trace := by
  rw [Papers.arxiv_2110_08078.trace_krausApply, isKrausComplete_iff.mp hN, Matrix.one_mul]

/-- Under `IsKrausComplete N`, `krausApply N` maps density matrices to density matrices. -/
theorem IsKrausComplete.isDensityMatrix_krausApply [Fintype ι] [Fintype n] [DecidableEq n]
    {N : ι → Matrix n n ℂ} (hN : IsKrausComplete N) {ρ : Matrix n n ℂ}
    (hρ : ρ.IsDensityMatrix) : (krausApply N ρ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨PosSemidef.krausApply N hρ.posSemidef, (hN.trace_krausApply ρ).trans hρ.trace⟩

/-- Random unitary channel action $\mathcal{N}(\rho) = \sum_i p_i U_i \rho U_i^\dagger$. -/
def randomUnitaryApply [Fintype ι] [Fintype n] (p : ι → ℝ) (U : ι → Matrix n n ℂ)
    (ρ : Matrix n n ℂ) : Matrix n n ℂ := ∑ i : ι, (p i : ℂ) • (U i * ρ * (U i)ᴴ)

/-- Definitional unfolding of `randomUnitaryApply`. -/
lemma randomUnitaryApply_def [Fintype ι] [Fintype n] (p : ι → ℝ) (U : ι → Matrix n n ℂ)
    (ρ : Matrix n n ℂ) :
    randomUnitaryApply p U ρ = ∑ i : ι, (p i : ℂ) • (U i * ρ * (U i)ᴴ) := by rfl

/-- Kraus operators $N_i = \sqrt{p_i}\,U_i$ associated with a random unitary channel. -/
def randomUnitaryKraus (p : ι → ℝ) (U : ι → Matrix n n ℂ) (i : ι) : Matrix n n ℂ :=
  (Real.sqrt (p i) : ℂ) • U i

/-- Definitional unfolding of `randomUnitaryKraus`. -/
lemma randomUnitaryKraus_def (p : ι → ℝ) (U : ι → Matrix n n ℂ) :
    randomUnitaryKraus p U = fun i ↦ (Real.sqrt (p i) : ℂ) • U i := by rfl

/-- Pointwise evaluation of `randomUnitaryKraus p U i`. -/
@[simp, grind =] theorem randomUnitaryKraus_apply (p : ι → ℝ) (U : ι → Matrix n n ℂ) (i : ι) :
    randomUnitaryKraus p U i = (Real.sqrt (p i) : ℂ) • U i := by rfl

/-- For $p_i \ge 0$, `krausApply (randomUnitaryKraus p U)` equals `randomUnitaryApply p U`. -/
theorem krausApply_randomUnitaryKraus [Fintype ι] [Fintype n] {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (U : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    krausApply (randomUnitaryKraus p U) ρ = randomUnitaryApply p U ρ := by
  rw [krausApply_def, randomUnitaryApply_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [randomUnitaryKraus_apply, Matrix.conjTranspose_smul, RCLike.star_def,
    Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (hp i)]

/-- When $p_i \ge 0$, $\sum_i p_i = 1$, and $U_i^\dagger U_i = I$, `randomUnitaryKraus p U`
satisfies `IsKrausComplete`. -/
theorem isKrausComplete_randomUnitaryKraus [Fintype ι] [Fintype n] [DecidableEq n] {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i : ι, p i = 1) {U : ι → Matrix n n ℂ}
    (hU : ∀ i, (U i)ᴴ * U i = 1) : IsKrausComplete (randomUnitaryKraus p U) := by
  rw [isKrausComplete_iff]
  have hterm : ∀ i : ι,
      (randomUnitaryKraus p U i)ᴴ * randomUnitaryKraus p U i = (p i : ℂ) • (1 : Matrix n n ℂ) :=
    fun i ↦ by
      simp only [randomUnitaryKraus_apply, Matrix.conjTranspose_smul, RCLike.star_def,
        Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hp0 i), hU i]
  simp_rw [hterm, ← Finset.sum_smul, ← Complex.ofReal_sum, hp1, Complex.ofReal_one, one_smul]

/-- A random unitary channel with $p_i \ge 0$, $\sum_i p_i = 1$, and $U_i^\dagger U_i = I$ preserves
density matrices. -/
theorem isDensityMatrix_randomUnitaryApply [Fintype ι] [Fintype n] [DecidableEq n] {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i : ι, p i = 1) {U : ι → Matrix n n ℂ}
    (hU : ∀ i, (U i)ᴴ * U i = 1) {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    (randomUnitaryApply p U ρ).IsDensityMatrix := by
  rw [← krausApply_randomUnitaryKraus hp0 U ρ]
  exact (isKrausComplete_randomUnitaryKraus hp0 hp1 hU).isDensityMatrix_krausApply hρ

/-- Extended Kraus operators $N_{A, i} \otimes I_B$ on a bipartite system $m \times n$. -/
def extendedKrausOp [DecidableEq n] (N : ι → Matrix m m ℂ) (i : ι) :
    Matrix (m × n) (m × n) ℂ :=
  N i ⊗ₖ (1 : Matrix n n ℂ)

/-- Definitional unfolding of `extendedKrausOp`. -/
lemma extendedKrausOp_def [DecidableEq n] (N : ι → Matrix m m ℂ) :
    extendedKrausOp (n := n) N = fun i ↦ N i ⊗ₖ (1 : Matrix n n ℂ) := by rfl

/-- Pointwise evaluation of `extendedKrausOp N i`. -/
@[simp, grind =] theorem extendedKrausOp_apply [DecidableEq n] (N : ι → Matrix m m ℂ) (i : ι) :
    extendedKrausOp (n := n) N i = N i ⊗ₖ (1 : Matrix n n ℂ) := by rfl

/-- Extended bipartite quantum channel $(\mathcal{N}_A \otimes I_B)(\rho_{AB})$. -/
def extendedKrausApply [Fintype ι] [Fintype m] [Fintype n] [DecidableEq n]
    (N : ι → Matrix m m ℂ) (ρ : Matrix (m × n) (m × n) ℂ) : Matrix (m × n) (m × n) ℂ :=
  krausApply (extendedKrausOp N) ρ

/-- Definitional unfolding of `extendedKrausApply`. -/
lemma extendedKrausApply_def [Fintype ι] [Fintype m] [Fintype n] [DecidableEq n]
    (N : ι → Matrix m m ℂ) (ρ : Matrix (m × n) (m × n) ℂ) :
    extendedKrausApply N ρ = krausApply (extendedKrausOp N) ρ := by rfl

/-- Complete positivity of `krausApply N`: $(\mathcal{N}_A \otimes I_B)(\rho_{AB})$ is positive
semidefinite whenever $\rho_{AB}$ is positive semidefinite. -/
theorem posSemidef_extendedKrausApply [Fintype ι] [Fintype m] [Fintype n] [DecidableEq n]
    (N : ι → Matrix m m ℂ) {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.PosSemidef) :
    (extendedKrausApply N ρ).PosSemidef := by
  rw [extendedKrausApply_def]; exact PosSemidef.krausApply _ hρ

private lemma sum_kronecker_right [Fintype ι] (A : ι → Matrix m m ℂ) (B : Matrix n n ℂ) :
    (∑ i : ι, A i) ⊗ₖ B = ∑ i : ι, (A i ⊗ₖ B) := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; simp [Matrix.sum_apply, Finset.sum_mul]

/-- If `IsKrausComplete N`, then `extendedKrausOp N` also satisfies `IsKrausComplete`. -/
theorem IsKrausComplete.extendedKrausOp [Fintype ι] [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {N : ι → Matrix m m ℂ} (hN : IsKrausComplete N) :
    IsKrausComplete (Papers.arxiv_2110_08078.extendedKrausOp (n := n) N) := by
  rw [isKrausComplete_iff]
  have hterm : ∀ i : ι,
      (Papers.arxiv_2110_08078.extendedKrausOp (n := n) N i)ᴴ *
        Papers.arxiv_2110_08078.extendedKrausOp (n := n) N i =
        ((N i)ᴴ * N i) ⊗ₖ (1 : Matrix n n ℂ) := fun i ↦ by
    rw [extendedKrausOp_apply, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← sum_kronecker_right, isKrausComplete_iff.mp hN,
    Matrix.one_kronecker_one]

/-- On a product state $\rho_A \otimes \rho_B$, $(\mathcal{N}_A \otimes I_B)(\rho_A \otimes \rho_B)
= \mathcal{N}_A(\rho_A) \otimes \rho_B$. -/
@[simp, grind =] theorem extendedKrausApply_kronecker [Fintype ι] [Fintype m] [Fintype n]
    [DecidableEq n] (N : ι → Matrix m m ℂ) (ρA : Matrix m m ℂ) (ρB : Matrix n n ℂ) :
    extendedKrausApply N (ρA ⊗ₖ ρB) = krausApply N ρA ⊗ₖ ρB := by
  rw [extendedKrausApply_def, krausApply_def, krausApply_def, sum_kronecker_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [extendedKrausOp_apply, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

end KrausChannels

end Papers.arxiv_2110_08078
end
