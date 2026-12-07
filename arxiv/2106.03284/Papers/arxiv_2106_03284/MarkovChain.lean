module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Exactly solvable discrete time
   birth and death processes", arXiv:2106.03284, https://arxiv.org/abs/2106.03284, DOI:
   https://doi.org/10.1063/5.0079228. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Stationary Markov Chains on Finite and Semi-Infinite Lattices

Formalization under standard Lean axioms of the general Markov-chain foundations of Section 2
(`Markov chain`) of Ryu Sasaki, *Exactly solvable discrete time birth and death processes*,
`arXiv:2106.03284v1` (`main.tex`, lines 148–215), for both finite
state spaces (specializing to `Fin (N + 1)`) and the semi-infinite lattice `ℕ` (`ℤ_{≥ 0}`):

1. **Column-stochastic transition operators and probability distributions**:
   `IsColStochasticMatrix` (bridged to `Matrix.colStochastic ℝ S` and closed under `1`, `*`, and
   `L ^ ℓ`), `IsFinProbDist`, `IsNatColStochastic`, and `IsNatProbDist`.
2. **Next-step evolution and conservation of probability**:
   `Matrix.mulVec` on finite state spaces and `natMarkovStep` on `ℕ`, establishing row and product
   summability, Fubini conservation of mass, `ℓ¹`-contraction, and invariance of probability laws.
3. **Spectral bounds, stationary distribution existence, and eigenvector sign changes**:
   eigenvalue bounds `-1 ≤ κ ≤ 1`, existence of a stationary probability distribution on nonempty
   finite state spaces via Cesàro averages on the compact probability simplex, `κ = 1` for
   probability-distribution eigenvectors, vanishing sum for `κ ≠ 1`, and strict sign changes
   `(∃ x, 0 < v x) ∧ (∃ y, v y < 0)` for nonzero eigenvectors with `κ ≠ 1`.
4. **Initial value problem and `ℓ`-step transition probabilities**:
   `(L.mulVec)^[ℓ] p₀ = (L ^ ℓ).mulVec p₀`, point-mass evolution `(L ^ ℓ) x y`, recursive kernels
   `natMarkovKernelPow` on `ℕ`, Chapman–Kolmogorov identity, and `ℓ`-step initial value formulas.

## Main declarations

* `Papers.arxiv_2106_03284.IsColStochasticMatrix`,
  `Papers.arxiv_2106_03284.mem_colStochastic_iff_isColStochasticMatrix`,
  `Papers.arxiv_2106_03284.IsFinProbDist`,
  `Papers.arxiv_2106_03284.IsNatColStochastic`,
  `Papers.arxiv_2106_03284.IsNatProbDist`.
* `Papers.arxiv_2106_03284.IsColStochasticMatrix.sum_mulVec`,
  `Papers.arxiv_2106_03284.IsColStochasticMatrix.isFinProbDist_mulVec`,
  `Papers.arxiv_2106_03284.natMarkovStep`,
  `Papers.arxiv_2106_03284.IsNatColStochastic.hasSum_natMarkovStep`,
  `Papers.arxiv_2106_03284.IsNatColStochastic.isNatProbDist_natMarkovStep`.
* `Papers.arxiv_2106_03284.IsColStochasticMatrix.eigenvalue_mem_Icc`,
  `Papers.arxiv_2106_03284.IsColStochasticMatrix.exists_stationary_finProbDist`,
  `Papers.arxiv_2106_03284.IsColStochasticMatrix.eigenvalue_eq_one_of_isFinProbDist`,
  `Papers.arxiv_2106_03284.IsColStochasticMatrix.exists_pos_and_neg_of_mulVec_eq_smul`,
  `Papers.arxiv_2106_03284.IsNatColStochastic.eigenvalue_mem_Icc`,
  `Papers.arxiv_2106_03284.IsNatColStochastic.eigenvalue_eq_one_of_isNatProbDist`,
  `Papers.arxiv_2106_03284.IsNatColStochastic.exists_pos_and_neg_of_natMarkovStep_eq_mul`.
* `Papers.arxiv_2106_03284.mulVec_iterate`,
  `Papers.arxiv_2106_03284.pow_mulVec_single_one`,
  `Papers.arxiv_2106_03284.natMarkovKernelPow`,
  `Papers.arxiv_2106_03284.IsNatColStochastic.natMarkovKernelPow_add`,
  `Papers.arxiv_2106_03284.IsNatColStochastic.natMarkovStep_iterate_apply`,
  `Papers.arxiv_2106_03284.IsNatColStochastic.natMarkovStep_iterate_ite_one`.

## Source correspondence

`main.tex`, Section 2 (`\label{sec:Markov}`, lines 148–215):
* `\label{ldef}` (`lines 159–168`): `IsColStochasticMatrix`,
  `mem_colStochastic_iff_isColStochasticMatrix`, `IsFinProbDist`, `IsNatColStochastic`,
  `IsNatProbDist`.
* `\label{nextstep}` (`lines 169–178`): `IsColStochasticMatrix.sum_mulVec`,
  `IsColStochasticMatrix.isFinProbDist_mulVec`, `natMarkovStep`,
  `IsNatColStochastic.summable_mul`, `IsNatColStochastic.hasSum_natMarkovStep`,
  `IsNatColStochastic.tsum_natMarkovStep`, `IsNatColStochastic.isNatProbDist_natMarkovStep`.
* `\label{eigbound}` (`lines 179–195`): `IsColStochasticMatrix.eigenvalue_mem_Icc`,
  `IsColStochasticMatrix.exists_stationary_finProbDist`,
  `IsColStochasticMatrix.eigenvalue_eq_one_of_isFinProbDist`,
  `IsColStochasticMatrix.sum_eq_zero_of_mulVec_eq_smul`,
  `IsColStochasticMatrix.not_isFinProbDist_of_mulVec_eq_smul`,
  `IsColStochasticMatrix.exists_pos_and_neg_of_mulVec_eq_smul`,
  `IsNatColStochastic.eigenvalue_mem_Icc`,
  `IsNatColStochastic.eigenvalue_eq_one_of_isNatProbDist`,
  `IsNatColStochastic.tsum_eq_zero_of_natMarkovStep_eq_mul`,
  `IsNatColStochastic.not_isNatProbDist_of_natMarkovStep_eq_mul`,
  `IsNatColStochastic.exists_pos_and_neg_of_natMarkovStep_eq_mul`.
* `\label{inipro}` (`lines 198–206`): `mulVec_iterate`, `mulVec_iterate_apply`,
  `IsColStochasticMatrix.isFinProbDist_pow_mulVec`, `natMarkovKernelPow`,
  `IsNatColStochastic.natMarkovKernelPow`, `IsNatColStochastic.natMarkovKernelPow_add`,
  `IsNatColStochastic.natMarkovStep_iterate_apply`,
  `IsNatColStochastic.isNatProbDist_iterate_natMarkovStep`.
* `\label{ellpro}` (`lines 207–213`): `pow_mulVec_single_one`, `mulVec_iterate_single_one`,
  `mulVec_iterate_ite_one`, `IsNatColStochastic.natMarkovStep_iterate_ite_one`,
  `IsNatColStochastic.natMarkovStep_iterate_single_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_03284

open Filter Finset
open scoped BigOperators Matrix Topology

/-! ### 1. Column-stochastic transition operators and probability distributions -/

section FiniteStochastic

variable {S : Type*} [Fintype S] {L : Matrix S S ℝ} {p : S → ℝ}

/-- A real square matrix `L` on a finite state space `S` is column-stochastic if all entries are
nonnegative and every column sums to `1`, representing transition probabilities `L x y` from `y`
to `x`. -/
def IsColStochasticMatrix (L : Matrix S S ℝ) : Prop :=
  (∀ x y, 0 ≤ L x y) ∧ ∀ y, ∑ x, L x y = 1

lemma isColStochasticMatrix_def (L : Matrix S S ℝ) :
    IsColStochasticMatrix L = ((∀ x y, 0 ≤ L x y) ∧ ∀ y, ∑ x, L x y = 1) := by rfl

@[grind =] lemma isColStochasticMatrix_iff :
    IsColStochasticMatrix L ↔ (∀ x y, 0 ≤ L x y) ∧ ∀ y, ∑ x, L x y = 1 := by rfl

lemma IsColStochasticMatrix.nonneg (hL : IsColStochasticMatrix L) (x y : S) : 0 ≤ L x y :=
  hL.1 x y

lemma IsColStochasticMatrix.col_sum_eq_one (hL : IsColStochasticMatrix L) (y : S) :
    ∑ x, L x y = 1 := hL.2 y

lemma IsColStochasticMatrix.entry_le_one (hL : IsColStochasticMatrix L) (x y : S) : L x y ≤ 1 := by
  rw [← hL.col_sum_eq_one y]
  exact single_le_sum (fun z _ ↦ hL.nonneg z y) (mem_univ x)

lemma isColStochasticMatrix_iff_mem_colStochastic [DecidableEq S] :
    IsColStochasticMatrix L ↔ L ∈ Matrix.colStochastic ℝ S :=
  Matrix.mem_colStochastic_iff_sum.symm

/-- Membership in `Matrix.colStochastic ℝ S` is equivalent to `IsColStochasticMatrix`. -/
lemma mem_colStochastic_iff_isColStochasticMatrix [DecidableEq S] :
    L ∈ Matrix.colStochastic ℝ S ↔ IsColStochasticMatrix L :=
  Matrix.mem_colStochastic_iff_sum

@[simp, grind ←]
lemma isColStochasticMatrix_permMatrix [DecidableEq S] (σ : Equiv.Perm S) :
    IsColStochasticMatrix (σ.permMatrix ℝ) :=
  isColStochasticMatrix_iff_mem_colStochastic.mpr Matrix.permMatrix_mem_colStochastic

/-- The identity matrix on a finite state space is column-stochastic. -/
@[simp, grind ←]
lemma isColStochasticMatrix_one [DecidableEq S] : IsColStochasticMatrix (1 : Matrix S S ℝ) :=
  isColStochasticMatrix_iff_mem_colStochastic.mpr (Submonoid.one_mem _)

/-- The product of two column-stochastic matrices is column-stochastic. -/
lemma IsColStochasticMatrix.mul {L₁ L₂ : Matrix S S ℝ} (h₁ : IsColStochasticMatrix L₁)
    (h₂ : IsColStochasticMatrix L₂) : IsColStochasticMatrix (L₁ * L₂) := by
  classical
  exact isColStochasticMatrix_iff_mem_colStochastic.mpr
    (Submonoid.mul_mem _ (isColStochasticMatrix_iff_mem_colStochastic.mp h₁)
      (isColStochasticMatrix_iff_mem_colStochastic.mp h₂))

/-- Any natural power `L ^ ℓ` of a column-stochastic matrix `L` is column-stochastic. -/
lemma IsColStochasticMatrix.pow [DecidableEq S] (hL : IsColStochasticMatrix L) (ℓ : ℕ) :
    IsColStochasticMatrix (L ^ ℓ) :=
  isColStochasticMatrix_iff_mem_colStochastic.mpr
    (Submonoid.pow_mem _ (isColStochasticMatrix_iff_mem_colStochastic.mp hL) ℓ)

/-- A real vector `p : S → ℝ` on a finite state space `S` is a probability distribution if it is
entrywise nonnegative and its entries sum to `1`. -/
def IsFinProbDist (p : S → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

lemma isFinProbDist_def (p : S → ℝ) :
    IsFinProbDist p = ((∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1) := by rfl

@[grind =] lemma isFinProbDist_iff :
    IsFinProbDist p ↔ (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 := by rfl

lemma IsFinProbDist.nonneg (hp : IsFinProbDist p) (x : S) : 0 ≤ p x := hp.1 x

lemma IsFinProbDist.sum_eq_one (hp : IsFinProbDist p) : ∑ x, p x = 1 := hp.2

lemma IsFinProbDist.le_one (hp : IsFinProbDist p) (x : S) : p x ≤ 1 := by
  rw [← hp.sum_eq_one]
  exact single_le_sum (fun z _ ↦ hp.nonneg z) (mem_univ x)

lemma IsFinProbDist.ne_zero (hp : IsFinProbDist p) : p ≠ 0 := by
  intro h0; have hsum := hp.sum_eq_one; simp [h0] at hsum

lemma IsFinProbDist.nonempty (hp : IsFinProbDist p) : Nonempty S := by
  by_contra! h; have hsum := hp.sum_eq_one; simp at hsum

lemma IsFinProbDist.exists_pos (hp : IsFinProbDist p) : ∃ x, 0 < p x := by
  by_contra! hle
  have hzero : ∑ x, p x = 0 := sum_eq_zero fun x _ ↦ le_antisymm (hle x) (hp.nonneg x)
  linarith [hp.sum_eq_one]

lemma isColStochasticMatrix_iff_forall_isFinProbDist :
    IsColStochasticMatrix L ↔ ∀ y, IsFinProbDist (fun x ↦ L x y) :=
  ⟨fun hL y ↦ ⟨fun x ↦ hL.nonneg x y, hL.col_sum_eq_one y⟩,
    fun h ↦ ⟨fun x y ↦ (h y).nonneg x, fun y ↦ (h y).sum_eq_one⟩⟩

lemma IsColStochasticMatrix.isFinProbDist_col (hL : IsColStochasticMatrix L) (y : S) :
    IsFinProbDist (fun x ↦ L x y) :=
  isColStochasticMatrix_iff_forall_isFinProbDist.mp hL y

@[simp, grind ←]
lemma isFinProbDist_single [DecidableEq S] (y : S) : IsFinProbDist (Pi.single y (1 : ℝ)) := by
  refine ⟨fun x ↦ ?_, by simp⟩
  rcases eq_or_ne x y with rfl | hne
  · simp
  · simp [hne]

@[simp]
lemma isFinProbDist_ite [DecidableEq S] (y : S) :
    IsFinProbDist (fun x ↦ if x = y then (1 : ℝ) else 0) :=
  ⟨fun x ↦ by dsimp only; split_ifs <;> norm_num, by simp⟩

end FiniteStochastic

section NatStochastic

variable {L : ℕ → ℕ → ℝ} {p : ℕ → ℝ}

/-- A kernel `L : ℕ → ℕ → ℝ` on the semi-infinite lattice `ℕ` is column-stochastic if all entries
are nonnegative and every column `fun x ↦ L x y` has infinite sum `1`. -/
def IsNatColStochastic (L : ℕ → ℕ → ℝ) : Prop :=
  (∀ x y, 0 ≤ L x y) ∧ ∀ y, HasSum (fun x ↦ L x y) 1

lemma isNatColStochastic_def (L : ℕ → ℕ → ℝ) :
    IsNatColStochastic L = ((∀ x y, 0 ≤ L x y) ∧ ∀ y, HasSum (fun x ↦ L x y) 1) := by rfl

@[grind =] lemma isNatColStochastic_iff :
    IsNatColStochastic L ↔ (∀ x y, 0 ≤ L x y) ∧ ∀ y, HasSum (fun x ↦ L x y) 1 := by rfl

lemma IsNatColStochastic.nonneg (hL : IsNatColStochastic L) (x y : ℕ) : 0 ≤ L x y := hL.1 x y

lemma IsNatColStochastic.hasSum (hL : IsNatColStochastic L) (y : ℕ) : HasSum (fun x ↦ L x y) 1 :=
  hL.2 y

lemma IsNatColStochastic.summable (hL : IsNatColStochastic L) (y : ℕ) :
    Summable (fun x ↦ L x y) := (hL.hasSum y).summable

lemma IsNatColStochastic.tsum_eq_one (hL : IsNatColStochastic L) (y : ℕ) : ∑' x, L x y = 1 :=
  (hL.hasSum y).tsum_eq

lemma IsNatColStochastic.entry_le_one (hL : IsNatColStochastic L) (x y : ℕ) : L x y ≤ 1 := by
  rw [← hL.tsum_eq_one y]
  exact (hL.summable y).le_tsum x fun z _ ↦ hL.nonneg z y

lemma isNatColStochastic_iff_summable_and_tsum_eq_one :
    IsNatColStochastic L ↔
      (∀ x y, 0 ≤ L x y) ∧ (∀ y, Summable (fun x ↦ L x y)) ∧ ∀ y, ∑' x, L x y = 1 :=
  ⟨fun hL ↦ ⟨hL.nonneg, hL.summable, hL.tsum_eq_one⟩,
    fun ⟨h0, hs, ht⟩ ↦ ⟨h0, fun y ↦ ht y ▸ (hs y).hasSum⟩⟩

/-- A real sequence `p : ℕ → ℝ` is a probability distribution on `ℕ` if it is entrywise
nonnegative and has infinite sum `1`. -/
def IsNatProbDist (p : ℕ → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ HasSum p 1

lemma isNatProbDist_def (p : ℕ → ℝ) : IsNatProbDist p = ((∀ x, 0 ≤ p x) ∧ HasSum p 1) := by rfl

@[grind =] lemma isNatProbDist_iff : IsNatProbDist p ↔ (∀ x, 0 ≤ p x) ∧ HasSum p 1 := by rfl

lemma IsNatProbDist.nonneg (hp : IsNatProbDist p) (x : ℕ) : 0 ≤ p x := hp.1 x

lemma IsNatProbDist.hasSum (hp : IsNatProbDist p) : HasSum p 1 := hp.2

lemma IsNatProbDist.summable (hp : IsNatProbDist p) : Summable p := hp.hasSum.summable

lemma IsNatProbDist.summable_abs (hp : IsNatProbDist p) : Summable (fun x ↦ |p x|) :=
  hp.summable.abs

lemma IsNatProbDist.tsum_eq_one (hp : IsNatProbDist p) : ∑' x, p x = 1 := hp.hasSum.tsum_eq

lemma IsNatProbDist.le_one (hp : IsNatProbDist p) (x : ℕ) : p x ≤ 1 := by
  rw [← hp.tsum_eq_one]
  exact hp.summable.le_tsum x fun z _ ↦ hp.nonneg z

lemma IsNatProbDist.ne_zero (hp : IsNatProbDist p) : p ≠ 0 := by
  intro h0; have hsum := hp.tsum_eq_one; simp [h0] at hsum

lemma IsNatProbDist.exists_pos (hp : IsNatProbDist p) : ∃ x, 0 < p x := by
  by_contra! hle
  exact hp.ne_zero (funext fun x ↦ le_antisymm (hle x) (hp.nonneg x))

lemma isNatProbDist_iff_summable_and_tsum_eq_one :
    IsNatProbDist p ↔ (∀ x, 0 ≤ p x) ∧ Summable p ∧ ∑' x, p x = 1 :=
  ⟨fun hp ↦ ⟨hp.nonneg, hp.summable, hp.tsum_eq_one⟩,
    fun ⟨h0, hs, ht⟩ ↦ ⟨h0, ht ▸ hs.hasSum⟩⟩

lemma isNatColStochastic_iff_forall_isNatProbDist :
    IsNatColStochastic L ↔ ∀ y, IsNatProbDist (fun x ↦ L x y) :=
  ⟨fun hL y ↦ ⟨fun x ↦ hL.nonneg x y, hL.hasSum y⟩,
    fun h ↦ ⟨fun x y ↦ (h y).nonneg x, fun y ↦ (h y).hasSum⟩⟩

lemma IsNatColStochastic.isNatProbDist_col (hL : IsNatColStochastic L) (y : ℕ) :
    IsNatProbDist (fun x ↦ L x y) :=
  isNatColStochastic_iff_forall_isNatProbDist.mp hL y

@[simp]
lemma isNatProbDist_ite (y : ℕ) : IsNatProbDist (fun x ↦ if x = y then (1 : ℝ) else 0) :=
  ⟨fun x ↦ by dsimp only; split_ifs <;> norm_num, hasSum_ite_eq y 1⟩

@[simp, grind ←]
lemma isNatProbDist_single (y : ℕ) : IsNatProbDist (Pi.single y (1 : ℝ)) := by
  have h : (Pi.single y (1 : ℝ) : ℕ → ℝ) = fun x ↦ if x = y then (1 : ℝ) else 0 := by
    ext x
    rcases eq_or_ne x y with rfl | hne
    · simp
    · simp [hne]
  rw [h]; exact isNatProbDist_ite y

end NatStochastic

/-! ### 2. Next-step evolution and conservation of probability -/

section FiniteEvolution

variable {S : Type*} [Fintype S] {L : Matrix S S ℝ} {p : S → ℝ}

/-- Applying a column-stochastic matrix `L` via `L.mulVec` preserves the sum of coordinates. -/
lemma IsColStochasticMatrix.sum_mulVec (hL : IsColStochasticMatrix L) (p : S → ℝ) :
    ∑ x, L.mulVec p x = ∑ y, p y := by
  classical
  exact Matrix.sum_mulVec_of_mem_colStochastic (isColStochasticMatrix_iff_mem_colStochastic.mp hL)

lemma IsColStochasticMatrix.mulVec_nonneg (hL : IsColStochasticMatrix L) (hp : ∀ x, 0 ≤ p x)
    (x : S) : 0 ≤ L.mulVec p x :=
  sum_nonneg fun y _ ↦ mul_nonneg (hL.nonneg x y) (hp y)

/-- `ℓ¹`-contraction for column-stochastic matrices: `∑ x, |L.mulVec v x| ≤ ∑ y, |v y|`. -/
lemma IsColStochasticMatrix.sum_abs_mulVec_le (hL : IsColStochasticMatrix L) (v : S → ℝ) :
    ∑ x, |L.mulVec v x| ≤ ∑ y, |v y| := by
  calc
    ∑ x, |L.mulVec v x|
      ≤ ∑ x, ∑ y, |L x y * v y| :=
        sum_le_sum fun x _ ↦ abs_sum_le_sum_abs (fun y ↦ L x y * v y) univ
    _ = ∑ x, ∑ y, L x y * |v y| := by
        refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hL.nonneg x y)]
    _ = ∑ y, (∑ x, L x y) * |v y| := by
        rw [sum_comm]
        exact sum_congr rfl fun y _ ↦ (sum_mul univ (fun x ↦ L x y) |v y|).symm
    _ = ∑ y, |v y| := by simp [hL.col_sum_eq_one]

/-- One-step Markov evolution `L.mulVec p` preserves finite probability distributions. -/
lemma IsColStochasticMatrix.isFinProbDist_mulVec (hL : IsColStochasticMatrix L)
    (hp : IsFinProbDist p) : IsFinProbDist (L.mulVec p) :=
  ⟨hL.mulVec_nonneg hp.nonneg, (hL.sum_mulVec p).trans hp.sum_eq_one⟩

end FiniteEvolution

section NatEvolution

variable {L : ℕ → ℕ → ℝ} {p : ℕ → ℝ}

private lemma abs_tsum_le_tsum_abs_of_summable {a : ℕ → ℝ} (ha : Summable (fun y ↦ |a y|)) :
    |∑' y, a y| ≤ ∑' y, |a y| := by
  have ha' : Summable a := ha.of_abs
  rw [abs_le]
  refine ⟨?_, Summable.tsum_le_tsum (fun y ↦ le_abs_self (a y)) ha' ha⟩
  rw [← tsum_neg]
  exact Summable.tsum_le_tsum (fun y ↦ neg_abs_le (a y)) ha.neg ha'

/-- One-step Markov evolution on the semi-infinite lattice `ℕ`:
`natMarkovStep L p x = ∑' y, L x y * p y`. -/
noncomputable def natMarkovStep (L : ℕ → ℕ → ℝ) (p : ℕ → ℝ) (x : ℕ) : ℝ :=
  ∑' y : ℕ, L x y * p y

lemma natMarkovStep_def :
    natMarkovStep = fun (L : ℕ → ℕ → ℝ) (p : ℕ → ℝ) (x : ℕ) ↦ ∑' y : ℕ, L x y * p y := by rfl

@[simp, grind =]
lemma natMarkovStep_apply (L : ℕ → ℕ → ℝ) (p : ℕ → ℝ) (x : ℕ) :
    natMarkovStep L p x = ∑' y : ℕ, L x y * p y := by rfl

lemma IsNatColStochastic.summable_abs_mul (hL : IsNatColStochastic L)
    (hp : Summable (fun y ↦ |p y|)) (x : ℕ) : Summable (fun y ↦ |L x y * p y|) := by
  refine Summable.of_nonneg_of_le (fun y ↦ abs_nonneg _) (fun y ↦ ?_) hp
  rw [abs_mul, abs_of_nonneg (hL.nonneg x y)]
  exact mul_le_of_le_one_left (abs_nonneg (p y)) (hL.entry_le_one x y)

/-- For a column-stochastic kernel `L` on `ℕ` and an absolutely summable vector `p`, each row
series `fun y ↦ L x y * p y` defining `natMarkovStep L p x` is summable. -/
lemma IsNatColStochastic.summable_mul (hL : IsNatColStochastic L)
    (hp : Summable (fun y ↦ |p y|)) (x : ℕ) : Summable (fun y ↦ L x y * p y) :=
  (hL.summable_abs_mul hp x).of_abs

lemma IsNatColStochastic.summable_uncurry_abs_mul (hL : IsNatColStochastic L)
    (hp : Summable (fun y ↦ |p y|)) :
    Summable (Function.uncurry fun x y ↦ |L x y * p y|) := by
  have hswap : Summable (fun yx : ℕ × ℕ ↦ |L yx.2 yx.1 * p yx.1|) := by
    rw [summable_prod_of_nonneg (fun _ ↦ abs_nonneg _)]
    have hrow : ∀ y, (fun x ↦ |L x y * p y|) = fun x ↦ L x y * |p y| := fun y ↦ by
      ext x; rw [abs_mul, abs_of_nonneg (hL.nonneg x y)]
    refine ⟨fun y ↦ hrow y ▸ (hL.summable y).mul_right |p y|, ?_⟩
    have htsum : (fun y ↦ ∑' x, |L x y * p y|) = fun y ↦ |p y| := by
      ext y; rw [hrow y, tsum_mul_right, hL.tsum_eq_one y, one_mul]
    rwa [htsum]
  exact hswap.prod_symm

lemma IsNatColStochastic.summable_uncurry_mul (hL : IsNatColStochastic L)
    (hp : Summable (fun y ↦ |p y|)) :
    Summable (Function.uncurry fun x y ↦ L x y * p y) :=
  (hL.summable_uncurry_abs_mul hp).of_abs

lemma IsNatColStochastic.summable_abs_natMarkovStep (hL : IsNatColStochastic L)
    (hp : Summable (fun y ↦ |p y|)) : Summable (fun x ↦ |natMarkovStep L p x|) :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun x ↦ abs_tsum_le_tsum_abs_of_summable (hL.summable_abs_mul hp x))
    (hL.summable_uncurry_abs_mul hp).prod

lemma IsNatColStochastic.summable_natMarkovStep (hL : IsNatColStochastic L)
    (hp : Summable (fun y ↦ |p y|)) : Summable (natMarkovStep L p) :=
  (hL.summable_abs_natMarkovStep hp).of_abs

lemma IsNatColStochastic.tsum_abs_natMarkovStep_le (hL : IsNatColStochastic L)
    (hp : Summable (fun y ↦ |p y|)) : ∑' x, |natMarkovStep L p x| ≤ ∑' y, |p y| := by
  have hunc := hL.summable_uncurry_abs_mul hp
  calc
    ∑' x, |natMarkovStep L p x|
      ≤ ∑' x, ∑' y, |L x y * p y| :=
        Summable.tsum_le_tsum
          (fun x ↦ abs_tsum_le_tsum_abs_of_summable (hL.summable_abs_mul hp x))
          (hL.summable_abs_natMarkovStep hp) hunc.prod
    _ = ∑' y, ∑' x, |L x y * p y| := (Summable.tsum_comm hunc).symm
    _ = ∑' y, |p y| := by
        refine tsum_congr fun y ↦ ?_
        have hrow : (fun x ↦ |L x y * p y|) = fun x ↦ L x y * |p y| := by
          ext x; rw [abs_mul, abs_of_nonneg (hL.nonneg x y)]
        rw [hrow, tsum_mul_right, hL.tsum_eq_one y, one_mul]

/-- Fubini conservation of total mass on `ℕ`: `∑' x, natMarkovStep L p x = ∑' y, p y` for
column-stochastic `L` and absolutely summable `p`. -/
lemma IsNatColStochastic.tsum_natMarkovStep (hL : IsNatColStochastic L)
    (hp : Summable (fun y ↦ |p y|)) : ∑' x, natMarkovStep L p x = ∑' y, p y := by
  calc
    ∑' x, natMarkovStep L p x
      = ∑' x, ∑' y, L x y * p y := by rfl
    _ = ∑' y, ∑' x, L x y * p y := (Summable.tsum_comm (hL.summable_uncurry_mul hp)).symm
    _ = ∑' y, p y := by
        refine tsum_congr fun y ↦ ?_
        rw [tsum_mul_right, hL.tsum_eq_one y, one_mul]

/-- Fubini conservation in `HasSum` form: `HasSum (natMarkovStep L p) (∑' y, p y)` whenever `L` is
column-stochastic and `p` is absolutely summable. -/
lemma IsNatColStochastic.hasSum_natMarkovStep (hL : IsNatColStochastic L)
    (hp : Summable (fun y ↦ |p y|)) : HasSum (natMarkovStep L p) (∑' y, p y) :=
  hL.tsum_natMarkovStep hp ▸ (hL.summable_natMarkovStep hp).hasSum

lemma IsNatColStochastic.natMarkovStep_nonneg (hL : IsNatColStochastic L)
    (hp : ∀ y, 0 ≤ p y) (x : ℕ) : 0 ≤ natMarkovStep L p x :=
  tsum_nonneg fun y ↦ mul_nonneg (hL.nonneg x y) (hp y)

/-- Conservation of probability on `ℕ`: `natMarkovStep L p` is a probability distribution whenever
`L` is column-stochastic and `p` is a probability distribution. -/
lemma IsNatColStochastic.isNatProbDist_natMarkovStep (hL : IsNatColStochastic L)
    (hp : IsNatProbDist p) : IsNatProbDist (natMarkovStep L p) :=
  ⟨hL.natMarkovStep_nonneg hp.nonneg,
    hp.tsum_eq_one ▸ hL.hasSum_natMarkovStep hp.summable_abs⟩

end NatEvolution

/-! ### 3. Eigenvalue bounds, stationary distribution existence, and eigenvector sign changes -/

section FiniteSpectrum

variable {S : Type*} [Fintype S] {L : Matrix S S ℝ} {v : S → ℝ} {κ : ℝ}

/-- Any real eigenvalue `κ` of a column-stochastic matrix `L` on a finite state space satisfies
`|κ| ≤ 1`. -/
lemma IsColStochasticMatrix.abs_eigenvalue_le_one (hL : IsColStochasticMatrix L) (hv : v ≠ 0)
    (heig : L.mulVec v = κ • v) : |κ| ≤ 1 := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hv
  have hnorm_pos : 0 < ∑ x, |v x| :=
    lt_of_lt_of_le (abs_pos.mpr hx₀) (single_le_sum (fun x _ ↦ abs_nonneg (v x)) (mem_univ x₀))
  have hle : |κ| * ∑ x, |v x| ≤ 1 * ∑ x, |v x| := by
    calc
      |κ| * ∑ x, |v x|
        = ∑ x, |κ * v x| := by
          rw [mul_sum]; exact sum_congr rfl fun x _ ↦ (abs_mul κ (v x)).symm
      _ = ∑ x, |L.mulVec v x| := by
          refine sum_congr rfl fun x _ ↦ ?_
          have hx := congr_fun heig x
          simp only [Pi.smul_apply, smul_eq_mul] at hx; rw [hx]
      _ ≤ ∑ x, |v x| := hL.sum_abs_mulVec_le v
      _ = 1 * ∑ x, |v x| := (one_mul _).symm
  exact le_of_mul_le_mul_right hle hnorm_pos

/-- Every real eigenvalue `κ` of a finite column-stochastic matrix `L` satisfies `-1 ≤ κ ≤ 1`. -/
lemma IsColStochasticMatrix.eigenvalue_mem_Icc (hL : IsColStochasticMatrix L) (hv : v ≠ 0)
    (heig : L.mulVec v = κ • v) : -1 ≤ κ ∧ κ ≤ 1 :=
  abs_le.mp (hL.abs_eigenvalue_le_one hv heig)

private lemma isCompact_setOf_isFinProbDist : IsCompact {p : S → ℝ | IsFinProbDist p} := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : S ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hclosed : IsClosed {p : S → ℝ | IsFinProbDist p} := by
    have heq : {p : S → ℝ | IsFinProbDist p} =
        (⋂ x : S, {p : S → ℝ | 0 ≤ p x}) ∩ {p : S → ℝ | ∑ x, p x = 1} := by
      ext p; simp [isFinProbDist_iff]
    rw [heq]
    exact (isClosed_iInter fun x ↦ isClosed_Ici.preimage (continuous_apply x)).inter
      (isClosed_singleton.preimage (continuous_finsetSum univ fun x _ ↦ continuous_apply x))
  exact hbox.of_isClosed_subset hclosed fun p hp x _ ↦ ⟨hp.nonneg x, hp.le_one x⟩

lemma IsColStochasticMatrix.isFinProbDist_iterate_mulVec (hL : IsColStochasticMatrix L) (ℓ : ℕ)
    {p₀ : S → ℝ} (hp₀ : IsFinProbDist p₀) : IsFinProbDist ((L.mulVec)^[ℓ] p₀) := by
  induction ℓ with
  | zero => exact hp₀
  | succ k ih => rw [Function.iterate_succ_apply']; exact hL.isFinProbDist_mulVec ih

/-- Every column-stochastic matrix on a nonempty finite state space admits a stationary probability
distribution `v` satisfying `IsFinProbDist v` and `L.mulVec v = v`. -/
theorem IsColStochasticMatrix.exists_stationary_finProbDist [Nonempty S]
    (hL : IsColStochasticMatrix L) : ∃ v : S → ℝ, IsFinProbDist v ∧ L.mulVec v = v := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty S›
  let p₀ : S → ℝ := Pi.single x₀ 1
  have hp₀ : IsFinProbDist p₀ := isFinProbDist_single x₀
  let c : ℕ → S → ℝ := fun K ↦ ((K + 1 : ℝ))⁻¹ • ∑ k ∈ range (K + 1), (L.mulVec)^[k] p₀
  have hc_mem : ∀ K, c K ∈ {p : S → ℝ | IsFinProbDist p} := fun K ↦ by
    have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    refine ⟨fun x ↦ ?_, ?_⟩
    · simp only [c, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hKpos.le)
        (sum_nonneg fun k _ ↦ (hL.isFinProbDist_iterate_mulVec k hp₀).nonneg x)
    · simp only [c, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← mul_sum]
      rw [sum_comm]
      have hinner : ∑ k ∈ range (K + 1), ∑ x : S, (L.mulVec)^[k] p₀ x = (K : ℝ) + 1 := by
        calc
          ∑ k ∈ range (K + 1), ∑ x : S, (L.mulVec)^[k] p₀ x
            = ∑ _k ∈ range (K + 1), (1 : ℝ) :=
              sum_congr rfl fun k _ ↦ (hL.isFinProbDist_iterate_mulVec k hp₀).sum_eq_one
          _ = (K : ℝ) + 1 := by simp
      rw [hinner, inv_mul_cancel₀ hKpos.ne']
  obtain ⟨v, hv_mem, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_setOf_isFinProbDist.tendsto_subseq hc_mem
  refine ⟨v, hv_mem, ?_⟩
  have hcont_mulVec : Continuous (fun p : S → ℝ ↦ L.mulVec p) :=
    continuous_pi fun x ↦ continuous_finsetSum univ (f := fun y (p : S → ℝ) ↦ L x y * p y)
      fun y _ ↦ continuous_const.mul (continuous_apply y)
  have hlim_diff : Tendsto (fun n ↦ L.mulVec (c (φ n)) - c (φ n)) atTop (𝓝 (L.mulVec v - v)) :=
    (hcont_mulVec.tendsto v).comp hφ_lim |>.sub hφ_lim
  have htele : ∀ K x, (L.mulVec (c K) - c K) x =
      (((L.mulVec)^[K + 1] p₀ x - p₀ x) / ((K : ℝ) + 1)) := fun K x ↦ by
    have hlin : L.mulVec (c K) =
        ((K + 1 : ℝ))⁻¹ • ∑ k ∈ range (K + 1), (L.mulVec)^[k + 1] p₀ := by
      ext z
      simp only [c, Matrix.mulVec, dotProduct, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      calc
        ∑ y : S, L z y * (((K : ℝ) + 1)⁻¹ * ∑ k ∈ range (K + 1), (L.mulVec)^[k] p₀ y)
          = ∑ y : S, ((K : ℝ) + 1)⁻¹ * ∑ k ∈ range (K + 1), L z y * (L.mulVec)^[k] p₀ y := by
            refine sum_congr rfl fun y _ ↦ ?_
            rw [← mul_assoc, mul_comm (L z y), mul_assoc, mul_sum]
        _ = ((K : ℝ) + 1)⁻¹ * ∑ y : S, ∑ k ∈ range (K + 1), L z y * (L.mulVec)^[k] p₀ y :=
            (mul_sum _ _ _).symm
        _ = ((K : ℝ) + 1)⁻¹ * ∑ k ∈ range (K + 1), (L.mulVec)^[k + 1] p₀ z := by
            rw [sum_comm]
            refine congrArg (((K : ℝ) + 1)⁻¹ * ·) (sum_congr rfl fun k _ ↦ ?_)
            rw [Function.iterate_succ_apply']; rfl
    rw [Pi.sub_apply, hlin]
    simp only [c, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← mul_sub, ← sum_sub_distrib]
    rw [sum_range_sub (fun k ↦ (L.mulVec)^[k] p₀ x) (K + 1), Function.iterate_zero_apply,
      div_eq_inv_mul]
  have hzero_K : Tendsto (fun K ↦ L.mulVec (c K) - c K) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro x
    have hbound : ∀ K : ℕ, ‖(L.mulVec (c K) - c K) x‖ ≤ 1 / ((K : ℝ) + 1) := fun K ↦ by
      have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      have ha₀ := (hL.isFinProbDist_iterate_mulVec (K + 1) hp₀).nonneg x
      have ha₁ := (hL.isFinProbDist_iterate_mulVec (K + 1) hp₀).le_one x
      have hb₀ := hp₀.nonneg x
      have hb₁ := hp₀.le_one x
      rw [htele K x, Real.norm_eq_abs, abs_div, abs_of_pos hKpos]
      refine div_le_div_of_nonneg_right ?_ hKpos.le
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    simpa only [Pi.zero_apply] using
      squeeze_zero_norm hbound tendsto_one_div_add_atTop_nhds_zero_nat
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim_diff (hzero_K.comp hφ_mono.tendsto_atTop))

/-- If a finite probability distribution `v` is an eigenvector of a column-stochastic matrix `L`
with eigenvalue `κ`, then `κ = 1`. -/
lemma IsColStochasticMatrix.eigenvalue_eq_one_of_isFinProbDist (hL : IsColStochasticMatrix L)
    (hv : IsFinProbDist v) (heig : L.mulVec v = κ • v) : κ = 1 := by
  have hsum : ∑ x, L.mulVec v x = κ * ∑ x, v x := by rw [heig]; simp [← mul_sum]
  rw [hL.sum_mulVec v, hv.sum_eq_one, mul_one] at hsum
  exact hsum.symm

/-- Every eigenvector `v` of a finite column-stochastic matrix `L` with eigenvalue `κ ≠ 1` has
coordinate sum `∑ x, v x = 0`. -/
lemma IsColStochasticMatrix.sum_eq_zero_of_mulVec_eq_smul (hL : IsColStochasticMatrix L)
    (heig : L.mulVec v = κ • v) (hκ : κ ≠ 1) : ∑ x, v x = 0 := by
  have hsum : ∑ x, L.mulVec v x = κ * ∑ x, v x := by rw [heig]; simp [← mul_sum]
  rw [hL.sum_mulVec v] at hsum
  have hsub : (1 - κ) * ∑ x, v x = 0 := by linarith
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hκ.symm)

/-- An eigenvector of a finite column-stochastic matrix corresponding to an eigenvalue `κ ≠ 1` can
never be a probability distribution. -/
lemma IsColStochasticMatrix.not_isFinProbDist_of_mulVec_eq_smul (hL : IsColStochasticMatrix L)
    (heig : L.mulVec v = κ • v) (hκ : κ ≠ 1) : ¬ IsFinProbDist v :=
  fun hv ↦ hκ (hL.eigenvalue_eq_one_of_isFinProbDist hv heig)

/-- Every nonzero eigenvector `v` of a finite column-stochastic matrix `L` with eigenvalue `κ ≠ 1`
has strict sign changes: there exist states `x` and `y` with `0 < v x` and `v y < 0`. -/
theorem IsColStochasticMatrix.exists_pos_and_neg_of_mulVec_eq_smul (hL : IsColStochasticMatrix L)
    (hv : v ≠ 0) (heig : L.mulVec v = κ • v) (hκ : κ ≠ 1) :
    (∃ x, 0 < v x) ∧ (∃ y, v y < 0) := by
  have hsum := hL.sum_eq_zero_of_mulVec_eq_smul heig hκ
  refine ⟨?_, ?_⟩
  · by_contra! hnonpos
    have hneg_zero : ∀ x ∈ (univ : Finset S), -v x = 0 :=
      (sum_eq_zero_iff_of_nonneg fun x _ ↦ neg_nonneg.mpr (hnonpos x)).mp
        (by rw [sum_neg_distrib, hsum, neg_zero])
    exact hv (funext fun x ↦ neg_eq_zero.mp (hneg_zero x (mem_univ x)))
  · by_contra! hnonneg
    have hpos_zero : ∀ x ∈ (univ : Finset S), v x = 0 :=
      (sum_eq_zero_iff_of_nonneg fun x _ ↦ hnonneg x).mp hsum
    exact hv (funext fun x ↦ hpos_zero x (mem_univ x))

end FiniteSpectrum

section NatSpectrum

variable {L : ℕ → ℕ → ℝ} {v : ℕ → ℝ} {κ : ℝ}

/-- Any real `ℓ¹`-eigenvalue `κ` of a column-stochastic kernel `L` on `ℕ` satisfies `|κ| ≤ 1`. -/
lemma IsNatColStochastic.abs_eigenvalue_le_one (hL : IsNatColStochastic L)
    (hv_sum : Summable (fun x ↦ |v x|)) (hv : v ≠ 0)
    (heig : ∀ x, natMarkovStep L v x = κ * v x) : |κ| ≤ 1 := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hv
  have hnorm_pos : 0 < ∑' x, |v x| :=
    lt_of_lt_of_le (abs_pos.mpr hx₀) (hv_sum.le_tsum x₀ fun x _ ↦ abs_nonneg (v x))
  have hle : |κ| * ∑' x, |v x| ≤ 1 * ∑' x, |v x| := by
    calc
      |κ| * ∑' x, |v x| = ∑' x, |κ| * |v x| := tsum_mul_left.symm
      _ = ∑' x, |natMarkovStep L v x| := tsum_congr fun x ↦ by rw [heig x, abs_mul]
      _ ≤ ∑' x, |v x| := hL.tsum_abs_natMarkovStep_le hv_sum
      _ = 1 * ∑' x, |v x| := (one_mul _).symm
  exact le_of_mul_le_mul_right hle hnorm_pos

/-- Every real `ℓ¹`-eigenvalue `κ` of a column-stochastic kernel `L` on `ℕ` satisfies
`-1 ≤ κ ≤ 1`. -/
lemma IsNatColStochastic.eigenvalue_mem_Icc (hL : IsNatColStochastic L)
    (hv_sum : Summable (fun x ↦ |v x|)) (hv : v ≠ 0)
    (heig : ∀ x, natMarkovStep L v x = κ * v x) : -1 ≤ κ ∧ κ ≤ 1 :=
  abs_le.mp (hL.abs_eigenvalue_le_one hv_sum hv heig)

/-- If a probability distribution `v` on `ℕ` is an eigenvector of a column-stochastic kernel `L`
with eigenvalue `κ`, then `κ = 1`. -/
lemma IsNatColStochastic.eigenvalue_eq_one_of_isNatProbDist (hL : IsNatColStochastic L)
    (hv : IsNatProbDist v) (heig : ∀ x, natMarkovStep L v x = κ * v x) : κ = 1 := by
  have hsum : ∑' x, natMarkovStep L v x = κ * ∑' x, v x :=
    (tsum_congr heig).trans tsum_mul_left
  rw [hL.tsum_natMarkovStep hv.summable_abs, hv.tsum_eq_one, mul_one] at hsum
  exact hsum.symm

/-- Every `ℓ¹`-eigenvector `v` of a column-stochastic kernel `L` on `ℕ` with eigenvalue `κ ≠ 1`
satisfies `∑' x, v x = 0`. -/
lemma IsNatColStochastic.tsum_eq_zero_of_natMarkovStep_eq_mul (hL : IsNatColStochastic L)
    (hv_sum : Summable (fun x ↦ |v x|)) (heig : ∀ x, natMarkovStep L v x = κ * v x)
    (hκ : κ ≠ 1) : ∑' x, v x = 0 := by
  have hsum : ∑' x, natMarkovStep L v x = κ * ∑' x, v x :=
    (tsum_congr heig).trans tsum_mul_left
  rw [hL.tsum_natMarkovStep hv_sum] at hsum
  have hsub : (1 - κ) * ∑' x, v x = 0 := by linarith
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hκ.symm)

/-- An eigenvector of a column-stochastic kernel on `ℕ` with eigenvalue `κ ≠ 1` can never be a
probability distribution on `ℕ`. -/
lemma IsNatColStochastic.not_isNatProbDist_of_natMarkovStep_eq_mul (hL : IsNatColStochastic L)
    (heig : ∀ x, natMarkovStep L v x = κ * v x) (hκ : κ ≠ 1) : ¬ IsNatProbDist v :=
  fun hv ↦ hκ (hL.eigenvalue_eq_one_of_isNatProbDist hv heig)

/-- Every nonzero `ℓ¹`-eigenvector `v` of a column-stochastic kernel `L` on `ℕ` with eigenvalue
`κ ≠ 1` has strict sign changes: `(∃ x, 0 < v x) ∧ (∃ y, v y < 0)`. -/
theorem IsNatColStochastic.exists_pos_and_neg_of_natMarkovStep_eq_mul (hL : IsNatColStochastic L)
    (hv_sum : Summable (fun x ↦ |v x|)) (hv : v ≠ 0)
    (heig : ∀ x, natMarkovStep L v x = κ * v x) (hκ : κ ≠ 1) :
    (∃ x, 0 < v x) ∧ (∃ y, v y < 0) := by
  have hv_summable : Summable v := hv_sum.of_abs
  have htsum := hL.tsum_eq_zero_of_natMarkovStep_eq_mul hv_sum heig hκ
  refine ⟨?_, ?_⟩
  · by_contra! hnonpos
    have hneg_zero : ∀ x : ℕ, -v x = 0 := fun x ↦ by
      have hle : -v x ≤ ∑' z, -v z :=
        hv_summable.neg.le_tsum x fun z _ ↦ neg_nonneg.mpr (hnonpos z)
      rw [tsum_neg, htsum, neg_zero] at hle
      exact le_antisymm hle (neg_nonneg.mpr (hnonpos x))
    exact hv (funext fun x ↦ neg_eq_zero.mp (hneg_zero x))
  · by_contra! hnonneg
    have hpos_zero : ∀ x : ℕ, v x = 0 := fun x ↦ by
      have hle : v x ≤ ∑' z, v z := hv_summable.le_tsum x fun z _ ↦ hnonneg z
      rw [htsum] at hle; exact le_antisymm hle (hnonneg x)
    exact hv (funext hpos_zero)

end NatSpectrum

/-! ### 4. Initial value problem and `ℓ`-step transition probabilities -/

section FiniteInitialValue

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Iterating the one-step Markov map `L.mulVec` `ℓ` times coincides with multiplying by the
matrix power `L ^ ℓ`. -/
lemma mulVec_iterate (L : Matrix S S ℝ) (ℓ : ℕ) (p₀ : S → ℝ) :
    (L.mulVec)^[ℓ] p₀ = (L ^ ℓ).mulVec p₀ := by
  induction ℓ with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, Matrix.mulVec_mulVec, pow_succ']

/-- Entrywise `ℓ`-step initial value formula on a finite state space:
`(L.mulVec)^[ℓ] p₀ x = ∑ y, (L ^ ℓ) x y * p₀ y`. -/
lemma mulVec_iterate_apply (L : Matrix S S ℝ) (ℓ : ℕ) (p₀ : S → ℝ) (x : S) :
    (L.mulVec)^[ℓ] p₀ x = ∑ y, (L ^ ℓ) x y * p₀ y := by
  rw [mulVec_iterate]; rfl

/-- Multiplying an initial finite probability distribution `p₀` by `L ^ ℓ` yields a finite
probability distribution. -/
lemma IsColStochasticMatrix.isFinProbDist_pow_mulVec {L : Matrix S S ℝ}
    (hL : IsColStochasticMatrix L) (ℓ : ℕ) {p₀ : S → ℝ} (hp₀ : IsFinProbDist p₀) :
    IsFinProbDist ((L ^ ℓ).mulVec p₀) :=
  (hL.pow ℓ).isFinProbDist_mulVec hp₀

/-- Starting from `Pi.single y 1`, the `ℓ`-step distribution at `x` equals `(L ^ ℓ) x y`. -/
lemma pow_mulVec_single_one (L : Matrix S S ℝ) (ℓ : ℕ) (x y : S) :
    (L ^ ℓ).mulVec (Pi.single y 1) x = (L ^ ℓ) x y := by
  simp [Matrix.mulVec]

lemma mulVec_iterate_single_one (L : Matrix S S ℝ) (ℓ : ℕ) (x y : S) :
    (L.mulVec)^[ℓ] (Pi.single y 1) x = (L ^ ℓ) x y := by
  rw [mulVec_iterate, pow_mulVec_single_one]

lemma mulVec_iterate_ite_one (L : Matrix S S ℝ) (ℓ : ℕ) (x y : S) :
    (L.mulVec)^[ℓ] (fun z ↦ if z = y then (1 : ℝ) else 0) x = (L ^ ℓ) x y := by
  rw [mulVec_iterate_apply]; simp

end FiniteInitialValue

section NatInitialValue

/-- Recursive `ℓ`-step Markov transition kernel on `ℕ`: `natMarkovKernelPow L 0` is the Kronecker
delta kernel and `natMarkovKernelPow L (ℓ + 1) x y = ∑' z, L x z * natMarkovKernelPow L ℓ z y`. -/
noncomputable def natMarkovKernelPow (L : ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0 => fun x y ↦ if x = y then 1 else 0
  | ℓ + 1 => fun x y ↦ ∑' z : ℕ, L x z * natMarkovKernelPow L ℓ z y

lemma natMarkovKernelPow_def (L : ℕ → ℕ → ℝ) (ℓ : ℕ) :
    natMarkovKernelPow L ℓ =
      match ℓ with
      | 0 => fun x y ↦ if x = y then 1 else 0
      | k + 1 => fun x y ↦ ∑' z : ℕ, L x z * natMarkovKernelPow L k z y := by
  cases ℓ <;> rfl

@[simp, grind =]
lemma natMarkovKernelPow_zero (L : ℕ → ℕ → ℝ) (x y : ℕ) :
    natMarkovKernelPow L 0 x y = if x = y then 1 else 0 := by rfl

@[simp, grind =]
lemma natMarkovKernelPow_succ (L : ℕ → ℕ → ℝ) (ℓ x y : ℕ) :
    natMarkovKernelPow L (ℓ + 1) x y = ∑' z : ℕ, L x z * natMarkovKernelPow L ℓ z y := by rfl

lemma natMarkovKernelPow_succ_eq_natMarkovStep (L : ℕ → ℕ → ℝ) (ℓ x y : ℕ) :
    natMarkovKernelPow L (ℓ + 1) x y =
      natMarkovStep L (fun z ↦ natMarkovKernelPow L ℓ z y) x := by rfl

lemma natMarkovKernelPow_one (L : ℕ → ℕ → ℝ) (x y : ℕ) :
    natMarkovKernelPow L 1 x y = L x y := by
  simp [natMarkovKernelPow_succ, natMarkovKernelPow_zero]

/-- Every power `natMarkovKernelPow L ℓ` of a column-stochastic kernel `L` on `ℕ` is
column-stochastic. -/
lemma IsNatColStochastic.natMarkovKernelPow {L : ℕ → ℕ → ℝ} (hL : IsNatColStochastic L) (ℓ : ℕ) :
    IsNatColStochastic (Papers.arxiv_2106_03284.natMarkovKernelPow L ℓ) := by
  induction ℓ with
  | zero => rw [isNatColStochastic_iff_forall_isNatProbDist]; exact isNatProbDist_ite
  | succ k ih =>
    rw [isNatColStochastic_iff_forall_isNatProbDist]
    exact fun y ↦ hL.isNatProbDist_natMarkovStep (ih.isNatProbDist_col y)

lemma IsNatColStochastic.summable_abs_iterate_natMarkovStep {L : ℕ → ℕ → ℝ}
    (hL : IsNatColStochastic L) (ℓ : ℕ) {p₀ : ℕ → ℝ} (hp₀ : Summable (fun y ↦ |p₀ y|)) :
    Summable (fun x ↦ |(natMarkovStep L)^[ℓ] p₀ x|) := by
  induction ℓ with
  | zero => exact hp₀
  | succ k ih => rw [Function.iterate_succ_apply']; exact hL.summable_abs_natMarkovStep ih

/-- Iterating `natMarkovStep L` `ℓ` times preserves probability distributions on `ℕ`. -/
lemma IsNatColStochastic.isNatProbDist_iterate_natMarkovStep {L : ℕ → ℕ → ℝ}
    (hL : IsNatColStochastic L) (ℓ : ℕ) {p₀ : ℕ → ℝ} (hp₀ : IsNatProbDist p₀) :
    IsNatProbDist ((natMarkovStep L)^[ℓ] p₀) := by
  induction ℓ with
  | zero => exact hp₀
  | succ k ih => rw [Function.iterate_succ_apply']; exact hL.isNatProbDist_natMarkovStep ih

/-- Solution of the `ℓ`-step initial value problem on `ℕ`: for column-stochastic `L` and any
absolutely summable `p₀`,
`(natMarkovStep L)^[ℓ] p₀ x = ∑' y, natMarkovKernelPow L ℓ x y * p₀ y`. -/
theorem IsNatColStochastic.natMarkovStep_iterate_apply {L : ℕ → ℕ → ℝ}
    (hL : IsNatColStochastic L) (ℓ : ℕ) {p₀ : ℕ → ℝ} (hp₀ : Summable (fun y ↦ |p₀ y|))
    (x : ℕ) :
    (natMarkovStep L)^[ℓ] p₀ x =
      ∑' y : ℕ, Papers.arxiv_2106_03284.natMarkovKernelPow L ℓ x y * p₀ y := by
  induction ℓ generalizing x with
  | zero =>
    simp only [Function.iterate_zero_apply, natMarkovKernelPow_zero]
    have hite : (fun y ↦ (if x = y then (1 : ℝ) else 0) * p₀ y) =
        fun y ↦ if y = x then p₀ x else 0 := by
      ext y
      rcases eq_or_ne y x with rfl | hne
      · simp
      · simp [hne, Ne.symm hne]
    rw [hite, tsum_ite_eq]
  | succ k ih =>
    have hk : IsNatColStochastic (Papers.arxiv_2106_03284.natMarkovKernelPow L k) :=
      hL.natMarkovKernelPow k
    rw [Function.iterate_succ_apply', natMarkovStep_apply]
    have hinner : (fun z ↦ L x z * (natMarkovStep L)^[k] p₀ z) =
        fun z ↦ ∑' y, L x z * (Papers.arxiv_2106_03284.natMarkovKernelPow L k z y * p₀ y) := by
      ext z; rw [ih z, ← tsum_mul_left]
    rw [hinner]
    have hprod_abs : Summable (Function.uncurry fun z y ↦
        |L x z * (Papers.arxiv_2106_03284.natMarkovKernelPow L k z y * p₀ y)|) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun zy ↦ ?_)
        (hk.summable_uncurry_abs_mul hp₀)
      dsimp [Function.uncurry]
      rw [abs_mul, abs_of_nonneg (hL.nonneg x zy.1)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hL.entry_le_one x zy.1)
    rw [(Summable.tsum_comm hprod_abs.of_abs).symm]
    refine tsum_congr fun y ↦ ?_
    simp only [← mul_assoc]; rw [tsum_mul_right, ← natMarkovKernelPow_succ]

lemma IsNatColStochastic.natMarkovStep_iterate_eq {L : ℕ → ℕ → ℝ} (hL : IsNatColStochastic L)
    (ℓ : ℕ) {p₀ : ℕ → ℝ} (hp₀ : Summable (fun y ↦ |p₀ y|)) :
    (natMarkovStep L)^[ℓ] p₀ =
      natMarkovStep (Papers.arxiv_2106_03284.natMarkovKernelPow L ℓ) p₀ :=
  funext (hL.natMarkovStep_iterate_apply ℓ hp₀)

lemma IsNatColStochastic.summable_natMarkovKernelPow_mul {L : ℕ → ℕ → ℝ}
    (hL : IsNatColStochastic L) (ℓ₁ ℓ₂ x y : ℕ) :
    Summable (fun z ↦ Papers.arxiv_2106_03284.natMarkovKernelPow L ℓ₁ x z *
      Papers.arxiv_2106_03284.natMarkovKernelPow L ℓ₂ z y) :=
  (hL.natMarkovKernelPow ℓ₁).summable_mul
    ((hL.natMarkovKernelPow ℓ₂).isNatProbDist_col y).summable_abs x

/-- Chapman–Kolmogorov identity for `natMarkovKernelPow` on `ℕ`:
`natMarkovKernelPow L (ℓ₁ + ℓ₂) x y` equals
`∑' z, natMarkovKernelPow L ℓ₁ x z * natMarkovKernelPow L ℓ₂ z y`. -/
theorem IsNatColStochastic.natMarkovKernelPow_add {L : ℕ → ℕ → ℝ} (hL : IsNatColStochastic L)
    (ℓ₁ ℓ₂ x y : ℕ) :
    Papers.arxiv_2106_03284.natMarkovKernelPow L (ℓ₁ + ℓ₂) x y =
      ∑' z : ℕ, Papers.arxiv_2106_03284.natMarkovKernelPow L ℓ₁ x z *
        Papers.arxiv_2106_03284.natMarkovKernelPow L ℓ₂ z y := by
  have hiter : ∀ k z, Papers.arxiv_2106_03284.natMarkovKernelPow L (k + ℓ₂) z y =
      (natMarkovStep L)^[k]
        (fun w ↦ Papers.arxiv_2106_03284.natMarkovKernelPow L ℓ₂ w y) z := by
    intro k
    induction k with
    | zero => intro z; simp
    | succ m ihm =>
      intro z
      rw [Nat.succ_add, natMarkovKernelPow_succ_eq_natMarkovStep, Function.iterate_succ_apply']
      exact congrArg (fun f ↦ natMarkovStep L f z) (funext ihm)
  rw [hiter ℓ₁ x]
  exact hL.natMarkovStep_iterate_apply ℓ₁
    ((hL.natMarkovKernelPow ℓ₂).isNatProbDist_col y).summable_abs x

/-- Starting from the concentrated indicator distribution `fun z ↦ if z = y then 1 else 0` on `ℕ`,
the `ℓ`-step distribution at `x` equals `natMarkovKernelPow L ℓ x y`. -/
theorem IsNatColStochastic.natMarkovStep_iterate_ite_one {L : ℕ → ℕ → ℝ}
    (hL : IsNatColStochastic L) (ℓ x y : ℕ) :
    (natMarkovStep L)^[ℓ] (fun z ↦ if z = y then (1 : ℝ) else 0) x =
      Papers.arxiv_2106_03284.natMarkovKernelPow L ℓ x y := by
  rw [hL.natMarkovStep_iterate_apply ℓ (isNatProbDist_ite y).summable_abs x]; simp

lemma IsNatColStochastic.natMarkovStep_iterate_single_one {L : ℕ → ℕ → ℝ}
    (hL : IsNatColStochastic L) (ℓ x y : ℕ) :
    (natMarkovStep L)^[ℓ] (Pi.single y (1 : ℝ)) x =
      Papers.arxiv_2106_03284.natMarkovKernelPow L ℓ x y := by
  have h : (Pi.single y (1 : ℝ) : ℕ → ℝ) = fun z ↦ if z = y then (1 : ℝ) else 0 := by
    ext z
    rcases eq_or_ne z y with rfl | hne
    · simp
    · simp [hne]
  rw [h]; exact hL.natMarkovStep_iterate_ite_one ℓ x y

end NatInitialValue

end Papers.arxiv_2106_03284
